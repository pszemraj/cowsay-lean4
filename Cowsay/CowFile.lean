import Cowsay.Types

/-!
Declarative cowfiles, parsed entirely in Lean. This module never evaluates code.

Traditional files contain one `$the_cow = <<EOC;` heredoc, with comments and
blank lines outside it. Bare and double-quoted delimiters interpolate three
known variables; single-quoted delimiters are literal. An explicitly marked
plain format uses `{{eyes}}`, `{{tongue}}`, and `{{thoughts}}` instead.
-/
namespace Cowsay

private def variableValue (name : String) (face : Face) (mode : BubbleMode) : Except String String :=
  match name with
  | "eyes" => .ok face.eyes
  | "tongue" => .ok face.tongue
  | "thoughts" => .ok (thoughts mode)
  | _ => .error s!"unsupported cowfile variable '${name}'; use eyes, tongue, or thoughts"

private def identifierChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def escapeValue (c : Char) : Except String Char :=
  match c with
  | '\\' => .ok '\\'
  | '$' => .ok '$'
  | '@' => .ok '@'
  | 'n' => .ok '\n'
  | 'r' => .ok '\r'
  | 't' => .ok '\t'
  | 'f' => .ok (Char.ofNat 12)
  | 'b' => .ok (Char.ofNat 8)
  | 'a' => .ok (Char.ofNat 7)
  | 'e' => .ok (Char.ofNat 27)
  | c => if c.isAlphanum then
      .error s!"unsupported cowfile escape '\\{c}'"
    else .ok c

/-- Fuel is at least the input character count; every iteration consumes input. -/
private def legacyLoop : Nat → List Char → Face → BubbleMode → String → Except String String
  | _, [], _, _, out => .ok out
  | 0, _ :: _, _, _, _ => .error "cowfile parser exhausted its input budget"
  | n + 1, '\\' :: c :: rest, face, mode, out => do
      let c ← escapeValue c
      legacyLoop n rest face mode (out.push c)
  | _ + 1, ['\\'], _, _, _ => .error "unfinished escape at end of cowfile"
  | n + 1, '$' :: '{' :: rest, face, mode, out => do
      let (name, tail) := rest.span (· != '}')
      match tail with
      | '}' :: remaining =>
          let value ← variableValue (String.ofList name) face mode
          legacyLoop n remaining face mode (out ++ value)
      | _ => .error "unclosed ${...} placeholder in cowfile"
  | n + 1, '$' :: rest, face, mode, out => do
      let (name, remaining) := rest.span identifierChar
      if name.isEmpty then
        throw "unsupported '$' expression in cowfile; escape a literal dollar as \\$"
      let value ← variableValue (String.ofList name) face mode
      legacyLoop n remaining face mode (out ++ value)
  | n + 1, '@' :: c :: rest, face, mode, out =>
      if identifierChar c || c == '{' then
        .error "array interpolation is unsupported in cowfiles; escape a literal @ as \\@"
      else legacyLoop n (c :: rest) face mode (out.push '@')
  | n + 1, c :: rest, face, mode, out => legacyLoop n rest face mode (out.push c)

/-- Render the interpolation syntax used in classic cowsay heredoc art. -/
def renderLegacyTemplate (body : String) (face : Face) (mode : BubbleMode) : Except String String :=
  legacyLoop body.length body.toList face mode ""

private def plainLoop : Nat → List Char → Face → BubbleMode → String → Except String String
  | _, [], _, _, out => .ok out
  | 0, _ :: _, _, _, _ => .error "cowfile parser exhausted its input budget"
  | n + 1, '{' :: '{' :: rest, face, mode, out => do
      let (name, tail) := rest.span (· != '}')
      match tail with
      | '}' :: '}' :: remaining =>
          let value ← variableValue (String.ofList name) face mode
          plainLoop n remaining face mode (out ++ value)
      | _ => .error "unclosed {{...}} placeholder in plain cowfile"
  | n + 1, c :: rest, face, mode, out => plainLoop n rest face mode (out.push c)

/-- Render the explicit plain-art format. Backslashes are literal. -/
def renderPlainTemplate (body : String) (face : Face) (mode : BubbleMode) : Except String String :=
  plainLoop body.length body.toList face mode ""

private def trim (s : String) : String := s.trimAscii.toString

private def isCommentOrBlank (s : String) : Bool :=
  let s := trim s
  s.isEmpty || s.startsWith "#"

private structure HeredocHeader where
  delimiter : String
  literal : Bool

private def parseHeader (s : String) : Except String HeredocHeader := do
  let s := trim s
  if !s.startsWith "$the_cow" then
    throw "cowfile must contain one declarative '$the_cow = <<EOC;' heredoc; executable Perl is unsupported"
  let assignment := trim ((s.drop 8).toString)
  if !assignment.startsWith "=" then throw "expected '=' after '$the_cow'"
  let heredoc := trim ((assignment.drop 1).toString)
  if !heredoc.startsWith "<<" then throw "cowfile art must use a heredoc"
  let raw := trim ((heredoc.drop 2).toString)
  if !raw.endsWith ";" then throw "cowfile heredoc assignment must end with ';'"
  let quoted := trim ((raw.dropEnd 1).toString)
  let (delimiter, literal) :=
    if quoted.startsWith "'" && quoted.endsWith "'" && quoted.length ≥ 2 then
      (((quoted.drop 1).toString.dropEnd 1).toString, true)
    else if quoted.startsWith "\"" && quoted.endsWith "\"" && quoted.length ≥ 2 then
      (((quoted.drop 1).toString.dropEnd 1).toString, false)
    else (quoted, false)
  if delimiter.isEmpty || !delimiter.toList.all identifierChar then
    throw "cowfile heredoc delimiter must be a nonempty identifier"
  pure { delimiter, literal }

private def finishNewline (s : String) : String :=
  if s.isEmpty || s.endsWith "\n" then s else s ++ "\n"

/--
Parse a custom cowfile without executing it. Blank/comment lines may precede
and follow a traditional heredoc. The plain format begins with the exact line
`# cowsay-lean: plain`; subsequent lines are art, not comments or program code.
-/
def parseCowFile (source : String) (face : Face) (mode : BubbleMode) : Except String String := do
  let source := source.replace "\r\n" "\n"
  let lines := source.splitOn "\n"
  match lines with
  | "# cowsay-lean: plain" :: body =>
      let rendered ← renderPlainTemplate (String.intercalate "\n" body) face mode
      pure (finishNewline rendered)
  | _ =>
      let meaningful := lines.dropWhile isCommentOrBlank
      match meaningful with
      | [] => throw "cowfile contains no art"
      | headerLine :: rest =>
          let header ← parseHeader headerLine
          let (body, tail) := rest.span (· != header.delimiter)
          match tail with
          | [] => throw s!"missing cowfile heredoc terminator '{header.delimiter}'"
          | _ :: after =>
              if !after.all isCommentOrBlank then
                throw "executable or unsupported text after cowfile heredoc"
              let raw := if body.isEmpty then "" else String.intercalate "\n" body ++ "\n"
              if header.literal then pure raw
              else renderLegacyTemplate raw face mode

end Cowsay
