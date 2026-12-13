import Cowsay.Types

/-!
Command-line parsing, entirely in Lean. Parsing stops at the first operand,
as it does with the original Getopt::Std interface. Personality switches are
collected before being applied in the original fixed precedence order.
-/
namespace Cowsay

def versionText : String := "cowsay-lean 0.1.1 (Lean 4)"

def helpText : String :=
  "Usage: cowsay [-bdgpstwy] [-n] [-e eyes] [-T tongue] [-W columns] [-f cow] [message ...]\n" ++
  "       cowthink [options] [message ...]\n\n" ++
  "With no message arguments, read standard input until EOF.\n" ++
  "Options stop at the first message argument; -- ends option parsing.\n\n" ++
  "  -b -d -g -p -s -t -w -y  Borg, dead, greedy, paranoid, stoned, tired, wired, young\n" ++
  "  -e, --eyes TEXT           First two characters of TEXT (default: oo)\n" ++
  "  -T, --tongue TEXT         First two characters of TEXT (default: two spaces)\n" ++
  "  -W, --width N             Wrap column, N >= 2 (default: 40; up to N-1 characters)\n" ++
  "  -n, --no-wrap             Preserve input lines; stdin only; expand tabs at 8 columns\n" ++
  "  -f, --file NAME           Built-in cow name or a path to a declarative cowfile\n" ++
  "  -l, --list               List available cows\n" ++
  "      --think              Use a thought bubble\n" ++
  "      --say                Use a speech bubble\n" ++
  "  -h, --help               Show this help\n" ++
  "      --version            Show the version\n\n" ++
  "Short flags may be grouped; option values may be attached (-bdW20, -e^^).\n" ++
  "Long value options also accept --width=20. Mood precedence follows the original\n" ++
  "b,d,g,p,s,t,w,y order regardless of argument order; moods override -e/-T.\n" ++
  "Legacy -L and -N are accepted as no-ops, matching the original.\n"

private inductive ValueOption where
  | eyes
  | tongue
  | width
  | file
  deriving BEq, Repr, Inhabited

private def ValueOption.label : ValueOption → String
  | .eyes => "--eyes/-e"
  | .tongue => "--tongue/-T"
  | .width => "--width/-W"
  | .file => "--file/-f"

private structure ParseState where
  config : Config
  moods : List Char := []
  pending : Option ValueOption := none
  stopped : Bool := false
  reversedMessage : List String := []
  help : Bool := false
  version : Bool := false
  list : Bool := false

private def setValue (state : ParseState) (option : ValueOption)
    (value : String) : Except String ParseState := do
  let config ← match option with
    | .eyes => pure { state.config with face.eyes := (value.take 2).toString }
    | .tongue => pure { state.config with face.tongue := (value.take 2).toString }
    | .file =>
      if value.isEmpty then throw "cowfile name must not be empty"
      else pure { state.config with cow := value }
    | .width =>
      match value.toNat? with
      | some width =>
        if width < 2 then
          throw "wrap column must be an integer of at least 2"
        else pure { state.config with width := width }
      | none => throw "wrap column must be an integer of at least 2"
  pure { state with config, pending := none }

private def valueOrPending (state : ParseState) (option : ValueOption)
    (value : Option String) : Except String ParseState :=
  match value with
  | some value => setValue state option value
  | none => pure { state with pending := some option }

private def shortValueOption : Char → Option ValueOption
  | 'e' => some .eyes
  | 'T' => some .tongue
  | 'W' => some .width
  | 'f' => some .file
  | _ => none

private def shortFlag (state : ParseState) (flag : Char) : Except String ParseState :=
  if ['b', 'd', 'g', 'p', 's', 't', 'w', 'y'].contains flag then
    pure { state with moods := flag :: state.moods }
  else match flag with
    | 'n' => pure { state with config.noWrap := true }
    | 'h' => pure { state with help := true }
    | 'l' => pure { state with list := true }
    | 'L' | 'N' => pure state
    | _ => throw s!"unknown option: -{flag}"

private def shortOptions (state : ParseState) : List Char → Except String ParseState
  | [] => pure state
  | flag :: rest => do
    match shortValueOption flag with
    | some option =>
      valueOrPending state option (if rest.isEmpty then none else some (String.ofList rest))
    | none =>
      let state ← shortFlag state flag
      shortOptions state rest

private def longOptions (state : ParseState) (option : String) : Except String ParseState := do
  let (name, value) := match option.splitOn "=" with
    | [] => ("", none)
    | name :: [] => (name, none)
    | name :: values => (name, some (String.intercalate "=" values))
  match name with
  | "eyes" => valueOrPending state .eyes value
  | "tongue" => valueOrPending state .tongue value
  | "width" => valueOrPending state .width value
  | "file" => valueOrPending state .file value
  | _ =>
    if value.isSome then throw s!"option --{name} does not accept a value"
    match name with
    | "help" => pure { state with help := true }
    | "version" => pure { state with version := true }
    | "list" => pure { state with list := true }
    | "think" => pure { state with config.mode := .think }
    | "say" => pure { state with config.mode := .say }
    | "no-wrap" => pure { state with config.noWrap := true }
    | _ => throw s!"unknown option: --{name}"

private def consumeArg (state : ParseState) (arg : String) : Except String ParseState :=
  if state.stopped then
    pure { state with reversedMessage := arg :: state.reversedMessage }
  else match state.pending with
    | some option => setValue state option arg
    | none =>
      if arg == "--" then pure { state with stopped := true }
      else if arg.startsWith "--" then longOptions state (arg.drop 2).toString
      else if arg.startsWith "-" && arg != "-" then shortOptions state (arg.toList.drop 1)
      else pure { state with stopped := true, reversedMessage := arg :: state.reversedMessage }

/-- Original fixed precedence: later personality cases override earlier eyes.
Dead and stoned set the tongue even if a later personality replaces their eyes. -/
def applyMoods (moods : List Char) (face : Face) : Face :=
  let face := if moods.contains 'b' then { face with eyes := "==" } else face
  let face := if moods.contains 'd' then { face with eyes := "xx", tongue := "U " } else face
  let face := if moods.contains 'g' then { face with eyes := "$$" } else face
  let face := if moods.contains 'p' then { face with eyes := "@@" } else face
  let face := if moods.contains 's' then { face with eyes := "**", tongue := "U " } else face
  let face := if moods.contains 't' then { face with eyes := "--" } else face
  let face := if moods.contains 'w' then { face with eyes := "OO" } else face
  if moods.contains 'y' then { face with eyes := ".." } else face

/-- Parse the command line without IO, external programs, or unbounded recursion.
The caller distinguishes an empty argument list from stdin at the IO boundary. -/
def parseArgs (args : List String) (defaultMode : BubbleMode := .say) : Except String Action := do
  let state ← args.foldlM consumeArg { config := { mode := defaultMode } }
  if let some option := state.pending then
    throw s!"missing value for {option.label}"
  if state.help then return .help
  if state.list then return .list
  if state.version then return .version
  let message := state.reversedMessage.reverse
  if state.config.noWrap && !message.isEmpty then
    throw "-n/--no-wrap accepts standard input only; pipe the message into cowsay"
  let config := { state.config with face := applyMoods state.moods state.config.face }
  pure (.render config message)

end Cowsay
