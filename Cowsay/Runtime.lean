import Cowsay.CLI
import Cowsay.Wrap
import Cowsay.Render
import Cowsay.Templates
import Cowsay.CowFile

/-!
The executable's I/O boundary. Rendering, parsing, and cowfile interpretation
are Lean code. The application never starts a subprocess.
-/
namespace Cowsay

/-- Remove exactly one terminal LF, as in the original line-oriented input.
Other characters, including a CR before that LF, remain unchanged. -/
def chompInput (input : String) : String :=
  if input.endsWith "\n" then String.ofList input.toList.dropLast else input

/-- Search external cow directories before falling back to embedded art. -/
def cowDirectories : IO (List System.FilePath) := do
  match ← IO.getEnv "COWPATH" with
  | some value =>
      let separator := if System.Platform.isWindows then ';' else ':'
      pure ((value.splitOn (String.singleton separator)).filterMap fun part =>
        if part.isEmpty then none else some (System.FilePath.mk part))
  | none =>
      pure ["/usr/local/share/cows", "/usr/share/cowsay/cows", "/usr/share/cows"]

def hasPathSeparator (name : String) : Bool :=
  name.contains '/' || name.contains '\\'

def regularFile (path : System.FilePath) : IO Bool := do
  match ← path.metadata.toBaseIO with
  | .ok metadata => pure (metadata.type == .file)
  | .error _ => pure false

def readCow (path : System.FilePath) (config : Config) : IO String := do
  let source ← IO.FS.readFile path
  match parseCowFile source config.face config.mode with
  | .ok art => pure art
  | .error message => throw (IO.userError s!"{path}: {message}")

def loadCow (config : Config) : IO String := do
  if hasPathSeparator config.cow || (System.FilePath.mk config.cow).isAbsolute then
    return ← readCow config.cow config
  for directory in ← cowDirectories do
    for name in [config.cow, config.cow ++ ".cow"] do
      let path := directory / name
      if ← regularFile path then
        return ← readCow path config
  let name := if config.cow.endsWith ".cow" then
      String.ofList (config.cow.toList.take (config.cow.length - 4))
    else config.cow
  match renderBuiltin name config.face config.mode with
  | some art => pure art
  | none => throw (IO.userError s!"could not find cow '{config.cow}'; use --list to see available cows")

def availableCows : IO (List String) := do
  let mut names := builtinNames
  for directory in ← cowDirectories do
    if ← directory.isDir then
      for entry in ← directory.readDir do
        if entry.fileName.endsWith ".cow" && (← regularFile entry.path) then
          let name := String.ofList (entry.fileName.toList.take (entry.fileName.length - 4))
          if !names.contains name then names := name :: names
  pure (names.mergeSort (· ≤ ·))

/-- Render from an already prepared message. This function performs no I/O.
The exact renderer proofs start with these supplied arguments; argument parsing,
stdin chomp and art selection have separate regression/integration coverage. -/
def renderMessage (config : Config) (message art : String) : String :=
  renderBubble config.mode (prepareLines config message) ++ art

def run (args : List String) (mode : BubbleMode := .say) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  match parseArgs args mode with
  | .error message =>
      stderr.putStrLn s!"cowsay: {message}\nTry 'cowsay --help' for usage."
      return 2
  | .ok action =>
      try
        match action with
        | .help => stdout.putStr helpText
        | .version => stdout.putStrLn versionText
        | .list =>
            for name in ← availableCows do stdout.putStrLn name
        | .render config words =>
            -- Resolve art before blocking on stdin so file errors are immediate.
            let art ← loadCow config
            let message ← if words.isEmpty then
                pure (chompInput (← (← IO.getStdin).readToEnd))
              else pure (String.intercalate " " words)
            stdout.putStr (renderMessage config message art)
        stdout.flush
        return 0
      catch error =>
        stderr.putStrLn s!"cowsay: {error}"
        return 1

end Cowsay
