import Init.System.IO

/-!
Install already-built executables, using only Lean's filesystem API.
Run from the project directory: lake env lean --run Install.lean [PREFIX]
-/
def main (args : List String) : IO UInt32 := do
  try
    let installRoot ← match args with
      | [] =>
          match ← IO.getEnv (if System.Platform.isWindows then "USERPROFILE" else "HOME") with
          | some directory => pure (System.FilePath.mk directory / ".local")
          | none => throw (IO.userError "home directory is unavailable; pass an installation prefix")
      | [directory] => pure (System.FilePath.mk directory)
      | _ => throw (IO.userError "usage: lake env lean --run Install.lean [PREFIX]")
    let bin := installRoot / "bin"
    let suffix := if System.Platform.isWindows then ".exe" else ""
    for name in ["cowsay", "cowthink"] do
      let source := System.FilePath.mk ".lake" / "build" / "bin" / (name ++ suffix)
      if !(← source.pathExists) then
        throw (IO.userError s!"{source} is missing; run 'lake build cowsay cowthink' first")
      let destination := bin / (name ++ suffix)
      if (← destination.symlinkMetadata.toBaseIO).isOk then
        throw (IO.userError s!"{destination} already exists; remove it or choose another prefix")
    IO.FS.createDirAll bin
    for name in ["cowsay", "cowthink"] do
      let source := System.FilePath.mk ".lake" / "build" / "bin" / (name ++ suffix)
      let destination := bin / (name ++ suffix)
      IO.FS.writeBinFile destination (← IO.FS.readBinFile source)
      IO.setAccessRights destination {
        user := { read := true, write := true, execution := true }
        group := { read := true, execution := true }
        other := { read := true, execution := true }
      }
      IO.println s!"Installed {destination}"
    return 0
  catch error =>
    (← IO.getStderr).putStrLn s!"install: {error}"
    return 1
