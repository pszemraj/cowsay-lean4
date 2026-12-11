import Lake
open Lake DSL

package cowsay where
  version := v!"1.0.0"

@[default_target]
lean_lib Cowsay

lean_lib Tests

@[default_target]
lean_exe cowsay where
  root := `Main

@[default_target]
lean_exe cowthink where
  root := `ThinkMain

@[test_driver]
lean_exe cowsayTests where
  root := `Tests.Main
  needs := #[.packageTarget .anonymous `cowsay, .packageTarget .anonymous `cowthink]

lean_exe cowsayCompare where
  root := `Tests.Compare
  needs := #[.packageTarget .anonymous `cowsay, .packageTarget .anonymous `cowthink]
