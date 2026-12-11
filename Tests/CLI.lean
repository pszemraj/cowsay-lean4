import Cowsay.CLI

namespace Cowsay.Tests

private def expectAction (result : Except String Action) (expected : Action) : Bool :=
  match result with
  | .ok actual => actual == expected
  | .error _ => false

private def expectError (result : Except String Action) : Bool :=
  match result with
  | .error _ => true
  | .ok _ => false

private def moodTable : List (Char × String) :=
  [('b', "=="), ('d', "xx"), ('g', "$$"), ('p', "@@"),
   ('s', "**"), ('t', "--"), ('w', "OO"), ('y', "..")]

/-- Runtime checks for original CLI behavior and documented extensions.
The supplied callback records each named result in the common test runner. -/
def testCLI (check : String → Bool → IO Unit) : IO Unit := do
  check "CLI: empty argv selects stdin" <|
    expectAction (parseArgs []) (.render {} [])
  check "CLI: grouped moods and attached width" <|
    expectAction (parseArgs ["-bdW20", "hi"])
      (.render {width := 20, face := {eyes := "xx", tongue := "U "}} ["hi"])
  check "CLI: mood precedence ignores argument order" <|
    expectAction (parseArgs ["-ydb", "hi"])
      (.render {face := {eyes := "..", tongue := "U "}} ["hi"])
  check "CLI: eye truncation and single-character tongue" <|
    expectAction (parseArgs ["-e", "xyz", "-TQ", "hi"])
      (.render {face := {eyes := "xy", tongue := "Q"}} ["hi"])
  check "CLI: long values preserve embedded equals and empty tongue" <|
    expectAction (parseArgs ["--eyes=a=b", "--tongue=", "--width=12", "--file=tux", "x"])
      (.render {width := 12, cow := "tux", face := {eyes := "a=", tongue := ""}} ["x"])
  check "CLI: attached option value may begin with dash" <|
    expectAction (parseArgs ["-e-d", "hi"]) (.render {face := {eyes := "-d"}} ["hi"])
  check "CLI: separate option value may begin with dash" <|
    expectAction (parseArgs ["-e", "-d", "hi"]) (.render {face := {eyes := "-d"}} ["hi"])
  check "CLI: options end at the first operand" <|
    expectAction (parseArgs ["hi", "-d", "--width=2"]) (.render {} ["hi", "-d", "--width=2"])
  check "CLI: double dash ends options" <|
    expectAction (parseArgs ["--", "-d", "hi"]) (.render {} ["-d", "hi"])
  check "CLI: lone dash is an operand" <|
    expectAction (parseArgs ["-"]) (.render {} ["-"])
  check "CLI: think mode" <|
    expectAction (parseArgs ["--think", "hi"]) (.render {mode := .think} ["hi"])
  check "CLI: last explicit bubble mode wins" <|
    expectAction (parseArgs ["--think", "--say", "hi"]) (.render {} ["hi"])
  check "CLI: cowthink default mode" <|
    expectAction (parseArgs [] .think) (.render {mode := .think} [])
  check "CLI: no-wrap selects stdin" <|
    expectAction (parseArgs ["-n"]) (.render {noWrap := true} [])
  check "CLI: original legacy no-op flags" <|
    expectAction (parseArgs ["-LnN"]) (.render {noWrap := true} [])
  check "CLI: help action" <| expectAction (parseArgs ["--help"]) .help
  check "CLI: version action" <| expectAction (parseArgs ["--version"]) .version
  check "CLI: list action" <| expectAction (parseArgs ["-l"]) .list
  check "CLI: reject no-wrap with operands" <| expectError (parseArgs ["-n", "hi"])
  check "CLI: reject width below minimum" <| expectError (parseArgs ["--width=1"])
  check "CLI: width has no arbitrary upper limit" <|
    expectAction (parseArgs ["--width=4097"]) (.render {width := 4097} [])
  check "CLI: reject nonnumeric width" <| expectError (parseArgs ["--width=abc"])
  check "CLI: reject missing long-option value" <| expectError (parseArgs ["--eyes"])
  check "CLI: reject missing short-option value" <| expectError (parseArgs ["-W"])
  check "CLI: reject value on a valueless option" <| expectError (parseArgs ["--help=1"])
  check "CLI: reject unknown short option" <| expectError (parseArgs ["-z"])
  check "CLI: reject unknown long option" <| expectError (parseArgs ["--z"])
  check "CLI: reject empty cowfile name" <| expectError (parseArgs ["-f", ""])

  -- Independent specification: the highest-priority selected mood supplies
  -- the eyes, and the presence of either dead or stoned supplies the tongue.
  -- Exercise every subset as separate flags and clusters in both directions.
  for mask in List.range 256 do
    let selected := moodTable.zipIdx.filterMap fun (entry, index) =>
      if mask.testBit index then some entry else none
    let flags := selected.map (·.1)
    let eyes := (selected.reverse.head?.map (·.2)).getD "XY"
    let tongue := if flags.contains 'd' || flags.contains 's' then "U " else "Z "
    let expected := Action.render {face := {eyes, tongue}} ["message"]
    let custom := ["-e", "XY", "-T", "Z "]
    let separate := flags.map fun flag => "-" ++ String.singleton flag
    let cluster := if flags.isEmpty then [] else ["-" ++ String.ofList flags]
    let reverseCluster := if flags.isEmpty then [] else ["-" ++ String.ofList flags.reverse]
    check s!"CLI: mood subset {mask}, separate forward" <|
      expectAction (parseArgs (custom ++ separate ++ ["message"])) expected
    check s!"CLI: mood subset {mask}, separate reverse after custom values" <|
      expectAction (parseArgs (separate.reverse ++ custom ++ ["message"])) expected
    check s!"CLI: mood subset {mask}, grouped forward" <|
      expectAction (parseArgs (custom ++ cluster ++ ["message"])) expected
    check s!"CLI: mood subset {mask}, grouped reverse" <|
      expectAction (parseArgs (reverseCluster ++ custom ++ ["message"])) expected

  check "CLI: non-BMP eyes truncate at two scalars" <|
    expectAction (parseArgs ["-e", "🐄👀Z", "message"])
      (.render {face := {eyes := "🐄👀"}} ["message"])
  check "CLI: non-BMP tongue truncates at two scalars" <|
    expectAction (parseArgs ["-T", "🐮💬X", "message"])
      (.render {face := {tongue := "🐮💬"}} ["message"])
  check "CLI: combining mark counts as a scalar" <|
    expectAction (parseArgs ["-e", "éx", "message"])
      (.render {face := {eyes := "é"}} ["message"])
  check "CLI: one Unicode scalar is preserved" <|
    expectAction (parseArgs ["-e", "🐄", "message"])
      (.render {face := {eyes := "🐄"}} ["message"])
  check "CLI: empty eyes are preserved" <|
    expectAction (parseArgs ["-e", "", "message"])
      (.render {face := {eyes := ""}} ["message"])
  check "CLI: CJK eyes truncate at two scalars" <|
    expectAction (parseArgs ["-e", "你好世界", "message"])
      (.render {face := {eyes := "你好"}} ["message"])
  check "CLI: attached Unicode option value" <|
    expectAction (parseArgs ["-e🐄👀X", "message"])
      (.render {face := {eyes := "🐄👀"}} ["message"])
  check "CLI: Unicode operands retain their exact text" <|
    expectAction (parseArgs ["γειά", "世界", "🐮"])
      (.render {} ["γειά", "世界", "🐮"])
  check "CLI: minimum wrap column" <|
    expectAction (parseArgs ["-W2", "x"]) (.render {width := 2} ["x"])
  check "CLI: large wrap column" <|
    expectAction (parseArgs ["-W4096", "x"]) (.render {width := 4096} ["x"])
  check "CLI: wrap column beyond machine integer range" <|
    expectAction (parseArgs ["--width=1844674407370955161600000000000000000000", "x"])
      (.render {width := 1844674407370955161600000000000000000000} ["x"])
  check "CLI: decimal width with leading zeros" <|
    expectAction (parseArgs ["-W0002", "x"]) (.render {width := 2} ["x"])
  check "CLI: reject negative width" <| expectError (parseArgs ["-W-2"])
  check "CLI: reject zero width" <| expectError (parseArgs ["-W0"])
  check "CLI: reject fractional width" <| expectError (parseArgs ["-W2.5"])
  check "CLI: reject empty width" <| expectError (parseArgs ["--width="])
  check "CLI: literal zero is a message operand" <|
    expectAction (parseArgs ["0"]) (.render {} ["0"])
  check "CLI: literal empty argument is a message operand" <|
    expectAction (parseArgs [""]) (.render {} [""])

end Cowsay.Tests
