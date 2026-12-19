# Sample solutions

Bunch of sample solutions from various models.

## Inclusion

Only successful attempts are included in the collection, meaning multiple sessions might be needed to get a valid proof, and harder problems will only have solutions by a few stronger models.

## Validity

All sample solutions are tested right before being added to the collection (i.e. each solution is valid at the time of its commit). If breaking changes were introduced in Lean/Rocq, the solutions might rot and no longer compile.

## Version

Some of the sample solutions come with the exact version used to check the proof.

### Lean

This is the Lean script used to extract and format the Lean version string:

```lean4
import Lean

#eval show Lean.Meta.MetaM Unit from do
  let manifest ← IO.FS.readFile "lake-manifest.json"
  let json := (Lean.Json.parse manifest).toOption.get!
  let pkgs := (json.getObjValAs? (Array Lean.Json) "packages").toOption.get!
  let isMathlib (p : Lean.Json) :=
    (p.getObjValAs? String "name").toOption == some "mathlib"
  let pkg := (pkgs.find? isMathlib).get!
  let get (k : String) := (pkg.getObjValAs? String k).toOption.get!
  Lean.logInfo <|
    m!"Checked using live.lean-lang.org\n" ++
    m!"Latest Mathlib with Lean v{Lean.versionString}\n\n" ++
    m!"Lean version: {Lean.versionString}\n" ++
    m!"Lean git hash: {Lean.githash}\n\n" ++
    m!"Mathlib version: {get "inputRev"}\n" ++
    m!"Mathlib git hash: {get "rev"}"
```

### Rocq

This is the Python script used to extract the Rocq version string:

```python
import subprocess

library_path = subprocess.run(
    ["rocq", "-where"], capture_output=True, text=True
).stdout

platform_version = library_path.split("/")[1]
print(platform_version, flush=True)

subprocess.run(["rocq", "-v"])
```

## Prompt structure

### First prompt

#### Syntax

```txt
<instructions>:
<problem>
```

#### `<instructions>`

Lean:
1. `Complete the following lean 4 proof`
1. `Complete the following lean 4 proof and golf it to the smallest size possible`
1. `Complete the following lean 4 proof without using native_decide`
1. `Complete the following lean 4 proof without using native_decide and golf it to the smallest size possible`

Rocq:
1. `Complete the following rocq 9.1 proof`
1. `Complete the following rocq 9.1 proof without using vm_compute`

#### `<problem>`

Lean:
```txt
import Mathlib

...
```

Rocq:
```txt
...
```

### Follow-up prompt

#### Errors

```txt
Line <Number> error(s):
...

Line <Number> error(s):
...
```

#### Refusal

The model refuses to attempt the task or provides a low-effort response, typically citing difficulties with completion or flagging practical constraints, such as not having access to a Lean environment. In such cases, follow-up prompts would include a mix of affirmations that the task is doable and an explicit request for a proper, full-effort attempt or continuation.
