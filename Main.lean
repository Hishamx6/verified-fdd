/-
  Main.lean — `verified-fdd-oracle`
  =================================
  Compiled native Lean 4 CLI executing the formally verified `VerifiedFDD` procedures:
    - `--self-test`: Built-in verification of multi-rule shadowing & differential counterexamples.
    - `audit` (stdin): Audits a multi-dimensional policy for live rules, harmless redundancies,
      and shadowing conflicts, and outputs the pruned policy rule indices.
    - `diff` (stdin): Compares two policies over `bounds` and outputs `EQUIV` or
      `DIFF <pkt_coords> <act1> <act2>`.

  Line-oriented stdin protocol:
    Mode `audit`:
      Line 1: `BOUNDS <B_0> ... <B_{d-1}>`
      Line 2: `RULES <n>`
      Next `n` lines: `<lo_0> <hi_0> ... <lo_{d-1}> <hi_{d-1}> <action_nat>`
      Output per rule `i`:
        `LIVE <i> <w_0>,...,<w_{d-1}>`
        or `SHADOW_REDUNDANT <i>`
        or `SHADOW_CONFLICT <i> <prev_act> <w_0>,...,<w_{d-1}>`

    Mode `diff`:
      Line 1: `BOUNDS <B_0> ... <B_{d-1}>`
      Line 2: `POLICY1 <default1> <n1>`
      Next `n1` lines: `<lo_0> <hi_0> ... <lo_{d-1}> <hi_{d-1}> <action_nat>`
      Next line: `POLICY2 <default2> <n2>`
      Next `n2` lines: `<lo_0> <hi_0> ... <lo_{d-1}> <hi_{d-1}> <action_nat>`
      Output:
        `EQUIV` or `DIFF <w_0>,...,<w_{d-1}> <act1> <act2>`
-/
import VerifiedFDD

open VerifiedFDD

def trimWs (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

def splitTokens (s : String) : List String :=
  (trimWs s).splitOn " " |>.filter (fun t => !t.isEmpty)

def parseNatList (toks : List String) : Except String (List Nat) := do
  let mut out : List Nat := []
  for t in toks do
    match t.toNat? with
    | some n => out := out ++ [n]
    | none => throw s!"invalid Nat token '{t}'"
  return out

def formatPacket (pkt : Packet) : String :=
  String.intercalate "," (pkt.map toString)

def parseRuleLine (dim : Nat) (line : String) : Except String (Rule Nat) := do
  let nums ← parseNatList (splitTokens line)
  if nums.length != 2 * dim + 1 then
    throw s!"expected {2 * dim + 1} integers on rule line, got {nums.length}: '{line}'"
  let rec buildBox : Nat → List Nat → Except String (Box × Nat)
    | 0, [act] => .ok ([], act)
    | k + 1, lo :: hi :: rest => do
      let (ivs, act) ← buildBox k rest
      return ((lo, hi) :: ivs, act)
    | _, _ => .error "internal box parse mismatch"
  buildBox dim nums

def runSelfTest : IO UInt32 := do
  -- 2D joint-union shadowing test:
  -- Rule 0: [0, 5] x [0, 10] -> ALLOW (1)
  -- Rule 1: [6, 10] x [0, 10] -> DENY (0)
  -- Rule 2: [3, 8] x [2, 5] -> ALLOW (1)  <-- Shadowed jointly by Rule 0 + Rule 1 (conflict with Rule 1!)
  let bounds : Bounds := [10, 10]
  let r0 : Rule Nat := ([(0, 5), (0, 10)], 1)
  let r1 : Rule Nat := ([(6, 10), (0, 10)], 0)
  let r2 : Rule Nat := ([(3, 8), (2, 5)], 1)
  if !(isRuleShadowed bounds [r0, r1] r2.1) then
    IO.eprintln "FAIL self-test 1: expected r2 shadowed by r0 ∪ r1"
    return 1
  let conf := findShadowConflict bounds (compileFirstMatch bounds [r0, r1]) r2.1 r2.2
  match conf with
  | some ([6, 2], 0) => pure ()
  | other =>
    IO.eprintln s!"FAIL self-test 2: unexpected conflict witness {repr other}"
    return 1
  let d := diffPolicies bounds [r0, r1, r2] 0 [r0, r1] 0
  if d.isSome then
    IO.eprintln s!"FAIL self-test 3: pruned policy differed on {repr d}"
    return 1
  IO.println "OK verified-fdd-oracle self-test passed"
  return 0

def runAudit (lines : List String) : Except String (List String) := do
  match lines with
  | bLine :: rHdr :: rLines =>
    let bToks := splitTokens bLine
    let rToks := splitTokens rHdr
    match bToks, rToks with
    | "BOUNDS" :: bNums, ["RULES", nStr] =>
      let bounds ← parseNatList bNums
      let n ← match nStr.toNat? with | some v => .ok v | none => .error "bad RULES count"
      if rLines.length != n then
        throw s!"expected {n} rule lines, got {rLines.length}"
      let mut prevFdd : FDD (Option Nat) := constFDD bounds none
      let mut out : List String := []
      let mut idx : Nat := 0
      for line in rLines do
        let (box, act) ← parseRuleLine bounds.length line
        match findReachableWitness bounds prevFdd box with
        | some pkt =>
          out := out ++ [s!"LIVE {idx} {formatPacket pkt}"]
          prevFdd := combineFDD Option.or bounds prevFdd (boxFDD bounds box (some act) none)
        | none =>
          match findShadowConflict bounds prevFdd box act with
          | none =>
            out := out ++ [s!"SHADOW_REDUNDANT {idx}"]
          | some (cpkt, prevAct) =>
            out := out ++ [s!"SHADOW_CONFLICT {idx} {prevAct} {formatPacket cpkt}"]
        idx := idx + 1
      return out
    | _, _ => throw "invalid BOUNDS or RULES header"
  | _ => throw "insufficient input lines for audit"

def runDiff (lines : List String) : Except String String := do
  match lines with
  | bLine :: p1Hdr :: rest =>
    let bToks := splitTokens bLine
    let p1Toks := splitTokens p1Hdr
    match bToks, p1Toks with
    | "BOUNDS" :: bNums, ["POLICY1", d1Str, n1Str] =>
      let bounds ← parseNatList bNums
      let d1 ← match d1Str.toNat? with | some v => .ok v | none => .error "bad default1"
      let n1 ← match n1Str.toNat? with | some v => .ok v | none => .error "bad n1"
      if rest.length < n1 + 1 then
        throw "insufficient lines for POLICY1 + POLICY2 header"
      let p1Lines := rest.take n1
      let afterP1 := rest.drop n1
      match afterP1 with
      | p2Hdr :: p2Lines =>
        match splitTokens p2Hdr with
        | ["POLICY2", d2Str, n2Str] =>
          let d2 ← match d2Str.toNat? with | some v => .ok v | none => .error "bad default2"
          let n2 ← match n2Str.toNat? with | some v => .ok v | none => .error "bad n2"
          if p2Lines.length != n2 then
            throw s!"expected {n2} lines for POLICY2, got {p2Lines.length}"
          let mut P1 : Policy Nat := []
          for l in p1Lines do
            let r ← parseRuleLine bounds.length l
            P1 := P1 ++ [r]
          let mut P2 : Policy Nat := []
          for l in p2Lines do
            let r ← parseRuleLine bounds.length l
            P2 := P2 ++ [r]
          match diffPolicies bounds P1 d1 P2 d2 with
          | none => return "EQUIV"
          | some (pkt, (a1, a2)) => return s!"DIFF {formatPacket pkt} {a1} {a2}"
        | _ => throw "invalid POLICY2 header"
      | [] => throw "missing POLICY2 header"
    | _, _ => throw "invalid BOUNDS or POLICY1 header"
  | _ => throw "insufficient input lines for diff"

def main (args : List String) : IO UInt32 := do
  if args.contains "--self-test" then
    return (← runSelfTest)
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let lines := raw.splitOn "\n"
    |>.map trimWs
    |>.filter (fun l => !l.isEmpty && !l.startsWith "#")
  match args with
  | ["audit"] =>
    match runAudit lines with
    | .ok outLines =>
      for l in outLines do IO.println l
      return 0
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
  | ["diff"] =>
    match runDiff lines with
    | .ok res =>
      IO.println res
      return 0
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: verified-fdd-oracle [--self-test | audit | diff]"
    return 1
