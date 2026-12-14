import NoiseStability.Certificates

/-!
Independent integer replay of the mesh in Section 11 (mark 18).

Run after building the library, with
    lake env lean --run scripts/check_spline_grid.lean

This diagnostic uses compiled Lean arithmetic and returns a nonzero status on
any failed comparison. It is separate from the kernel proofs of the homogeneous
Bernstein inequalities in NoiseStability.Certificates.
-/
open NoiseStability.Certificates

namespace DirectMesh

def sample (k : Int) (i : Nat) : Int × Int :=
  let j := Int.ofNat i
  let r := 100000 - k * j
  (100 * (100 - k) * j * j * (300000 - k * j), r * r * r)

def testGrid (grid₁ grid₂ : Array (Int × Int)) (J bound a b : Int) : Bool := Id.run do
  let shift₁ : Nat := if a < 0 then 1 else 0
  let shift₂ : Nat := if b < 0 then 1 else 0
  for i in [0:1000] do
    let (c, r) := grid₁[i + shift₁]!
    let (f, t) := grid₂[i + shift₂]!
    let y := J * r * t
    let x := y + a * c * t + b * f * r
    if y ≤ 0 || 1000000 * x < bound * y then
      return false
  return true

def replay (name : String) (tables : List Table) (labels : List Int)
    (d k h bound : Int) : IO Unit := do
  unless knotsOK tables labels d do
    throw (IO.userError s!"{name}: endpoint or center check failed")
  let g₁ := ((List.range 1001).map (sample k)).toArray
  let g₂ := ((List.range 1001).map (sample h)).toArray
  let check := testGrid g₁ g₂ (2 * d * unitScale) bound
  for (t, u) in tables.zip tables.tail do
    unless spanOK check t u do
      throw (IO.userError s!"{name}: failed on span [{t.label},{u.label}]")
  let count := (tables.length - 1) * 31 * 3 * 1000
  IO.println s!"{name}: {count} comparisons passed at lower bound {bound} / 1000000"

end DirectMesh

def main : IO Unit := do
  DirectMesh.replay "k" kTables kLabels 1000 30 85 108316
  DirectMesh.replay "g" gTables gLabels 100000 50 94 113888
