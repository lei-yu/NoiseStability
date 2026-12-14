import NoiseStability.Jobs

/-!
# Exact task partition and count totals in Appendix B

Equality is ordered list equality, hence also accounts for multiplicities.
Only the metadata in counts.tsv is certified. Neither a transcript of the
programs nor the signs of inequalities on their boxes follow from this fact.
-/
namespace NoiseStability.Coverage

def allowed (j : Job) : Bool :=
  match j.kind, j.prog with
  | .k, .main | .k, .kmix => true
  | .g, .mix => decide (j.a ≠ 15)
  | .g, .eff | .g, .lift | .g, .fast | .g, .slope => true
  | _, _ => false

def good (j : Job) : Bool :=
  allowed j && decide (j.first < j.stop ∧ j.stop ≤ 28 ∧ 0 < j.boxes ∧ j.boxes ≤ j.inner)

abbrev Task := Kind × Nat × Nat × Nat

def expand (j : Job) : List Task :=
  (List.range (j.stop - j.first)).map fun i => (j.kind, j.a, j.b, j.first+i)

def knotsK := (List.range 26).map (fun i => 70+10*i) ++ [325]
def knotsG := 15 :: (List.range 14).map (fun i => 500*(i+1))

def target (kind : Kind) (knots : List Nat) : List Task :=
  (knots.zip knots.tail).flatMap (fun ab =>
    (List.range 28).map (fun j => (kind, ab.1, ab.2, j)))

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jobs_ok : jobs.all good = true := by decide +kernel

theorem totals :
    (jobs.map Job.boxes).sum = 1705959 ∧
    (jobs.map Job.inner).sum = 2055734916 := by decide +kernel

theorem partition :
    jobs.flatMap expand = target .k knotsK ++ target .g knotsG := by rfl

theorem task_count : (jobs.flatMap expand).length = 1120 := by decide +kernel

end NoiseStability.Coverage
