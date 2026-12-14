import NoiseStability.Data

/-!
# Section 11, integer certificates for the spline controls

This module depends only on Std and the supplied data.  It does not call the
original C++ or Python programs.  All four closed theorems at the end use
kernel reduction.  The predicates give the exact scope of the checks.

* `knotsOK` checks the endpoints, the two vanishing central combinations,
  and a strict positive central margin by squaring just once.
* `familyOK` checks a degree-six Bernstein certificate with integer
  coefficients for every control and parameter interval.  It uses the same
  lower bounds as mark 18, but skips the fine grid of the paper. For a direct
  independent replay of that grid, use `scripts/check_spline_grid.lean`.

The analytic step from the control inequalities to the real cubic spline uses
the nonnegative partition of unity property of the B-spline basis. That step,
the six-bit base enumeration and the split comparison are separate obligations.
-/

namespace NoiseStability.Certificates

def unitScale : Int := 100000000000

/-- Beginning at either end, require the first four B controls to be
proportional to (0,1,3,7) and the A controls to stay fixed. -/
def endOK : List Row → Bool
  | a :: b :: c :: d :: _ =>
      a.b == 0 && c.b == 3 * b.b && d.b == 7 * b.b &&
      b.a₁ == a.a₁ && c.a₁ == a.a₁ && d.a₁ == a.a₁ &&
      b.a₂ == a.a₂ && c.a₂ == a.a₂ && d.a₂ == a.a₂
  | _ => false

/-- If s = m/d and B(1/2) = N/J then the center test is
4 s B(1/2)^2 + 4 B(1/2) > 1.  For N,J,d,m positive this is equivalent to
B(1/2) > 1/(2(1+√(1+s))). -/
def centerOK (d m : Int) : List Row → Bool
  | a :: b :: c :: _ =>
      let N := a.b + 4 * b.b + c.b
      let J := 6 * unitScale
      a.a₁ + 4 * b.a₁ + c.a₁ == 0 &&
      a.a₂ + 4 * b.a₂ + c.a₂ == 0 &&
      decide (0 < N) && decide (d * J * J < 4 * m * N * N + 4 * d * N * J)
  | _ => false

def tableOK (d : Int) (t : Table) : Bool :=
  t.rows.length == 31 && decide (0 < t.label) &&
  endOK t.rows && endOK t.rows.reverse &&
  centerOK d t.label (t.rows.drop 14)

def kLabels : List Int :=
  [70,80,90,100,110,120,130,140,150,160,170,180,190,200,
   210,220,230,240,250,260,270,280,290,300,310,320,325]

def gLabels : List Int :=
  [15,500,1000,1500,2000,2500,3000,3500,4000,4500,5000,5500,6000,6500,7000]

def knotsOK (ts : List Table) (labels : List Int) (d : Int) : Bool :=
  decide (0 < d) && ts.map Table.label == labels && ts.all (tableOK d)

/-! ### A homogeneous certificate for the curvature factor

Write u = y, v = 1-y. A cubic below has coefficients in the order
v³, uv², u²v, u³. If k = K/100, the function Q_k of Section 11 is
`numer K / denom K`.  Products of two cubics are sextics, with the same
convention for ordering coefficients.
-/

structure Cubic where
  c₀ : Int
  c₁ : Int
  c₂ : Int
  c₃ : Int

def denom (K : Int) : Cubic :=
  let h := 100 - K
  ⟨1000000, 30000 * h, 300 * h * h, h * h * h⟩

def numer (K : Int) : Cubic :=
  let h := 100 * (100 - K)
  ⟨0, 0, 300 * h, (300 - K) * h⟩

structure Sextic where
  c₀ : Int
  c₁ : Int
  c₂ : Int
  c₃ : Int
  c₄ : Int
  c₅ : Int
  c₆ : Int

def product (x y : Cubic) : Sextic :=
  ⟨x.c₀*y.c₀,
   x.c₀*y.c₁ + x.c₁*y.c₀,
   x.c₀*y.c₂ + x.c₁*y.c₁ + x.c₂*y.c₀,
   x.c₀*y.c₃ + x.c₁*y.c₂ + x.c₂*y.c₁ + x.c₃*y.c₀,
   x.c₁*y.c₃ + x.c₂*y.c₂ + x.c₃*y.c₁,
   x.c₂*y.c₃ + x.c₃*y.c₂,
   x.c₃*y.c₃⟩

def combine (A B C : Int) (x y z : Sextic) : Sextic :=
  ⟨A*x.c₀ + B*y.c₀ + C*z.c₀,
   A*x.c₁ + B*y.c₁ + C*z.c₁,
   A*x.c₂ + B*y.c₂ + C*z.c₂,
   A*x.c₃ + B*y.c₃ + C*z.c₃,
   A*x.c₄ + B*y.c₄ + C*z.c₄,
   A*x.c₅ + B*y.c₅ + C*z.c₅,
   A*x.c₆ + B*y.c₆ + C*z.c₆⟩

def Sextic.ok (p : Sextic) : Bool :=
  decide (0 ≤ p.c₀) && decide (0 ≤ p.c₁) && decide (0 ≤ p.c₂) &&
  decide (0 ≤ p.c₃) && decide (0 ≤ p.c₄) && decide (0 ≤ p.c₅) &&
  decide (0 ≤ p.c₆)

/-- Coefficients of p(u, u+2v), the half where the first argument
of the original form is at most the second. -/
def leftHalf (p : Sextic) : Sextic :=
  ⟨64*p.c₀,
   32*(6*p.c₀+p.c₁),
   16*(15*p.c₀+5*p.c₁+p.c₂),
   8*(20*p.c₀+10*p.c₁+4*p.c₂+p.c₃),
   4*(15*p.c₀+10*p.c₁+6*p.c₂+3*p.c₃+p.c₄),
   2*(6*p.c₀+5*p.c₁+4*p.c₂+3*p.c₃+2*p.c₄+p.c₅),
   p.c₀+p.c₁+p.c₂+p.c₃+p.c₄+p.c₅+p.c₆⟩

def swap (p : Sextic) : Sextic :=
  ⟨p.c₆,p.c₅,p.c₄,p.c₃,p.c₂,p.c₁,p.c₀⟩

/-- Coefficients of p(2u+v, v). -/
def rightHalf (p : Sextic) : Sextic := swap (leftHalf (swap p))

/-- Accept only at nonnegative coefficient vectors, or after both halves
have been accepted. Exhausting the depth budget cannot give a false pass. -/
def covers : Nat → Sextic → Bool
  | 0, p => p.ok
  | n+1, p => p.ok || (covers n (leftHalf p) && covers n (rightHalf p))

/-- For common denominator J = 2*d*unitScale, check a control of
  1 + (a/J) Q_{K/100} + (b/J) Q_{H/100} ≥ bound/10⁶.
The first two cubic denominators are positive for 0 ≤ y ≤ 1. -/
def controlOK (d K H bound a b : Int) : Bool :=
  let J := 2 * d * unitScale
  let x := product (denom K) (denom H)
  let y := product (numer K) (denom H)
  let z := product (denom K) (numer H)
  covers 5 (combine (J * (1000000 - bound)) (1000000*a) (1000000*b) x y z)

/-- Three controls of s times an interpolated A, in the quadratic
Bernstein basis of the parameter interval. -/
def rowOK (test : Int → Int → Bool) (m n : Int) (x y : Row) : Bool :=
  test (2*m*x.a₁) (2*m*x.a₂) &&
  test (m*y.a₁+n*x.a₁) (m*y.a₂+n*x.a₂) &&
  test (2*n*y.a₁) (2*n*y.a₂)

def spanOK (test : Int → Int → Bool) (s t : Table) : Bool :=
  decide (s.label < t.label) && s.rows.length == 31 && t.rows.length == 31 &&
    (s.rows.zip t.rows).all (fun xy => rowOK test s.label t.label xy.1 xy.2)

def familyOK (ts : List Table) (d K H bound : Int) : Bool :=
  decide (0 < d) && decide (0 < K) && decide (K < H) && decide (H < 100) &&
    (ts.zip ts.tail).all (fun st => spanOK (controlOK d K H bound) st.1 st.2)

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem k_knots : knotsOK kTables kLabels 1000 = true := by decide +kernel

theorem g_knots : knotsOK gTables gLabels 100000 = true := by decide +kernel

theorem k_coefficients : familyOK kTables 1000 30 85 108316 = true := by decide +kernel

theorem g_coefficients : familyOK gTables 100000 50 94 113888 = true := by decide +kernel

end NoiseStability.Certificates
