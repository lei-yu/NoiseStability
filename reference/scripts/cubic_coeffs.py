"""Generate the seven rows for mark 05. The identities themselves are proved by Lean."""
from pathlib import Path
import sympy as S
w,t = S.symbols('w t')
h=(30+7*w)/200
c=(h*(2+h))**2/2
d=1-t*(1-S.Rational(13,5)*c)+t**2*(h*(2+h)**2/2-S.Rational(13,5)*c)
u=2*c*t*d+c*c*t*t
P=S.Poly(S.cancel((2*c*t*d**4-u*((1-t)*d*d+u))/(c*t**2*(1-t))),w,t)
assert P.degree(w)==16 and P.degree(t)==6
def fraction(v):
    return f'({v.p}/{v.q})'
def power(i,j):
    return P.coeff_monomial(w**i*t**j)
def bern(i,j):
    return sum(power(k,l)*S.binomial(16-k,i-k)*S.binomial(6-l,j-l)
               for k in range(i+1) for l in range(j+1))
assert min(bern(i,j) for i in range(17) for j in range(7))==S.Rational(16641,1600000)
def horner(a):
    v=a[-1]
    for m in reversed(a[:-1]):
        v=m+' + w * ('+v+')'
    return v
out=['''import NoiseStability.Basic

/-!
# The polynomial certificate for the cubic comparison, mark 05

Parametrize h = (30+7w)/200 on the closed interval. The seven
univariate power polynomials are the coefficients in the basis
t^j (1-t)^(6-j). For each of them an identity in w certifies its
sign on [0,1]. The final identity is checked independently of the
coefficient generator. No substitution divides by 1-t or 1-w.
-/

noncomputable section
namespace NoiseStability.CubicCheck

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
''']
for j in range(7):
    row=[fraction(sum(power(k,l)*S.binomial(6-l,j-l) for l in range(j+1))) for k in range(17)]
    out.append(f'def row{j} (w : ℝ) :=\n  '+horner(row)+'\n')
    out.append(f'lemma row{j}_nn {{w : ℝ}} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row{j} w := by')
    out.append('  have hv := sub_nonneg.mpr hu')
    out.append(f'  have he : row{j} w =\n      '+' +\n      '.join(
        f'{fraction(bern(i,j))} * w^{i} * (1-w)^{16-i}' for i in range(17))+' := by')
    out.append(f'    unfold row{j}\n    ring\n  rw [he]\n  positivity\n')
out.append('def cert (w t : ℝ) : ℝ :=\n  '+' +\n  '.join(f'row{j} w * t^{j} * (1-t)^{6-j}' for j in range(7))+'\n')
out.append('''theorem cert_nn {w t : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ cert w t := by
  have ht1 := sub_nonneg.mpr ht\x27''')
for j in range(7):
    out.append(f'  have h{j} := row{j}_nn hw hu')
out.append('  unfold cert\n  positivity\n\nend NoiseStability.CubicCheck\n')
Path('NoiseStability/CubicRows.lean').write_text('\n'.join(out),encoding='utf-8')
