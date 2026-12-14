"""Exact arithmetic certificates for one-sided noise stability, exponent 1/2.

Run with Python 3 and SymPy. All arithmetic is rational. No sampled values
or files are required. The analytic inequalities are given in the text.
"""

from fractions import Fraction as F
from math import comb, factorial

import sympy as sp


def check(condition):
    if not condition:
        raise ArithmeticError("A certificate failed")


def local_certificate():
    """Use formal power series at zero, retaining terms through degree 36."""
    n = 36
    zero = [F(0)] * (n + 1)

    def multiply(a, b):
        return [sum(a[k] * b[i-k] for k in range(i+1)) for i in range(n+1)]

    def exponential(a):
        check(a[0] == 0)
        b = [F(1)]
        for i in range(1, n+1):
            b.append(F(1, i) * sum(k*a[k]*b[i-k] for k in range(1, i+1)))
        return b

    def logarithm(a):
        check(a[0] == 1)
        b = [F(0)]
        for i in range(1, n+1):
            b.append(a[i] - F(1, i) * sum(k*b[k]*a[i-k] for k in range(1, i)))
        return b

    exponent = zero.copy()
    exponent[2] = -F(1733, 5000)
    beta = zero.copy()
    beta[0], beta[2] = F(1), -F(1, 2)
    arg = zero.copy()
    arg[0] = arg[1] = F(1)
    log1p = logarithm(arg)
    first = exponential(exponent)
    second = exponential(multiply(log1p, beta))
    bracket = [(9*a + 11*b)/20 for a, b in zip(first, second)]
    power = [F(1, 2)**(1+i//2) if i % 2 == 0 else F(0) for i in range(n+1)]
    lhs = exponential(multiply(power, logarithm(bracket)))
    rhs = exponential([a/2 for a in log1p])
    coeff = [a-b for a, b in zip(lhs, rhs)]
    check(all(isinstance(a, F) for a in coeff))
    check(coeff[0] == 0)
    lower = coeff[2] + sum(min(coeff[i], F(0)) / 2**(i-2) for i in range(4, n+1, 2))
    check(lower > F(45, 100000))
    check(20 * F(5, 7)**38 / (1 - F(25, 49)) < F(12, 100000))
    print("Local Taylor comparison passed")


def split(row):
    """Midpoint subdivision of a Bernstein vector, scaled by 2**degree."""
    left, right = [], []
    degree = len(row) - 1
    while row:
        left.append(row[0] << degree)
        right.append(row[-1] << degree)
        row = [x+y for x, y in zip(row, row[1:])]
        degree -= 1
    return left, right[::-1]


def certify_matrix(matrix, remaining):
    """Verify nonnegative Bernstein coefficients on each dyadic box."""
    if min(map(min, matrix)) >= 0:
        return 0
    check(remaining > 0)
    deepest = 0
    for half in zip(*(split(row) for row in matrix)):
        for quadrant in zip(*(split(row) for row in zip(*half))):
            deepest = max(deepest, certify_matrix(quadrant, remaining-1))
    return 1 + deepest


def bernstein(poly, variables, depth):
    """Convert a polynomial on the unit interval or square to Bernstein form."""
    p = sp.Poly(poly, *variables, domain=sp.QQ)
    terms = p.terms()
    degrees = p.degree_list()

    def coefficient(indices):
        return sum(c * sp.prod(sp.Rational(comb(i, k), comb(d, k))
                               for i, k, d in zip(indices, powers, degrees))
                   for powers, c in terms)

    if len(variables) == 1:
        matrix = [[coefficient([i]) for i in range(degrees[0]+1)]]
    else:
        matrix = [[coefficient([i, j]) for j in range(degrees[1]+1)]
                  for i in range(degrees[0]+1)]
    scale = sp.ilcm(*(q.q for line in matrix for q in line))
    integers = [[int(q*scale) for q in line] for line in matrix]
    return certify_matrix(integers, depth)


def paired_certificates():
    R = sp.Rational
    bound, penalty = R(301, 400), R(33, 100)
    cross = (1-bound)/(1-penalty)
    vertices = [(0, 0), (0, 1), (bound, 0), (1-cross, cross)]
    u, t, r = sp.symbols("u t r")
    x, z = 3*u/2, 3*t/2
    v, y = (x*x + z*z)/2 - 1, (x*x - z*z)/2
    rows = [
        (R(1, 10), R(2, 5), [197716, 13536, 67088, 4294, 2512, 3588, 46, 80, 245]),
        (R(2, 5), R(1, 2), [382989, 91585, 94973, 27171, -14647, 1841, 2194, 2311, 4137]),
    ]
    for lo, hi, params in rows:
        a, b, c, d, e, eta, ell, C, G = [R(s, 100000) for s in params]
        check(a > 0 and c > 0 and eta > 0 and d >= c*hi**3)
        depths = []
        for h, k in [(1, 0), (-1, 0), (0, 1)]:
            # The fourth sign pair (0,-1) follows by interchanging x and z.
            quadratic = a*v*v - b*h*v + c*y*y - d*k*y + e*v + ell*h + C*h*h + G
            residual = 2*x*x*z*z*(quadratic - (x-1)**2 - (z-1)**2)
            residual += eta*(x*x + z*z - 2*x*x*z*z)
            depths.append(bernstein(residual, (u, t), 7))
        print(f"Paired bounds on [{lo}, {hi}] passed at depths {depths}")

        q = 1 - 2*r*r
        X = 2*r*r*R(1733, 2500)
        B = sum(X**j * q**(10-j) / factorial(j) for j in range(1, 10))
        B += R(11, 10) * X**10 / factorial(10)
        psi = -4*sum(sp.binomial(R(1, 2), 2*i)*r**(2*i) for i in range(1, 7))
        for W, D in vertices:
            for branch in [0, 1]:
                upper = G + C*D + (c*r*r-d*r)*W + branch*(a*r**4-b*r*r)*D
                margin = q**10 * (psi - upper - R(1, 100000)) - eta*B
                bernstein(margin.subs(r, lo+(hi-lo)*t), (t,), 0)
        print(f"Eight margin polynomials on [{lo}, {hi}] passed without subdivision")


if __name__ == "__main__":
    local_certificate()
    paired_certificates()
