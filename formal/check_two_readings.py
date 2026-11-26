"""Recompute the two-reading extremizer by the mean/variance two-atom construction."""
from fractions import Fraction as F
from itertools import product


def centered_solution(mean, second, target):
    variance = second - mean * mean
    displacement = target - mean
    other = mean - variance / displacement
    mass = variance / (variance + displacement * displacement)
    return mass, other


def main():
    cases = exact = below = left = right = 0
    for x, s, alpha, ratio in product(
        (F(1, 4), F(1, 2), F(3, 4)),
        (F(-1, 64), F(-1, 16), F(1, 32), F(1, 8)),
        (F(1, 8), F(1, 2), F(1), F(2), F(4)),
        (F(0), F(1, 8), F(1, 2), F(1)),
    ):
        target = x + s
        e1 = alpha * s**2 * ratio / (2*x)
        e2 = alpha * s**2 - 2*x*e1
        beta = e1/s
        if abs(beta) > F(1,4) or beta**2 >= alpha:
            continue
        mean, second = x-e1, x*x+e2
        mass, other = centered_solution(mean, second, target)
        if not 0 < other <= 1 or not 0 < target <= 1:
            continue
        assert 0 < mass < 1 and target != other
        assert mass*target + (1-mass)*other == mean
        assert mass*target**2 + (1-mass)*other**2 == second
        certificate = (second-2*other*mean+other**2)/(target-other)**2
        assert certificate == mass == (alpha-beta**2)/(1+alpha+2*beta)
        leading = alpha/(1+alpha)-2*alpha*beta/(1+alpha)**2
        residual = mass-leading
        assert residual == -beta**2*(alpha-1)**2/((1+alpha)**2*(1+alpha+2*beta))
        assert -2*beta**2 <= residual <= 0
        assert (residual == 0) == (beta == 0 or alpha == 1)
        cases += 1
        exact += residual == 0
        below += residual < 0
        left += s < 0
        right += s > 0
    assert min(exact, below, left, right) > 0
    print(f"PASS {cases} rational designs, {left} left and {right} right anchors")
    print(f"Exact linear approximation in {exact} cases and strictly negative remainder in {below}")


if __name__ == "__main__":
    main()
