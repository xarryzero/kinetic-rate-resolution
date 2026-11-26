# Exact remainder for two readings

Let $x$ be the reference survival, $s=z-x\ne0$ be the signed query displacement, and $e_1,e_2\ge0$ be the absolute half-widths of the first two raw moment bands. Write

$$
\alpha=(e_2+2xe_1)/s^2,\qquad \beta=e_1/s,\qquad f(\alpha)=\alpha/(1+\alpha).
$$

For $|\beta|\le1/4$, $\beta^2<\alpha$, and physical nodes $z=x+s$ and $y=x-s(\alpha+\beta)/(1+\beta)$ in $(0,1]$, the largest attainable mass at $z$ is

$$
p=\frac{\alpha-\beta^2}{1+\alpha+2\beta}.
$$

The unique extremizer places mass $p$ at $z$ and $1-p$ at $y$. The signed remainder satisfies

$$
p-\left[f(\alpha)-\frac{2\alpha\beta}{(1+\alpha)^2}\right]
=-\frac{\beta^2(\alpha-1)^2}{(1+\alpha)^2(1+\alpha+2\beta)}.
$$

The correction is exact when $\beta=0$ or $\alpha=1$. Its absolute error is at most $2\beta^2$. The Lean declarations are TwoReadings.exactOneRate, TwoReadings.rawUniformOneRate and TwoReadings.oneRateHankel. A second calculation using the mean and variance appears in formal/check_two_readings.py.
