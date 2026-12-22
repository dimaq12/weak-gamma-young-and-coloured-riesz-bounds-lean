# Convolutions with weak Lebesgue kernels, coloured Gaussian series, and the negative part of Euler schemes

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/weak_gamma_young_and_coloured_riesz_bounds.pdf` by Dmitry Serikov.

The first part treats Gaussian series `∑ γ_i μ_i K ⋆ (g f_i)` with a kernel `K` in a weak Lebesgue space, in particular the
Riesz kernels `‖x‖^{σ-d}`. The second part contains two model problems, a semilinear heat equation without noise and
Euler schemes for finite systems with multiplicative noise.

**Scope.** We do not treat stochastic integrals or well-posedness and positivity theorems for stochastic partial
differential equations; for these see A. Agresti, F. Germ and M. Veraar (arXiv:2606.07417). Which part of
arXiv:2601.19639 is covered is stated below.

## Results

* **Convolution with a weak kernel** (`weak_young`). On a measurable abelian group with an s-finite measure invariant
  under translations and inversion: if `p₁, p₂ > 1`, `P > 0` and `1/P + 1 = 1/p₁ + 1/p₂`, then
  `‖F ⋆ V‖_P ≤ C A ‖V‖_{p₂}` whenever `μ{F > t} ≤ (A/t)^{p₁}` for all `t > 0`, with an explicit constant `C`. The relation is
  necessary on finite-dimensional spaces (`weak_young_exponents_necessary`). The kernels `‖x‖^{-d/r}` and the heat
  kernel satisfy the hypothesis (`weakBound_powerKernel`, `weakBound_heatKernel`), the former without belonging to `L^r`
  (`powerKernel_not_strong`).
* **The γ-Young inequality** (`weak_gamma_young`) for `∑ γ_i K ⋆ (g f_i)` with `(f_i)` orthonormal in `L²`, for
  `r, η > 2` and `1/q + 1/2 = 1/r + 1/η`, which implies `q > 2`.
* **Coloured series** (`coloured_gamma_young`, `trace_class_gamma_young`, `coloured_riesz`), for `2 < ζ < ∞` and, separately,
  `ζ = 2`; for `ζ = ∞` one has the γ-Young inequality. The colouring satisfies `∑ |μ_i|^ζ w_i² ≤ M^ζ` with `|f_i| ≤ w_i`. For the kernel `‖x‖^{σ-d}` on a normed space `E` of
  finite dimension `d` the conditions are `σ/d + 1/q = 1/η + 1/2 - 1/ζ` and `1/η - 1/ζ < 1/2`, with `0 < σ < d` and
  `0 < η < q`.
* **Necessity** (`coloured_exponents_necessary`, `unweighted_colouring_fails`). Tested on a single term, with `f` and `g`
  multiples of the indicator function of a ball in `E`, the estimate forces the first relation
  `σ/d + 1/q = 1/η + 1/2 - 1/ζ`; and the weights cannot be omitted. Two results of arXiv:2601.19639v3 on necessity are not
  reproduced: Proposition 4.3 there assumes the estimate only for smooth functions with compact support in an open set
  `𝒪 ⊆ ℝ^d` and includes the inhomogeneous spaces on `𝒪`, and Proposition 4.12 there shows, on the torus, that the second
  condition `1/η - 1/ζ < 1/2` is necessary.
* **A critical integral equation, without noise** (`critical_integral_equation`, `heat_equation_critical`,
  `heat_equation_local`). For `h > 1 + 2/d` the equation `u = 1_D (a + k ⋆ f(u))` with the heat kernel `k` has exactly one
  solution in a small ball of `L^P(ℝ × E)`, `P = (d+2)(h-1)/2`.
* **The negative part of Euler schemes** (`euler_negative_part`, `limit_nonneg`, `graph_limit_nonneg`). For finite systems
  with a quasi-positive Lipschitz drift and Lipschitz noise coefficients with `|G_i(x)| ≤ L |x_i|`, the mean square of the
  negative part is at most of the order of the step size; mean square limits of the schemes are nonnegative. The scheme itself
  does not preserve the cone (`euler_step_leaves_cone`).

## Hypotheses

* The convergence of the Euler schemes is a hypothesis of `limit_nonneg` and `graph_limit_nonneg`. For Brownian
  increments and Lipschitz coefficients it is a classical theorem of Maruyama, which is not formalised here.
* The increments of the noise are described by the structure `StepNoise` (adapted, independent of the past, centred,
  second moments at most `κδ`, fourth moments at most `κ₄δ²`). Coloured Gaussian increments satisfying it are constructed in
  `exists_stepNoise`.
* The nonlinearity in the critical equation satisfies `f 0 = 0` and
  `|f u - f v| ≤ L (|u|^{h-1} + |v|^{h-1}) |u - v|`; the example `|u|^h` is `powerLipschitz_abs_rpow`.
* The norm of the finite-dimensional space is arbitrary. The function `heatKernel` is the heat kernel for the
  Euclidean norm and Lebesgue measure.

## Relation to earlier work

The convolution inequality is due to R. O'Neil (1963) and R. A. Hunt (1966), and for Riesz kernels is the
Hardy–Littlewood–Sobolev inequality. The γ-Young inequality and the sharp estimates for coloured series, including
the necessity of the two conditions on the exponents (Propositions 4.3 and 4.12) and the failure of the unweighted
estimate (Proposition 5.2), are due to A. Agresti, F. Germ and M. Veraar, *Sharp bounds for non-trace class noise
and applications to SPDEs* (arXiv:2601.19639v3), followed by arXiv:2606.07417. This repository gives elementary proofs
with explicit constants, replacing complex interpolation by a weighted Hausdorff–Young inequality (Marcinkiewicz–Zygmund),
and verifies them in Lean 4 with Mathlib.

Tau Ceti (revision `a6aa384`, 22 December 2026) already formalises the Hardy–Littlewood–Sobolev inequality for the Riesz
potential (`TauCeti.exists_eLpNorm_rieszPotential_le`, via Hedberg's proof without an explicit constant), Duhamel
fixed-point estimates in scale-invariant `L^q` spaces (`Analysis/ODE/WeaklySingular/Lp.lean`), heat kernel norms,
weak `L^p`/Lorentz spaces and strong-norm Young's inequality; Carleson also formalises real interpolation and
strong-norm Young's inequality. The general weak-kernel Young inequality with an explicit constant on groups and the
estimates of Sections 3, 4 and 6 were not found in those libraries.

## Not covered

Stochastic integrals, Itô's formula, and SPDE theory (arXiv:2606.07417); of arXiv:2601.19639, the spaces `H^{-s,q}` on
open sets (Theorem 4.1), the identification of `‖x‖^{σ-d}` with `(-Δ)^{-σ/2}`, the smooth/torus forms of necessity
(Propositions 4.3 and 4.12), endpoint cases of γ-Young, and Section 5. All theorems, propositions, lemmas and
corollaries of the paper are formalised in Lean 4 using Mathlib only.

## Modules

| Module | Content |
|---|---|
| `WeakYoung` | weak Lebesgue bounds, truncation, the convolution inequality |
| `Kernels` | the kernels `‖x‖^{-d/r}` and the heat kernel, necessity of the exponent relation |
| `CriticalEquation` | the contraction argument, the integral equation, the heat equation without noise |
| `GaussianSeries` | square functions of Gaussian series, the γ-Young inequality |
| `ColouredNoise` | weighted Hausdorff–Young inequality, coloured series, necessity |
| `EulerScheme` | second moments of the Euler scheme |
| `Positivity` | the negative part, limits, Gaussian increments, systems on graphs |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper.

`python3 scripts/verify_weak_gamma_young_and_coloured_riesz.py` needs numpy. It tests constants, exponents and examples in floating-point
arithmetic and writes `scripts/weak_gamma_young_and_coloured_riesz_verification.json`; it is not part of any proof.

## License

Apache-2.0.
