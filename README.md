# Random Euclidean Steiner Tree Constant ($C_{112a}$): Upper Bound in Lean 4

A Lean 4.36.0 proof of the rational upper bound
$$C_{112a} \le \frac{6987}{10000} = 0.6987$$
on the planar random Euclidean Steiner minimal tree constant $C_{112a}$, defined directly from finite i.i.d. uniform point configurations $X_1, \dots, X_n \in [0, 1]^2$:
$$C_{112a} = \limsup_{n \to \infty} \frac{\mathbb{E}[L_{\mathrm{SMT}}(X_1, \dots, X_n)]}{\sqrt{n}}.$$

This improves on Gilbert's bound $1/\sqrt{2} \approx 0.70711$ (`[Gil1965]`, listed as $0.7072$ in `constants/112a.md`). Tighter unrefereed computer-assisted upper bounds down to $0.6500859^*$ are recorded in the problem catalog (`[Gup2026-ST]`, `[Gup2026-109a-upper2]`). Because the proof uses only $L_{\mathrm{SMT}} \le L_{\mathrm{MST}}$, the same argument also implies $C_{109a} \le 0.6987$. The 68-rectangle symmetric one-step left-probe construction and certificate proving $C_{112a} \le 6987/10000$ are original to this repository (adapting the Kruskal threshold integral viewpoint behind `[Gil1965]`), and no prior formalization of this bound is known.

## Mathematical Overview

1. **Steiner-to-MST domination (`SMT2DUB/KruskalBase.lean`)**: Every spanning tree of the $n$ terminals is a Steiner tree with zero Steiner points, so $L_{\mathrm{SMT}}(X) \le L_{\mathrm{MST}}(X)$ pointwise, and upper semicontinuity of $L_{\mathrm{SMT}}$ gives Borel measurability and integrability.
2. **Finite-$n$ Kruskal threshold integral and grid tail (`SMT2DUB/KruskalBase.lean`)**: A greedy Kruskal tree yields the pointwise bound
   $$L_{\mathrm{MST}}(X) \le \sum_{i=1}^n \int_0^{\sqrt{2}} \mathbf{1}[\text{$i$ is leftmost in its radius-$r$ component}]\, dr,$$
   together with the deterministic pigeonhole bound $(\sqrt{2}/r + 1)^2$ on the number of leftmost vertices at radius $r > 0$.
3. **One-step left-probe gain (`upper-bound-lean/SMT2DUB/MeasureGeom.lean`, `LeftProbeGain.lean`, `RectCert68.lean`)**: For $r \in (0, n^{-3/8}]$ and interior points $X_i \in [2r, 1-2r]^2$, `68` rational-certified grid cells (symmetric across $\pm y$, giving `136` pairwise disjoint half-open cells) with left-probe rectangles lying outside the radius-$r$ disk (which may overlap each other) certify
   $$C_{112a} \le \frac{1}{\sqrt{2}} - \frac{\sqrt{\pi}}{288} \sum_{k=1}^{68} \left(A_k^{-3/2} - (A_k + B_k)^{-3/2}\right) \le \frac{6987}{10000}.$$
   This formalization uses $L_{\mathrm{SMT}} \le L_{\mathrm{MST}}$ and does not include a separate local Steiner-saving separation term between $C_{112a}$ and $C_{109a}$.

## Repository Layout

- `Challenge.lean`: Problem statement defining `SMT2DUB.smtConst2D` and `SMT2DUB.c112a_le_bound` (contains a single placeholder `sorry` for Comparator matching).
- `Solution.lean`: Zero-`sorry` proof of `SMT2DUB.c112a_le_bound`.
- `SMT2DUB/RectCert68.lean`: Kernel-checked 68-rectangle certificate table and rational-square bounds (`decide +kernel`).
- `SMT2DUB/KruskalBase.lean`: Pointwise Kruskal threshold integral, grid tail bound, and `smtLength` measurability/integrability.
- `SMT2DUB/MeasureGeom.lean`: 2D Lebesgue measures for half-disks, circular caps, rectangles, and improper Gaussian integrals.
- `SMT2DUB/LeftProbeGain.lean`: Joint measurability, Fubini reduction, finite-$n$ interior gain bound, and asymptotic limit.

## Build Instructions

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## References

- `[Gil1965]` E. N. Gilbert, *Random minimal trees*, J. Soc. Indust. Appl. Math. **13** (1965), 376–387, `doi:10.1137/0113021`.
- `[Ste1981]` J. M. Steele, *Subadditive Euclidean functionals and nonlinear growth in geometric probability*, Ann. Probab. **9** (1981), 365–376, `doi:10.1214/aop/1176994411`.
- `[Gup2026-ST]` M. Gupta, *An upper bound for the random Euclidean Steiner tree constant*, unrefereed computer-assisted proof. <https://github.com/mnn31/random-steiner-tree-constant/tree/05a26509e4d444ed7a803293ebabf53ab28a9775>
- `[Gup2026-109a-upper2]` M. Gupta, *The planar Euclidean MST constant: the same search on a finer mesh*, unrefereed computer-assisted proof. <https://github.com/mnn31/euclidean-mst-constant/tree/85e748f7f5c3039d821d0ae9b88b0499426d18b5/upper2>
- Problem catalog: `teorth/optimizationproblems` (`constants/112a.md`), maintained by Damek Davis, Paata Ivanisvili, and Terence Tao.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du. Licensed under the Apache License, Version 2.0 (`Apache-2.0`); see `LICENSE`.
