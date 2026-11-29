# Lassak's 9-Part Borsuk Cover in $\mathbb{R}^4$ in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization of Lassak's theorem (1982) in dimension 4, matching `Borsuk.borsuk_conjecture.four.nine_parts` from `google-deepmind/formal-conjectures`: every bounded subset of $\mathbb{R}^4$ with at least two points can be covered by 9 sets of strictly smaller extended diameter.

## Proof Overview

1. **Reduction to compact diameter-1 sets:** Scale `s` by `(ediam s).toReal⁻¹` and pass to its closure `K`, preserving `ediam K = 1`.
2. **Jung's theorem in $\mathbb{R}^4$:** Construct a minimal enclosing ball centered at `c` of radius `R` via compactness, prove `0 ∈ convexHull ℝ {x ∈ K₀ | ‖x‖ = R}` via Hahn–Banach separation, apply Carathéodory's theorem to extract at most 5 boundary points with convex combination `0`, and deduce $R^2 \le 2/5$.
3. **Explicit 9-piece Lassak cover:** Rotate a boundary point of `K₀` of norm `R` to `(0, 0, 0, R)` using an orthonormal basis and cover the rotated set by 9 explicit pieces — one polar cap $\{x_3 \ge \frac{4}{5}R\}$ and 8 octant pieces on $(x_0, x_1, x_2)$ inside $\{x_3 \le \frac{4}{5}R\}$ — proving every piece has squared diameter at most $24/25 < 1$.

## References

- Marek Lassak (1982), *An estimate concerning Borsuk partition problem*, Bulletin of the Polish Academy of Sciences, Mathematics 30(9–10), 449–451.
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/BorsukConjecture.lean`.
