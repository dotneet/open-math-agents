import Mathlib

/-!
# OEIS A399918: Nieuwland number of the regular tetrahedron

Source: https://oeis.org/A399918
Credit: @dotneet

For a convex body `P ⊂ ℝ³`, a scaling factor `ν > 0` admits a Rupert passage through `P` if there
exist rotations `R₁, R₂ ∈ SO(3)` and a translation `t ∈ ℝ²` such that the orthogonal projection of
the scaled rotated copy `ν • R₁(P)` onto the `xy`-plane, translated by `t`, lies in the topological
interior of the orthogonal projection of `R₂(P)` onto the `xy`-plane:
`ν • π(R₁(P)) + t ⊆ interior (π(R₂(P)))`.

The **Nieuwland number** `ν(P)` of `P` is the supremum of all scaling factors `ν > 0` admitting a
Rupert passage through `P` (Steininger and Yurkevich, "The Nieuwland number of the Octahedron",
arXiv:2609.10788; see also Jerrard, Wetzel, and Yuan 2017). A convex polyhedron has Rupert's
property if and only if `ν(P) > 1`.

The regular tetrahedron `T` is realized as the convex hull in `ℝ³` of the four vertices
`(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)` (all six edges have length `2√2`); since
`ν(P)` is invariant under uniform scaling and rigid motions, any regular tetrahedron has the same
Nieuwland number.

OEIS A399918 gives the value `√6 / (1 + √2) = 2√3 - √6 ≈ 1.01461187...`.
Bence Hervay's Lean formalization (https://bence.io/research/nieuwland-numbers/)
establishes the optimum and characterizes it by `x^4 + 36 = 36*x^2` and an
isolating interval inside `(1, 2)`. The displayed radical is the unique root in that interval `(1, 2)`.

Formalization notes:
* `regularTetrahedron` is `convexHull ℝ` of the four vertices `(1, 1, 1)`, `(1, -1, -1)`,
  `(-1, 1, -1)`, `(-1, -1, 1)` in `EuclideanSpace ℝ (Fin 3)`.
* `projXY` is orthogonal projection onto the first two coordinates, mapping
  `EuclideanSpace ℝ (Fin 3)` to `EuclideanSpace ℝ (Fin 2)`.
* Rotations in `SO(3)` are elements `R : Matrix.specialOrthogonalGroup (Fin 3) ℝ`, acting on
  `EuclideanSpace ℝ (Fin 3)` via `Matrix.toEuclideanLin R.1`. Because a planar reflection in the
  `xy`-plane lifts to the `180°` rotation `diag(1, -1, -1) ∈ SO(3)`, quantifying over
  `R₁, R₂ ∈ SO(3)` and `t ∈ ℝ²` captures all relative orientations of the two projections.
* `nieuwlandNumber P` is `sSup {ν : ℝ | HasRupertPassage P ν}`. For `regularTetrahedron`, the
  admissible set is nonempty (e.g. `ν = 1/2` with `R₁ = R₂ = 1`, `t = 0`) and bounded above, so
  `sSup` is its exact least upper bound (and coincides with the supremum for non-strict inclusion).
-/

namespace OMA.S_oeis_a399918

/-- The four vertices `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)` of a regular
tetrahedron in `ℝ³` (edge length `2√2`, centered at the origin). -/
def regularTetrahedronVertices : Set (EuclideanSpace ℝ (Fin 3)) :=
  { WithLp.toLp 2 ![1, 1, 1],
    WithLp.toLp 2 ![1, -1, -1],
    WithLp.toLp 2 ![-1, 1, -1],
    WithLp.toLp 2 ![-1, -1, 1] }

/-- The solid regular tetrahedron in `ℝ³`, defined as the convex hull of its four vertices. -/
def regularTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ regularTetrahedronVertices

/-- Orthogonal projection `π : ℝ³ → ℝ²` onto the first two coordinates. -/
def projXY (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1]

/-- A scaling factor `ν > 0` admits a Rupert passage through `P ⊂ ℝ³` if there exist rotations
`R₁, R₂ ∈ SO(3)` and a translation `t ∈ ℝ²` such that `ν • π(R₁(P)) + t ⊆ interior (π(R₂(P)))`. -/
def HasRupertPassage (P : Set (EuclideanSpace ℝ (Fin 3))) (ν : ℝ) : Prop :=
  0 < ν ∧
  ∃ (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 2)),
    ∀ x ∈ P,
      ν • projXY (Matrix.toEuclideanLin R₁.1 x) + t ∈
        interior (projXY '' (Matrix.toEuclideanLin R₂.1 '' P))

/-- The Nieuwland number `ν(P)` of `P ⊂ ℝ³`: the supremum of all scaling factors `ν > 0`
admitting a Rupert passage through `P`. -/
noncomputable def nieuwlandNumber (P : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  sSup {ν : ℝ | HasRupertPassage P ν}

/-- The Nieuwland number in OEIS A399918 for the regular tetrahedron equals
`√6 / (1 + √2)`. -/
theorem main :
    nieuwlandNumber regularTetrahedron = Real.sqrt 6 / (1 + Real.sqrt 2) := by
  sorry

end OMA.S_oeis_a399918
