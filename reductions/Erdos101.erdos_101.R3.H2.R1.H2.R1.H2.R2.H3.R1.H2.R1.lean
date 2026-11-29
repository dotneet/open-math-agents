import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
Choose any two of the four witness blocks and consider the field generated
by their anchor coordinates. Every transversal line is determined by two
points defined over that field. If two different transversals meet at a
marked point, its coordinates therefore belong to the field. This applies
simultaneously to all six pairs. Removing at most one line per marked point
leaves the incidence problem over the intersection of the six pair fields.
-/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1
open EuclideanGeometry
open scoped Classical Finset

def H1 : Prop :=
  ∀ (V B : Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧
      p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
    (G.filter (fun L => ∃ p ∈ V, p ∈ L ∧ ∃ (F : Subfield ℝ) (i k : Fin 4),
      i ≠ k ∧
      (∀ b ∈ B, (χ b).1 = i ∨ (χ b).1 = k → ∀ t, b t ∈ F) ∧
      ∃ t, p t ∉ F)).card ≤ V.card

def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  (
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
       ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
       NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card^2 ≤ K*V.card →
       ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
       (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
       (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
         (∀ j, w j ∈ B ∧ χ (w j) = (i,j)) ∧
         line[ℝ,w 0,w 1] ≠ line[ℝ,w 2,w 3] ∧ p ∈ line[ℝ,w 0,w 1] ∧ p ∈ line[ℝ,w 2,w 3]) →
         (∀ i, (U i).card ≤ B.card ^ 4) →
       ∀ G : Finset (AffineSubspace ℝ ℝ²),
       (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
       (∀ L ∈ G, ¬ (fun L => ∃ p ∈ V, p ∈ L ∧ ∃ (F : Subfield ℝ) (i k : Fin 4),
      i ≠ k ∧
      (∀ b ∈ B, (χ b).1 = i ∨ (χ b).1 = k → ∀ t, b t ∈ F) ∧
      ∃ t, p t ∉ F) L) →
       (G.card : ℝ) < ε * (V.card : ℝ)^2
  )

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1.H2 := by
  classical
  intro hex hcore pairbudget incid K ε hε
  obtain ⟨N,hN⟩ := hcore pairbudget incid K (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (2/ε)
  refine ⟨max N M, ?_⟩
  intro V B hsize hdis hcap hbudget χ U hU hu hw hcard G hG
  let bad : AffineSubspace ℝ ℝ² → Prop := (fun L => ∃ p ∈ V, p ∈ L ∧ ∃ (F : Subfield ℝ) (i k : Fin 4),
      i ≠ k ∧
      (∀ b ∈ B, (χ b).1 = i ∨ (χ b).1 = k → ∀ t, b t ∈ F) ∧
      ∃ t, p t ∉ F)
  let E := G.filter bad
  let D := G.filter (fun L => ¬ bad L)
  have he : E.card ≤ V.card := hex V B χ U hu hw G hG
  have hd : (D.card : ℝ) < ε/2 * (V.card : ℝ)^2 :=
    hN V B ((le_max_left _ _).trans hsize) hdis hcap hbudget χ U hU hu hw hcard D
      (fun L hL => hG L (Finset.mem_filter.mp hL).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)
  have hs : E.card + D.card = G.card := Finset.card_filter_add_card_filter_not ..
  have hsc : (E.card : ℝ) + D.card = G.card := by exact_mod_cast hs
  have hvc : (M : ℝ) ≤ V.card := by exact_mod_cast ((le_max_right N M).trans hsize)
  have hcoef : 2 < (V.card : ℝ)*ε := (div_lt_iff₀ hε).mp (hM.trans_le hvc)
  have hnc : 0 ≤ (V.card : ℝ) := by positivity
  have heb : (E.card : ℝ) ≤ V.card := by exact_mod_cast he
  nlinarith [mul_nonneg (sub_nonneg.mpr hcoef.le) hnc]

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1
