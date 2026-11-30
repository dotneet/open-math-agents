import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R2
import Mathlib

/-
Step Erdos101.erdos_101.R11.H2.R2.H2.R3.H2.R2.H1.

Statement: a family Q of four-point subsets of a finite set Z of complex numbers, any two
of which share at most one point, with at least eta * |Z|^2 members, spans at least
delta * |Z|^3 ordered triples of distinct points whose three pairs are covered by three
different members of Q (for |Z| large).

Proof: take the graph on Z whose edges are the pairs covered by a member of Q. Choosing three
points in every member of Q gives |Q| triangles that pairwise share at most one vertex, so the
graph is eta-far from triangle-free and the triangle removal lemma of Mathlib gives at least
b * |Z|^3 triangles, where b is the triangle removal bound of eta. A triangle whose three
covering blocks are not pairwise different lies inside one block, and there are at most
4 * |Q| <= 4 * |Z|^2 such triangles. Every other triangle gives a counted ordered triple.
So the count is at least b * |Z|^3 - 4 * |Z|^2, which is at least (b / 2) * |Z|^3 once
b * |Z| >= 8.
-/

namespace A4Erdos101

/-- The graph of pairs of points of Z covered by a member of Q. -/
def covG (Z : Finset ℂ) (Q : Finset (Finset ℂ)) : SimpleGraph {x // x ∈ Z} :=
  SimpleGraph.fromRel (fun a b => ∃ L ∈ Q, a.1 ∈ L ∧ b.1 ∈ L)

theorem covG_adj {Z : Finset ℂ} {Q : Finset (Finset ℂ)} {a b : {x // x ∈ Z}} :
    (covG Z Q).Adj a b ↔ a ≠ b ∧ ∃ L ∈ Q, a.1 ∈ L ∧ b.1 ∈ L := by
  unfold covG
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨L, hL, h1, h2⟩ | ⟨L, hL, h1, h2⟩⟩
    · exact ⟨h, L, hL, h1, h2⟩
    · exact ⟨h, L, hL, h2, h1⟩
  · rintro ⟨h, L, hL, h1, h2⟩
    exact ⟨h, Or.inl ⟨L, hL, h1, h2⟩⟩

theorem core (η : ℝ) (Z : Finset ℂ) (Q : Finset (Finset ℂ))
    (hN : 8 / SimpleGraph.triangleRemovalBound η ≤ (Z.card : ℝ))
    (hb : 0 < SimpleGraph.triangleRemovalBound η)
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hlin : ∀ L ∈ Q, ∀ M ∈ Q, ∀ x y : ℂ, x ≠ y → x ∈ L → y ∈ L → x ∈ M → y ∈ M → L = M)
    (hbig : η * (Z.card : ℝ) ^ 2 ≤ Q.card)
    (T : Finset (ℂ × ℂ × ℂ))
    (hT : ∀ t : ℂ × ℂ × ℂ, t ∈ T ↔ (t ∈ Z ×ˢ (Z ×ˢ Z) ∧ ∃ L ∈ Q, ∃ M ∈ Q, ∃ K ∈ Q,
            L ≠ M ∧ M ≠ K ∧ K ≠ L ∧
            t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
            t.1 ∈ L ∧ t.2.1 ∈ L ∧ t.2.1 ∈ M ∧ t.2.2 ∈ M ∧
            t.2.2 ∈ K ∧ t.1 ∈ K)) :
    SimpleGraph.triangleRemovalBound η / 2 * (Z.card : ℝ) ^ 3 ≤ (T.card : ℝ) := by
  classical
  -- three distinct points in every block
  have key : ∀ L : {L // L ∈ Q}, ∃ a b c : {x // x ∈ Z},
      a.1 ∈ L.1 ∧ b.1 ∈ L.1 ∧ c.1 ∈ L.1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rintro ⟨L, hL⟩
    obtain ⟨hsub, hcard⟩ := hQ L hL
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < L.card)
    exact ⟨⟨a, hsub ha⟩, ⟨b, hsub hb⟩, ⟨c, hsub hc⟩, ha, hb, hc,
      fun h => hab (congrArg Subtype.val h), fun h => hac (congrArg Subtype.val h),
      fun h => hbc (congrArg Subtype.val h)⟩
  choose fa fb fc ha hb' hc hab hac hbc using key
  have two : ∀ L M : {L // L ∈ Q}, ∀ x y : {x // x ∈ Z}, x ≠ y → x.1 ∈ L.1 → y.1 ∈ L.1 →
      x.1 ∈ M.1 → y.1 ∈ M.1 → L = M := by
    intro L M x y hxy h1 h2 h3 h4
    exact Subtype.ext
      (hlin L.1 L.2 M.1 M.2 x.1 y.1 (fun h => hxy (Subtype.ext h)) h1 h2 h3 h4)
  obtain ⟨tri, htri⟩ : ∃ tri : {L // L ∈ Q} → Finset {x // x ∈ Z},
      ∀ L, tri L = {fa L, fb L, fc L} := ⟨fun L => {fa L, fb L, fc L}, fun _ => rfl⟩
  have tri_mem : ∀ (L : {L // L ∈ Q}) (x : {x // x ∈ Z}), x ∈ tri L → x.1 ∈ L.1 := by
    intro L x hx
    rw [htri] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha L
    · exact hb' L
    · exact hc L
  have tri_a : ∀ L, fa L ∈ tri L := by intro L; rw [htri]; simp
  have tri_b : ∀ L, fb L ∈ tri L := by intro L; rw [htri]; simp
  have tri_inj : Function.Injective tri := by
    intro L M h
    exact two L M (fa L) (fb L) (hab L) (ha L) (hb' L)
      (tri_mem M _ (by rw [← h]; exact tri_a L)) (tri_mem M _ (by rw [← h]; exact tri_b L))
  have hclq : ∀ L, tri L ∈ (covG Z Q).cliqueFinset 3 := by
    intro L
    rw [SimpleGraph.mem_cliqueFinset_iff, htri, SimpleGraph.is3Clique_triple_iff]
    exact ⟨covG_adj.mpr ⟨hab L, L.1, L.2, ha L, hb' L⟩,
      covG_adj.mpr ⟨hac L, L.1, L.2, ha L, hc L⟩,
      covG_adj.mpr ⟨hbc L, L.1, L.2, hb' L, hc L⟩⟩
  have hfar : (covG Z Q).FarFromTriangleFree η := by
    apply SimpleGraph.farFromTriangleFree_of_disjoint_triangles (Finset.univ.image tri)
    · intro s hs
      obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hs
      exact hclq L
    · intro s hs t ht hst
      rw [Finset.mem_coe] at hs ht
      obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨M, -, rfl⟩ := Finset.mem_image.mp ht
      intro x hx y hy
      by_contra hxy
      apply hst
      have hLM : L = M := two L M x y hxy (tri_mem L x hx.1) (tri_mem L y hy.1)
        (tri_mem M x hx.2) (tri_mem M y hy.2)
      rw [hLM]
    · rw [Finset.card_image_of_injective _ tri_inj]
      simp only [Finset.card_univ, Fintype.card_coe]
      push_cast
      exact hbig
  have h1 := hfar.le_card_cliqueFinset
  simp only [Fintype.card_coe] at h1
  -- every triangle is a counted triple or lies inside a block
  have h2 : ((covG Z Q).cliqueFinset 3).card ≤ T.card + Q.card * 4 := by
    have hinj : Function.Injective
        (fun s : Finset {x // x ∈ Z} => Finset.image Subtype.val s) :=
      Finset.image_injective Subtype.val_injective
    have hsub : (((covG Z Q).cliqueFinset 3).image
        (fun s : Finset {x // x ∈ Z} => Finset.image Subtype.val s)) ⊆
        T.image (fun t : ℂ × ℂ × ℂ => ({t.1, t.2.1, t.2.2} : Finset ℂ)) ∪
          Q.biUnion (fun L => L.powersetCard 3) := by
      intro u hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨a, b, c, hab', hac', hbc', rfl⟩ :=
        SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 hs)
      obtain ⟨nab, L, hL, aL, bL⟩ := covG_adj.mp hab'
      obtain ⟨nac, K, hK, aK, cK⟩ := covG_adj.mp hac'
      obtain ⟨nbc, M, hM, bM, cM⟩ := covG_adj.mp hbc'
      have himg : Finset.image Subtype.val ({a, b, c} : Finset {x // x ∈ Z}) =
          ({a.1, b.1, c.1} : Finset ℂ) := by
        simp only [Finset.image_insert, Finset.image_singleton]
      have vab : a.1 ≠ b.1 := fun h => nab (Subtype.ext h)
      have vac : a.1 ≠ c.1 := fun h => nac (Subtype.ext h)
      have vbc : b.1 ≠ c.1 := fun h => nbc (Subtype.ext h)
      have inblock : ∀ B ∈ Q, a.1 ∈ B → b.1 ∈ B → c.1 ∈ B →
          ({a.1, b.1, c.1} : Finset ℂ) ∈
            T.image (fun t : ℂ × ℂ × ℂ => ({t.1, t.2.1, t.2.2} : Finset ℂ)) ∪
              Q.biUnion (fun L => L.powersetCard 3) := by
        intro B hB h1 h2 h3
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨B, hB, Finset.mem_powersetCard.mpr
          ⟨?_, Finset.card_eq_three.mpr ⟨a.1, b.1, c.1, vab, vac, vbc, rfl⟩⟩⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      show Finset.image Subtype.val ({a, b, c} : Finset {x // x ∈ Z}) ∈ _
      rw [himg]
      by_cases e1 : L = M
      · exact inblock L hL aL bL (by rw [e1]; exact cM)
      by_cases e2 : M = K
      · exact inblock M hM (by rw [e2]; exact aK) bM cM
      by_cases e3 : K = L
      · exact inblock L hL aL bL (by rw [← e3]; exact cK)
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      exact ⟨(a.1, b.1, c.1), (hT _).mpr ⟨Finset.mem_product.mpr
        ⟨a.2, Finset.mem_product.mpr ⟨b.2, c.2⟩⟩, L, hL, M, hM, K, hK, e1, e2, e3,
        vab, vbc, fun h => vac h.symm, aL, bL, bM, cM, cK, aK⟩, rfl⟩
    have hblk : (Q.biUnion (fun L => L.powersetCard 3)).card ≤ Q.card * 4 := by
      apply Finset.card_biUnion_le_card_mul
      intro L hL
      rw [Finset.card_powersetCard, (hQ L hL).2]
      decide
    calc ((covG Z Q).cliqueFinset 3).card
        = (((covG Z Q).cliqueFinset 3).image
            (fun s : Finset {x // x ∈ Z} => Finset.image Subtype.val s)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (T.image (fun t : ℂ × ℂ × ℂ => ({t.1, t.2.1, t.2.2} : Finset ℂ)) ∪
            Q.biUnion (fun L => L.powersetCard 3)).card := Finset.card_le_card hsub
      _ ≤ (T.image (fun t : ℂ × ℂ × ℂ => ({t.1, t.2.1, t.2.2} : Finset ℂ))).card +
            (Q.biUnion (fun L => L.powersetCard 3)).card := Finset.card_union_le _ _
      _ ≤ T.card + Q.card * 4 := Nat.add_le_add Finset.card_image_le hblk
  -- the number of blocks is at most the number of ordered pairs
  have h3 : Q.card ≤ Z.card * Z.card := by
    have hinj2 : Function.Injective
        (fun L : {L // L ∈ Q} => (((fa L).1, (fb L).1) : ℂ × ℂ)) := by
      intro L M h
      have e1 : (fa L).1 = (fa M).1 := congrArg Prod.fst h
      have e2 : (fb L).1 = (fb M).1 := congrArg Prod.snd h
      exact two L M (fa L) (fb L) (hab L) (ha L) (hb' L)
        (by rw [e1]; exact ha M) (by rw [e2]; exact hb' M)
    calc Q.card = (Finset.univ : Finset {L // L ∈ Q}).card := by
          rw [Finset.card_univ, Fintype.card_coe]
      _ = ((Finset.univ : Finset {L // L ∈ Q}).image
            (fun L : {L // L ∈ Q} => (((fa L).1, (fb L).1) : ℂ × ℂ))).card :=
          (Finset.card_image_of_injective _ hinj2).symm
      _ ≤ (Z ×ˢ Z).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_product.mpr ⟨(fa L).2, (fb L).2⟩
      _ = Z.card * Z.card := Finset.card_product _ _
  have e2 : (((covG Z Q).cliqueFinset 3).card : ℝ) ≤ (T.card : ℝ) + (Q.card : ℝ) * 4 := by
    exact_mod_cast h2
  have e3 : (Q.card : ℝ) ≤ (Z.card : ℝ) * (Z.card : ℝ) := by exact_mod_cast h3
  have hb8 : 8 ≤ (Z.card : ℝ) * SimpleGraph.triangleRemovalBound η := by
    rwa [div_le_iff₀ hb] at hN
  have h9 : 0 ≤ (Z.card : ℝ) ^ 2 * ((Z.card : ℝ) * SimpleGraph.triangleRemovalBound η - 8) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hb8)
  nlinarith [h1, e2, e3, h9]

end A4Erdos101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R2.H1 := by
  intro η hη
  have hb := SimpleGraph.triangleRemovalBound_pos hη
  refine ⟨SimpleGraph.triangleRemovalBound η / 2, half_pos hb,
    ⌈8 / SimpleGraph.triangleRemovalBound η⌉₊, ?_⟩
  intro Z Q hN hQ hlin hbig
  have hlin' : ∀ L ∈ Q, ∀ M ∈ Q, ∀ x y : ℂ, x ≠ y → x ∈ L → y ∈ L → x ∈ M → y ∈ M →
      L = M := by
    intro L hL M hM x y hxy hxL hyL hxM hyM
    exact hlin L hL M hM (Finset.one_lt_card.mpr
      ⟨x, Finset.mem_inter.mpr ⟨hxL, hxM⟩, y, Finset.mem_inter.mpr ⟨hyL, hyM⟩, hxy⟩)
  apply A4Erdos101.core η Z Q ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)) hb hQ hlin' hbig
  intro t
  exact Finset.mem_filter
