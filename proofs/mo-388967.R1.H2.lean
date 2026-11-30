import OMAReductions.R_mo_388967_R1
import Mathlib

/-!
Step mo-388967.R1.H2: the lower bound 2n - 1 for the dimension of the span of an
admissible family of rank one matrices.

Proof. Write each rank one matrix as A i = u i * (v i)^T. For a set s of n indices the sum
of the A i over s is U * V with U, V square (columns u i, rows v i), so invertibility of the
sum gives dual vectors: x with x . u i = delta(i, i0) and y with v i . y = delta(i, i0) for
i in s. Now take the first 2n - 1 matrices and a linear relation among them with coefficients
c. For an index i0 choose two n-sets s1, s2 both containing i0 and covering the 2n - 1
indices; sandwiching the relation between x (from s1) and y (from s2) kills every term
except the one at i0, so c i0 = 0. Hence the first 2n - 1 matrices are linearly independent
and the span has dimension at least 2n - 1.
-/

namespace MO388967H2

open OMA.S_mo_388967

theorem rank_one_decomp (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (h : M.rank = 1) :
    ∃ u v : Fin n → ℂ, M = Matrix.vecMulVec u v := by
  have h' : Module.finrank ℂ (LinearMap.range M.mulVecLin) = 1 := h
  obtain ⟨w, _, hw⟩ := finrank_eq_one_iff'.mp h'
  have hcol : ∀ j : Fin n, ∃ c : ℂ, ∀ i : Fin n, M i j = w.1 i * c := by
    intro j
    obtain ⟨c, hc⟩ := hw ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
    refine ⟨c, fun i => ?_⟩
    have h1 : (c • w).1 i = (M.mulVecLin (Pi.single j 1)) i := by rw [hc]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h1
    have h2 : (c • w).1 i = c * w.1 i := rfl
    have h3 : M.col j i = M i j := rfl
    rw [h2, h3] at h1
    rw [← h1]; ring
  choose c hc using hcol
  exact ⟨w.1, c, by ext i j; rw [Matrix.vecMulVec_apply]; exact hc j i⟩

theorem dual (n : ℕ) (u v : ℕ → Fin n → ℂ) (s : Finset ℕ) (hs : s.card = n)
    (hdet : IsUnit (∑ i ∈ s, Matrix.vecMulVec (u i) (v i)).det) (i0 : ℕ) (hi0 : i0 ∈ s) :
    (∃ x : Fin n → ℂ, (∀ i ∈ s, i ≠ i0 → ∑ j, x j * u i j = 0) ∧ ∑ j, x j * u i0 j = 1) ∧
    (∃ y : Fin n → ℂ, (∀ i ∈ s, i ≠ i0 → ∑ k, v i k * y k = 0) ∧ ∑ k, v i0 k * y k = 1) := by
  set M : Matrix (Fin n) (Fin n) ℂ := ∑ i ∈ s, Matrix.vecMulVec (u i) (v i) with hM
  let U : Matrix (Fin n) s ℂ := Matrix.of fun j i => u i.1 j
  let V : Matrix s (Fin n) ℂ := Matrix.of fun i j => v i.1 j
  have hUV : U * V = M := by
    ext j k
    rw [Matrix.mul_apply, hM, Matrix.sum_apply]
    rw [← Finset.sum_coe_sort s (fun i => Matrix.vecMulVec (u i) (v i) j k)]
    rfl
  have hcard : Fintype.card (Fin n) = Fintype.card s := by simp [hs]
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have h2 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hY : V * (M⁻¹ * U) = 1 := by
    have h : (M⁻¹ * U) * V = 1 := by rw [Matrix.mul_assoc, hUV, h1]
    exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp h
  have hX : (V * M⁻¹) * U = 1 := by
    have h : U * (V * M⁻¹) = 1 := by rw [← Matrix.mul_assoc, hUV, h2]
    exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp h
  refine ⟨⟨fun j => (V * M⁻¹) ⟨i0, hi0⟩ j, fun i hi hne => ?_, ?_⟩,
    ⟨fun k => (M⁻¹ * U) k ⟨i0, hi0⟩, fun i hi hne => ?_, ?_⟩⟩
  · have h := congrFun (congrFun hX ⟨i0, hi0⟩) ⟨i, hi⟩
    rw [Matrix.mul_apply,
      Matrix.one_apply_ne (fun e => hne (congrArg Subtype.val e).symm)] at h
    exact h
  · have h := congrFun (congrFun hX ⟨i0, hi0⟩) ⟨i0, hi0⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    exact h
  · have h := congrFun (congrFun hY ⟨i, hi⟩) ⟨i0, hi0⟩
    rw [Matrix.mul_apply,
      Matrix.one_apply_ne (fun e => hne (congrArg Subtype.val e))] at h
    exact h
  · have h := congrFun (congrFun hY ⟨i0, hi0⟩) ⟨i0, hi0⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    exact h

theorem coeff_zero (n : ℕ) (u v : ℕ → Fin n → ℂ)
    (hdet : ∀ s : Finset ℕ, s.card = n →
      IsUnit (∑ i ∈ s, Matrix.vecMulVec (u i) (v i)).det)
    (c : ℕ → ℂ) (T s1 s2 : Finset ℕ) (h1 : s1.card = n) (h2 : s2.card = n)
    (hT : ∀ i ∈ T, i ∈ s1 ∨ i ∈ s2) (i0 : ℕ) (hi0T : i0 ∈ T) (hi1 : i0 ∈ s1) (hi2 : i0 ∈ s2)
    (hsum : ∑ i ∈ T, c i • Matrix.vecMulVec (u i) (v i) = 0) : c i0 = 0 := by
  obtain ⟨x, hx0, hx1⟩ := (dual n u v s1 h1 (hdet s1 h1) i0 hi1).1
  obtain ⟨y, hy0, hy1⟩ := (dual n u v s2 h2 (hdet s2 h2) i0 hi2).2
  have hzero : ∀ j k, ∑ i ∈ T, c i * (u i j * v i k) = 0 := by
    intro j k
    have h := congrFun (congrFun hsum j) k
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply] using h
  have key : ∑ i ∈ T, c i * ((∑ j, x j * u i j) * (∑ k, v i k * y k))
      = ∑ j, ∑ k, x j * y k * ∑ i ∈ T, c i * (u i j * v i k) := by
    calc ∑ i ∈ T, c i * ((∑ j, x j * u i j) * (∑ k, v i k * y k))
        = ∑ i ∈ T, ∑ j, ∑ k, x j * y k * (c i * (u i j * v i k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ j, ∑ i ∈ T, ∑ k, x j * y k * (c i * (u i j * v i k)) := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i ∈ T, x j * y k * (c i * (u i j * v i k)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_comm
      _ = ∑ j, ∑ k, x j * y k * ∑ i ∈ T, c i * (u i j * v i k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
  have hR : ∑ j, ∑ k, x j * y k * ∑ i ∈ T, c i * (u i j * v i k) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by rw [hzero, mul_zero]
  rw [hR] at key
  rw [Finset.sum_eq_single i0] at key
  · rw [hx1, hy1] at key
    simpa using key
  · intro i hiT hne
    rcases hT i hiT with h | h
    · rw [hx0 i h hne]; ring
    · rw [hy0 i h hne]; ring
  · intro h
    exact absurd hi0T h

end MO388967H2

open OMA.S_mo_388967 in
theorem OMA.solution : OMA.R_mo_388967_R1.H2 := by
  intro n hn m hm
  have hm' : ∃ A : ℕ → Sq n, Admissible n A ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = m := hm
  obtain ⟨A, ⟨hrank, hdet⟩, hfin⟩ := hm'
  have hdec : ∀ i, ∃ u v : Fin n → ℂ, A i = Matrix.vecMulVec u v :=
    fun i => MO388967H2.rank_one_decomp n (A i) (hrank i)
  choose u v huv using hdec
  have hdet' : ∀ s : Finset ℕ, s.card = n →
      IsUnit (∑ i ∈ s, Matrix.vecMulVec (u i) (v i)).det := by
    intro s hs
    have h := hdet s hs
    rwa [Finset.sum_congr rfl (fun i _ => huv i)] at h
  have hli : LinearIndependent ℂ (fun i : Fin (2 * n - 1) => A i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    let c : ℕ → ℂ := fun i => if h : i < 2 * n - 1 then g ⟨i, h⟩ else 0
    have hc : ∀ i : Fin (2 * n - 1), c i.1 = g i := by
      intro i
      show (if h : i.1 < 2 * n - 1 then g ⟨i.1, h⟩ else 0) = g i
      rw [dif_pos i.2]
    have hsum : ∑ i ∈ Finset.range (2 * n - 1), c i • Matrix.vecMulVec (u i) (v i) = 0 := by
      rw [Finset.sum_range (fun i => c i • Matrix.vecMulVec (u i) (v i)), ← hg]
      exact Finset.sum_congr rfl fun i _ => by rw [hc i, huv i.1]
    rw [← hc i0]
    rcases Nat.lt_or_ge i0.1 n with hlt | hge
    · refine MO388967H2.coeff_zero n u v hdet' c (Finset.range (2 * n - 1)) (Finset.range n)
        (insert i0.1 (Finset.Ico n (2 * n - 1))) (Finset.card_range n) ?_ ?_ i0.1
        (Finset.mem_range.mpr i0.2) (Finset.mem_range.mpr hlt) (Finset.mem_insert_self _ _) hsum
      · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Ico]; omega), Nat.card_Ico]
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        by_cases h : i < n
        · exact Or.inl (Finset.mem_range.mpr h)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega, hi⟩))
    · have hi0 := i0.2
      refine MO388967H2.coeff_zero n u v hdet' c (Finset.range (2 * n - 1))
        (insert i0.1 (Finset.range (n - 1))) (Finset.Ico (n - 1) (2 * n - 1)) ?_ ?_ ?_ i0.1
        (Finset.mem_range.mpr i0.2) (Finset.mem_insert_self _ _)
        (Finset.mem_Ico.mpr ⟨by omega, i0.2⟩) hsum
      · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_range]; omega), Finset.card_range]
        omega
      · rw [Nat.card_Ico]
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        by_cases h : i < n - 1
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_range.mpr h))
        · exact Or.inr (Finset.mem_Ico.mpr ⟨by omega, hi⟩)
  have hcard := finrank_span_eq_card hli
  have hle : Submodule.span ℂ (Set.range (fun i : Fin (2 * n - 1) => A i.1)) ≤
      Submodule.span ℂ (Set.range A) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  have hmono := Submodule.finrank_mono hle
  rw [hcard, Fintype.card_fin, hfin] at hmono
  exact hmono
