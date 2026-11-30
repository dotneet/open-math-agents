import OMAReductions.R_arxiv_2605_20131_R1
import Mathlib

/-!
Step arxiv-2605.20131.R1.H1: existence of the R-polynomials and the Kazhdan-Lusztig polynomials
of the symmetric group, for the recursions and the rank-matrix Bruhat order of the statement.

Plan of the proof.
* Lengths and descents: right multiplication by an adjacent transposition changes the inversion
  count by one, up or down according to the order of the two values.
* The rank-matrix order: four row lemmas (the lifting property) and strict growth of the length.
* The Hecke operators on functions on the group: right operators, left operators, they commute,
  the quadratic relation. The commuting trick gives well defined operators T v, their scaled
  inverses U v, and the R-polynomials are the signed coordinates of U v applied to the unit vector.
* The recursion, the support, the degree and reflection symmetry and the inversion formula for R.
* The Kazhdan-Lusztig polynomials by induction on the length difference.
-/

namespace KLBuild

open OMA.S_arxiv_2605_20131
open Polynomial

theorem adj_ne {n : ℕ} {i j : Fin n} (hadj : j.val = i.val + 1) : i ≠ j := by
  intro h
  rw [h] at hadj
  omega

theorem adj_lt {n : ℕ} {i j : Fin n} (hadj : j.val = i.val + 1) : i < j := by
  rw [Fin.lt_def]
  omega

theorem len_desc {n : ℕ} (w : Perm n) (i j : Fin n) (hadj : j.val = i.val + 1) (h : w j < w i) :
    inversionCount (w * Equiv.swap i j) + 1 = inversionCount w :=
  OMA.R_arxiv_2605_20131_R1.countAfterDescentSwap w i j hadj h

theorem len_asc {n : ℕ} (w : Perm n) (i j : Fin n) (hadj : j.val = i.val + 1) (h : w i < w j) :
    inversionCount (w * Equiv.swap i j) = inversionCount w + 1 := by
  have h1 : (w * Equiv.swap i j) j < (w * Equiv.swap i j) i := by
    simpa [Equiv.Perm.mul_apply] using h
  have h2 := len_desc (w * Equiv.swap i j) i j hadj h1
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h2
  omega

theorem asc_of_not_desc {n : ℕ} (w : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1)
    (h : ¬ w j < w i) : w i < w j := by
  have hne : w i ≠ w j := fun e => adj_ne hadj (w.injective e)
  exact lt_of_le_of_ne (not_lt.mp h) hne

theorem desc_iff {n : ℕ} (w : Perm n) (i j : Fin n) (hadj : j.val = i.val + 1) :
    inversionCount (w * Equiv.swap i j) < inversionCount w ↔ w j < w i := by
  constructor
  · intro h
    by_contra hc
    have := len_asc w i j hadj (asc_of_not_desc w hadj hc)
    omega
  · intro h
    have := len_desc w i j hadj h
    omega

theorem len_one {n : ℕ} : inversionCount (1 : Perm n) = 0 := by
  unfold inversionCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact lt_asymm h.1 h.2

theorem eq_one_of_len_zero {n : ℕ} (w : Perm n) (h : inversionCount w = 0) : w = 1 := by
  by_contra hw
  obtain ⟨i, j, hadj, hd⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent w hw
  have := len_desc w i j hadj hd
  omega

/-! ### The rank-matrix order -/

noncomputable def pc {n : ℕ} (w : Perm n) (i b : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => k < i ∧ b ≤ w k).card

theorem upc_row_i {n : ℕ} (w : Perm n) (i b : Fin n) :
    upperPrefixCount w i b = pc w i b + (if b ≤ w i then 1 else 0) := by
  unfold upperPrefixCount pc
  rw [Finset.card_filter, Finset.card_filter]
  have h : ∀ k : Fin n, (if k ≤ i ∧ b ≤ w k then 1 else 0 : ℕ) =
      (if k < i ∧ b ≤ w k then 1 else 0) + (if k = i then (if b ≤ w i then 1 else 0) else 0) := by
    intro k
    by_cases hk : k = i
    · rw [hk]
      simp
    · have h1 : k ≤ i ↔ k < i := ⟨fun h => lt_of_le_of_ne h hk, le_of_lt⟩
      simp [h1, hk]
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem upc_row_j {n : ℕ} (w : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1) (b : Fin n) :
    upperPrefixCount w j b =
      pc w i b + (if b ≤ w i then 1 else 0) + (if b ≤ w j then 1 else 0) := by
  unfold upperPrefixCount pc
  rw [Finset.card_filter, Finset.card_filter]
  have hij := adj_lt hadj
  have hne := adj_ne hadj
  have h : ∀ k : Fin n, (if k ≤ j ∧ b ≤ w k then 1 else 0 : ℕ) =
      (if k < i ∧ b ≤ w k then 1 else 0) + (if k = i then (if b ≤ w i then 1 else 0) else 0)
        + (if k = j then (if b ≤ w j then 1 else 0) else 0) := by
    intro k
    by_cases hk : k = i
    · rw [hk]
      simp [le_of_lt hij, hne]
    · by_cases hk2 : k = j
      · rw [hk2]
        simp [not_lt.mpr (le_of_lt hij), hne.symm]
      · have h1 : k ≤ j ↔ k < i := by
          have e1 : k.val ≠ i.val := fun h => hk (Fin.ext h)
          have e2 : k.val ≠ j.val := fun h => hk2 (Fin.ext h)
          rw [Fin.le_def, Fin.lt_def]
          omega
        simp [h1, hk, hk2]
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem upc_swap_row {n : ℕ} (w : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1) (b : Fin n) :
    upperPrefixCount (w * Equiv.swap i j) i b = pc w i b + (if b ≤ w j then 1 else 0) := by
  unfold upperPrefixCount pc
  rw [Finset.card_filter, Finset.card_filter]
  have hij := adj_lt hadj
  have h : ∀ k : Fin n, (if k ≤ i ∧ b ≤ (w * Equiv.swap i j) k then 1 else 0 : ℕ) =
      (if k < i ∧ b ≤ w k then 1 else 0) + (if k = i then (if b ≤ w j then 1 else 0) else 0) := by
    intro k
    by_cases hk : k = i
    · rw [hk]
      simp [Equiv.Perm.mul_apply]
    · have h1 : k ≤ i ↔ k < i := ⟨fun h => lt_of_le_of_ne h hk, le_of_lt⟩
      by_cases hlt : k < i
      · have hkj : k ≠ j := fun e => by
          rw [e] at hlt
          exact lt_asymm hlt hij
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk hkj, h1, hk]
      · simp [h1, hlt, hk]
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem swap_le_iff {n : ℕ} {i j : Fin n} (hadj : j.val = i.val + 1) {a : Fin n} (ha : a ≠ i)
    (k : Fin n) : Equiv.swap i j k ≤ a ↔ k ≤ a := by
  have ha' : a.val ≠ i.val := fun h => ha (Fin.ext h)
  rw [Equiv.swap_apply_def]
  by_cases h1 : k = i
  · rw [if_pos h1, h1, Fin.le_def, Fin.le_def]
    omega
  · rw [if_neg h1]
    by_cases h2 : k = j
    · rw [if_pos h2, h2, Fin.le_def, Fin.le_def]
      omega
    · rw [if_neg h2]

theorem upc_swap_other {n : ℕ} (w : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1) {a : Fin n}
    (ha : a ≠ i) (b : Fin n) :
    upperPrefixCount (w * Equiv.swap i j) a b = upperPrefixCount w a b := by
  unfold upperPrefixCount
  rw [Finset.card_filter, Finset.card_filter]
  refine Eq.trans ?_
    (Equiv.sum_comp (Equiv.swap i j) (fun k => if k ≤ a ∧ b ≤ w k then (1 : ℕ) else 0))
  apply Finset.sum_congr rfl
  intro k _
  exact if_congr (and_congr_left' (swap_le_iff hadj ha k).symm) rfl rfl

theorem pc_mono {n : ℕ} {x y : Perm n} (h : BruhatLE x y) (i b : Fin n) :
    pc x i b ≤ pc y i b := by
  by_cases hi : i.val = 0
  · have hz : ∀ w : Perm n, pc w i b = 0 := by
      intro w
      unfold pc
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      have h1 := hk.1
      rw [Fin.lt_def] at h1
      omega
    rw [hz x, hz y]
  · have hlt : i.val - 1 < n := by
      have := i.isLt
      omega
    have hz : ∀ w : Perm n, pc w i b = upperPrefixCount w ⟨i.val - 1, hlt⟩ b := by
      intro w
      unfold pc upperPrefixCount
      congr 1
      apply Finset.filter_congr
      intro k _
      have e : k < i ↔ k ≤ (⟨i.val - 1, hlt⟩ : Fin n) := by
        rw [Fin.lt_def, Fin.le_def]
        show k.val < i.val ↔ k.val ≤ i.val - 1
        omega
      rw [e]
    rw [hz x, hz y]
    exact h _ b

theorem dom_refl {n : ℕ} (x : Perm n) : BruhatLE x x := fun _ _ => le_rfl

theorem dom_trans {n : ℕ} {x y z : Perm n} (h1 : BruhatLE x y) (h2 : BruhatLE y z) :
    BruhatLE x z := fun a b => le_trans (h1 a b) (h2 a b)

/-- going up along an ascent -/
theorem dom_Z0 {n : ℕ} (x : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1) (hx : x i < x j) :
    BruhatLE x (x * Equiv.swap i j) := by
  have _hx := hx
  intro a b
  by_cases ha : a = i
  · have x1 := upc_row_i x i b
    have x3 := upc_swap_row x hadj b
    rw [ha]
    split_ifs at x1 x3 <;> omega
  · have e1 := upc_swap_other x hadj ha b
    omega

/-- both ascents: the order is kept after multiplying both -/
theorem dom_Z1 {n : ℕ} {x y : Perm n} {i j : Fin n} (hadj : j.val = i.val + 1)
    (hxy : BruhatLE x y) (hx : x i < x j) (hy : y i < y j) :
    BruhatLE (x * Equiv.swap i j) (y * Equiv.swap i j) := by
  have _hx := hx
  have _hy := hy
  intro a b
  by_cases ha : a = i
  · have x1 := upc_row_i x i b
    have x2 := upc_row_j x hadj b
    have x3 := upc_swap_row x hadj b
    have y1 := upc_row_i y i b
    have y2 := upc_row_j y hadj b
    have y3 := upc_swap_row y hadj b
    have h0 := pc_mono hxy i b
    have h1 := hxy i b
    have h2 := hxy j b
    rw [ha]
    split_ifs at x1 x2 x3 y1 y2 y3 <;> omega
  · have e1 := upc_swap_other x hadj ha b
    have e2 := upc_swap_other y hadj ha b
    have := hxy a b
    omega

/-- both descents: the order is kept after multiplying both -/
theorem dom_Z2 {n : ℕ} {x y : Perm n} {i j : Fin n} (hadj : j.val = i.val + 1)
    (hxy : BruhatLE x y) (hx : x j < x i) (hy : y j < y i) :
    BruhatLE (x * Equiv.swap i j) (y * Equiv.swap i j) := by
  have _hx := hx
  have _hy := hy
  intro a b
  by_cases ha : a = i
  · have x1 := upc_row_i x i b
    have x2 := upc_row_j x hadj b
    have x3 := upc_swap_row x hadj b
    have y1 := upc_row_i y i b
    have y2 := upc_row_j y hadj b
    have y3 := upc_swap_row y hadj b
    have h0 := pc_mono hxy i b
    have h1 := hxy i b
    have h2 := hxy j b
    rw [ha]
    split_ifs at x1 x2 x3 y1 y2 y3 <;> omega
  · have e1 := upc_swap_other x hadj ha b
    have e2 := upc_swap_other y hadj ha b
    have := hxy a b
    omega

/-- ascent below, descent above: the lower element stays below after going down above -/
theorem dom_Z3 {n : ℕ} {x y : Perm n} {i j : Fin n} (hadj : j.val = i.val + 1)
    (hxy : BruhatLE x y) (hx : x i < x j) (hy : y j < y i) :
    BruhatLE x (y * Equiv.swap i j) := by
  have _hx := hx
  have _hy := hy
  intro a b
  by_cases ha : a = i
  · have x1 := upc_row_i x i b
    have x2 := upc_row_j x hadj b
    have y1 := upc_row_i y i b
    have y2 := upc_row_j y hadj b
    have y3 := upc_swap_row y hadj b
    have h0 := pc_mono hxy i b
    have h1 := hxy i b
    have h2 := hxy j b
    rw [ha]
    split_ifs at x1 x2 y1 y2 y3 <;> omega
  · have e2 := upc_swap_other y hadj ha b
    have := hxy a b
    omega

theorem dom_len_aux {n : ℕ} : ∀ (m : ℕ) (u v : Perm n), inversionCount v = m → BruhatLE u v →
    inversionCount u ≤ inversionCount v ∧ (inversionCount u = inversionCount v → u = v) := by
  intro m
  induction m with
  | zero =>
    intro u v hv huv
    have hv1 : v = 1 := eq_one_of_len_zero v hv
    rw [hv1] at huv
    have hu1 : u = 1 := (OMA.R_arxiv_2605_20131_R1.bruhatBelowOne u).mp huv
    rw [hu1, hv1]
    exact ⟨le_rfl, fun _ => rfl⟩
  | succ m ih =>
    intro u v hv huv
    have hv1 : v ≠ 1 := by
      intro e
      rw [e, len_one] at hv
      omega
    obtain ⟨i, j, hadj, hd⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent v hv1
    have hlv := len_desc v i j hadj hd
    by_cases hu : u j < u i
    · have hlu := len_desc u i j hadj hu
      have h := ih (u * Equiv.swap i j) (v * Equiv.swap i j) (by omega) (dom_Z2 hadj huv hu hd)
      refine ⟨by omega, fun e => ?_⟩
      have e2 : u * Equiv.swap i j = v * Equiv.swap i j := h.2 (by omega)
      exact mul_right_cancel e2
    · have hu' := asc_of_not_desc u hadj hu
      have h := ih u (v * Equiv.swap i j) (by omega) (dom_Z3 hadj huv hu' hd)
      refine ⟨by omega, fun e => ?_⟩
      omega

theorem dom_len_le {n : ℕ} {u v : Perm n} (h : BruhatLE u v) :
    inversionCount u ≤ inversionCount v := (dom_len_aux _ u v rfl h).1

theorem dom_len_lt {n : ℕ} {u v : Perm n} (h : BruhatLE u v) (hne : u ≠ v) :
    inversionCount u < inversionCount v := by
  have h1 := dom_len_aux _ u v rfl h
  rcases Nat.lt_or_ge (inversionCount u) (inversionCount v) with h2 | h2
  · exact h2
  · exact absurd (h1.2 (le_antisymm h1.1 h2)) hne

/-! ### Hecke operators on functions on the group -/

theorem swap_cancel {n : ℕ} (v : Perm n) (i j : Fin n) :
    v * Equiv.swap i j * Equiv.swap i j = v := by
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

theorem asc_swap {n : ℕ} (v : Perm n) {i j : Fin n} (hd : v j < v i) :
    (v * Equiv.swap i j) i < (v * Equiv.swap i j) j := by
  simpa [Equiv.Perm.mul_apply] using hd

noncomputable def opM {n : ℕ} (i j : Fin n) : Module.End ℤ[X] (Perm n → ℤ[X]) where
  toFun f := fun u => if u j < u i then f (u * Equiv.swap i j) + (X - 1) * f u
    else X * f (u * Equiv.swap i j)
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem opM_apply {n : ℕ} (i j : Fin n) (f : Perm n → ℤ[X]) (u : Perm n) :
    opM i j f u = if u j < u i then f (u * Equiv.swap i j) + (X - 1) * f u
      else X * f (u * Equiv.swap i j) := rfl

noncomputable def opL {n : ℕ} (a b : Fin n) : Module.End ℤ[X] (Perm n → ℤ[X]) where
  toFun f := fun u => if u⁻¹ b < u⁻¹ a then f (Equiv.swap a b * u) + (X - 1) * f u
    else X * f (Equiv.swap a b * u)
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem opL_apply {n : ℕ} (a b : Fin n) (f : Perm n → ℤ[X]) (u : Perm n) :
    opL a b f u = if u⁻¹ b < u⁻¹ a then f (Equiv.swap a b * u) + (X - 1) * f u
      else X * f (Equiv.swap a b * u) := rfl

theorem opM_sq {n : ℕ} {i j : Fin n} (hadj : j.val = i.val + 1) :
    opM i j * opM i j = (X - 1 : ℤ[X]) • opM i j
      + (X : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X])) := by
  apply LinearMap.ext
  intro f
  funext u
  have hne : u i ≠ u j := fun e => adj_ne hadj (u.injective e)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, opM_apply,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, swap_cancel]
  by_cases h : u j < u i
  · have h' : ¬ u i < u j := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]
    ring
  · have h' : u i < u j := lt_of_le_of_ne (not_lt.mp h) hne
    simp only [h, h', ↓reduceIte]
    ring

theorem swap_val {n : ℕ} (a b x : Fin n) : (Equiv.swap a b x).val =
    if x.val = a.val then b.val else if x.val = b.val then a.val else x.val := by
  rw [Equiv.swap_apply_def]
  by_cases h1 : x = a
  · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (Fin.ext h))]
    by_cases h2 : x = b
    · rw [if_pos h2, if_pos (congrArg Fin.val h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (Fin.ext h))]

theorem swap_lt_iff {n : ℕ} {a b : Fin n} (hadj : b.val = a.val + 1) (x y : Fin n)
    (h1 : ¬ (x = a ∧ y = b)) (h2 : ¬ (x = b ∧ y = a)) :
    Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
  rw [Fin.lt_def, Fin.lt_def, swap_val, swap_val]
  have h1' : ¬ (x.val = a.val ∧ y.val = b.val) := fun h => h1 ⟨Fin.ext h.1, Fin.ext h.2⟩
  have h2' : ¬ (x.val = b.val ∧ y.val = a.val) := fun h => h2 ⟨Fin.ext h.1, Fin.ext h.2⟩
  split_ifs <;> omega

theorem conj_eq {n : ℕ} {a b i j : Fin n} (u : Perm n)
    (h : (u i = a ∧ u j = b) ∨ (u i = b ∧ u j = a)) :
    Equiv.swap a b * u = u * Equiv.swap i j := by
  have key : Equiv.swap (u i) (u j) * u = u * Equiv.swap i j := by
    rw [Equiv.swap_apply_apply, inv_mul_cancel_right]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact key
  · rw [← h1, ← h2, Equiv.swap_comm]
    exact key

theorem opL_opM_comm {n : ℕ} {a b i j : Fin n} (hab : b.val = a.val + 1)
    (hij : j.val = i.val + 1) : opL a b * opM i j = opM i j * opL a b := by
  apply LinearMap.ext
  intro f
  funext u
  simp only [Module.End.mul_apply, opL_apply, opM_apply]
  have c1 : (Equiv.swap a b * u) j < (Equiv.swap a b * u) i ↔
      Equiv.swap a b (u j) < Equiv.swap a b (u i) := Iff.rfl
  have c2 : (u * Equiv.swap i j)⁻¹ b < (u * Equiv.swap i j)⁻¹ a ↔
      Equiv.swap i j (u⁻¹ b) < Equiv.swap i j (u⁻¹ a) := by
    rw [mul_inv_rev, Equiv.swap_inv]
    exact Iff.rfl
  have assoc : Equiv.swap a b * (u * Equiv.swap i j) = Equiv.swap a b * u * Equiv.swap i j :=
    (mul_assoc _ _ _).symm
  rw [assoc]
  by_cases hE : (u i = a ∧ u j = b) ∨ (u i = b ∧ u j = a)
  · have hEq := conj_eq u hE
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : u⁻¹ b = j := Equiv.Perm.inv_eq_iff_eq.mpr h2.symm
      have e2 : u⁻¹ a = i := Equiv.Perm.inv_eq_iff_eq.mpr h1.symm
      have hA : ¬ u j < u i := by
        rw [h1, h2]
        exact not_lt.mpr (le_of_lt (adj_lt hab))
      have hB : ¬ u⁻¹ b < u⁻¹ a := by
        rw [e1, e2]
        exact not_lt.mpr (le_of_lt (adj_lt hij))
      have hA' : (Equiv.swap a b * u) j < (Equiv.swap a b * u) i := by
        rw [c1, h1, h2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact adj_lt hab
      have hB' : (u * Equiv.swap i j)⁻¹ b < (u * Equiv.swap i j)⁻¹ a := by
        rw [c2, e1, e2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact adj_lt hij
      simp only [hA, hB, hA', hB', ↓reduceIte]
      rw [hEq]
    · have e1 : u⁻¹ b = i := Equiv.Perm.inv_eq_iff_eq.mpr h1.symm
      have e2 : u⁻¹ a = j := Equiv.Perm.inv_eq_iff_eq.mpr h2.symm
      have hA : u j < u i := by
        rw [h1, h2]
        exact adj_lt hab
      have hB : u⁻¹ b < u⁻¹ a := by
        rw [e1, e2]
        exact adj_lt hij
      have hA' : ¬ (Equiv.swap a b * u) j < (Equiv.swap a b * u) i := by
        rw [c1, h1, h2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact not_lt.mpr (le_of_lt (adj_lt hab))
      have hB' : ¬ (u * Equiv.swap i j)⁻¹ b < (u * Equiv.swap i j)⁻¹ a := by
        rw [c2, e1, e2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact not_lt.mpr (le_of_lt (adj_lt hij))
      simp only [hA, hB, hA', hB', ↓reduceIte]
      rw [hEq]
  · have hA' : (Equiv.swap a b * u) j < (Equiv.swap a b * u) i ↔ u j < u i := by
      rw [c1]
      exact swap_lt_iff hab _ _ (fun h => hE (Or.inr ⟨h.2, h.1⟩)) (fun h => hE (Or.inl ⟨h.2, h.1⟩))
    have hB' : (u * Equiv.swap i j)⁻¹ b < (u * Equiv.swap i j)⁻¹ a ↔ u⁻¹ b < u⁻¹ a := by
      rw [c2]
      exact swap_lt_iff hij _ _
        (fun h => hE (Or.inr ⟨(Equiv.Perm.inv_eq_iff_eq.mp h.1).symm,
          (Equiv.Perm.inv_eq_iff_eq.mp h.2).symm⟩))
        (fun h => hE (Or.inl ⟨(Equiv.Perm.inv_eq_iff_eq.mp h.2).symm,
          (Equiv.Perm.inv_eq_iff_eq.mp h.1).symm⟩))
    by_cases hA : u j < u i <;> by_cases hB : u⁻¹ b < u⁻¹ a <;>
      simp only [hA', hB', hA, hB, ↓reduceIte] <;> ring

theorem opM_single {n : ℕ} {i j : Fin n} (w : Perm n) (hw : w i < w j) :
    opM i j (Pi.single w 1) = Pi.single (w * Equiv.swap i j) 1 := by
  funext u
  rw [opM_apply]
  by_cases hu : u = w * Equiv.swap i j
  · have h1 : u * Equiv.swap i j = w := by rw [hu, swap_cancel]
    have h2 : u j < u i := by
      rw [hu]
      simpa [Equiv.Perm.mul_apply] using hw
    have h3 : u ≠ w := by
      intro e
      rw [e] at h2
      exact lt_asymm h2 hw
    rw [if_pos h2, h1, Pi.single_eq_same, Pi.single_eq_of_ne h3, hu, Pi.single_eq_same]
    ring
  · have h1 : u * Equiv.swap i j ≠ w := by
      intro e
      apply hu
      rw [← e, swap_cancel]
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hu]
    by_cases h2 : u j < u i
    · have h3 : u ≠ w := by
        intro e
        rw [e] at h2
        exact lt_asymm h2 hw
      rw [if_pos h2, Pi.single_eq_of_ne h3]
      ring
    · rw [if_neg h2]
      ring

theorem opL_single {n : ℕ} {a b : Fin n} (w : Perm n) (hw : w⁻¹ a < w⁻¹ b) :
    opL a b (Pi.single w 1) = Pi.single (Equiv.swap a b * w) 1 := by
  funext u
  rw [opL_apply]
  by_cases hu : u = Equiv.swap a b * w
  · have h1 : Equiv.swap a b * u = w := by
      rw [hu, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have h2 : u⁻¹ b < u⁻¹ a := by
      rw [hu, mul_inv_rev, Equiv.swap_inv]
      simpa [Equiv.Perm.mul_apply] using hw
    have h3 : u ≠ w := by
      intro e
      rw [e] at h2
      exact lt_asymm h2 hw
    rw [if_pos h2, h1, Pi.single_eq_same, Pi.single_eq_of_ne h3, hu, Pi.single_eq_same]
    ring
  · have h1 : Equiv.swap a b * u ≠ w := by
      intro e
      apply hu
      rw [← e, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hu]
    by_cases h2 : u⁻¹ b < u⁻¹ a
    · have h3 : u ≠ w := by
        intro e
        rw [e] at h2
        exact lt_asymm h2 hw
      rw [if_pos h2, Pi.single_eq_of_ne h3]
      ring
    · rw [if_neg h2]
      ring

/-! ### The commuting trick -/

theorem cyc_aux {n : ℕ} (P Q : Module.End ℤ[X] (Perm n → ℤ[X]))
    (hP : ∀ a b : Fin n, b.val = a.val + 1 → opL a b * P = P * opL a b)
    (hQ : ∀ a b : Fin n, b.val = a.val + 1 → opL a b * Q = Q * opL a b)
    (h1 : P (Pi.single 1 1) = Q (Pi.single 1 1)) :
    ∀ (m : ℕ) (w : Perm n), inversionCount w⁻¹ = m →
      P (Pi.single w 1) = Q (Pi.single w 1) := by
  intro m
  induction m with
  | zero =>
    intro w hw
    have h2 : w⁻¹ = 1 := eq_one_of_len_zero _ hw
    have hw1 : w = 1 := inv_eq_one.mp h2
    rw [hw1]
    exact h1
  | succ m ih =>
    intro w hw
    have hne : w⁻¹ ≠ 1 := by
      intro e
      rw [e, len_one] at hw
      omega
    obtain ⟨a, b, hab, hd⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent w⁻¹ hne
    have hl := len_desc w⁻¹ a b hab hd
    have hinv : (Equiv.swap a b * w)⁻¹ = w⁻¹ * Equiv.swap a b := by
      rw [mul_inv_rev, Equiv.swap_inv]
    have hasc : (Equiv.swap a b * w)⁻¹ a < (Equiv.swap a b * w)⁻¹ b := by
      rw [hinv]
      simpa [Equiv.Perm.mul_apply] using hd
    have hback : Equiv.swap a b * (Equiv.swap a b * w) = w := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hs := opL_single (Equiv.swap a b * w) hasc
    rw [hback] at hs
    have ihw := ih (Equiv.swap a b * w) (by rw [hinv]; omega)
    calc P (Pi.single w 1) = (P * opL a b) (Pi.single (Equiv.swap a b * w) 1) := by
          rw [Module.End.mul_apply, hs]
      _ = (opL a b * P) (Pi.single (Equiv.swap a b * w) 1) := by rw [hP a b hab]
      _ = (opL a b * Q) (Pi.single (Equiv.swap a b * w) 1) := by
          rw [Module.End.mul_apply, Module.End.mul_apply, ihw]
      _ = (Q * opL a b) (Pi.single (Equiv.swap a b * w) 1) := by rw [hQ a b hab]
      _ = Q (Pi.single w 1) := by rw [Module.End.mul_apply, hs]

theorem cyc {n : ℕ} (P Q : Module.End ℤ[X] (Perm n → ℤ[X]))
    (hP : ∀ a b : Fin n, b.val = a.val + 1 → opL a b * P = P * opL a b)
    (hQ : ∀ a b : Fin n, b.val = a.val + 1 → opL a b * Q = Q * opL a b)
    (h1 : P (Pi.single 1 1) = Q (Pi.single 1 1)) : P = Q := by
  apply LinearMap.pi_ext
  intro w x
  have hx : (Pi.single w x : Perm n → ℤ[X]) = x • Pi.single w 1 := by
    funext u
    by_cases hu : u = w
    · rw [hu]
      simp
    · simp [Pi.single_eq_of_ne hu]
  rw [hx, map_smul, map_smul, cyc_aux P Q hP hQ h1 _ w rfl]

abbrev Tgood {n : ℕ} (v : Perm n) (P : Module.End ℤ[X] (Perm n → ℤ[X])) : Prop :=
  (∀ a b : Fin n, b.val = a.val + 1 → opL a b * P = P * opL a b) ∧
    P (Pi.single 1 1) = Pi.single v 1

theorem exists_T_aux {n : ℕ} : ∀ (m : ℕ) (v : Perm n), inversionCount v = m →
    ∃ P, Tgood v P := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have h1 : v = 1 := eq_one_of_len_zero v hv
    refine ⟨1, fun a b _ => by rw [mul_one, one_mul], ?_⟩
    rw [h1]
    rfl
  | succ m ih =>
    intro v hv
    have hne : v ≠ 1 := by
      intro e
      rw [e, len_one] at hv
      omega
    obtain ⟨i, j, hadj, hd⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent v hne
    have hl := len_desc v i j hadj hd
    obtain ⟨P, hP1, hP2⟩ := ih (v * Equiv.swap i j) (by omega)
    refine ⟨opM i j * P, fun a b hab => ?_, ?_⟩
    · rw [← mul_assoc, opL_opM_comm hab hadj, mul_assoc, hP1 a b hab, mul_assoc]
    · rw [Module.End.mul_apply, hP2, opM_single _ (asc_swap v hd), swap_cancel]

theorem exists_T {n : ℕ} (v : Perm n) : ∃ P, Tgood v P := exists_T_aux _ v rfl

noncomputable def Top {n : ℕ} (v : Perm n) : Module.End ℤ[X] (Perm n → ℤ[X]) :=
  Classical.choose (exists_T v)

theorem Top_spec {n : ℕ} (v : Perm n) : Tgood v (Top v) := Classical.choose_spec (exists_T v)

theorem Top_unique {n : ℕ} {v : Perm n} {P : Module.End ℤ[X] (Perm n → ℤ[X])}
    (h : Tgood v P) : P = Top v :=
  cyc P (Top v) h.1 (Top_spec v).1 (by rw [h.2, (Top_spec v).2])

theorem Top_one {n : ℕ} : Top (1 : Perm n) = 1 :=
  (Top_unique ⟨fun a b _ => by rw [mul_one, one_mul], rfl⟩).symm

theorem Top_left {n : ℕ} (w : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1)
    (hw : w⁻¹ i < w⁻¹ j) : Top (Equiv.swap i j * w) = Top w * opM i j := by
  symm
  apply Top_unique
  refine ⟨fun a b hab => ?_, ?_⟩
  · rw [← mul_assoc, (Top_spec w).1 a b hab, mul_assoc, opL_opM_comm hab hadj, mul_assoc]
  · have h1 : opM i j (Pi.single (1 : Perm n) 1) = Pi.single (Equiv.swap i j) 1 := by
      have h := opM_single (i := i) (j := j) (1 : Perm n) (by simpa using adj_lt hadj)
      rwa [one_mul] at h
    have h2 : opL i j (Pi.single (1 : Perm n) 1) = Pi.single (Equiv.swap i j) 1 := by
      have h := opL_single (a := i) (b := j) (1 : Perm n) (by simpa using adj_lt hadj)
      rwa [mul_one] at h
    calc (Top w * opM i j) (Pi.single 1 1) = Top w (opL i j (Pi.single 1 1)) := by
          rw [Module.End.mul_apply, h1, h2]
      _ = (Top w * opL i j) (Pi.single 1 1) := rfl
      _ = (opL i j * Top w) (Pi.single 1 1) := by rw [(Top_spec w).1 i j hadj]
      _ = opL i j (Pi.single w 1) := by rw [Module.End.mul_apply, (Top_spec w).2]
      _ = Pi.single (Equiv.swap i j * w) 1 := opL_single w hw

noncomputable def opN {n : ℕ} (i j : Fin n) : Module.End ℤ[X] (Perm n → ℤ[X]) :=
  opM i j - (X - 1 : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X]))

theorem opN_apply {n : ℕ} (i j : Fin n) (f : Perm n → ℤ[X]) (u : Perm n) :
    opN i j f u = if u j < u i then f (u * Equiv.swap i j)
      else X * f (u * Equiv.swap i j) - (X - 1) * f u := by
  simp only [opN, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, opM_apply]
  split_ifs <;> ring

theorem opN_opM {n : ℕ} {i j : Fin n} (hadj : j.val = i.val + 1) :
    opN i j * opM i j = (X : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X])) := by
  rw [opN, sub_mul, smul_mul_assoc, one_mul, opM_sq hadj]
  exact add_sub_cancel_left _ _

theorem opM_opN {n : ℕ} {i j : Fin n} (hadj : j.val = i.val + 1) :
    opM i j * opN i j = (X : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X])) := by
  rw [opN, mul_sub, mul_smul_comm, mul_one, opM_sq hadj]
  exact add_sub_cancel_left _ _

abbrev Ugood {n : ℕ} (v : Perm n) (U : Module.End ℤ[X] (Perm n → ℤ[X])) : Prop :=
  U * Top v⁻¹ = (X ^ inversionCount v : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X])) ∧
    Top v⁻¹ * U = (X ^ inversionCount v : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X]))

theorem Ugood_step {n : ℕ} (v : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1)
    (hv : v i < v j) {U : Module.End ℤ[X] (Perm n → ℤ[X])} (hU : Ugood v U) :
    Ugood (v * Equiv.swap i j) (opN i j * U) := by
  have hT : Top (v * Equiv.swap i j)⁻¹ = Top v⁻¹ * opM i j := by
    rw [mul_inv_rev, Equiv.swap_inv]
    exact Top_left v⁻¹ hadj (by simpa using hv)
  have hl := len_asc v i j hadj hv
  constructor
  · rw [hT, hl]
    calc opN i j * U * (Top v⁻¹ * opM i j) = opN i j * (U * Top v⁻¹) * opM i j := by
          simp only [mul_assoc]
      _ = (X ^ (inversionCount v + 1) : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X])) := by
          rw [hU.1, mul_smul_comm, mul_one, smul_mul_assoc, opN_opM hadj, smul_smul, pow_succ]
  · rw [hT, hl]
    calc Top v⁻¹ * opM i j * (opN i j * U) = Top v⁻¹ * (opM i j * opN i j) * U := by
          simp only [mul_assoc]
      _ = (X ^ (inversionCount v + 1) : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X])) := by
          rw [opM_opN hadj, mul_smul_comm, mul_one, smul_mul_assoc, hU.2, smul_smul, pow_succ']

theorem smul_cancel {n : ℕ} (k : ℕ) {P Q : Module.End ℤ[X] (Perm n → ℤ[X])}
    (h : (X ^ k : ℤ[X]) • P = (X ^ k : ℤ[X]) • Q) : P = Q := by
  apply LinearMap.ext
  intro f
  funext u
  have h1 := congrArg (fun T : Module.End ℤ[X] (Perm n → ℤ[X]) => T f u) h
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1
  exact mul_left_cancel₀ (pow_ne_zero k X_ne_zero) h1

theorem Ugood_unique {n : ℕ} {v : Perm n} {U U' : Module.End ℤ[X] (Perm n → ℤ[X])}
    (h : Ugood v U) (h' : Ugood v U') : U = U' := by
  apply smul_cancel (inversionCount v)
  calc (X ^ inversionCount v : ℤ[X]) • U
      = U * ((X ^ inversionCount v : ℤ[X]) • (1 : Module.End ℤ[X] (Perm n → ℤ[X]))) := by
        rw [mul_smul_comm, mul_one]
    _ = U * (Top v⁻¹ * U') := by rw [h'.2]
    _ = (U * Top v⁻¹) * U' := by rw [mul_assoc]
    _ = (X ^ inversionCount v : ℤ[X]) • U' := by rw [h.1, smul_mul_assoc, one_mul]

theorem Ugood_one {n : ℕ} : Ugood (1 : Perm n) 1 := by
  constructor <;> rw [inv_one, Top_one, len_one, pow_zero, one_smul, mul_one]

theorem exists_U_aux {n : ℕ} : ∀ (m : ℕ) (v : Perm n), inversionCount v = m →
    ∃ U, Ugood v U := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have h1 : v = 1 := eq_one_of_len_zero v hv
    rw [h1]
    exact ⟨1, Ugood_one⟩
  | succ m ih =>
    intro v hv
    have hne : v ≠ 1 := by
      intro e
      rw [e, len_one] at hv
      omega
    obtain ⟨i, j, hadj, hd⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent v hne
    have hl := len_desc v i j hadj hd
    obtain ⟨U, hU⟩ := ih (v * Equiv.swap i j) (by omega)
    have h := Ugood_step (v * Equiv.swap i j) hadj (asc_swap v hd) hU
    rw [swap_cancel] at h
    exact ⟨_, h⟩

theorem exists_U {n : ℕ} (v : Perm n) : ∃ U, Ugood v U := exists_U_aux _ v rfl

noncomputable def Uop {n : ℕ} (v : Perm n) : Module.End ℤ[X] (Perm n → ℤ[X]) :=
  Classical.choose (exists_U v)

theorem Uop_spec {n : ℕ} (v : Perm n) : Ugood v (Uop v) := Classical.choose_spec (exists_U v)

theorem Uop_one {n : ℕ} : Uop (1 : Perm n) = 1 := Ugood_unique (Uop_spec 1) Ugood_one

theorem Uop_step {n : ℕ} (v : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1)
    (hv : v i < v j) : Uop (v * Equiv.swap i j) = opN i j * Uop v :=
  Ugood_unique (Uop_spec _) (Ugood_step v hadj hv (Uop_spec v))

/-! ### The R-polynomials -/

noncomputable def nvec {n : ℕ} (v : Perm n) : Perm n → ℤ[X] := Uop v (Pi.single 1 1)

theorem nvec_one {n : ℕ} : nvec (1 : Perm n) = Pi.single 1 1 := by
  unfold nvec
  rw [Uop_one, Module.End.one_apply]

theorem nvec_step {n : ℕ} (v : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1)
    (hv : v i < v j) : nvec (v * Equiv.swap i j) = opN i j (nvec v) := by
  unfold nvec
  rw [Uop_step v hadj hv, Module.End.mul_apply]

noncomputable def Rp {n : ℕ} : PolynomialFamily n :=
  fun u v => (-1) ^ (inversionCount u + inversionCount v) * nvec v u

theorem Rp_step {n : ℕ} (u v : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1)
    (hv : v i < v j) :
    Rp u (v * Equiv.swap i j) = if u j < u i then Rp (u * Equiv.swap i j) v
      else X * Rp (u * Equiv.swap i j) v + (X - 1) * Rp u v := by
  unfold Rp
  rw [nvec_step v hadj hv, opN_apply, len_asc v i j hadj hv]
  by_cases hu : u j < u i
  · rw [if_pos hu, if_pos hu]
    have h := len_desc u i j hadj hu
    rw [← h]
    ring
  · have hu' := asc_of_not_desc u hadj hu
    rw [if_neg hu, if_neg hu, len_asc u i j hadj hu']
    ring

theorem Rp_rec {n : ℕ} (u v : Perm n) (i j : Fin n) (hadj : j.val = i.val + 1)
    (h : inversionCount (v * Equiv.swap i j) < inversionCount v) :
    Rp u v = if inversionCount (u * Equiv.swap i j) < inversionCount u
      then Rp (u * Equiv.swap i j) (v * Equiv.swap i j)
      else X * Rp (u * Equiv.swap i j) (v * Equiv.swap i j)
        + (X - 1) * Rp u (v * Equiv.swap i j) := by
  have hd := (desc_iff v i j hadj).mp h
  have h1 := Rp_step u (v * Equiv.swap i j) hadj (asc_swap v hd)
  rw [swap_cancel] at h1
  rw [h1]
  exact if_congr (desc_iff u i j hadj).symm rfl rfl

theorem Rp_supp_aux {n : ℕ} : ∀ (m : ℕ) (u v : Perm n), inversionCount v = m →
    ¬ BruhatLE u v → Rp u v = 0 := by
  intro m
  induction m with
  | zero =>
    intro u v hv hnot
    have h1 : v = 1 := eq_one_of_len_zero v hv
    have hu : u ≠ 1 := by
      intro e
      apply hnot
      rw [e, h1]
      exact dom_refl 1
    rw [h1]
    unfold Rp
    rw [nvec_one, Pi.single_eq_of_ne hu, mul_zero]
  | succ m ih =>
    intro u v hv hnot
    have hne : v ≠ 1 := by
      intro e
      rw [e, len_one] at hv
      omega
    obtain ⟨i, j, hadj, hd⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent v hne
    have hl := len_desc v i j hadj hd
    have hasc := asc_swap v hd
    have h1 := Rp_step u (v * Equiv.swap i j) hadj hasc
    rw [swap_cancel] at h1
    rw [h1]
    have hvv : BruhatLE (v * Equiv.swap i j) v := by
      have h := dom_Z0 (v * Equiv.swap i j) hadj hasc
      rwa [swap_cancel] at h
    by_cases hu : u j < u i
    · rw [if_pos hu]
      apply ih _ _ (by omega)
      intro hle
      apply hnot
      have h := dom_Z1 hadj hle (asc_swap u hu) hasc
      rwa [swap_cancel, swap_cancel] at h
    · have hu' := asc_of_not_desc u hadj hu
      rw [if_neg hu]
      have e1 : Rp (u * Equiv.swap i j) (v * Equiv.swap i j) = 0 := by
        apply ih _ _ (by omega)
        intro hle
        exact hnot (dom_trans (dom_trans (dom_Z0 u hadj hu') hle) hvv)
      have e2 : Rp u (v * Equiv.swap i j) = 0 := by
        apply ih _ _ (by omega)
        intro hle
        exact hnot (dom_trans hle hvv)
      rw [e1, e2]
      ring

theorem Rp_supp {n : ℕ} (u v : Perm n) (h : ¬ BruhatLE u v) : Rp u v = 0 :=
  Rp_supp_aux _ u v rfl h

theorem Rp_diag_aux {n : ℕ} : ∀ (m : ℕ) (u : Perm n), inversionCount u = m → Rp u u = 1 := by
  intro m
  induction m with
  | zero =>
    intro u hu
    have h1 : u = 1 := eq_one_of_len_zero u hu
    rw [h1]
    unfold Rp
    rw [nvec_one, Pi.single_eq_same, len_one]
    simp
  | succ m ih =>
    intro u hu
    have hne : u ≠ 1 := by
      intro e
      rw [e, len_one] at hu
      omega
    obtain ⟨i, j, hadj, hd⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent u hne
    have hl := len_desc u i j hadj hd
    have h1 := Rp_step u (u * Equiv.swap i j) hadj (asc_swap u hd)
    rw [swap_cancel, if_pos hd] at h1
    rw [h1]
    exact ih _ (by omega)

theorem Rp_diag {n : ℕ} (u : Perm n) : Rp u u = 1 := Rp_diag_aux _ u rfl

theorem Rp_isR {n : ℕ} : RPolynomials (Rp (n := n)) :=
  ⟨Rp_diag, Rp_supp, fun u v i j hadj h => Rp_rec u v i j hadj h⟩

/-! ### Degree and reflection symmetry of R -/

theorem refl2X : reflect 2 (X : ℤ[X]) = X := by
  have h := reflect_monomial (R := ℤ) 2 1
  rw [pow_one, revAt_le (by norm_num : 1 ≤ 2)] at h
  simpa using h

theorem refl1_one : reflect 1 (1 : ℤ[X]) = X := by
  simp

theorem refl0_one : reflect 0 (1 : ℤ[X]) = 1 := by
  simp

theorem natDegree_Xm1 : (X - 1 : ℤ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))

theorem refl_X_mul (d : ℕ) (a : ℤ[X]) (h : a.natDegree + 2 ≤ d) :
    reflect d (X * a) = X * reflect (d - 2) a := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 + k := ⟨d - 2, by omega⟩
  rw [reflect_mul X a (le_trans natDegree_X_le (by norm_num : 1 ≤ 2))
    (by omega : a.natDegree ≤ k), refl2X, Nat.add_sub_cancel_left]

theorem refl_Xm1_mul (d : ℕ) (b : ℤ[X]) (h : b.natDegree + 1 ≤ d) :
    reflect d ((X - 1) * b) = (1 - X) * reflect (d - 1) b := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 1 + k := ⟨d - 1, by omega⟩
  rw [reflect_mul (X - 1) b natDegree_Xm1 (by omega : b.natDegree ≤ k), reflect_sub,
    reflect_one_X, refl1_one, Nat.add_sub_cancel_left]

theorem Rp_refl_aux {n : ℕ} : ∀ (m : ℕ) (u v : Perm n) (d : ℕ), inversionCount v = m →
    BruhatLE u v → inversionCount u + d = inversionCount v →
    (Rp u v).natDegree ≤ d ∧ reflect d (Rp u v) = (-1) ^ d * Rp u v := by
  intro m
  induction m with
  | zero =>
    intro u v d hv huv hlen
    have hv1 : v = 1 := eq_one_of_len_zero v hv
    rw [hv1] at huv
    have hu1 : u = 1 := (OMA.R_arxiv_2605_20131_R1.bruhatBelowOne u).mp huv
    have hd0 : d = 0 := by omega
    rw [hu1, hv1, hd0, Rp_diag, refl0_one]
    exact ⟨by simp, by simp⟩
  | succ m ih =>
    intro u v d hv huv hlen
    have hne : v ≠ 1 := by
      intro e
      rw [e, len_one] at hv
      omega
    obtain ⟨i, j, hadj, hdv⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent v hne
    have hl := len_desc v i j hadj hdv
    have hasc := asc_swap v hdv
    have h1 := Rp_step u (v * Equiv.swap i j) hadj hasc
    rw [swap_cancel] at h1
    by_cases hu : u j < u i
    · have hlu := len_desc u i j hadj hu
      rw [h1, if_pos hu]
      exact ih _ _ d (by omega) (dom_Z2 hadj huv hu hdv) (by omega)
    · have hu' := asc_of_not_desc u hadj hu
      have hlu := len_asc u i j hadj hu'
      have hle1 := dom_Z3 hadj huv hu' hdv
      have hl1 := dom_len_le hle1
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      obtain ⟨bd, br⟩ := ih u (v * Equiv.swap i j) k (by omega) hle1 (by omega)
      rw [h1, if_neg hu]
      by_cases hle2 : BruhatLE (u * Equiv.swap i j) (v * Equiv.swap i j)
      · have hl2 := dom_len_le hle2
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨ad, ar⟩ := ih (u * Equiv.swap i j) (v * Equiv.swap i j) k' (by omega) hle2
          (by omega)
        constructor
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · have h2 := natDegree_X_le (R := ℤ)
            exact natDegree_mul_le.trans (by omega)
          · have h2 := natDegree_Xm1
            exact natDegree_mul_le.trans (by omega)
        · rw [reflect_add, refl_X_mul _ _ (by omega), refl_Xm1_mul _ _ (by omega)]
          have e1 : k' + 1 + 1 - 2 = k' := by omega
          have e2 : k' + 1 + 1 - 1 = k' + 1 := by omega
          rw [e1, e2, ar, br]
          ring
      · have hA := Rp_supp _ _ hle2
        rw [hA, mul_zero, zero_add]
        constructor
        · have h2 := natDegree_Xm1
          exact natDegree_mul_le.trans (by omega)
        · rw [refl_Xm1_mul _ _ (by omega)]
          have e2 : k + 1 - 1 = k := by omega
          rw [e2, br]
          ring

theorem Rp_refl {n : ℕ} (u v : Perm n) (d : ℕ) (h : BruhatLE u v)
    (hlen : inversionCount u + d = inversionCount v) :
    (Rp u v).natDegree ≤ d ∧ reflect d (Rp u v) = (-1) ^ d * Rp u v :=
  Rp_refl_aux _ u v d rfl h hlen

/-! ### The inversion formula for R -/

theorem h_lemma {n : ℕ} (u z : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1) :
    (if z j < z i then -X * Rp u (z * Equiv.swap i j)
      else -Rp u (z * Equiv.swap i j) + (X - 1) * Rp u z) =
    (if u j < u i then -Rp (u * Equiv.swap i j) z + (X - 1) * Rp u z
      else -X * Rp (u * Equiv.swap i j) z) := by
  by_cases hz : z j < z i
  · rw [if_pos hz]
    have hza := asc_swap z hz
    have a1 := Rp_step u (z * Equiv.swap i j) hadj hza
    have a2 := Rp_step (u * Equiv.swap i j) (z * Equiv.swap i j) hadj hza
    rw [swap_cancel] at a1
    simp only [swap_cancel] at a2
    by_cases hu : u j < u i
    · have hu2 : ¬ (u * Equiv.swap i j) j < (u * Equiv.swap i j) i :=
        not_lt.mpr (le_of_lt (asc_swap u hu))
      rw [if_pos hu] at a1
      rw [if_neg hu2] at a2
      rw [if_pos hu, a2, a1]
      ring
    · have hu' := asc_of_not_desc u hadj hu
      have hu2 : (u * Equiv.swap i j) j < (u * Equiv.swap i j) i := by
        simpa [Equiv.Perm.mul_apply] using hu'
      rw [if_pos hu2] at a2
      rw [if_neg hu, a2]
  · have hz' := asc_of_not_desc z hadj hz
    rw [if_neg hz, Rp_step u z hadj hz']
    split_ifs <;> ring

noncomputable def Gs {n : ℕ} (u v : Perm n) : ℤ[X] :=
  ∑ z : Perm n, (-1) ^ (inversionCount u + inversionCount z) * Rp u z * Rp z v

theorem Gs_step {n : ℕ} (u v : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1)
    (hv : v i < v j) :
    Gs u (v * Equiv.swap i j) = if u j < u i then Gs (u * Equiv.swap i j) v + (X - 1) * Gs u v
      else X * Gs (u * Equiv.swap i j) v := by
  have key : ∀ z : Perm n,
      (-1) ^ (inversionCount u + inversionCount (z * Equiv.swap i j)) * Rp u (z * Equiv.swap i j)
          * (if (z * Equiv.swap i j) j < (z * Equiv.swap i j) i then 1 else X) * Rp z v
        + (-1) ^ (inversionCount u + inversionCount z) * Rp u z
          * (if z j < z i then 0 else X - 1) * Rp z v
      = (-1) ^ (inversionCount u + inversionCount z) * Rp z v *
          (if u j < u i then -Rp (u * Equiv.swap i j) z + (X - 1) * Rp u z
            else -X * Rp (u * Equiv.swap i j) z) := by
    intro z
    rw [← h_lemma u z hadj]
    by_cases hz : z j < z i
    · have hz2 : ¬ (z * Equiv.swap i j) j < (z * Equiv.swap i j) i :=
        not_lt.mpr (le_of_lt (asc_swap z hz))
      rw [if_neg hz2, if_pos hz, if_pos hz, ← len_desc z i j hadj hz]
      ring
    · have hz' := asc_of_not_desc z hadj hz
      have hz2 : (z * Equiv.swap i j) j < (z * Equiv.swap i j) i := by
        simpa [Equiv.Perm.mul_apply] using hz'
      rw [if_pos hz2, if_neg hz, if_neg hz, len_asc z i j hadj hz']
      ring
  have e1 : ∀ z : Perm n,
      (-1) ^ (inversionCount u + inversionCount z) * Rp u z * Rp z (v * Equiv.swap i j) =
      (-1) ^ (inversionCount u + inversionCount z) * Rp u z
          * (if z j < z i then 1 else X) * Rp (z * Equiv.swap i j) v
        + (-1) ^ (inversionCount u + inversionCount z) * Rp u z
          * (if z j < z i then 0 else X - 1) * Rp z v := by
    intro z
    rw [Rp_step z v hadj hv]
    split_ifs <;> ring
  have e2 : ∑ z : Perm n, (-1) ^ (inversionCount u + inversionCount z) * Rp u z
          * (if z j < z i then 1 else X) * Rp (z * Equiv.swap i j) v
      = ∑ z : Perm n, (-1) ^ (inversionCount u + inversionCount (z * Equiv.swap i j))
          * Rp u (z * Equiv.swap i j)
          * (if (z * Equiv.swap i j) j < (z * Equiv.swap i j) i then 1 else X) * Rp z v := by
    refine Eq.trans (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))
      (fun z : Perm n => (-1) ^ (inversionCount u + inversionCount z) * Rp u z
          * (if z j < z i then 1 else X) * Rp (z * Equiv.swap i j) v)).symm ?_
    apply Finset.sum_congr rfl
    intro z _
    show (-1) ^ (inversionCount u + inversionCount (z * Equiv.swap i j))
          * Rp u (z * Equiv.swap i j)
          * (if (z * Equiv.swap i j) j < (z * Equiv.swap i j) i then 1 else X)
          * Rp (z * Equiv.swap i j * Equiv.swap i j) v = _
    rw [swap_cancel]
  unfold Gs
  rw [Finset.sum_congr rfl (fun z _ => e1 z), Finset.sum_add_distrib, e2,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun z _ => key z)]
  by_cases hu : u j < u i
  · rw [if_pos hu]
    simp only [hu, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [← len_desc u i j hadj hu]
    ring
  · have hu' := asc_of_not_desc u hadj hu
    rw [if_neg hu]
    simp only [hu, ↓reduceIte]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [len_asc u i j hadj hu']
    ring

theorem Gs_eq_aux {n : ℕ} : ∀ (m : ℕ) (u v : Perm n), inversionCount v = m →
    Gs u v = if u = v then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro u v hv
    have h1 : v = 1 := eq_one_of_len_zero v hv
    rw [h1]
    unfold Gs
    rw [Finset.sum_eq_single (1 : Perm n)]
    · by_cases hu : u = 1
      · rw [if_pos hu, hu, Rp_diag, len_one]
        simp
      · have h0 : Rp u 1 = 0 :=
          Rp_supp u 1 (fun h => hu ((OMA.R_arxiv_2605_20131_R1.bruhatBelowOne u).mp h))
        rw [if_neg hu, h0]
        ring
    · intro z _ hz
      have h0 : Rp z 1 = 0 :=
        Rp_supp z 1 (fun h => hz ((OMA.R_arxiv_2605_20131_R1.bruhatBelowOne z).mp h))
      rw [h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    intro u v hv
    have hne : v ≠ 1 := by
      intro e
      rw [e, len_one] at hv
      omega
    obtain ⟨i, j, hadj, hdv⟩ := OMA.R_arxiv_2605_20131_R1.existsAdjacentDescent v hne
    have hl := len_desc v i j hadj hdv
    have hasc := asc_swap v hdv
    have h1 := Gs_step u (v * Equiv.swap i j) hadj hasc
    rw [swap_cancel] at h1
    have hlen : inversionCount (v * Equiv.swap i j) = m := by omega
    have hiff : u * Equiv.swap i j = v * Equiv.swap i j ↔ u = v := mul_left_inj _
    rw [h1]
    by_cases hu : u j < u i
    · have hne' : u ≠ v * Equiv.swap i j := by
        intro e
        rw [e] at hu
        exact lt_asymm hu hasc
      rw [if_pos hu, ih _ _ hlen, ih _ _ hlen, if_neg hne']
      by_cases huv : u = v
      · rw [if_pos (hiff.mpr huv), if_pos huv]
        ring
      · rw [if_neg (fun e => huv (hiff.mp e)), if_neg huv]
        ring
    · have huv : u ≠ v := by
        intro e
        rw [e] at hu
        exact hu hdv
      rw [if_neg hu, ih _ _ hlen, if_neg (fun e => huv (hiff.mp e)), if_neg huv]
      ring

theorem Gs_eq {n : ℕ} (u v : Perm n) : Gs u v = if u = v then 1 else 0 :=
  Gs_eq_aux _ u v rfl

/-! ### The Kazhdan-Lusztig polynomials -/

theorem coeff_reverseAt (d : ℕ) (f : ℤ[X]) (k : ℕ) :
    (reverseAt d f).coeff k = if k ≤ d then f.coeff (d - k) else 0 := by
  unfold reverseAt
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ d
  · rw [if_pos hk, Finset.sum_eq_single (d - k)]
    · rw [if_pos (show k = d - (d - k) by omega), mul_one]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [if_neg (show ¬ k = d - i by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (show ¬ k = d - i by omega), mul_zero]

theorem reverseAt_eq_reflect (d : ℕ) (f : ℤ[X]) (h : f.natDegree ≤ d) :
    reverseAt d f = reflect d f := by
  ext k
  rw [coeff_reverseAt, coeff_reflect]
  by_cases hk : k ≤ d
  · rw [if_pos hk, revAt_le hk]
  · rw [if_neg hk, revAt_eq_self_of_lt (show d < k by omega)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

noncomputable def lowerNeg (d : ℕ) (F : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range d, monomial i (if 2 * i < d then -(F.coeff i) else 0)

theorem coeff_lowerNeg (d : ℕ) (F : ℤ[X]) (k : ℕ) :
    (lowerNeg d F).coeff k = if 2 * k < d then -(F.coeff k) else 0 := by
  unfold lowerNeg
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : 2 * k < d
  · rw [if_pos (Finset.mem_range.mpr (show k < d by omega))]
  · rw [if_neg h]
    simp

theorem lowerNeg_spec (d : ℕ) (F : ℤ[X]) (hd : 0 < d) (hF : reflect d F = -F) :
    2 * (lowerNeg d F).natDegree < d ∧ reverseAt d (lowerNeg d F) = lowerNeg d F + F := by
  have hsym : ∀ k, k ≤ d → F.coeff (d - k) = -F.coeff k := by
    intro k hk
    have h := congrArg (fun p : ℤ[X] => p.coeff k) hF
    simp only [coeff_reflect, coeff_neg, revAt_le hk] at h
    exact h
  have hhigh : ∀ k, d < k → F.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun p : ℤ[X] => p.coeff k) hF
    simp only [coeff_reflect, coeff_neg, revAt_eq_self_of_lt hk] at h
    omega
  refine ⟨?_, ?_⟩
  · have h1 : (lowerNeg d F).natDegree ≤ (d - 1) / 2 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_lowerNeg, if_neg (show ¬ 2 * N < d by omega)]
    omega
  · ext k
    rw [coeff_reverseAt, coeff_add, coeff_lowerNeg, coeff_lowerNeg]
    by_cases hk : k ≤ d
    · rw [if_pos hk]
      have h1 := hsym k hk
      by_cases c1 : 2 * k < d
      · rw [if_neg (show ¬ 2 * (d - k) < d by omega), if_pos c1]
        ring
      · rw [if_neg c1]
        by_cases c2 : 2 * (d - k) < d
        · rw [if_pos c2, h1]
          ring
        · rw [if_neg c2]
          have e : d - k = k := by omega
          rw [e] at h1
          omega
    · rw [if_neg hk, if_neg (show ¬ 2 * k < d by omega), hhigh k (by omega)]
      ring

theorem refl_sum {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  ext k
  simp only [coeff_reflect, finsetSum_coeff]

theorem sign_eq {a b : ℕ} (h : a ≤ b) : (-1 : ℤ[X]) ^ (b - a) = (-1) ^ (a + b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (-1 : ℤ[X]) ^ (a + a) = 1 := Even.neg_one_pow ⟨a, rfl⟩
  rw [Nat.add_sub_cancel_left, ← add_assoc, pow_add, e, one_mul]

noncomputable def Fsum {n : ℕ} (K : PolynomialFamily n) (u v : Perm n) : ℤ[X] :=
  ∑ z : Perm n, if z = u then 0 else Rp u z * K z v

theorem sum_split {n : ℕ} (K : PolynomialFamily n) (u v : Perm n) :
    (∑ z : Perm n, Rp u z * K z v) = K u v + Fsum K u v := by
  unfold Fsum
  have h : ∀ z : Perm n, Rp u z * K z v =
      (if z = u then Rp u z * K z v else 0) + (if z = u then 0 else Rp u z * K z v) := by
    intro z
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun z _ => h z), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Rp_diag]

theorem Ssum_zero {n : ℕ} {K : PolynomialFamily n}
    (hK : ∀ u v : Perm n, ¬ BruhatLE u v → K u v = 0) {z v : Perm n} (h : ¬ BruhatLE z v) :
    (∑ w : Perm n, Rp z w * K w v) = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  by_cases h1 : BruhatLE z w
  · rw [hK w v (fun h2 => h (dom_trans h1 h2)), mul_zero]
  · rw [Rp_supp z w h1, zero_mul]

theorem Ssum_diag {n : ℕ} {K : PolynomialFamily n} (hK1 : ∀ u : Perm n, K u u = 1)
    (hK : ∀ u v : Perm n, ¬ BruhatLE u v → K u v = 0) (v : Perm n) :
    (∑ w : Perm n, Rp v w * K w v) = 1 := by
  rw [Finset.sum_eq_single v]
  · rw [Rp_diag, hK1, mul_one]
  · intro w _ hw
    by_cases h1 : BruhatLE v w
    · by_cases h2 : BruhatLE w v
      · have a := dom_len_lt h1 (Ne.symm hw)
        have b := dom_len_lt h2 hw
        omega
      · rw [hK w v h2, mul_zero]
    · rw [Rp_supp v w h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

abbrev KLupto {n : ℕ} (m : ℕ) (K : PolynomialFamily n) : Prop :=
  (∀ u : Perm n, K u u = 1) ∧ (∀ u v : Perm n, ¬ BruhatLE u v → K u v = 0) ∧
  ∀ u v : Perm n, BruhatLE u v → u ≠ v → inversionCount v - inversionCount u ≤ m →
    2 * (K u v).natDegree < inversionCount v - inversionCount u ∧
    reverseAt (inversionCount v - inversionCount u) (K u v) = ∑ z : Perm n, Rp u z * K z v

theorem F_antisym {n : ℕ} {m : ℕ} {K : PolynomialFamily n} (hK : KLupto m K) (u v : Perm n)
    (hd : inversionCount v - inversionCount u = m + 1) :
    reflect (m + 1) (Fsum K u v) = -Fsum K u v := by
  obtain ⟨hK1, hK2, hK3⟩ := hK
  have star : ∀ z : Perm n, inversionCount u < inversionCount z → BruhatLE z v →
      (K z v).natDegree ≤ inversionCount v - inversionCount z ∧
      reflect (inversionCount v - inversionCount z) (K z v) = ∑ w : Perm n, Rp z w * K w v := by
    intro z hz hzv
    by_cases hzeq : z = v
    · rw [hzeq, hK1 v, Nat.sub_self, refl0_one, Ssum_diag hK1 hK2 v]
      exact ⟨by simp, rfl⟩
    · have hlt := dom_len_lt hzv hzeq
      obtain ⟨h1, h2⟩ := hK3 z v hzv hzeq (by omega)
      have hdeg : (K z v).natDegree ≤ inversionCount v - inversionCount z := by omega
      exact ⟨hdeg, by rw [← reverseAt_eq_reflect _ _ hdeg, h2]⟩
  have tw : ∀ z : Perm n, z ≠ u → reflect (m + 1) (Rp u z * K z v) =
      (-1) ^ (inversionCount u + inversionCount z) * Rp u z
        * (∑ w : Perm n, Rp z w * K w v) := by
    intro z hz
    by_cases h1 : BruhatLE u z
    · have hlt := dom_len_lt h1 (Ne.symm hz)
      by_cases h2 : BruhatLE z v
      · have hle := dom_len_le h2
        obtain ⟨kd, kr⟩ := star z hlt h2
        obtain ⟨rd, rr⟩ := Rp_refl u z (inversionCount z - inversionCount u) h1 (by omega)
        have e : inversionCount z - inversionCount u + (inversionCount v - inversionCount z)
            = m + 1 := by omega
        have h := reflect_mul (Rp u z) (K z v) rd kd
        rw [e] at h
        rw [h, rr, kr, sign_eq (le_of_lt hlt)]
      · rw [hK2 z v h2, mul_zero, reflect_zero, Ssum_zero hK2 h2, mul_zero]
    · rw [Rp_supp u z h1, zero_mul, reflect_zero, mul_zero, zero_mul]
  have hrefl : reflect (m + 1) (Fsum K u v) =
      ∑ z : Perm n, ((-1) ^ (inversionCount u + inversionCount z) * Rp u z
          * (∑ w : Perm n, Rp z w * K w v)
        - (if z = u then (∑ w : Perm n, Rp u w * K w v) else 0)) := by
    unfold Fsum
    rw [refl_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z = u
    · have e : (-1 : ℤ[X]) ^ (inversionCount u + inversionCount u) = 1 :=
        Even.neg_one_pow ⟨_, rfl⟩
      rw [if_pos hz, if_pos hz, reflect_zero, hz, e, Rp_diag]
      ring
    · rw [if_neg hz, if_neg hz, tw z hz, sub_zero]
  have hG : (∑ z : Perm n, (-1) ^ (inversionCount u + inversionCount z) * Rp u z
      * (∑ w : Perm n, Rp z w * K w v)) = K u v := by
    calc (∑ z : Perm n, (-1) ^ (inversionCount u + inversionCount z) * Rp u z
          * (∑ w : Perm n, Rp z w * K w v))
        = ∑ z : Perm n, ∑ w : Perm n,
            (-1) ^ (inversionCount u + inversionCount z) * Rp u z * Rp z w * K w v := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          ring
      _ = ∑ w : Perm n, ∑ z : Perm n,
            (-1) ^ (inversionCount u + inversionCount z) * Rp u z * Rp z w * K w v :=
          Finset.sum_comm
      _ = ∑ w : Perm n, Gs u w * K w v := by
          apply Finset.sum_congr rfl
          intro w _
          unfold Gs
          rw [Finset.sum_mul]
      _ = ∑ w : Perm n, (if u = w then K w v else 0) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [Gs_eq]
          split_ifs <;> ring
      _ = K u v := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrefl, Finset.sum_sub_distrib, hG]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_split K u v]
  ring

open Classical in
noncomputable def Knext {n : ℕ} (m : ℕ) (K : PolynomialFamily n) : PolynomialFamily n :=
  fun u v => if BruhatLE u v ∧ u ≠ v ∧ inversionCount v - inversionCount u = m + 1
    then lowerNeg (m + 1) (Fsum K u v) else K u v

theorem Knext_neg {n : ℕ} {m : ℕ} (K : PolynomialFamily n) (u v : Perm n)
    (h : ¬ (BruhatLE u v ∧ u ≠ v ∧ inversionCount v - inversionCount u = m + 1)) :
    Knext m K u v = K u v := by
  unfold Knext
  split_ifs
  rfl

theorem Knext_pos {n : ℕ} {m : ℕ} (K : PolynomialFamily n) (u v : Perm n)
    (h : BruhatLE u v ∧ u ≠ v ∧ inversionCount v - inversionCount u = m + 1) :
    Knext m K u v = lowerNeg (m + 1) (Fsum K u v) := by
  unfold Knext
  split_ifs
  rfl

theorem Fsum_next {n : ℕ} {m : ℕ} (K : PolynomialFamily n) (u v : Perm n)
    (h : inversionCount v - inversionCount u ≤ m + 1) :
    Fsum (Knext m K) u v = Fsum K u v := by
  unfold Fsum
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z = u
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz]
    by_cases h1 : BruhatLE u z
    · have hlt := dom_len_lt h1 (Ne.symm hz)
      rw [Knext_neg K z v (fun hc => by
        have h3 := hc.2.2
        omega)]
    · rw [Rp_supp u z h1, zero_mul, zero_mul]

theorem KL_step {n : ℕ} {m : ℕ} {K : PolynomialFamily n} (hK : KLupto m K) :
    KLupto (m + 1) (Knext m K) := by
  refine ⟨fun u => ?_, fun u v hnot => ?_, fun u v huv hne hle => ?_⟩
  · rw [Knext_neg K u u (fun hc => hc.2.1 rfl)]
    exact hK.1 u
  · rw [Knext_neg K u v (fun hc => hnot hc.1)]
    exact hK.2.1 u v hnot
  · rw [sum_split (Knext m K) u v, Fsum_next K u v hle]
    by_cases hd : inversionCount v - inversionCount u = m + 1
    · rw [Knext_pos K u v ⟨huv, hne, hd⟩, hd]
      exact lowerNeg_spec (m + 1) _ (Nat.succ_pos m) (F_antisym hK u v hd)
    · rw [Knext_neg K u v (fun hc => hd hc.2.2)]
      have h := hK.2.2 u v huv hne (by omega)
      rw [sum_split K u v] at h
      exact h

theorem KL_zero {n : ℕ} : KLupto 0 (fun u v : Perm n => if u = v then (1 : ℤ[X]) else 0) := by
  refine ⟨fun u => if_pos rfl, fun u v hnot => if_neg (fun e => hnot ?_),
    fun u v huv hne hle => ?_⟩
  · rw [e]
    exact dom_refl v
  · exfalso
    have h := dom_len_lt huv hne
    omega

theorem exists_KL {n : ℕ} : ∀ m : ℕ, ∃ K : PolynomialFamily n, KLupto m K := by
  intro m
  induction m with
  | zero => exact ⟨_, KL_zero⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨_, KL_step hK⟩

theorem main_exists (n : ℕ) :
    ∃ R K : PolynomialFamily n, RPolynomials R ∧ KLPolynomials R K := by
  obtain ⟨K, hK⟩ := exists_KL (n := n) (Finset.univ.sup (fun w : Perm n => inversionCount w))
  refine ⟨Rp, K, Rp_isR, ?_⟩
  unfold KLPolynomials
  refine ⟨hK.1, hK.2.1, ?_⟩
  intro u v huv hne
  exact hK.2.2 u v huv hne (le_trans (Nat.sub_le _ _)
    (Finset.le_sup (f := fun w : Perm n => inversionCount w) (Finset.mem_univ v)))

end KLBuild

theorem OMA.solution : OMA.R_arxiv_2605_20131_R1.H1 :=
  fun n => KLBuild.main_exists n
