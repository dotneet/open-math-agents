import OMAReductions.R_oeis_a250362_R1
import Mathlib

/-
oeis-a250362.R1.H1: the generating function identity
  (1 - X)^5 * sum a(n) X^n = X (16 + X + 10 X^2 - 2 X^3 - 2 X^4 + X^5).

Proof.  An array w : Fin 4 -> Fin (n+1) is constant in the sense of the statement exactly
when w i = w 0 - i, so constant arrays are in bijection with Fin (n - 2) (send w to w 0 - 3).
Hence a n = (n+1)^4 - (n - 2) for n >= 1 (truncated subtraction) and a 0 = 0.
The coefficient of X^n on the left is the alternating fifth difference of a, which is
computed from the closed form: it vanishes for n >= 7 (a is a quartic polynomial from n = 2 on)
and the seven small cases are checked by hand.
-/

namespace A250362Sol

open OMA.S_oeis_a250362 PowerSeries

/-- Constant arrays are in bijection with `Fin (n - 2)`. -/
def constEquiv (n : ℕ) : { w : ArrayChoice n // constantArray w } ≃ Fin (n - 2) where
  toFun w := ⟨(w.1 0).val - 3, by
    have h3 : (w.1 3).val + 3 = (w.1 0).val := w.2 3
    have h0 := (w.1 0).isLt
    omega⟩
  invFun k := ⟨fun i => ⟨k.val + 3 - i.val, by
      have h1 := k.isLt
      have h2 := i.isLt
      omega⟩, by
    intro i
    have h1 := k.isLt
    have h2 := i.isLt
    show k.val + 3 - i.val + i.val = k.val + 3 - 0
    omega⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h : (w.1 i).val + i.val = (w.1 0).val := w.2 i
    have h3 : (w.1 3).val + 3 = (w.1 0).val := w.2 3
    show (w.1 0).val - 3 + 3 - i.val = (w.1 i).val
    omega
  right_inv k := by
    apply Fin.ext
    show k.val + 3 - 0 - 3 = k.val
    omega

theorem a_eq (n : ℕ) (hn : n ≠ 0) : a n = (n + 1) ^ 4 - (n - 2) := by
  classical
  have h1 : Fintype.card { w : ArrayChoice n // constantArray w } = n - 2 := by
    rw [Fintype.card_congr (constEquiv n), Fintype.card_fin]
  have h2 : Fintype.card (ArrayChoice n) = (n + 1) ^ 4 := by
    simp [ArrayChoice]
  unfold a
  rw [if_neg hn, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h1, h2]

theorem a_cast (n : ℕ) (hn : 2 ≤ n) : (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - ((n : ℤ) - 2) := by
  rw [a_eq n (by omega)]
  have h : n - 2 ≤ (n + 1) ^ 4 := by
    calc n - 2 ≤ n + 1 := by omega
      _ ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  rw [Nat.cast_sub h, Nat.cast_sub hn]
  push_cast
  ring

theorem av0 : a 0 = 0 := by simp [a]
theorem av1 : a 1 = 16 := by simpa using a_eq 1 (by norm_num)
theorem av2 : a 2 = 81 := by simpa using a_eq 2 (by norm_num)
theorem av3 : a 3 = 255 := by simpa using a_eq 3 (by norm_num)
theorem av4 : a 4 = 623 := by simpa using a_eq 4 (by norm_num)
theorem av5 : a 5 = 1293 := by simpa using a_eq 5 (by norm_num)
theorem av6 : a 6 = 2397 := by simpa using a_eq 6 (by norm_num)

theorem coeffL (f : ℕ → ℤ) (n : ℕ) :
    coeff n ((1 - X) ^ 5 * mk f) =
      f n - 5 * (if 1 ≤ n then f (n - 1) else 0) + 10 * (if 2 ≤ n then f (n - 2) else 0)
        - 10 * (if 3 ≤ n then f (n - 3) else 0) + 5 * (if 4 ≤ n then f (n - 4) else 0)
        - (if 5 ≤ n then f (n - 5) else 0) := by
  have hL : ((1 : ℤ⟦X⟧) - X) ^ 5 =
      1 - C (5 : ℤ) * X ^ 1 + C (10 : ℤ) * X ^ 2 - C (10 : ℤ) * X ^ 3 + C (5 : ℤ) * X ^ 4
        - X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [hL]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk]

theorem coeffR (n : ℕ) :
    coeff n ((X : ℤ⟦X⟧) * (16 + X + 10 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + X ^ 5)) =
      16 * (if n = 1 then 1 else 0) + (if n = 2 then 1 else 0) + 10 * (if n = 3 then 1 else 0)
        - 2 * (if n = 4 then 1 else 0) - 2 * (if n = 5 then 1 else 0)
        + (if n = 6 then 1 else 0) := by
  have hR : (X : ℤ⟦X⟧) * (16 + X + 10 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + X ^ 5) =
      C (16 : ℤ) * X ^ 1 + X ^ 2 + C (10 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 4 - C (2 : ℤ) * X ^ 5
        + X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hR]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]

end A250362Sol

theorem OMA.solution : OMA.R_oeis_a250362_R1.H1 := by
  unfold OMA.R_oeis_a250362_R1.H1
  ext n
  rw [A250362Sol.coeffL, A250362Sol.coeffR]
  by_cases h7 : 7 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
      show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
      show m + 7 - 5 = m + 2 by omega]
    rw [A250362Sol.a_cast (m + 7) (by omega), A250362Sol.a_cast (m + 6) (by omega),
      A250362Sol.a_cast (m + 5) (by omega), A250362Sol.a_cast (m + 4) (by omega),
      A250362Sol.a_cast (m + 3) (by omega), A250362Sol.a_cast (m + 2) (by omega)]
    push_cast
    ring
  · have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [A250362Sol.av0, A250362Sol.av1, A250362Sol.av2, A250362Sol.av3,
        A250362Sol.av4, A250362Sol.av5, A250362Sol.av6]
