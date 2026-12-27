import OMAReductions.R_oeis_a113191_R1_H2_R1_H2_R1

-- Step oeis-a113191.R1.H2.R1.H2.R1.H1
-- Credit: @dotneet
-- Source: https://oeis.org/A113191
-- For all 1 ≤ u,v ≤ 300, one of 5 and 3001 occurs in 5 F_u F_v
-- with multiplicity between 1 and 3. No bound on a or p is needed.

namespace FibThree
open Nat (fib)

private lemma bounded_multiplicity {q x k : ℕ} (hq : q.Prime) (h : ¬ q ^ k ∣ x) :
    x.factorization q < k := by
  have hx : x ≠ 0 := fun he => h (he ▸ dvd_zero _)
  exact lt_of_not_ge (fun e => h ((hq.pow_dvd_iff_le_factorization hx).mpr e))

private lemma power_multiplicity {q a p x : ℕ} (hq : q.Prime) (hx : x ≠ 0)
    (h : q ∣ x) (e : x = a ^ p) : p ≤ x.factorization q := by
  have hqa := hq.dvd_of_dvd_pow (e ▸ h : q ∣ a ^ p)
  apply (hq.pow_dvd_iff_le_factorization hx).mp
  rw [e]
  exact pow_dvd_pow_of_dvd hqa p

private lemma table {n : ℕ} (hn : 0 < n) (hn' : n ≤ 300) :
    (5 ^ 2 ∣ fib n → 3001 ∣ fib n) ∧ ¬ 3001 ^ 2 ∣ fib n := by
  have rows : ∀ i : Fin 300,
      (5 ^ 2 ∣ fib (i.val+1) → 3001 ∣ fib (i.val+1)) ∧
      ¬ 3001 ^ 2 ∣ fib (i.val+1) := by decide +kernel
  have row := rows ⟨n-1, by omega⟩
  simpa only [Nat.sub_add_cancel hn] using row

private lemma obstruction {x y a p : ℕ} (hx : (5 ^ 2 ∣ x → 3001 ∣ x) ∧ ¬ 3001 ^ 2 ∣ x)
    (hy : (5 ^ 2 ∣ y → 3001 ∣ y) ∧ ¬ 3001 ^ 2 ∣ y) (hp : 4 ≤ p) :
    5 * x * y ≠ a ^ p := by
  intro eq
  have nx : x ≠ 0 := fun e => hx.2 (e ▸ dvd_zero _)
  have ny : y ≠ 0 := fun e => hy.2 (e ▸ dvd_zero _)
  have obs : ∀ q : ℕ, q.Prime → q ∣ 5*x*y → ¬ q^2 ∣ 5 → ¬ q^2 ∣ x → ¬ q^2 ∣ y → False := by
    intro q hq hd h5 hxu hyv
    have lo := power_multiplicity hq (mul_ne_zero (mul_ne_zero (by decide) nx) ny) hd eq
    rw [Nat.factorization_mul (mul_ne_zero (by decide) nx) ny, Nat.factorization_mul
      (by decide) nx, Finsupp.add_apply, Finsupp.add_apply] at lo
    have f := bounded_multiplicity hq h5
    have g := bounded_multiplicity hq hxu
    have k := bounded_multiplicity hq hyv
    omega
  by_cases h : 5 ^ 2 ∣ x ∨ 5 ^ 2 ∣ y
  · apply obs 3001 (by norm_num) _ (by decide) hx.2 hy.2
    rcases h with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hx.1 h) 5) y
    · exact dvd_mul_of_dvd_right (hy.1 h) (5*x)
  · exact obs 5 (by decide) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide)
      (fun d => h (.inl d)) (fun d => h (.inr d))

theorem solve : OMA.R_oeis_a113191_R1_H2_R1_H2_R1.H1 := by
  intro u v a p hu hv hvu _ _ _ _ hp _
  exact obstruction (table (hv.trans_le hvu) hu) (table hv (hvu.trans hu)) (by omega)

end FibThree

theorem OMA.solution : OMA.R_oeis_a113191_R1_H2_R1_H2_R1.H1 := FibThree.solve
