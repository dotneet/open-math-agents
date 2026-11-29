import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
# Eliminate scales `s ∈ {26, 29, 31, 32}` by certified prime-chain collisions and split the remaining scales

In `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2`, we are asked to show
that for every `s ≥ 12` with `s ∉ {15, 19, 21}`, there is a bound `A` on `a` in any solution to
`(2^a + 1) * (1 + 3^(2^s)) * ∏ p ∈ P, (p + 1) ∣ 2^(a + 1) * 3^v * ∏ p ∈ P, p`
where every `p ∈ P` is a prime above `3`.

We prove directly in `theorem main` that the divisibility condition has **no solution at all** for the
four scales `s ∈ {26, 29, 31, 32}`:
- `s = 26`: `3221225473 ∣ 1 + 3^(2^26)` forces `20387503 ∈ P`, which forces both `43 ∈ P` and
  `29633 ∈ P`, colliding at `11 ∣ 43 + 1` and `11 ∣ 29633 + 1`.
- `s = 29`: `77309411329 ∣ 1 + 3^(2^29)` forces `29 ∈ P`, colliding at `5 ∣ 77309411329 + 1`
  and `5 ∣ 29 + 1`.
- `s = 31`: `273963078909953 ∣ 1 + 3^(2^31)` forces `149 ∈ P`, which violates squarefreeness of
  `∏ p ∈ P, p` via `5^2 ∣ 149 + 1`.
- `s = 32`: `206158430209 ∣ 1 + 3^(2^32)` forces `25049627 ∈ P` and then `1693 ∈ P`, which violates
  squarefreeness via `11^2 ∣ 1693 + 1`.

We then split the surviving scales into `H1` (`12 ≤ s ≤ 25` with `s ∉ {15, 19, 21}`) and `H2`
(`27 ≤ s` with `s ∉ {29, 31, 32}`).
-/

-- Credit: @dotneet (extends @IBaklanov's scale elimination)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1 (divisor_of_squares)
open Finset

/-- Bound on `a` for the surviving medium scales `12 ≤ s ≤ 25` outside `{15, 19, 21}`. -/
def H1 : Prop :=
  ∀ s : ℕ, 12 ≤ s → s ≤ 25 → s ∉ ({15, 19, 21} : Finset ℕ) →
    ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ 3 < p) →
      (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
        2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

/-- Bound on `a` for the surviving large scales `27 ≤ s` outside `{29, 31, 32}`. -/
def H2 : Prop :=
  ∀ s : ℕ, 27 ≤ s → s ∉ ({29, 31, 32} : Finset ℕ) →
    ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ 3 < p) →
      (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣
        2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p → a ≤ A

theorem mem_of_prime_dvd_rhs {a v q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p) (hq : q.Prime) (hq3 : 3 < q)
    (hdvd : q ∣ 2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : q ∈ P := by
  have hcop2 : q.Coprime (2 ^ (a + 1)) :=
    (hq.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h; omega).pow_right _
  have hcop3 : q.Coprime (3 ^ v) :=
    (hq.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h; omega).pow_right _
  have hdvdP : q ∣ ∏ p ∈ P, p := (hcop2.mul_right hcop3).dvd_of_dvd_mul_left hdvd
  obtain ⟨p, hpP, hqp⟩ := Prime.exists_mem_finset_dvd hq.prime hdvdP
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hP p hpP).1).mp hqp
  rwa [heq]

theorem not_sq_dvd_rhs {a v r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p) (hr : r.Prime) (hr3 : 3 < r)
    (hdvd : r * r ∣ 2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) : False := by
  have hcop2 : r.Coprime (2 ^ (a + 1)) :=
    (hr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h; omega).pow_right _
  have hcop3 : r.Coprime (3 ^ v) :=
    (hr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h; omega).pow_right _
  have hcop : (r * r).Coprime (2 ^ (a + 1) * 3 ^ v) :=
    (hcop2.mul_right hcop3).mul_left (hcop2.mul_right hcop3)
  have hdvdP : r * r ∣ ∏ p ∈ P, p := hcop.dvd_of_dvd_mul_left hdvd
  have hrP : r ∈ P := mem_of_prime_dvd_rhs hP hr hr3 ((dvd_mul_right r r).trans hdvd)
  have hsplit : (∏ p ∈ P, p) = r * ∏ p ∈ P.erase r, p :=
    (Finset.mul_prod_erase P (fun p => p) hrP).symm
  rw [hsplit] at hdvdP
  have hdvd_erase : r ∣ ∏ p ∈ P.erase r, p := (Nat.mul_dvd_mul_iff_left hr.pos).mp hdvdP
  obtain ⟨p, hpE, hrp⟩ := Prime.exists_mem_finset_dvd hr.prime hdvd_erase
  have hpP : p ∈ P := Finset.mem_of_mem_erase hpE
  have hne : p ≠ r := Finset.ne_of_mem_erase hpE
  exact hne ((Nat.prime_dvd_prime_iff_eq hr (hP p hpP).1).mp hrp).symm

theorem start_div {a s v p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (hdiv : (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ q ∈ P, q)
    (hp : p.Prime) (hp3 : 3 < p) (hd : p ∣ 1 + 3 ^ (2 ^ s)) : p ∈ P := by
  have hd1 : p ∣ (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) := dvd_mul_of_dvd_right hd _
  have hd2 : p ∣ (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) := dvd_mul_of_dvd_left hd1 _
  exact mem_of_prime_dvd_rhs hP hp hp3 (hd2.trans hdiv)

theorem step_div {a s v p r : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (hdiv : (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ q ∈ P, q)
    (hr : r.Prime) (hr3 : 3 < r) (hpP : p ∈ P) (hd : r ∣ p + 1) : r ∈ P := by
  have hd1 : r ∣ ∏ q ∈ P, (q + 1) := hd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hpP)
  have hd2 : r ∣ (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) := dvd_mul_of_dvd_right hd1 _
  exact mem_of_prime_dvd_rhs hP hr hr3 (hd2.trans hdiv)

theorem repeat_div {a s v x r : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (hdiv : (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ q ∈ P, q)
    (hr : r.Prime) (hr3 : 3 < r) (hxP : x ∈ P) (hd : r * r ∣ x + 1) : False := by
  have hd1 : r * r ∣ ∏ q ∈ P, (q + 1) := hd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hxP)
  have hd2 : r * r ∣ (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) := dvd_mul_of_dvd_right hd1 _
  exact not_sq_dvd_rhs hP hr hr3 (hd2.trans hdiv)

theorem collide_div {a s v x y r : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (hdiv : (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ q ∈ P, q)
    (hr : r.Prime) (hr3 : 3 < r) (hxP : x ∈ P) (hyP : y ∈ P)
    (hx : r ∣ x + 1) (hy : r ∣ y + 1) (hne : x ≠ y) : False := by
  have hyE : y ∈ P.erase x := Finset.mem_erase.mpr ⟨hne.symm, hyP⟩
  have hsplit1 : (∏ q ∈ P, (q + 1)) = (x + 1) * ∏ q ∈ P.erase x, (q + 1) :=
    (Finset.mul_prod_erase P (fun q => q + 1) hxP).symm
  have hd_erase : r ∣ ∏ q ∈ P.erase x, (q + 1) :=
    hy.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hyE)
  have hd1 : r * r ∣ ∏ q ∈ P, (q + 1) := by
    rw [hsplit1]
    exact mul_dvd_mul hx hd_erase
  have hd2 : r * r ∣ (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) := dvd_mul_of_dvd_right hd1 _
  exact not_sq_dvd_rhs hP hr hr3 (hd2.trans hdiv)

set_option maxHeartbeats 2000000 in
theorem kill_four_scales {a s v : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (hdiv : (2 ^ a + 1) * (1 + 3 ^ (2 ^ s)) * ∏ q ∈ P, (q + 1) ∣
      2 ^ (a + 1) * 3 ^ v * ∏ q ∈ P, q)
    (hs : s = 26 ∨ s = 29 ∨ s = 31 ∨ s = 32) : False := by
  rcases hs with rfl | rfl | rfl | rfl
  · have hroot : 3221225473 ∈ P :=
      start_div hP hdiv (by norm_num) (by decide)
        (divisor_of_squares (p := 3221225473) (s := 26) (by decide))
    have h20387503 : 20387503 ∈ P :=
      step_div hP hdiv (by norm_num) (by decide) hroot (by decide)
    have h43 : 43 ∈ P :=
      step_div hP hdiv (by norm_num) (by decide) h20387503 (by decide)
    have h29633 : 29633 ∈ P :=
      step_div hP hdiv (by norm_num) (by decide) h20387503 (by decide)
    exact collide_div hP hdiv (r := 11) (by norm_num) (by decide) h43 h29633
      (by decide) (by decide) (by decide)
  · have hroot : 77309411329 ∈ P :=
      start_div hP hdiv (by norm_num) (by decide)
        (divisor_of_squares (p := 77309411329) (s := 29) (by decide))
    have h29 : 29 ∈ P :=
      step_div hP hdiv (by norm_num) (by decide) hroot (by decide)
    exact collide_div hP hdiv (r := 5) (by norm_num) (by decide) hroot h29
      (by decide) (by decide) (by decide)
  · have hroot : 273963078909953 ∈ P :=
      start_div hP hdiv (by norm_num) (by decide)
        (divisor_of_squares (p := 273963078909953) (s := 31) (by decide))
    have h149 : 149 ∈ P :=
      step_div hP hdiv (by norm_num) (by decide) hroot (by decide)
    exact repeat_div hP hdiv (r := 5) (by norm_num) (by decide) h149 (by decide)
  · have hroot : 206158430209 ∈ P :=
      start_div hP hdiv (by norm_num) (by decide)
        (divisor_of_squares (p := 206158430209) (s := 32) (by decide))
    have h25049627 : 25049627 ∈ P :=
      step_div hP hdiv (by norm_num) (by decide) hroot (by decide)
    have h1693 : 1693 ∈ P :=
      step_div hP hdiv (by norm_num) (by decide) h25049627 (by decide)
    exact repeat_div hP hdiv (r := 11) (by norm_num) (by decide) h1693 (by decide)

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 s
  by_cases hs12 : 12 ≤ s
  · by_cases hs_old : s ∈ ({15, 19, 21} : Finset ℕ)
    · exact ⟨0, fun a v P _ hnot _ _ => (hnot hs_old).elim⟩
    · by_cases hs_kill : s = 26 ∨ s = 29 ∨ s = 31 ∨ s = 32
      · exact ⟨0, fun a v P _ _ hP hdiv => (kill_four_scales hP hdiv hs_kill).elim⟩
      · by_cases hs25 : s ≤ 25
        · obtain ⟨A, hA⟩ := h1 s hs12 hs25 hs_old
          exact ⟨A, fun a v P _ _ hP hdiv => hA a v P hP hdiv⟩
        · have hs27 : 27 ≤ s := by omega
          have hs_new : s ∉ ({29, 31, 32} : Finset ℕ) := by
            intro hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> omega
          obtain ⟨A, hA⟩ := h2 s hs27 hs_new
          exact ⟨A, fun a v P _ _ hP hdiv => hA a v P hP hdiv⟩
  · exact ⟨0, fun a v P h12 _ _ _ => (hs12 h12).elim⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
