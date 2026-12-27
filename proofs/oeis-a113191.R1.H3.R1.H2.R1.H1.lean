import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1

-- Step oeis-a113191.R1.H3.R1.H2.R1.H1
-- Credit: @dotneet
-- Source: https://oeis.org/A113191
-- Of two Lucas numbers in this range which are not coprime, at least
-- one has a factor among seven fixed primes. For each of those primes
-- the multiplicity in any single term is at most two.

namespace LucasSeven
open OMA.S_oeis_a113191 (lucas)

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

private def pair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n+1 => let v := pair n; (v.2, v.1 + v.2)

private lemma pair_eq (n : ℕ) : pair n = (lucas n, lucas (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pair, ih]; rfl

private def primes := [2, 11, 29, 199, 521, 3571, 9349]

private lemma prime_mem {q : ℕ} (h : q ∈ primes) : q.Prime := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def covered (x : ℕ) : Bool := primes.any fun q => decide (q ∣ x)

private lemma low {q n : ℕ} (h : q ∈ primes) (hn : n ≤ 300) : ¬ q^3 ∣ lucas n := by
  have ok : (Nat.allLTTR 301 fun i _ =>
      primes.all (fun r => decide (¬ r^3 ∣ (pair i).1))) = true := by decide +kernel
  have row := Nat.allLTTR_eq_true.mp ok n (by omega)
  rw [pair_eq] at row
  exact of_decide_eq_true (List.all_eq_true.mp row q h)

private lemma cover {u v : ℕ} (hu : u ≤ 300) (hv : v < u) (hv' : Odd v)
    (hn : ¬(lucas u).Coprime (lucas v)) :
    ∃ q ∈ primes, q ∣ lucas u * lucas v := by
  obtain ⟨t, rfl⟩ := hv'
  have tab : (Nat.allLTTR 150 fun j _ =>
      let x := (pair (2*j+1)).1
      covered x || Nat.allLTTR 301 fun i _ =>
        let y := (pair i).1
        decide (i ≤ 2*j+1) || covered y || (Nat.gcd y x == 1)) = true := by decide +kernel
  have outer := Nat.allLTTR_eq_true.mp tab t (by omega)
  rw [pair_eq] at outer
  simp only [Bool.or_eq_true] at outer
  rcases outer with h | h
  · obtain ⟨q, mem, hq⟩ := List.any_eq_true.mp h
    exact ⟨q, mem, dvd_mul_of_dvd_right (of_decide_eq_true hq) _⟩
  have inner := Nat.allLTTR_eq_true.mp h u (by omega)
  rw [pair_eq] at inner
  simp only [Bool.or_eq_true] at inner
  rcases inner with h | h
  · rcases h with h | h
    · exact (hv.not_ge (of_decide_eq_true h)).elim
    obtain ⟨q, mem, hq⟩ := List.any_eq_true.mp h
    exact ⟨q, mem, dvd_mul_of_dvd_left (of_decide_eq_true hq) _⟩
  exact (hn (eq_of_beq h)).elim

theorem solve : OMA.R_oeis_a113191_R1_H3_R1_H2_R1.H1 := by
  intro u v a p hu hv ho hn _ hp _ _ e
  obtain ⟨q,hq,hd⟩ := cover hu hv ho hn
  have pr := prime_mem hq
  have xu := low hq hu
  have xv := low hq (hv.le.trans hu)
  have nu : lucas u ≠ 0 := fun eq => xu (eq ▸ dvd_zero _)
  have nv : lucas v ≠ 0 := fun eq => xv (eq ▸ dvd_zero _)
  have he := power_multiplicity pr (mul_ne_zero nu nv) hd e
  rw [Nat.factorization_mul nu nv, Finsupp.add_apply] at he
  have bu := bounded_multiplicity pr xu
  have bv := bounded_multiplicity pr xv
  omega

end LucasSeven

theorem OMA.solution : OMA.R_oeis_a113191_R1_H3_R1_H2_R1.H1 := LucasSeven.solve
