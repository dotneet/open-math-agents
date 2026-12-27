import OMAReductions.R_oeis_a358074_R2_H1_R1

-- Step oeis-a358074.R2.H1.R1.H2
-- Credit: @dotneet
-- We show more generally that l! - i! is never a square for l > i > 300.
-- Put m = floor(i/2) and take s just above sqrt(i)/2. A large prime
-- factor of choose (m+s) s forces l < i+2s. But the prime factors of
-- choose (2m) m then force the square to be larger than l!.

namespace FactorialGap

open Nat Finset

private def threshold (s : ℕ) : ℕ := 2 * s^2 + s

private def cap (s : ℕ) : ℕ :=
  ∏ p ∈ primesLE (2*s), p ^ log p (threshold s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem small : ∀ s : Fin 60, 9 ≤ s.val →
    cap s.val * s.val.factorial < (2 * (s.val - 1)^2 + 1)^s.val ∧
    (2 * threshold s.val)^((primesLE (2*s.val)).card + 1 + 2*s.val) ≤
      4^(2 * (s.val - 1)^2) := by
  decide +kernel

-- Check an upper endpoint of each interval of s.
set_option maxRecDepth 4096 in
private theorem mid : ∀ s : Fin 165, 60 ≤ s.val →
    (primesLE (2*s.val)).card * 2 ≤ s.val := by
  have cert : ∀ t : Fin 165, 60 ≤ t.val →
      ([63,68,74,81,90,99,116,138,164] : List ℕ).any (fun a =>
        decide (t.val ≤ a ∧ (primesLE (2*a)).card * 2 ≤ t.val)) := by
    decide +kernel
  intro s hs
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp (cert s hs)
  obtain ⟨ha,hb⟩ := of_decide_eq_true ha
  exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card
    (primesLE_mono (Nat.mul_le_mul_left 2 ha)))) hb

/-- Count the possible new primes in a block of 210 consecutive integers
  by mapping them injectively to the 48 invertible residues. -/
private theorem wheel (n : ℕ) (hn : 7 ≤ n) :
    (primesLE (n+210) \ primesLE n).card ≤ 48 := by
  let units := (range 210).filter (fun a => a.Coprime 210)
  have hc : units.card = 48 := by decide +kernel
  rw [← hc]
  apply card_le_card_of_injOn (fun p => p % 210)
  · intro p h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    obtain ⟨_, hp⟩ := mem_primesLE.mp h₁
    have hpn : n < p := lt_of_not_ge (fun e => h₂ (mem_primesLE.mpr ⟨e,hp⟩))
    refine mem_filter.mpr ⟨mem_range.mpr (mod_lt _ (by decide)), ?_⟩
    rw [coprime_iff_gcd_eq_one, ← gcd_rec, ← coprime_iff_gcd_eq_one, Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    intro hd
    change p ∣ 6 * 35 at hd
    rcases hp.dvd_mul.mp hd with h₆ | h₃₅
    · have := le_of_dvd (by decide : 0 < 6) h₆
      omega
    · change p ∣ 5 * 7 at h₃₅
      rcases hp.dvd_mul.mp h₃₅ with h₅ | h₇
      · have := le_of_dvd (by decide : 0 < 5) h₅
        omega
      · have := le_of_dvd (by decide : 0 < 7) h₇
        omega
  · intro p hp q hq he
    change p % 210 = q % 210 at he
    simp only [Finset.mem_coe, mem_sdiff, mem_primesLE] at hp hq
    have h₁ : n < p := lt_of_not_ge (fun e => hp.2 ⟨e,hp.1.2⟩)
    have h₂ : n < q := lt_of_not_ge (fun e => hq.2 ⟨e,hq.1.2⟩)
    omega

private theorem count (s : ℕ) (hs : 60 ≤ s) : (primesLE (2*s)).card * 2 ≤ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 165
    · exact mid ⟨s,h⟩ hs
    have hi := ih (s-105) (by omega) (by omega)
    have hw := wheel (2*(s-105)) (by omega)
    rw [show 2*(s-105)+210 = 2*s by omega] at hw
    have hcard := card_sdiff_add_card_eq_card (primesLE_mono (show 2*(s-105) ≤ 2*s by omega))
    omega

/-- A binomial coefficient is bounded by its small prime powers and a
  common multiple of all its prime divisors above the square root. -/
private theorem control {n k s D : ℕ} (hkn : k ≤ n) (hns : n < (2*s)^2) (hd : 0 < D)
    (h : ∀ p : ℕ, p.Prime → 2*s < p → p ∣ n.choose k → p ∣ D) :
    n.choose k ≤ (∏ p ∈ primesLE (2*s), p ^ (n.choose k).factorization p) * D := by
  apply Nat.le_of_dvd
  · exact Nat.mul_pos (Finset.prod_pos fun p hp =>
      pow_pos (mem_primesLE.mp hp).2.pos _) hd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp ha
  have ha' := (hp.pow_dvd_iff_le_factorization (choose_pos hkn).ne').mp ha
  by_cases hs : p ≤ 2*s
  · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow p ha')
      (dvd_prod_of_mem (fun q => q ^ (n.choose k).factorization q)
        (mem_primesLE.mpr ⟨hs,hp⟩))) _
  have hsp : 2*s < p := by omega
  have h₁ : a ≤ 1 := ha'.trans (factorization_choose_le_one
    (hns.trans_le (Nat.pow_le_pow_left hsp.le 2)))
  rcases Nat.eq_zero_or_pos a with h₀ | h₀
  · simp [h₀]
  rw [show a = 1 by omega, pow_one] at ha ⊢
  exact dvd_mul_of_dvd_right (h p hp hsp ha) _

/-- Every prime occurring to odd order in the smaller factorial must
  divide the quotient of factorials minus one. -/
private theorem odd_order {i x d p r : ℕ} (hd : 0 < d) (hx : x^2 = i.factorial * d)
    (ho : i.factorial.factorization p = 2*r + 1) : p ∣ d := by
  by_contra h
  have he := congrArg (fun a : ℕ => a.factorization p) hx
  simp only [Nat.factorization_pow, Nat.factorization_mul (factorial_ne_zero i) hd.ne',
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, ho,
    factorization_eq_zero_of_not_dvd h] at he
  omega

private theorem interval_dvd {i l a d p : ℕ} (h₁ : i < a) (h₂ : a ≤ l) (ha : p ∣ a)
    (hl : l.factorial = i.factorial * d) : p ∣ d := by
  apply Nat.dvd_of_mul_dvd_mul_left (factorial_pos i)
  rw [← hl]
  refine dvd_trans ?_ (factorial_dvd_factorial h₂)
  rw [show a.factorial = a * (a - 1).factorial by
        simpa only [show a - 1 + 1 = a by omega] using factorial_succ (a - 1),
      Nat.mul_comm i.factorial]
  exact Nat.mul_dvd_mul ha (factorial_dvd_factorial (by omega))

/-- A large prime divisor of this short binomial coefficient gives
  a multiple just above half the smaller index. -/
private theorem crossing {m s p : ℕ} (hms : 0 < m+s) (hp : p.Prime)
    (hs : 2*s < p) (hn : m+s < p^2) (hc : p ∣ (m+s).choose s) :
    (m/p+1)*p ≤ m+s := by
  have hpos := hp.factorization_pos_of_dvd (choose_pos (show s ≤ m+s by omega)).ne' hc
  rw [factorization_choose hp (by omega) (log_lt_of_lt_pow hms.ne' hn),
    show Ico 1 2 = ({1} : Finset ℕ) by decide] at hpos
  have h : p ≤ s + m % p := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hpos
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    have hr' := mem_singleton.mp hr
    simpa [hr', Nat.mod_eq_of_lt (show s < p by omega)] using he
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / p)]
  have := Nat.div_add_mod m p
  omega

private theorem gap_prime {i m s l d x p : ℕ} (him : 2*m ≤ i) (hmi : i ≤ 2*m+1)
    (hi : 1 < i) (hsi : i < (2*s)^2) (hms : m+s ≤ i) (hl : i+2*s ≤ l)
    (hd : 0 < d) (hx : x^2 = i.factorial * d)
    (he : l.factorial = i.factorial * (d+1)) (hp : p.Prime)
    (hs : 2*s < p) (hc : p ∣ (m+s).choose s) : False := by
  have hsq : i < p^2 := hsi.trans_le (Nat.pow_le_pow_left hs.le 2)
  have h₁ : m < (m/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
  have h₂ := crossing (m := m) (s := s) (by omega) hp hs (lt_of_le_of_lt hms hsq) hc
  have hdiv : i/p = 2*(m/p)+1 := by
    apply Nat.div_eq_of_lt_le
    · nlinarith only [him, hs, h₂]
    · nlinarith only [hmi, h₁]
  have ho : i.factorial.factorization p = 2*(m/p)+1 := by
    rw [factorization_factorial hp (log_lt_of_lt_pow (by omega : i ≠ 0) hsq),
      show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, pow_one, hdiv]
  have hpd := odd_order hd hx ho
  have had : p ∣ d+1 :=
    interval_dvd (a := 2*((m/p+1)*p)) (by omega) (by omega) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) he
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub had hpd)

private theorem short_large {s m : ℕ} (hs : 60 ≤ s) (hm : s^2 + s ≤ m) :
    ((m+s) ^ (primesLE (2*s)).card * s.factorial)^2 < ((m+1)^s)^2 := by
  have hm' : m+s > 0 := by omega
  have hbase : (m+s)*s^2 < (m+1)^2 := by
    have h₁ := Nat.mul_le_mul_left m hm
    have h₂ := Nat.mul_le_mul_left s (show s^2 ≤ m by omega)
    nlinarith
  calc
    _ = ((m+s)^((primesLE (2*s)).card*2)) * s.factorial^2 := by
      rw [mul_pow, pow_mul]
    _ ≤ (m+s)^s * (s^s)^2 := Nat.mul_le_mul
      (Nat.pow_le_pow_right hm' (count s hs)) (Nat.pow_le_pow_left (factorial_le_pow s) 2)
    _ = ((m+s)*s^2)^s := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm s 2]
    _ < ((m+1)^2)^s := Nat.pow_lt_pow_left hbase (by omega)
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm s 2]

private theorem short {m s : ℕ} (hs : 9 ≤ s) (hm : 2*(s-1)^2 ≤ m)
    (hm' : m ≤ 2*s^2) :
    (∏ p ∈ primesLE (2*s), p ^ ((m+s).choose s).factorization p) <
      (m+s).choose s := by
  have hlow : (m+1)^s ≤ (m+s).choose s * s.factorial := by
    rw [Nat.mul_comm, ← ascFactorial_eq_factorial_mul_choose]
    exact pow_succ_le_ascFactorial _ _
  by_contra! h
  have hle := hlow.trans (Nat.mul_le_mul_right s.factorial h)
  by_cases hlo : s < 60
  · have hcap : (∏ p ∈ primesLE (2*s), p ^ ((m+s).choose s).factorization p) ≤ cap s := by
      apply Finset.prod_le_prod'
      intro p hp
      exact Nat.pow_le_pow_right (mem_primesLE.mp hp).2.pos (factorization_choose_le_log.trans
        (Nat.log_mono_right (show m+s ≤ threshold s from Nat.add_le_add_right hm' s)))
    have hlt : cap s * s.factorial < (2*(s-1)^2+1)^s := (small ⟨s,hlo⟩ hs).1
    exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) s).trans
      (hle.trans (Nat.mul_le_mul_right s.factorial hcap)))
  · have hcap : (∏ p ∈ primesLE (2*s), p ^ ((m+s).choose s).factorization p) ≤
        (m+s) ^ (primesLE (2*s)).card := by
      exact prod_le_pow_card _ _ _ fun _ _ => pow_factorization_choose_le (by omega)
    have hm'' : s^2 + s ≤ m := by
      have he := Nat.sub_add_cancel (show 1 ≤ s by omega)
      nlinarith [Nat.mul_le_mul_left s (show 60 ≤ s by omega)]
    exact (not_le_of_gt (short_large (by omega) hm''))
      (Nat.pow_le_pow_left (hle.trans (Nat.mul_le_mul_right s.factorial hcap)) 2)

private theorem upper {i m s l d x : ℕ} (hi : 300 < i) (him : 2*m ≤ i) (hmi : i ≤ 2*m+1)
    (hsi : i < (2*s)^2) (hs : 9 ≤ s) (hm : 2*(s-1)^2 ≤ m) (hd : 0 < d)
    (hx : x^2 = i.factorial * d) (he : l.factorial = i.factorial * (d+1)) :
    l < i+2*s := by
  by_contra! hl
  have hms : m+s ≤ i := by
    have he' := Nat.sub_add_cancel (show 1 ≤ s by omega)
    nlinarith [Nat.mul_le_mul_left s hs]
  have hbound := control (show s ≤ m+s by omega) (hms.trans_lt hsi)
    (by decide : 0 < 1) (fun p hp hsp hc =>
      (gap_prime him hmi (by omega) hsi hms hl hd hx he hp hsp hc).elim)
  rw [Nat.mul_one] at hbound
  exact (not_le_of_gt (short hs hm (by nlinarith))) hbound

private theorem center_prime {m s p x d : ℕ} (hms : 2*m < (2*s)^2)
    (hd : 0 < d) (hx : x^2 = (2*m).factorial * d) (hp : p.Prime)
    (hsp : 2*s < p) (hc : p ∣ (2*m).choose m) : p ∣ d := by
  have hpos : (2*m).choose m ≠ 0 := (choose_pos (by omega)).ne'
  have he : ((2*m).choose m).factorization p = 1 :=
    le_antisymm (factorization_choose_le_one
      (hms.trans_le (Nat.pow_le_pow_left hsp.le 2))) (hp.factorization_pos_of_dvd hpos hc)
  apply odd_order (r := m.factorial.factorization p) hd hx
  have hfact : (2*m).factorial = (2*m).choose m * m.factorial * m.factorial := by
    rw [two_mul]
    exact (Nat.add_choose_mul_factorial_mul_factorial m m).symm
  rw [hfact, Nat.factorization_mul (Nat.mul_ne_zero hpos (factorial_ne_zero m))
    (factorial_ne_zero m), Nat.factorization_mul hpos (factorial_ne_zero m),
    Finsupp.add_apply, Finsupp.add_apply, he]
  omega

private theorem extract {i l x n : ℕ} (hi : 0 < i) (hil : i < l) (hn : n ≤ i)
    (h : x^2 + i.factorial = l.factorial) :
    ∃ d : ℕ, 0 < d ∧ x^2 = n.factorial * d ∧ d ≤ l^(l-n) := by
  have hlt := (Nat.factorial_lt hi).mpr hil
  have hd : n.factorial ∣ x^2 := by
    rw [show x^2 = l.factorial - i.factorial by omega]
    exact Nat.dvd_sub (factorial_dvd_factorial (hn.trans hil.le)) (factorial_dvd_factorial hn)
  obtain ⟨d,he⟩ := hd
  refine ⟨d, Nat.pos_of_ne_zero (fun he' => ?_), he, ?_⟩
  · rw [he', Nat.mul_zero] at he
    omega
  · have hnl : n + (l-n) = l := by omega
    have hle : d ≤ (n+1).ascFactorial (l-n) := by
      apply Nat.le_of_mul_le_mul_left _ (factorial_pos n)
      rw [← he, factorial_mul_ascFactorial, hnl]
      omega
    exact hle.trans (by simpa only [hnl] using ascFactorial_le_pow_add n (l-n))

private theorem threshold_pow (s : ℕ) (hs : 60 ≤ s) : 2*threshold s ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide +kernel
  | succ s hs ih =>
    rw [Nat.pow_succ]
    unfold threshold at ih ⊢
    nlinarith [Nat.mul_le_mul_left s hs]

private theorem lower {m s : ℕ} (hs : 9 ≤ s) (hm : 2*(s-1)^2 ≤ m) :
    (2 * threshold s)^((primesLE (2*s)).card + 1 + 2*s) ≤ 4^m := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 4) hm)
  by_cases h : s < 60
  · exact (small ⟨s,h⟩ hs).2
  · have hs' : 60 ≤ s := by omega
    have hc := count s hs'
    calc
      _ ≤ (2^s)^((primesLE (2*s)).card + 1 + 2*s) :=
        Nat.pow_le_pow_left (threshold_pow s hs') _
      _ ≤ (2^s)^(3*s) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ ≤ (2^2)^(2*(s-1)^2) := by
        rw [← pow_mul, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have he := Nat.sub_add_cancel (show 1 ≤ s by omega)
        nlinarith [Nat.mul_le_mul_left s hs']
      _ = _ := by rfl

private theorem no_short {i l x m s : ℕ} (hi : 300 < i) (him : 2*m ≤ i) (hmi : i ≤ 2*m+1)
    (hsi : i < (2*s)^2) (hs : 9 ≤ s) (hm : 2*(s-1)^2 ≤ m)
    (hil : i < l) (hl : l < i+2*s) (h : x^2 + i.factorial = l.factorial) : False := by
  obtain ⟨d,hd,he,hd'⟩ := extract (by omega : 0 < i) hil him h
  have hsmall : 2*m < (2*s)^2 := him.trans_lt hsi
  have hctl := control (show m ≤ 2*m by omega) hsmall hd
    (fun _ hp hsp hc => center_prime hsmall hd he hp hsp hc)
  have hc : 4^m < m * (2*m).choose m := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have hl' : l ≤ 2*threshold s := by unfold threshold; nlinarith
  have hsm : 2*m ≤ 2*threshold s := by omega
  have hB : 0 < 2*threshold s := by omega
  have hpow : (∏ p ∈ primesLE (2*s), p ^ ((2*m).choose m).factorization p) ≤
      (2*threshold s)^(primesLE (2*s)).card :=
    prod_le_pow_card _ _ _ fun _ _ =>
      le_trans (pow_factorization_choose_le (by omega : 0 < 2*m)) hsm
  have hdB : d ≤ (2*threshold s)^(2*s) :=
    hd'.trans ((Nat.pow_le_pow_left hl' _).trans (Nat.pow_le_pow_right hB (by omega)))
  apply (not_le_of_gt hc)
  calc
    _ ≤ (2*threshold s) * ((2*threshold s)^(primesLE (2*s)).card * (2*threshold s)^(2*s)) :=
      Nat.mul_le_mul (by omega) (hctl.trans (Nat.mul_le_mul hpow hdB))
    _ = (2*threshold s)^((primesLE (2*s)).card + 1 + 2*s) := by
      rw [pow_add, pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2*threshold s)]
    _ ≤ 4^m := lower hs hm

private theorem no_large (i l x : ℕ) (hi : 300 < i) (hil : i < l)
    (h : x^2 + i.factorial = l.factorial) : False := by
  let m := i/2
  let s := i.sqrt/2+1
  have h₁ : 2*m ≤ i := by unfold m; omega
  have h₂ : i ≤ 2*m+1 := by unfold m; omega
  have hsqrt : 17 ≤ i.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hs : 9 ≤ s := by unfold s; omega
  have hsi : i < (2*s)^2 := Nat.sqrt_lt'.mp (by unfold s; omega)
  have hm : 2*(s-1)^2 ≤ m := by
    have hsq := (Nat.pow_le_pow_left (show 2*(s-1) ≤ i.sqrt by unfold s; omega) 2).trans
      (Nat.sqrt_le' i)
    nlinarith
  obtain ⟨d,hd,hx,_⟩ := extract (by omega : 0 < i) hil (le_refl i) h
  have he : l.factorial = i.factorial * (d+1) := by rw [← h, hx, Nat.mul_add, Nat.mul_one]
  exact no_short hi h₁ h₂ hsi hs hm hil (upper hi h₁ h₂ hsi hs hm hd hx he) h

end FactorialGap

theorem OMA.solution : OMA.R_oeis_a358074_R2_H1_R1.H2 := by
  intro i j k l x y z w N hi _ hij hjk hkl hx _ _ hw _ _ _ _ _ hw0 _ _ _ _
  exact FactorialGap.no_large i l x hi (by omega) (hx.trans (by simpa [hw0] using hw.symm))
