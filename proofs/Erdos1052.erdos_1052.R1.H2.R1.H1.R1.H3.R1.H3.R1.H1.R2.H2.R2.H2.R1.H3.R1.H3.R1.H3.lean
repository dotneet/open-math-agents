import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# The endpoint obstruction in the two-core 17 branch

Suppose the second repeated odd prime is 5 or 41761 and the binary
exponent is greater than four in the phase-two branch. Then the second
prime is 41761 and the exceptional simple prime is 5. The 41761 exponent
is divisible by 512, and each divisor of its odd part forces an isolated
prime of exact multiplicative order. A dyadic witness exceeds 100,000,000.

For the excluded cases, a charge along the unique successor edges bounds
the abundancy of the ordinary prime set. Small primes are checked against
four explicit closed candidate lists; the contribution from ordinary
successors above 8191 is charged injectively either to a small prime or to
another large successor. The remaining smooth successors satisfy a
geometric product bound. In every case rational arithmetic gives a strict
upper bound below 2, contradicting unitary perfection.

The proof uses the merged charge inequality and balance equation of
Erdos1052.erdos_1052.R1.H2.R1.H1.R1 (@adammcarter and contributors).
The Lucas certificates reuse the modular verifier of @RGerhardt-Pressmind
in the merged 17-source H1 and its antecedent PR #42675.
-/
-- Credit: @dotneet

/- A rational majorant for the sum of reciprocals of large smooth numbers. -/

open Finset
open scoped BigOperators

namespace SmoothTriple

abbrev Index := ℕ × ℕ × ℕ

def value (z : ℕ) (t : Index) : ℕ := 2^t.1 * 17^t.2.1 * z^t.2.2

def weight (z : ℕ) (t : Index) : ℚ := ((value z t : ℕ) : ℚ)⁻¹

def box (n m l : ℕ) : Finset Index := (range n) ×ˢ ((range m) ×ˢ (range l))

def small (z : ℕ) : Finset Index := (box 13 3 6).filter (fun t => value z t ≤ 4096)

theorem geom_bound (x : ℚ) (hx : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    (∑ i ∈ range n, x^i) ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr h1)).2
  have h := geom_sum_mul x n
  nlinarith [pow_nonneg hx n]

theorem all_weight (z : ℕ) (hz : 1 < z) (T : Finset Index) :
    ∑ t ∈ T, weight z t ≤ 2 * (17/16 : ℚ) * ((z:ℚ)/(z-1)) := by
  let N := T.sup (fun t => t.1 + t.2.1 + t.2.2) + 1
  have sub : T ⊆ box N N N := by
    intro t ht
    have h := Finset.le_sup (f := fun t : Index => t.1+t.2.1+t.2.2) ht
    simp only [box, Finset.mem_product, mem_range, N]
    omega
  have wz (t : Index) : weight z t =
      (1/2:ℚ)^t.1 * ((1/17:ℚ)^t.2.1 * (1/(z:ℚ))^t.2.2) := by
    simp [weight, value, Nat.cast_mul, Nat.cast_pow, mul_comm, mul_left_comm]
  have hzq : (1:ℚ) < z := by exact_mod_cast hz
  have hzinv : 1/(z:ℚ) < 1 := (div_lt_one (by linarith)).2 hzq
  have hi := geom_bound (1/2) (by norm_num) (by norm_num) N
  have hj := geom_bound (1/17) (by norm_num) (by norm_num) N
  have hk := geom_bound (1/z) (by positivity) hzinv N
  have hi' : (∑ i ∈ range N, (1/2:ℚ)^i) ≤ 2 := by norm_num at hi ⊢; exact hi
  have hj' : (∑ i ∈ range N, (1/17:ℚ)^i) ≤ 17/16 := by norm_num at hj ⊢; exact hj
  have hk' : (∑ i ∈ range N, (1/(z:ℚ))^i) ≤ (z:ℚ)/(z-1) := by
    convert hk using 1
    field_simp
  calc
    _ ≤ ∑ t ∈ box N N N, weight z t := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold weight; positivity)
    _ = (∑ i ∈ range N, (1/2:ℚ)^i) *
        ((∑ j ∈ range N, (1/17:ℚ)^j) * (∑ k ∈ range N, (1/(z:ℚ))^k)) := by
      simp only [box, sum_product, wz]
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_sum,mul_sum]
    _ ≤ 2 * ((17/16:ℚ) * ((z:ℚ)/(z-1))) := by
      gcongr
    _ = _ := by ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem finite_bound {z : ℕ} (hz : z=5 ∨ z=41761) :
    2 * (17/16 : ℚ) * ((z:ℚ)/(z-1)) - ∑ t ∈ small z, weight z t ≤ 3/503 := by
  rcases hz with rfl | rfl <;> decide +kernel

theorem tail_weight {z : ℕ} (hz : z=5 ∨ z=41761) (T : Finset Index)
    (hT : ∀ t∈T, 4096 < value z t) : ∑ t ∈ T, weight z t ≤ 3/503 := by
  have dis : Disjoint T (small z) := Finset.disjoint_left.mpr (fun t ht hl =>
    (hT t ht).not_ge (mem_filter.mp hl).2)
  have hh := all_weight z (by rcases hz with rfl | rfl <;> decide) (T ∪ small z)
  rw [sum_union dis] at hh
  linarith [finite_bound hz]

end SmoothTriple

namespace SmoothTriple

theorem one_sub_sum_le_prod {S : Finset ℕ} {w : ℕ → ℚ}
    (h : ∀ p∈S, 0 ≤ w p ∧ w p ≤ 1) :
    1 - ∑ p ∈ S, w p ≤ ∏ p ∈ S, (1-w p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have wa := h a (mem_insert_self ..)
    have ht : ∀ p∈S, 0 ≤ w p ∧ w p ≤ 1 := fun p hp => h p (mem_insert_of_mem hp)
    have hs : 0 ≤ ∑ p ∈ S, w p := sum_nonneg (fun p hp => (ht p hp).1)
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ p ∈ S, w p) := by nlinarith [mul_nonneg wa.1 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr wa.2)

theorem smooth_tail {z : ℕ} (hz : z = 5 ∨ z = 41761) (S : Finset ℕ)
    (h : ∀ p∈S, 8191 < p ∧ ∃ i j k : ℕ, 1 ≤ i ∧ p+1 = 2^i*17^j*z^k) :
    (∏ p ∈ S, ((p+1 : ℕ) : ℚ)/((p:ℚ)-1)) ≤ 1006/1000 := by
  classical
  have hex (p : ℕ) (hp : p∈S) : ∃ t : Index, p+1 = 2 * value z t := by
    obtain ⟨i,j,k,hi,e⟩ := (h p hp).2
    cases i with
    | zero => omega
    | succ i =>
      refine ⟨(i,j,k),?_⟩
      rw [e]
      simp [value,pow_succ]
      ring
  let pick (p : ℕ) : Index := if hp : p∈S then (hex p hp).choose else (0,0,0)
  have ev (p : ℕ) (hp : p∈S) : p+1 = 2*value z (pick p) := by
    simpa [pick,hp] using (hex p hp).choose_spec
  have inj : Set.InjOn pick (S : Set ℕ) := by
    intro p hp q hq heq
    have hp' := ev p hp
    have hq' := ev q hq
    rw [heq] at hp'
    omega
  have tail : ∑ p ∈ S, weight z (pick p) ≤ 3/503 := by
    rw [← sum_image inj]
    apply tail_weight hz
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    have es := ev p hp
    have lp := (h p hp).1
    omega
  let w := fun p : ℕ => (2 : ℚ)/(p+1)
  have weight_eq (p : ℕ) (hp : p∈S) : weight z (pick p) = w p := by
    have eq : (p:ℚ)+1 = 2*value z (pick p) := by exact_mod_cast ev p hp
    change ((value z (pick p):ℕ):ℚ)⁻¹ = 2/(p+1)
    rw [eq]
    ring
  have mass : ∑ p ∈ S, w p ≤ 3/503 := by
    simpa only [← sum_congr rfl weight_eq] using tail
  have hw (p : ℕ) (hp : p∈S) : 0 ≤ w p ∧ w p ≤ 1 := by
    have lp : (8191 : ℚ) < p := by exact_mod_cast (h p hp).1
    dsimp [w]
    exact ⟨by positivity,(div_le_one (by linarith)).2 (by linarith)⟩
  have low : (500/503:ℚ) ≤ ∏ p ∈ S, (1-w p) :=
    (show (500/503:ℚ) ≤ 1-∑ p ∈ S, w p by linarith).trans (one_sub_sum_le_prod hw)
  have back : (∏ p ∈ S, ((p+1 : ℕ):ℚ)/((p:ℚ)-1)) = (∏ p ∈ S, (1-w p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    have lp : (8191 : ℚ) < p := by exact_mod_cast (h p hp).1
    simp only [w, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [back]
  exact (inv_anti₀ (by norm_num) low).trans (by norm_num)

end SmoothTriple




namespace TenSearch.Fast

def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, k =>
    if n < k*k then n
    else if n % k = 0 then k
    else minFacAux n fuel (k+2)

def minFac (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else minFacAux n n 3

theorem minFacAux_eq (n fuel k : ℕ) (bound : n < k+fuel) :
    minFacAux n fuel k = n.minFacAux k := by
  induction fuel generalizing k with
  | zero =>
    have hk : 0 < k := by omega
    have hn : n < k*k := lt_of_lt_of_le (by omega : n < k) (Nat.le_mul_of_pos_right _ hk)
    rw [Nat.minFacAux]
    simp [minFacAux,hn]
  | succ fuel ih =>
    rw [Nat.minFacAux]
    simp only [minFacAux, ← Nat.dvd_iff_mod_eq_zero]
    split
    · rfl
    · split
      · rfl
      · exact ih (k+2) (by omega)

@[simp] theorem minFac_eq (n : ℕ) : minFac n = n.minFac := by
  rw [minFac,Nat.minFac_eq]
  simp only [← Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
  · exact minFacAux_eq n n 3 (by omega)

end TenSearch.Fast


namespace TenSearch.Fast

/-- Structural fuel avoids executing the well-founded recursion in primeFactorsList. -/
def factorLoop (smallest : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    if n < 2 then [] else
      let p := smallest n
      p :: factorLoop smallest k (n / p)

theorem factorLoop_eq (smallest : ℕ → ℕ) (correct : ∀ n, smallest n = n.minFac)
    (fuel n : ℕ) (enough : n ≤ fuel) :
    factorLoop smallest fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    simp [hn, factorLoop]
  | succ k ih =>
    rcases n with _ | (_ | n)
    · simp [factorLoop]
    · simp [factorLoop]
    · have hp : 1 < (n+2).minFac := (Nat.minFac_prime (by omega : n+2 ≠ 1)).one_lt
      have dec : (n+2)/(n+2).minFac < n+2 := Nat.div_lt_self (by omega) hp
      change n+2 ≤ k+1 at enough
      have hk : (n+2)/(n+2).minFac ≤ k := by omega
      rw [factorLoop, if_neg (by omega), correct, Nat.primeFactorsList_add_two]
      exact congrArg (List.cons _) (ih _ hk)

end TenSearch.Fast

namespace TenSearch.Fast

def factors (n : ℕ) : List ℕ := factorLoop minFac n n

@[simp] theorem factors_eq (n : ℕ) : factors n = n.primeFactorsList :=
  factorLoop_eq minFac minFac_eq n n (Nat.le_refl _)

def exponent (n p : ℕ) : ℕ := (factors n).count p

@[simp] theorem exponent_eq (n p : ℕ) : exponent n p = n.factorization p := by
  rw [exponent, factors_eq, Nat.primeFactorsList_count_eq]

end TenSearch.Fast

/- A verifier for the small primes allowed by the smooth-successor condition. -/

namespace OMA.Endpoint
open Finset
open TenSearch.Fast

def smallRow (z b : ℕ) (ks : List ℕ) (p : ℕ) : Bool :=
  if (p=3 ∨ p%3=1 ∨ p=b) ∧ p≠2 ∧ p≠17 ∧ p≠z ∧ 2≤p ∧
      (z=5 → ¬7∣p+1 ∧ ¬19∣p+1) ∧ minFac p = p then
    ks.contains p || !(factors (p+1)).all fun r =>
      decide (r=2 ∨ r=17 ∨ r=z ∨ (r∈ks ∧ ¬r^2∣p+1))
  else true

def smallBlock (z b : ℕ) (ks : List ℕ) (i : ℕ) : Bool :=
  (List.range' (128*i) 128).all (smallRow z b ks)

def smallVerified (z b : ℕ) (ks : List ℕ) : Bool :=
  (List.range 64).all (smallBlock z b ks)

def smallRatio (K : Finset ℕ) (b : ℕ) : ℚ :=
  (1+1/4096:ℚ)*(1+1/289)*(1+1/625)*(∏p∈K,(1+1/(p:ℚ)))*
    (8193/8191)^K.card*(if b=23 then 1 else 21/20)*(1006/1000)

theorem smallClosed {z b : ℕ} {ks : List ℕ} (hc : smallVerified z b ks = true)
    (p : ℕ) (lp : p≤8191) (pp : p.Prime) (no2 : p≠2) (no17 : p≠17) (nz : p≠z)
    (mode : p=3 ∨ p%3=1 ∨ p=b) (exclude : z=5 → ¬7∣p+1 ∧ ¬19∣p+1)
    (support : ∀ r∈(p+1).primeFactors,
      r=2 ∨ r=17 ∨ r=z ∨ (r∈ks.toFinset ∧ ¬r^2∣p+1)) : p∈ks.toFinset := by
  have chunk : p/128 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have good := List.all_eq_true.mp hc (p/128) chunk
  have hit : p ∈ List.range' (128*(p/128)) 128 := List.mem_range'_1.mpr (by omega)
  have row := List.all_eq_true.mp good p hit
  have gate : (p=3 ∨ p%3=1 ∨ p=b) ∧ p≠2 ∧ p≠17 ∧ p≠z ∧ 2≤p ∧
      (z=5 → ¬7∣p+1 ∧ ¬19∣p+1) ∧ minFac p = p :=
    ⟨mode,no2,no17,nz,pp.two_le,exclude,(minFac_eq p).trans pp.minFac_eq⟩
  have all : ((factors (p+1)).all fun r => decide (r=2 ∨ r=17 ∨ r=z ∨ (r∈ks ∧ ¬r^2∣p+1))) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    apply decide_eq_true
    have hr' : r∈(p+1).primeFactorsList := factors_eq _ ▸ hr
    have sup := support r (List.mem_toFinset.mpr hr')
    simpa only [List.mem_toFinset] using sup
  rw [smallRow, if_pos gate, all] at row
  simpa only [Bool.not_true, Bool.or_false, List.contains_iff_mem, List.mem_toFinset] using row

end OMA.Endpoint

namespace OMA.Endpoint

def ks5_23 : List ℕ := [3, 7, 19, 23, 31, 61, 67, 79, 127, 157, 199, 229, 271, 313, 367, 397, 457, 487, 499, 541, 577, 619, 631, 733, 919, 991, 997, 1087, 1153, 1237, 1249, 1279, 1471, 1549, 1579, 1699, 1831, 1951, 1993, 1999, 2143, 2311, 2473, 2503, 2539, 2557, 2719, 2851, 3049, 3967, 4153, 4327, 4621, 4951, 4999, 5023, 5077, 5113, 5119, 5419, 5437, 5701, 5749, 5779, 6163, 6199, 6367, 7129, 7351, 7873, 7927, 7933, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks5_23_verified : smallVerified 5 23 ks5_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks5_23_bound : smallRatio ks5_23.toFinset 23 < 2 := by decide +kernel

theorem ks5_23_23 : 23=23 → 23∈ks5_23.toFinset := by decide

end OMA.Endpoint

namespace OMA.Endpoint

def ks5_0 : List ℕ := [3, 7, 19, 31, 61, 67, 79, 127, 157, 199, 271, 313, 397, 487, 499, 541, 577, 619, 631, 991, 997, 1087, 1153, 1237, 1249, 1279, 1549, 1579, 1699, 1951, 1993, 1999, 2143, 2311, 2473, 2503, 2539, 2557, 2719, 3049, 3967, 4153, 4327, 4621, 4951, 4999, 5023, 5077, 5113, 5119, 5419, 5437, 5779, 6199, 6367, 7873, 7927, 7933, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks5_0_verified : smallVerified 5 0 ks5_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks5_0_bound : smallRatio ks5_0.toFinset 0 < 2 := by decide +kernel

theorem ks5_0_23 : 0=23 → 23∈ks5_0.toFinset := by decide

end OMA.Endpoint

namespace OMA.Endpoint

def ks41761_23 : List ℕ := [3, 7, 13, 23, 31, 61, 67, 103, 127, 181, 223, 271, 367, 433, 487, 541, 577, 643, 727, 733, 823, 853, 883, 937, 991, 1087, 1153, 1447, 1453, 1471, 1663, 1741, 1777, 1783, 1873, 1951, 2143, 2311, 2677, 2851, 3121, 3301, 3463, 3583, 3793, 3967, 4153, 4327, 4621, 4783, 5641, 5701, 5791, 6163, 6343, 6823, 6967, 7573, 7873, 7927, 7933, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks41761_23_verified : smallVerified 41761 23 ks41761_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks41761_23_bound : smallRatio ks41761_23.toFinset 23 < 2 := by decide +kernel

theorem ks41761_23_23 : 23=23 → 23∈ks41761_23.toFinset := by decide

end OMA.Endpoint

namespace OMA.Endpoint

def ks41761_0 : List ℕ := [3, 7, 13, 31, 61, 67, 103, 127, 181, 223, 271, 433, 487, 541, 577, 727, 823, 853, 883, 937, 991, 1087, 1153, 1447, 1453, 1663, 1741, 1777, 1783, 1873, 1951, 2143, 2311, 2677, 3121, 3301, 3463, 3583, 3793, 3967, 4153, 4327, 4621, 5641, 5791, 6343, 6823, 6967, 7573, 7873, 7927, 7933, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks41761_0_verified : smallVerified 41761 0 ks41761_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ks41761_0_bound : smallRatio ks41761_0.toFinset 0 < 2 := by decide +kernel

theorem ks41761_0_23 : 0=23 → 23∈ks41761_0.toFinset := by decide

end OMA.Endpoint

/- A finite certificate for each smooth-base and exceptional-prime case. -/

namespace OMA.Endpoint
open Finset

theorem small_certificate {z b : ℕ} (hz : z=5 ∨ z=41761) (hb : b=23 ∨ b=0) :
    ∃ K : Finset ℕ, (b=23 → 23∈K) ∧
      (∀ p : ℕ, p≤8191 → p.Prime → p≠2 → p≠17 → p≠z → (p=3 ∨ p%3=1 ∨ p=b) →
        (z=5 → ¬7∣p+1 ∧ ¬19∣p+1) →
        (∀r∈(p+1).primeFactors, r=2 ∨ r=17 ∨ r=z ∨ (r∈K ∧ ¬r^2∣p+1)) → p∈K) ∧
      (1+1/4096:ℚ)*(1+1/289)*(1+1/625)*(∏p∈K,(1+1/(p:ℚ)))*
        (8193/8191)^K.card*(if b=23 then 1 else 21/20)*(1006/1000)<2 := by
  rcases hz with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨ks5_23.toFinset, ks5_23_23, smallClosed ks5_23_verified, ks5_23_bound⟩
  · exact ⟨ks5_0.toFinset, ks5_0_23, smallClosed ks5_0_verified, ks5_0_bound⟩
  · exact ⟨ks41761_23.toFinset, ks41761_23_23, smallClosed ks41761_23_verified, ks41761_23_bound⟩
  · exact ⟨ks41761_0.toFinset, ks41761_0_23, smallClosed ks41761_0_verified, ks41761_0_bound⟩

end OMA.Endpoint



/- Euler-product splitting and uniqueness of the source of a simple odd prime. -/

open Finset
open scoped Classical

namespace OMA.Endpoint
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev ordinary (n z : ℕ) := (((n.primeFactors.erase 2).erase 17).erase z)

private lemma ordinary_entry {n z p : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hp : p ∈ ordinary n z) : p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := by
  obtain ⟨hz, h⟩ := Finset.mem_erase.mp hp
  obtain ⟨hs, h⟩ := Finset.mem_erase.mp h
  obtain ⟨h2, mem⟩ := Finset.mem_erase.mp h
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := pr.factorization_pos_of_dvd upn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have bound : ¬ 2 ≤ n.factorization p := by
    intro he
    have hin := (rep p).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization upn.2.ne').mpr he⟩
    simp [hz,hs] at hin
  exact ⟨pr,h2,by omega⟩

private lemma ordinary_mem_source {n z p : ℕ} (hp : p ∈ ordinary n z) : p ∈ n.primeFactors :=
  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))

private lemma budget {n c : ℕ} (upn : Erdos1052.IsUnitaryPerfect n) (c2 : c ≠ 2)
    (simple : n.factorization c = 1) :
    (∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization c) = 1 := by
  have he := congrArg (fun x : ℕ => x.factorization c) (prod_eq_two_mul upn)
  simpa only [Nat.factorization_prod (fun p (_ : p ∈ n.primeFactors) => by positivity :
    ∀ p ∈ n.primeFactors, 1 + p^n.factorization p ≠ 0), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) upn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm c2, if_false, simple,zero_add] using he

theorem ordinary_facts {n z : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    (∀ p∈ordinary n z, p.Prime ∧ p≠2 ∧ n.factorization p=1) ∧
    (∀ p∈ordinary n z, ∀ r : ℕ, r.Prime → r∣p+1 → r=2 ∨ r=17 ∨ r=z ∨ r∈ordinary n z) ∧
    (∀ c∈ordinary n z, ∀ p∈ordinary n z, ∀ r∈ordinary n z, c∣p+1 → c∣r+1 → p=r) ∧
    (∀ p∈ordinary n z, ∀ c∈ordinary n z, ¬ c^2∣p+1) := by
  classical
  have simple := fun p (hp : p ∈ ordinary n z) => ordinary_entry upn rep hp
  let w (c p : ℕ) := (1 + p ^ n.factorization p).factorization c
  have one {c p : ℕ} (hc : c∈ordinary n z) (hp : p∈ordinary n z) (d : c ∣ p+1) : 1 ≤ w c p := by
    dsimp [w]
    rw [(simple p hp).2.2,pow_one,add_comm]
    exact (simple c hc).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
  refine ⟨simple, ?_, ?_, ?_⟩
  · intro p hp r pr d
    by_cases h2 : r=2
    · exact Or.inl h2
    by_cases h17 : r=17
    · exact Or.inr (Or.inl h17)
    by_cases hz : r=z
    · exact Or.inr (Or.inr (Or.inl hz))
    have he : r ∣ 1+p^n.factorization p := by simpa [(simple p hp).2.2,add_comm] using d
    have all := he.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) (ordinary_mem_source hp))
    rw [prod_eq_two_mul upn] at all
    have hd := (pr.dvd_mul.mp all).resolve_left fun h => h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    exact Or.inr (Or.inr (Or.inr (by simp [ordinary,h2,h17,hz,Nat.mem_primeFactors,pr,hd,upn.2.ne'])))
  · intro c hc p hp r hr dp dr
    by_contra ne
    have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset (ordinary_mem_source hp) (Finset.singleton_subset_iff.mpr (ordinary_mem_source hr))
    have bound := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := w c) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne,budget upn (simple c hc).2.1 (simple c hc).2.2] at bound
    have posp := one hc hp dp
    have posr := one hc hr dr
    omega
  · intro p hp c hc bad
    have bound := Finset.single_le_sum (f := w c) (fun _ _ => Nat.zero_le _) (ordinary_mem_source hp)
    have large := ((simple c hc).1.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp bad
    rw [budget upn (simple c hc).2.1 (simple c hc).2.2] at bound
    simp [w,(simple p hp).2.2,add_comm] at bound
    exact (by decide : ¬2 ≤ 1) (large.trans bound)

theorem full_abundancy {n z a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4)
    (rep : ∀p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zp : z.Prime) (z17 : z≠17) :
    (2:ℚ) = (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^(n.factorization 17))*
      (1+1/(z:ℚ)^(n.factorization z))*(∏p∈ordinary n z, (1+1/(p:ℚ))) := by
  classical
  let w (p : ℕ) := 1+(1:ℚ)/(p:ℚ)^n.factorization p
  have a2 : n.factorization 2 = a := by simpa [Nat.factorization_def _ Nat.prime_two] using aval
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, a2]
    omega
  have mem {p : ℕ} (hp : p ∈ ({17,z}:Finset ℕ)) : p ∈ n.primeFactors := by
    obtain ⟨pr,_,d⟩ := (rep p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans d,upn.2.ne'⟩
  have ms : 17 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,mem (by simp)⟩
  have mz : z ∈ (n.primeFactors.erase 2).erase 17 := Finset.mem_erase.mpr ⟨z17,
    Finset.mem_erase.mpr ⟨((rep z).mp (by simp)).2.1,
      Nat.mem_primeFactors.mpr ⟨zp, Nat.dvd_of_mem_primeFactors (mem (by simp)), upn.2.ne'⟩⟩⟩
  have core : ∏p∈n.primeFactors,w p = 2 := by
    have numer : (∏p∈n.primeFactors, (1+(p:ℚ)^n.factorization p)) = 2*n := by
      exact_mod_cast prod_eq_two_mul upn
    have denom : (∏p∈n.primeFactors, (p:ℚ)^n.factorization p) = n := by
      exact_mod_cast prod_primeFactors_pow_self upn.2.ne'
    have term p (hm : p∈n.primeFactors) : w p=(1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hm).ne_zero
      dsimp [w]
      field_simp
      ring
    rw [prod_congr rfl term,prod_div_distrib,numer,denom]
    have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast upn.2.ne'
    field_simp
  rw [←mul_prod_erase _ w h2,←mul_prod_erase _ w ms,←mul_prod_erase _ w mz] at core
  have each : (∏p∈ordinary n z,w p) = (∏p∈ordinary n z,(1+1/(p:ℚ))) := by
    apply prod_congr rfl
    intro p hm
    simp [w,(ordinary_entry upn rep hm).2.2]
  change w 2*(w 17*(w z*∏p∈ordinary n z,w p))=2 at core
  rw [each] at core
  simpa [w,a2,mul_assoc] using core.symm


theorem ordinary_smooth {n z q : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hq : q∈ordinary n z) (noOrd : ∀ r ∈ ordinary n z, ¬r∣q+1)
    (zp : z.Prime) (z17 : z ≠ 17) :
    ∃ i j k : ℕ, 1 ≤ i ∧ q+1 = 2^i * 17^j * z^k := by
  classical
  let m := q+1
  have pos : m ≠ 0 := Nat.succ_ne_zero q
  obtain ⟨qp,q2,_⟩ := ordinary_entry upn rep hq
  have even : 2 ∣ m := by
    have odd := qp.odd_of_ne_two q2
    rw [Nat.odd_iff] at odd
    dsimp [m]
    omega
  have sub : m.primeFactors ⊆ ({2,17,z} : Finset ℕ) := by
    intro p hm
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hm
    have h := (ordinary_facts upn rep).2.1 q hq p pr d
    rcases h with rfl | rfl | rfl | hr
    · simp
    · simp
    · simp
    · exact (noOrd p hr d).elim
  have z2 := ((rep z).mp (by simp)).2.1
  refine ⟨m.factorization 2,m.factorization 17,m.factorization z,
    Nat.prime_two.factorization_pos_of_dvd pos even, ?_⟩
  change m = _
  calc
    m = ∏ p ∈ m.primeFactors, p^(m.factorization p) := (prod_primeFactors_pow_self pos).symm
    _ = ∏ p ∈ ({2,17,z} : Finset ℕ), p^(m.factorization p) := by
      apply Finset.prod_subset sub
      intro x _ nx
      have e : m.factorization x=0 := by
        rw [←Nat.support_factorization,Finsupp.mem_support_iff] at nx
        exact not_not.mp nx
      simp [e]
    _ = _ := by simp [Finset.prod_insert,Ne.symm z2,Ne.symm z17,mul_assoc]

private theorem seed41761 {n : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p∈({17,5}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (phase : padicValNat 2 (n.factorization 17) = 2) : 41761 ∈ ordinary n 5 := by
  have cp : Nat.Prime 41761 := by norm_num1
  have c17 := (rep 17).mp (by simp)
  have d17 : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans c17.2.2
  let e := n.factorization 17
  have ep : 0 < e := c17.1.factorization_pos_of_dvd upn.2.ne' d17
  let u := e / 2 ^ (e.factorization 2)
  have nd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ep.ne'
  have e2 : e.factorization 2=2 := by simpa [e,Nat.factorization_def _ Nat.prime_two] using phase
  have eu : 2^2 * u = e := calc
    2^2 * u = 2^(e.factorization 2)*u := by rw [e2]
    _ = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have dx := hu.nat_add_dvd_pow_add_pow (17^(2^2)) 1
  rw [one_pow,←pow_mul,eu] at dx
  have d : 41761 ∣ 1+17^e := by
    rw [add_comm]
    exact (by decide : 41761 ∣ 17^(2^2)+1).trans dx
  have m17 := Nat.mem_primeFactors.mpr ⟨c17.1,d17,upn.2.ne'⟩
  have all := d.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) m17)
  rw [prod_eq_two_mul upn] at all
  have dn := (cp.dvd_mul.mp all).resolve_left (by decide : ¬41761∣2)
  have mem := Nat.mem_primeFactors.mpr ⟨cp,dn,upn.2.ne'⟩
  simpa [ordinary] using mem

theorem core_guard {n z : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (z5 : z=5) (phase : padicValNat 2 (n.factorization 17)=2) :
    ∀ p∈ordinary n z, p≤8191 → ¬7∣p+1 ∧ ¬19∣p+1 := by
  subst z
  have m := seed41761 upn rep phase
  have fs := ordinary_facts upn rep
  intro p hp bound
  have exclude {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h17 : c ≠ 17) (h5 : c ≠ 5)
      (div : c ∣ 41761+1) : ¬c ∣ p+1 := by
    intro d
    have mc : c ∈ ordinary n 5 := (((fs.2.1 41761 m c hc div).resolve_left h2).resolve_left h17).resolve_left h5
    have eq := fs.2.2.1 c mc p hp 41761 m d div
    omega
  exact ⟨exclude (by decide) (by decide) (by decide) (by decide) (by decide),
    exclude (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end OMA.Endpoint

namespace OMA.Endpoint
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open scoped Classical
private abbrev wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
private abbrev env (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

theorem charge {S K : Finset ℕ} {z q : ℕ} {Q : ℚ}
    (sp : ∀p∈S,p.Prime ∧ p≠2)
    (unique : ∀c∈S,∀p∈S,∀r∈S,c∣p+1 → c∣r+1 → p=r)
    (short : ∀p∈S, p≤8191 → p≠q → (∀r∈S,r∣p+1 → r∈K) → p∈K)
    (smooth : ∀p∈S,(∀r∈S,¬r∣p+1) → ∃ i j k : ℕ, 1 ≤ i ∧ p+1=2^i*17^j*z^k)
    (tail : ∀ T : Finset ℕ, (∀p∈T,8191 < p ∧ ∃i j k:ℕ,1 ≤ i ∧ p+1=2^i*17^j*z^k) →
      (∏ p∈T,((p+1:ℕ):ℚ)/((p:ℚ)-1))≤1006/1000)
    (Q1 : 1≤Q) (Qq : q∈K ∨ env q≤Q) :
    (∏p∈S,wt p) ≤ (∏p∈K,wt p)*(8193/8191)^K.card*Q*(1006/1000) := by
  classical
  let T := S \ K
  have ts {p : ℕ} (hp : p∈T) : p∈S := (mem_sdiff.mp hp).1
  have tn {p : ℕ} (hp : p∈T) : p∉K := (mem_sdiff.mp hp).2
  have tw {p : ℕ} (hp : p∈S) : 2≤p := (sp p hp).1.two_le
  let f (p : ℕ) := if h : ∃r∈T,r∣p+1 then h.choose else 0
  have yes {p : ℕ} (h : ∃r∈T,r∣p+1) : f p∈T ∧ f p∣p+1 := by
    simp only [f,dif_pos h]; exact h.choose_spec
  have zer : 0∉T := fun e => (Nat.not_prime_zero ((sp _ (ts e)).1))
  have fdiv {p : ℕ} (m : f p∈T) : f p∣p+1 := by
    by_cases h : ∃r∈T,r∣p+1
    · exact (yes h).2
    · simp [f,h,zer] at m
  have twice {c p : ℕ} (mc : c∈S) (mp : p∈S) (d : c∣p+1) : 2*c≤p+1 := by
    obtain ⟨k,hk⟩ := d
    have po := (sp p mp).1.odd_of_ne_two (sp p mp).2
    have co := (sp c mc).1.odd_of_ne_two (sp c mc).2
    have even : Even (c*k) := hk ▸ po.add_one
    have ko : Even k := (Nat.even_mul.mp even).resolve_left (fun he => by have h1 := Nat.odd_iff.mp co; have h2 := Nat.even_iff.mp he; omega)
    have pp := (sp p mp).1.pos
    have kp : k≠0 := by intro e; rw [e,mul_zero] at hk; omega
    have kt : 2≤k := by have := Nat.even_iff.mp ko; omega
    simpa only [Nat.mul_comm 2 c,←hk] using Nat.mul_le_mul_left c kt
  let L := T.filter (fun p => f p∉T)
  have paths : ∏p∈T,wt p ≤ ∏p∈L,env p := by
    apply path_bound f env T.card T rfl (fun p hp => (sp p (ts hp)).1.pos)
    · intro p hp m
      have h := twice (ts m) (ts hp) (fdiv m); have h2 := tw (ts m); omega
    · intro p hp r hr fm eq
      apply unique _ (ts fm) _ (ts hp) _ (ts hr) (fdiv fm)
      rw [eq]; exact fdiv (eq ▸ fm)
    · exact fun p hp => one_add_le_B (tw (ts hp))
    · exact fun p hp hf => B_step (tw (ts hf)) (twice (ts hf) (ts hp) (fdiv hf))
  have lx {p : ℕ} (hp : p∈L) : p∈T := (mem_filter.mp hp).1
  have children {p : ℕ} (hp : p∈L) (r : ℕ) (hr : r∈S) (d : r∣p+1) : r∈K := by
    by_contra bad
    have m := (yes (p:=p) ⟨r,mem_sdiff.mpr ⟨hr,bad⟩,d⟩).1
    exact (mem_filter.mp hp).2 m
  have hi {p : ℕ} (hp : p∈L) (nq : p≠q) : 8191<p := by
    by_contra! small
    exact tn (lx hp) (short p (ts (lx hp)) small nq (children hp))
  let V := L.erase q
  have vl {p : ℕ} (hp : p∈V) : p∈L := mem_of_mem_erase hp
  have vbig {p : ℕ} (hp : p∈V) : 8191<p := hi (vl hp) (ne_of_mem_erase hp)
  have nonneg {p : ℕ} (hp : p∈L) : 0≤env p := B_nonneg (by have := tw (ts (lx hp)); omega)
  have splitq : (∏p∈L,env p) ≤ Q*(∏p∈V,env p) := by
    by_cases m : q∈L
    · rw [←mul_prod_erase L env m]
      exact mul_le_mul_of_nonneg_right (Qq.resolve_left (tn (lx m))) (prod_nonneg fun p hp => nonneg (vl hp))
    · have eq : V=L := erase_eq_of_notMem m
      rw [eq]; exact le_mul_of_one_le_left (prod_nonneg fun p hp => nonneg hp) Q1
  let U := V.filter (fun p => ∃r∈S,r∣p+1)
  let R := V.filter (fun p => ¬∃r∈S,r∣p+1)
  have card : U.card≤K.card := by
    let g (p : ℕ) (hp : p∈U) := (mem_filter.mp hp).2.choose
    have spec (p : ℕ) (hp : p∈U) : g p hp∈S ∧ g p hp∣p+1 := (mem_filter.mp hp).2.choose_spec
    apply card_le_card_of_injOn (fun p => if m:p∈U then g p m else 0)
    · intro p hp
      change p∈U at hp
      change (if m:p∈U then g p m else 0)∈K
      rw [dif_pos hp]
      exact children (vl (mem_filter.mp hp).1) _ (spec p hp).1 (spec p hp).2
    · intro p hp r hr eq
      change p∈U at hp; change r∈U at hr
      change (if m:p∈U then g p m else 0)=(if m:r∈U then g r m else 0) at eq
      rw [dif_pos hp,dif_pos hr] at eq
      exact unique _ (spec p hp).1 _ (ts (lx (vl (mem_filter.mp hp).1))) _ (ts (lx (vl (mem_filter.mp hr).1)))
        (spec p hp).2 (eq.symm ▸ (spec r hr).2)
  have ub : (∏p∈U,env p)≤(8193/8191)^K.card := by
    apply prod_le_pow_of_card (by norm_num) _ card
    intro p hp
    have pv := (mem_filter.mp hp).1
    refine ⟨nonneg (vl pv),?_⟩
    convert (B_anti (a:=8192) (by decide) (vbig pv)) using 1 <;> norm_num [env]
  have rb : (∏p∈R,env p)≤1006/1000 := by
    have bb := tail R (fun p hp => ⟨vbig (mem_filter.mp hp).1,smooth _ (ts (lx (vl (mem_filter.mp hp).1)))
       (fun r hr d => (mem_filter.mp hp).2 ⟨r,hr,d⟩)⟩)
    simpa only [Nat.cast_add,Nat.cast_one] using bb
  have eq : (∏ p∈U,env p)*(∏ p∈R,env p)=∏p∈V,env p := prod_filter_mul_prod_filter_not ..
  have vb : (∏ p∈V,env p) ≤ (8193/8191)^K.card*(1006/1000) := by
    rw [←eq]
    exact mul_le_mul ub rb (prod_nonneg fun p hp => nonneg (vl (mem_filter.mp hp).1)) (by positivity)
  have kb : (∏p∈S∩K,wt p) ≤ ∏p∈K,wt p :=
    prod_le_prod_of_subset_of_one_le (f:=wt) inter_subset_right (fun p _ => by dsimp [wt]; positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  calc
    (∏p∈S,wt p) = (∏p∈S∩K,wt p)*(∏p∈T,wt p) := by
      exact (prod_inter_mul_prod_sdiff S K wt).symm
    _ ≤ (∏p∈K,wt p)*(Q*((8193/8191)^K.card*(1006/1000))) :=
      mul_le_mul kb (paths.trans (splitq.trans (mul_le_mul_of_nonneg_left vb (by linarith))))
        (prod_nonneg fun p _ => by dsimp [wt]; positivity) (prod_nonneg fun p _ => by dsimp [wt]; positivity)
    _ = _ := by ring
end OMA.Endpoint

namespace OMA.Endpoint
open Finset
open scoped Classical
private theorem fixed_bound {a z t v : ℕ} (ha : 12≤a) (h17 : 2≤t) (hz : 625≤z^v) :
    (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^t)*(1+1/(z:ℚ)^v) ≤
    (1+1/4096:ℚ)*(1+1/289)*(1+1/625) := by
  have h1 : (4096 : ℚ)≤2^a := by
    calc (4096:ℚ)=2^12 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  have h2 : (289 : ℚ)≤17^t := by
    calc (289:ℚ)=17^2 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) h17
  have h3 : (625:ℚ)≤(z:ℚ)^v := by exact_mod_cast hz
  gcongr

theorem mass_obstruction {n z q a : ℕ} {K : Finset ℕ} {Q : ℚ}
    (upn : Erdos1052.IsUnitaryPerfect n) (aval : padicValNat 2 n=a)
    (rep : ∀p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zp : z.Prime) (z17 : z≠17) (a4 : a%8=4) (ha : 12≤a)
    (hzv : 625≤z^(n.factorization z))
    (Q1 : 1≤Q) (QQ : q∈K ∨ ((q:ℚ)+1)/((q:ℚ)-1)≤Q)
    (short : ∀p∈ordinary n z,p≤8191 → p≠q → (∀r∈ordinary n z,r∣p+1 → r∈K) → p∈K)
    (smooth : ∀p∈ordinary n z,(∀r∈ordinary n z,¬r∣p+1) →
      ∃ i j k : ℕ, 1 ≤ i ∧ p+1=2^i*17^j*z^k)
    (tail : ∀ T : Finset ℕ, (∀p∈T,8191 < p ∧ ∃i j k:ℕ,1 ≤ i ∧ p+1=2^i*17^j*z^k) →
       (∏p∈T,((p+1:ℕ):ℚ)/((p:ℚ)-1))≤1006/1000)
    (test : (1+1/4096:ℚ)*(1+1/289)*(1+1/625)*(∏p∈K,(1+1/(p:ℚ)))*
      (8193/8191)^K.card*Q*(1006/1000)<2) : False := by
  let S := ordinary n z
  obtain ⟨ord,_,uniq,_⟩ := ordinary_facts upn rep
  have weights := charge (S:=S) (K:=K) (q:=q) (Q:=Q) (fun p h => ⟨(ord p h).1,(ord p h).2.1⟩) uniq short smooth tail Q1 QQ
  have eq := full_abundancy upn aval a4 rep zp z17
  have square := ((rep 17).mp (by simp)).2.2
  have v17 := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization upn.2.ne').mp square
  have fixed := fixed_bound ha v17 hzv
  have nonneg : (0:ℚ)≤∏p∈S,(1+1/(p:ℚ)) := prod_nonneg fun p _ => by positivity
  have bound := mul_le_mul fixed weights nonneg (by norm_num : 0≤(1+1/4096:ℚ)*(1+1/289)*(1+1/625))
  change (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^n.factorization 17)*(1+1/(z:ℚ)^n.factorization z)*
      (∏p∈ordinary n z, (1+1/(p:ℚ))) ≤ _ at bound
  rw [←eq] at bound
  simp only [mul_assoc] at test bound
  exact (not_lt_of_ge bound) test

theorem endpoint_contradiction {n z q a b : ℕ} {K : Finset ℕ}
    (upn : Erdos1052.IsUnitaryPerfect n) (aval : padicValNat 2 n=a)
    (rep : ∀p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zp : z.Prime) (z17 : z≠17) (a4 : a%8=4) (ha : 12≤a)
    (hzv : 625≤z^(n.factorization z))
    (uq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q)
    (mode : (b=23 ∧ q=23) ∨ (b=0 ∧ 41≤q))
    (contains : b=23 → 23∈K)
    (small : ∀p : ℕ, p≤8191 → p.Prime → p≠2 → p≠17 → p≠z → (p=3 ∨ p%3=1 ∨ p=b) →
      (z=5 → ¬7∣p+1 ∧ ¬19∣p+1) →
      (∀r∈(p+1).primeFactors, r=2 ∨ r=17 ∨ r=z ∨ (r∈K ∧ ¬r^2∣p+1)) → p∈K)
    (test : (1+1/4096:ℚ)*(1+1/289)*(1+1/625)*(∏p∈K,(1+1/(p:ℚ)))*
      (8193/8191)^K.card*(if b=23 then 1 else 21/20)*(1006/1000)<2)
    (guard : z=5 → ∀p∈ordinary n z,p≤8191 → ¬7∣p+1 ∧ ¬19∣p+1)
    (smooth : ∀p∈ordinary n z,(∀r∈ordinary n z,¬r∣p+1) →
      ∃ i j k : ℕ, 1 ≤ i ∧ p+1=2^i*17^j*z^k)
    (tail : ∀ T : Finset ℕ, (∀p∈T,8191 < p ∧ ∃i j k:ℕ,1 ≤ i ∧ p+1=2^i*17^j*z^k) →
       (∏p∈T,((p+1:ℕ):ℚ)/((p:ℚ)-1))≤1006/1000) : False := by
  let S := ordinary n z
  let Q : ℚ := if b=23 then 1 else 21/20
  obtain ⟨ord,close,uniq,one⟩ := ordinary_facts upn rep
  have short (p : ℕ) (hp : p∈S) (bound : p≤8191) (ex : p≠q)
      (next : ∀r∈S,r∣p+1 → r∈K) : p∈K := by
    obtain ⟨pp,p2,ep⟩ := ord p hp
    obtain ⟨pnz,hm⟩ := mem_erase.mp hp
    obtain ⟨p17,hm⟩ := mem_erase.mp hm
    have pn := mem_of_mem_erase hm
    have residue : p=3 ∨ p%3=1 ∨ p=b := by
      by_cases d : 3∣p
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
      · have ne : p%3≠0 := fun h => d (Nat.dvd_of_mod_eq_zero h)
        have n2 : p%3≠2 := fun h => ex (uq p pn h (by simp [ep]))
        exact Or.inr (Or.inl (by omega))
    apply small p bound pp p2 p17 pnz residue (fun e => guard e p hp bound)
    intro r hr
    obtain ⟨rp,dd,_⟩ := Nat.mem_primeFactors.mp hr
    rcases close p hp r rp dd with e|e|e|rr
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr ⟨next _ rr dd,one p hp r rr⟩))
  have Q1 : 1≤Q := by dsimp [Q]; split <;> norm_num
  have QQ : q∈K ∨ ((q:ℚ)+1)/((q:ℚ)-1)≤Q := by
    rcases mode with ⟨b23,rfl⟩|⟨b0,gt⟩
    · exact Or.inl (contains b23)
    · right
      have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=41) (by decide) gt
      norm_num [Q,b0] at this ⊢
      exact this
  exact mass_obstruction upn aval rep zp z17 a4 ha hzv Q1 QQ short smooth tail test

end OMA.Endpoint

namespace OMA.Endpoint
open Finset

/-- In the endpoint cases, a binary exponent greater than four forces the larger
second core and pins down the exceptional simple prime. -/
theorem endpoint_core {n z q a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4) (big : 1<a/4)
    (rep : ∀p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zp : z.Prime) (z17 : z≠17)
    (qmem : q∈n.primeFactors) (qres : q%9=5) (qone : n.factorization q=1)
    (uq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q)
    (phase : padicValNat 2 (n.factorization 17)=2)
    (zs : z=5 ∨ z=41761) (zlow : z=5 → 4≤padicValNat 2 (n.factorization z)) :
    z=41761 ∧ q=5 := by
  have square := ((rep z).mp (by simp)).2.2
  have ztwo := (zp.pow_dvd_iff_le_factorization upn.2.ne').mp square
  have hzv : 625≤z^(n.factorization z) := by
    rcases zs with rfl|rfl
    · have d4 : 2^4 ∣ n.factorization 5 :=
        (pow_dvd_pow 2 (zlow rfl)).trans pow_padicValNat_dvd
      have lo := Nat.le_of_dvd (by omega : 0<n.factorization 5) d4
      exact Nat.pow_le_pow_right (by decide : 0<5) (by omega : 4≤n.factorization 5)
    · calc 625≤41761^2 := by decide
           _ ≤ _ := Nat.pow_le_pow_right (by decide) ztwo
  have qeq : q=5 := by
    by_contra bad
    have pp := Nat.prime_of_mem_primeFactors qmem
    have modes : q=23 ∨ 41≤q := by
      by_cases large : 41≤q
      · exact Or.inr large
      · have vals : q=14 ∨ q=23 ∨ q=32 := by omega
        rcases vals with rfl|e|rfl
        · exact ((by decide : ¬Nat.Prime 14) pp).elim
        · exact Or.inl e
        · exact ((by decide : ¬Nat.Prime 32) pp).elim
    let b := if q=23 then 23 else 0
    have hb : b=23 ∨ b=0 := by dsimp [b]; split <;> simp
    obtain ⟨K,c23,small,test⟩ := small_certificate zs hb
    apply endpoint_contradiction (a:=a) (b:=b) (q:=q) (K:=K) upn aval rep zp z17 a4 (by omega) hzv uq _ c23 small test
    · intro eq
      exact core_guard upn rep eq phase
    · exact fun p hp h => ordinary_smooth upn rep hp h zp z17
    · exact SmoothTriple.smooth_tail zs
    · rcases modes with eq|large
      · exact Or.inl ⟨by simp [b,eq],eq⟩
      · exact Or.inr ⟨by simp [b,ne_of_gt (by omega : 23<q)],large⟩
  refine ⟨zs.resolve_left ?_,qeq⟩
  intro ze
  have eq : z=q := ze.trans qeq.symm
  rw [eq,qone] at ztwo
  omega
end OMA.Endpoint



/- Finite candidates when the ordinary prime 7 is absent from the surviving branch. -/

namespace OMA.Endpoint
open Finset
open TenSearch.Fast

def restrict19 (has19 : Bool) (p : ℕ) : Prop := if has19 then (5 ∣ p+1 → p=19) else p≠19

instance (b : Bool) (p : ℕ) : Decidable (restrict19 b p) := by
  unfold restrict19
  split <;> infer_instance

def sevenRow (has19 : Bool) (ks : List ℕ) (p : ℕ) : Bool :=
  if (p=3 ∨ p%3=1 ∨ p=5) ∧ p≠2 ∧ p≠17 ∧ p≠41761 ∧ 2≤p ∧ p≠7 ∧
      restrict19 has19 p ∧ minFac p = p then
    ks.contains p || !(factors (p+1)).all fun r =>
      decide (r=2 ∨ r=17 ∨ r=41761 ∨ (r∈ks ∧ ¬r^2∣p+1))
  else true

def sevenVerified (b : Bool) (ks : List ℕ) : Bool :=
  (List.range 64).all fun i => (List.range' (128*i) 128).all (sevenRow b ks)

theorem sevenClosed {b : Bool} {ks : List ℕ} (hc : sevenVerified b ks = true)
    (p : ℕ) (lp : p≤8191) (pp : p.Prime) (no2 : p≠2) (no17 : p≠17) (nz : p≠41761)
    (mode : p=3 ∨ p%3=1 ∨ p=5) (n7 : p≠7)
    (h19 : if b then 5∣p+1 → p=19 else p≠19)
    (support : ∀ r∈(p+1).primeFactors,
      r=2 ∨ r=17 ∨ r=41761 ∨ (r∈ks.toFinset ∧ ¬r^2∣p+1)) : p∈ks.toFinset := by
  have chunk : p/128 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have good := List.all_eq_true.mp hc (p/128) chunk
  have hit : p ∈ List.range' (128*(p/128)) 128 := List.mem_range'_1.mpr (by omega)
  have row := List.all_eq_true.mp good p hit
  have gate : (p=3 ∨ p%3=1 ∨ p=5) ∧ p≠2 ∧ p≠17 ∧ p≠41761 ∧ 2≤p ∧ p≠7 ∧
      restrict19 b p ∧ minFac p = p :=
    ⟨mode,no2,no17,nz,pp.two_le,n7,h19,(minFac_eq p).trans pp.minFac_eq⟩
  have all : ((factors (p+1)).all fun r => decide (r=2 ∨ r=17 ∨ r=41761 ∨ (r∈ks ∧ ¬r^2∣p+1))) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    apply decide_eq_true
    have hr' : r∈(p+1).primeFactorsList := factors_eq _ ▸ hr
    have sup := support r (List.mem_toFinset.mpr hr')
    simpa only [List.mem_toFinset] using sup
  rw [sevenRow, if_pos gate, all] at row
  simpa only [Bool.not_true, Bool.or_false, List.contains_iff_mem, List.mem_toFinset] using row

end OMA.Endpoint

namespace OMA.Endpoint
open Finset

def without19 : List ℕ := [3, 5, 31, 61, 67, 79, 127, 157, 271, 313, 487, 541, 577, 619, 631, 991, 1087, 1153, 1237, 1279, 1579, 1951, 2143, 2311, 2473, 2503, 2539, 2557, 2719, 3967, 4153, 4327, 4621, 4951, 5023, 5077, 5113, 5119, 5419, 5437, 5779, 7873, 7927, 7933, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem without19_check : sevenVerified false without19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem without19_ratio : smallRatio without19.toFinset 23 < 2 := by decide +kernel

def with19 : List ℕ := [3, 5, 19, 31, 37, 61, 67, 73, 127, 151, 271, 487, 541, 577, 607, 991, 1087, 1153, 1213, 1291, 1951, 2143, 2293, 2311, 3967, 4153, 4327, 4513, 4621, 4831, 4957, 5167, 5623, 5737, 7873, 7927, 7933, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem with19_check : sevenVerified true with19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem with19_ratio : smallRatio with19.toFinset 23 < 2 := by decide +kernel

theorem seven_certificate (has19 : Bool) :
    ∃ K : Finset ℕ, 5∈K ∧
      (∀ p : ℕ, p≤8191 → p.Prime → p≠2 → p≠17 → p≠41761 → (p=3 ∨ p%3=1 ∨ p=5) →
        p≠7 → (if has19 then 5∣p+1 → p=19 else p≠19) →
        (∀r∈(p+1).primeFactors, r=2 ∨ r=17 ∨ r=41761 ∨ (r∈K ∧ ¬r^2∣p+1)) → p∈K) ∧
      (1+1/4096:ℚ)*(1+1/289)*(1+1/625)*(∏p∈K,(1+1/(p:ℚ)))*
        (8193/8191)^K.card*(1006/1000)<2 := by
  cases has19
  · exact ⟨without19.toFinset,by decide,sevenClosed without19_check,by simpa [smallRatio] using without19_ratio⟩
  · exact ⟨with19.toFinset,by decide,sevenClosed with19_check,by simpa [smallRatio] using with19_ratio⟩

end OMA.Endpoint

namespace OMA.Endpoint
open Finset
open scoped Classical

/-- Omitting seven is impossible in the surviving endpoint; if nineteen is
present, it consumes five's unique incoming source. -/
theorem seven_forced {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4) (big : 1<a/4)
    (rep : ∀p,p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (qm : 5∈n.primeFactors) (uq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) :
    7∈ordinary n 41761 := by
  classical
  let S := ordinary n 41761
  obtain ⟨ord,close,uniq,one⟩ := ordinary_facts upn rep
  by_contra absent
  let t := decide (19∈S)
  obtain ⟨K,k5,small,test⟩ := seven_certificate t
  have o5 : 5∈S := by simpa [S,ordinary] using qm
  have short (p : ℕ) (hp : p∈S) (bound : p≤8191) (ex : p≠5)
      (next : ∀r∈S,r∣p+1 → r∈K) : p∈K := by
    obtain ⟨pp,p2,ep⟩ := ord p hp
    obtain ⟨pnz,hm⟩ := mem_erase.mp hp
    obtain ⟨p17,hm⟩ := mem_erase.mp hm
    have pn := mem_of_mem_erase hm
    have residue : p=3 ∨ p%3=1 ∨ p=5 := by
      by_cases d : 3∣p
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
      · have ne : p%3≠0 := fun h => d (Nat.dvd_of_mod_eq_zero h)
        have n2 : p%3≠2 := fun h => ex (uq p pn h (by simp [ep]))
        exact Or.inr (Or.inl (by omega))
    apply small p bound pp p2 p17 pnz residue (fun eq => absent (eq ▸ hp))
    · by_cases hs : 19∈S
      · simp only [t,decide_eq_true hs,if_true]
        intro s
        exact uniq 5 o5 p hp 19 hs s (by decide)
      · simp only [t,decide_eq_false hs,if_false]
        exact fun eq => hs (eq ▸ hp)
    · intro r hr
      obtain ⟨rp,dd,_⟩ := Nat.mem_primeFactors.mp hr
      rcases close p hp r rp dd with e|e|e|rr
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr ⟨next _ rr dd,one p hp r rr⟩))
  have zp : Nat.Prime 41761 := ((rep 41761).mp (by simp)).1
  have ze := (zp.pow_dvd_iff_le_factorization upn.2.ne').mp (((rep 41761).mp (by simp)).2.2)
  have hzv : 625≤41761^(n.factorization 41761) :=
    le_trans (by decide : 625≤41761^2) (Nat.pow_le_pow_right (by decide) ze)
  apply mass_obstruction (q:=5) (K:=K) (Q:=1) upn aval rep zp (by decide) a4 (by omega) hzv le_rfl (Or.inl k5) short
  · exact fun p hp h => ordinary_smooth upn rep hp h zp (by decide)
  · exact SmoothTriple.smooth_tail (Or.inr rfl)
  · simpa only [mul_one] using test
end OMA.Endpoint

/- Ordinary prime suppliers of 5 and 19 in the surviving repeated-prime branch. -/

open Finset
open scoped Classical
namespace OMA.Endpoint

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem spine_source {n c : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hc : c∈ordinary n 41761)
    (no2 : ¬c∣1+2^n.factorization 2) (no17 : ¬c∣1+17^n.factorization 17)
    (noz : ¬c∣1+41761^n.factorization 41761) :
    ∃ p∈ordinary n 41761, c∣p+1 ∧ ∀r∈ordinary n 41761, c∣r+1 → r=p := by
  have fs := ordinary_facts upn rep
  have cm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  have dv : c ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul upn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors cm) _
  obtain ⟨p,hp,dp⟩ := ((fs.1 c hc).1.prime.dvd_finsetProd_iff _).mp dv
  have ord : p∈ordinary n 41761 := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hp⟩⟩⟩
    · rintro rfl; exact noz dp
    · rintro rfl; exact no17 dp
    · rintro rfl; exact no2 dp
  have ds : c∣p+1 := by simpa [(fs.1 p ord).2.2,add_comm] using dp
  exact ⟨p,ord,ds,fun r hr dr => fs.2.2.1 c hc r hr p ord dr ds⟩

private theorem supplier_congruences {n p c : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q, q∈({17,41761}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (uq : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=1 → q=5)
    (hp : p∈ordinary n 41761) (dv : c∣p+1) (d4 : ¬c∣4) (d6 : ¬c∣6) :
    p%2=1 ∧ p%3=1 := by
  obtain ⟨pr,ne2,exp⟩ := (ordinary_facts upn rep).1 p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two ne2)
  have mem := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hp))
  have h0 : p%3 ≠ 0 := by
    intro z
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp
      (Nat.dvd_of_mod_eq_zero z)
    rw [← same] at dv
    exact d4 dv
  have h2 : p%3 ≠ 2 := by
    intro two
    have same := uq p mem two (by simp [exp])
    rw [same] at dv
    exact d6 dv
  exact ⟨odd,by omega⟩

private theorem exponent_four_of_phase {n : ℕ} (phase : padicValNat 2 (n.factorization 17)=2) :
    4 ∣ n.factorization 17 := by
  have e2 : (n.factorization 17).factorization 2=2 := by
    simpa [Nat.factorization_def _ Nat.prime_two] using phase
  have h := Nat.ordProj_dvd (n.factorization 17) 2
  change 2^(n.factorization 17).factorization 2 ∣ n.factorization 17 at h
  simpa [e2] using h

private theorem no_div_period {c x m e : ℕ}
    (h : x^m ≡ 1 [MOD c]) (d : m∣e) (no : ¬c∣2) : ¬c∣1+x^e := by
  obtain ⟨t,rfl⟩ := d
  have eq : 1+x^(m*t) ≡ 2 [MOD c] := by
    simpa [pow_mul] using (Nat.ModEq.refl 1).add (h.pow t)
  exact fun dv => no (Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)))

theorem survivor_supplier {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4)
    (rep : ∀p, p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (qmem : 5∈n.primeFactors)
    (uq : ∀p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=5)
    (phase : padicValNat 2 (n.factorization 17)=2) :
    ∃p∈ordinary n 41761, p%30=19 ∧ 5∣p+1 ∧ ∀r∈ordinary n 41761,5 ∣ r+1 → r = p := by
  have ae : n.factorization 2 = a := by simpa [Nat.factorization_def _ Nat.prime_two] using aval
  have qord : 5 ∈ ordinary n 41761 := by simp [ordinary,qmem]
  have no2 := no_div_period (by decide : 2^4 ≡ 1 [MOD 5]) (show 4∣n.factorization 2 by omega) (by decide)
  have no17 := no_div_period (by decide : 17^4 ≡ 1 [MOD 5]) (exponent_four_of_phase phase) (by decide)
  have noz := no_div_period (by decide : 41761^1 ≡ 1 [MOD 5]) (one_dvd (n.factorization 41761)) (by decide)
  obtain ⟨p,hp,dp,unique⟩ := spine_source upn rep qord no2 no17 noz
  have hh := supplier_congruences upn rep uq hp dp (by decide) (by decide)
  exact ⟨p,hp,by omega,dp,unique⟩

private theorem no_div_square_nineteen (v : ℕ) : ¬19∣1+v^2 := by
  have finite : ∀r:Fin 19, ¬19∣1+(r.val)^2 := by decide
  have x := finite ⟨v%19,Nat.mod_lt _ (by decide)⟩
  have eq := (Nat.ModEq.refl 1).add ((Nat.mod_modEq v 19).pow 2)
  exact fun dv => x (Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dv)))

private theorem no_even_nineteen {v e : ℕ} (he : Even e) : ¬19∣1+v^e := by
  obtain ⟨k,rfl⟩ := he
  simpa [pow_add,pow_two] using no_div_square_nineteen (v^k)

theorem survivor_supplier_nineteen {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4)
    (rep : ∀p, p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (qmem : 19∈ordinary n 41761)
    (uq : ∀p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=5)
    (phase : padicValNat 2 (n.factorization 17)=2) (evenZ : Even (n.factorization 41761)) :
    ∃p∈ordinary n 41761, p%114=37 ∧ 19∣p+1 ∧ ∀r∈ordinary n 41761,19 ∣ r+1 → r = p := by
  have ae : n.factorization 2 = a := by simpa [Nat.factorization_def _ Nat.prime_two] using aval
  have ea : Even (n.factorization 2) := even_iff_two_dvd.mpr (by omega)
  have es : Even (n.factorization 17) := even_iff_two_dvd.mpr ((by decide : 2∣4).trans (exponent_four_of_phase phase))
  obtain ⟨p,hp,dp,unique⟩ := spine_source upn rep qmem (no_even_nineteen ea) (no_even_nineteen es)
    (no_even_nineteen evenZ)
  have hh := supplier_congruences upn rep uq hp dp (by decide) (by decide)
  exact ⟨p,hp,by omega,dp,unique⟩

private theorem fourth_power_exclusion {c x e : ℕ} (pr : c.Prime) (c2 : c≠2)
    (bad : c%8≠1) (ex : 4∣e) : ¬c∣1+x^e := by
  intro dv
  obtain ⟨u,rfl⟩ := ex
  let _ : Fact c.Prime := ⟨pr⟩
  have ht : (2:ZMod c) ≠ 0 := fun h => c2
    ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 c).mp (by exact_mod_cast h)))
  let g := (x:ZMod c)^u
  have fourth : g^4 = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (x^(4*u)+1) c).mpr (by simpa [add_comm] using dv)
    push_cast at z
    rw [Nat.mul_comm 4 u,pow_mul] at z
    exact eq_neg_of_add_eq_zero_left z
  have gn : g≠0 := by
    intro z
    simp [z] at fourth
  have gnot : g^(2^2)≠1 := by
    change g^4 ≠ 1
    rw [fourth]
    intro eq
    apply ht
    linear_combination (-1:ZMod c)*eq
  have gfin : g^(2^(2+1))=1 := by
    change g^(4*2)=1
    rw [pow_mul,fourth]
    norm_num
  have ord : orderOf g=8 := orderOf_eq_prime_pow gnot gfin
  have dvd8 : 8∣c-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one gn
  have pos := pr.two_le
  omega

theorem survivor_spine {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4)
    (rep : ∀p, p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (uq : ∀p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=5)
    (phase : padicValNat 2 (n.factorization 17)=2) (z4 : 4∣n.factorization 41761)
    {c : ℕ} (hc : c∈ordinary n 41761) (bad : c%8≠1) :
    ∃p∈ordinary n 41761, c∣p+1 ∧ 2*c≤p+1 ∧ (5≤c → p%6=1) ∧
      ∀r∈ordinary n 41761, c∣r+1 → r=p := by
  have fs := (ordinary_facts upn rep).1
  obtain ⟨cp,c2,_⟩ := fs c hc
  have ae : n.factorization 2 = a := by simpa [Nat.factorization_def _ Nat.prime_two] using aval
  obtain ⟨p,hp,dp,unique⟩ := spine_source upn rep hc
    (fourth_power_exclusion cp c2 bad (show 4∣n.factorization 2 by omega))
    (fourth_power_exclusion cp c2 bad (exponent_four_of_phase phase))
    (fourth_power_exclusion cp c2 bad z4)
  have co := Nat.odd_iff.mp (cp.odd_of_ne_two c2)
  have po := Nat.odd_iff.mp ((fs p hp).1.odd_of_ne_two (fs p hp).2.1)
  have grow : 2*c≤p+1 := by
    obtain ⟨k,eq⟩ := dp
    have k2 : 2≤k := by
      by_contra! small
      interval_cases k <;> simp at eq <;> omega
    calc
      2*c = c*2 := by omega
      _ ≤ c*k := Nat.mul_le_mul_left c k2
      _ = p+1 := eq.symm
  refine ⟨p,hp,dp,grow,?_,unique⟩
  intro lb
  have no4 : ¬c∣4 := fun h => by have := Nat.le_of_dvd (by decide : 0<4) h; omega
  have no6 : ¬c∣6 := by
    intro hv
    change c∣2*3 at hv
    rcases cp.dvd_mul.mp hv with hs | hs
    · have := Nat.le_of_dvd (by decide : 0<2) hs
      omega
    · have := Nat.le_of_dvd (by decide : 0<3) hs
      omega
  have hm := supplier_congruences upn rep uq hp dp no4 no6
  omega

theorem survivor_supplier_thirteen {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4)
    (rep : ∀p, p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (uq : ∀p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=5)
    (phase : padicValNat 2 (n.factorization 17)=2) (z4 : 4∣n.factorization 41761)
    (h13 : 13∈ordinary n 41761) :
    ∃p∈ordinary n 41761, p%78=25 ∧ 103≤p ∧ 13∣p+1 ∧
      ∀r∈ordinary n 41761, 13∣r+1 → r=p := by
  obtain ⟨p,hp,dp,_,mode,unique⟩ := survivor_spine upn aval a4 rep uq phase z4 h13 (by decide)
  have p6 := mode (by decide)
  have res : p%78=25 := by omega
  have pr := ((ordinary_facts upn rep).1 p hp).1
  have ne : p≠25 := fun eq => (by decide : ¬Nat.Prime 25) (eq ▸ pr)
  exact ⟨p,hp,res,by omega,dp,unique⟩

end OMA.Endpoint

namespace OMA.Endpoint
open Finset
open scoped Classical
private theorem grows {c p : ℕ} (cp : c.Prime) (c2 : c≠2) (pp : p.Prime) (p2 : p≠2)
    (d : c∣p+1) : c<p := by
  obtain ⟨k,hk⟩ := d
  have op := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have oc := Nat.odd_iff.mp (cp.odd_of_ne_two c2)
  have kt : 2≤k := by
    by_contra! bad
    obtain rfl | rfl : k=0 ∨ k=1 := by omega
    · simp at hk
    · simp at hk; omega
  have inc := Nat.mul_le_mul_left c kt
  have cpos := cp.two_le
  omega

theorem terminal_sources {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n) (aval : padicValNat 2 n=a)
    (rep : ∀ p, p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (uq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5)
    (next : ∀c∈ordinary n 41761,c%8≠1 → ∃p∈ordinary n 41761,c∣p+1) :
    ∀c∈ordinary n 41761, ∃w∈ordinary n 41761,w%24=1 ∧ (∀p∈ordinary n 41761,¬w∣p+1) ∧
      (w∣2^a+1 ∨ w∣17^(n.factorization 17)+1 ∨ w∣41761^(n.factorization 41761)+1) ∧
      Relation.ReflTransGen (fun i j : ℕ => j∈ordinary n 41761 ∧ i<j ∧ i∣j+1) c w := by
  classical
  let S := ordinary n 41761
  let E := fun i j : ℕ => j∈S ∧ i<j ∧ i∣j+1
  obtain ⟨facts,_,_,_⟩ := ordinary_facts upn rep
  intro c hc
  let D := S.filter (fun x => Relation.ReflTransGen E c x)
  have cd : c∈D := mem_filter.mpr ⟨hc,Relation.ReflTransGen.refl⟩
  have non : D.Nonempty := ⟨c,cd⟩
  let w := D.max' non
  have hw : w∈D := D.max'_mem non
  obtain ⟨ws,path⟩ := mem_filter.mp hw
  obtain ⟨wp,w2,single⟩ := facts w ws
  have none (p : ℕ) (hp : p∈S) : ¬w∣p+1 := by
    intro d
    have prop := facts p hp
    have lt := grows wp w2 prop.1 prop.2.1 d
    have pd : p∈D := mem_filter.mpr ⟨hp,path.tail (show E w p from ⟨hp,lt,d⟩)⟩
    exact lt.not_ge (D.le_max' _ pd)
  have e8 : w%8=1 := by
    by_contra ne
    obtain ⟨p,pm,edge⟩ := next w ws ne
    exact none p pm edge
  have wm : w∈n.primeFactors := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ws))
  have e3 : w%3=1 := by
    by_cases hh : 3∣w
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three wp).mp hh
      omega
    · have n0 : w%3≠0 := fun h=>hh (Nat.dvd_of_mod_eq_zero h)
      have n2 : w%3≠2 := fun h=>by have e := uq w wm h (by simp [single]); omega
      omega
  have div : w∣∏p∈n.primeFactors,(1+p^n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul upn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors wm) _
  obtain ⟨p,pm,dp⟩ := (wp.prime.dvd_finsetProd_iff _).mp div
  have incoming : w∣2^a+1 ∨ w∣17^(n.factorization 17)+1 ∨ w∣41761^(n.factorization 41761)+1 := by
    by_cases h2 : p=2
    · subst p; exact Or.inl (by simpa only [Nat.add_comm 1,Nat.factorization_def _ Nat.prime_two,aval] using dp)
    by_cases h17 : p=17
    · subst p; exact Or.inr (Or.inl (by simpa only [Nat.add_comm 1] using dp))
    by_cases hz : p=41761
    · subst p; exact Or.inr (Or.inr (by simpa only [Nat.add_comm 1] using dp))
    have ps : p∈S := mem_erase.mpr ⟨hz,mem_erase.mpr ⟨h17,mem_erase.mpr ⟨h2,pm⟩⟩⟩
    exact (none p ps (by simpa [(facts p ps).2.2,Nat.add_comm 1] using dp)).elim
  exact ⟨w,ws,by omega,none,incoming,path⟩
end OMA.Endpoint
/-! Finite candidates when 13, 19 and 31 are absent from the surviving branch. -/

namespace OMA.Endpoint
open Finset
open TenSearch.Fast

def restrict79 (has79 : Bool) (p : ℕ) : Prop := if has79 then (5 ∣ p+1 → p=79) else p≠79

instance (b : Bool) (p : ℕ) : Decidable (restrict79 b p) := by
  unfold restrict79
  split <;> infer_instance

def leastOrdRow (has79 : Bool) (ks : List ℕ) (p : ℕ) : Bool :=
  if (p=3 ∨ p%3=1 ∨ p=5) ∧ p≠2 ∧ p≠17 ∧ p≠41761 ∧ 2≤p ∧ (p≠13 ∧ p≠19 ∧ p≠31) ∧
      restrict79 has79 p ∧ minFac p = p then
    ks.contains p || !(factors (p+1)).all fun r =>
      decide (r=2 ∨ r=17 ∨ r=41761 ∨ (r∈ks ∧ ¬r^2∣p+1))
  else true

def leastOrdVerified (b : Bool) (ks : List ℕ) : Bool :=
  (List.range 64).all fun i => (List.range' (128*i) 128).all (leastOrdRow b ks)

theorem leastOrdClosed {b : Bool} {ks : List ℕ} (hc : leastOrdVerified b ks = true)
    (p : ℕ) (lp : p≤8191) (pp : p.Prime) (no2 : p≠2) (no17 : p≠17) (nz : p≠41761)
    (mode : p=3 ∨ p%3=1 ∨ p=5) (n7 : p≠13 ∧ p≠19 ∧ p≠31)
    (h79 : if b then 5∣p+1 → p=79 else p≠79)
    (support : ∀ r∈(p+1).primeFactors,
      r=2 ∨ r=17 ∨ r=41761 ∨ (r∈ks.toFinset ∧ ¬r^2∣p+1)) : p∈ks.toFinset := by
  have chunk : p/128 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have good := List.all_eq_true.mp hc (p/128) chunk
  have hit : p ∈ List.range' (128*(p/128)) 128 := List.mem_range'_1.mpr (by omega)
  have row := List.all_eq_true.mp good p hit
  have gate : (p=3 ∨ p%3=1 ∨ p=5) ∧ p≠2 ∧ p≠17 ∧ p≠41761 ∧ 2≤p ∧ (p≠13 ∧ p≠19 ∧ p≠31) ∧
      restrict79 b p ∧ minFac p = p :=
    ⟨mode,no2,no17,nz,pp.two_le,n7,h79,(minFac_eq p).trans pp.minFac_eq⟩
  have all : ((factors (p+1)).all fun r => decide (r=2 ∨ r=17 ∨ r=41761 ∨ (r∈ks ∧ ¬r^2∣p+1))) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    apply decide_eq_true
    have hr' : r∈(p+1).primeFactorsList := factors_eq _ ▸ hr
    have sup := support r (List.mem_toFinset.mpr hr')
    simpa only [List.mem_toFinset] using sup
  rw [leastOrdRow, if_pos gate, all] at row
  simpa only [Bool.not_true, Bool.or_false, List.contains_iff_mem, List.mem_toFinset] using row

end OMA.Endpoint

namespace OMA.Endpoint
open Finset

def without79 : List ℕ := [3, 5, 7, 67, 127, 139, 223, 271, 277, 541, 577, 937, 1087, 1153, 1279, 1777, 1783, 1873, 2143, 2239, 2311, 2539, 2557, 2719, 3121, 3583, 3793, 3877, 4327, 4447, 4621, 4759, 5077, 5113, 5119, 5419, 5437, 5779, 7573, 7753, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem without79_check : leastOrdVerified false without79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem without79_ratio : smallRatio without79.toFinset 23 < 2 := by decide +kernel

def with79 : List ℕ := [3, 5, 7, 67, 79, 127, 157, 223, 271, 313, 541, 577, 631, 937, 1087, 1153, 1777, 1783, 1873, 2143, 2311, 2503, 3121, 3583, 3793, 4327, 4423, 4621, 5023, 7573, 8191]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem with79_check : leastOrdVerified true with79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem with79_ratio : smallRatio with79.toFinset 23 < 2 := by decide +kernel

theorem leastOrd_certificate (has79 : Bool) :
    ∃ K : Finset ℕ, 5∈K ∧
      (∀ p : ℕ, p≤8191 → p.Prime → p≠2 → p≠17 → p≠41761 → (p=3 ∨ p%3=1 ∨ p=5) →
        (p≠13 ∧ p≠19 ∧ p≠31) → (if has79 then 5∣p+1 → p=79 else p≠79) →
        (∀r∈(p+1).primeFactors, r=2 ∨ r=17 ∨ r=41761 ∨ (r∈K ∧ ¬r^2∣p+1)) → p∈K) ∧
      (1+1/4096:ℚ)*(1+1/289)*(1+1/625)*(∏p∈K,(1+1/(p:ℚ)))*
        (8193/8191)^K.card*(1006/1000)<2 := by
  cases has79
  · exact ⟨without79.toFinset,by decide,leastOrdClosed without79_check,by simpa [smallRatio] using without79_ratio⟩
  · exact ⟨with79.toFinset,by decide,leastOrdClosed with79_check,by simpa [smallRatio] using with79_ratio⟩

end OMA.Endpoint

namespace OMA.Endpoint
open Finset
open scoped Classical

/-- The least ordinary prime beyond seven is among 13, 19 and 31. -/
theorem least_forced {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4) (big : 1<a/4)
    (rep : ∀p,p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (qm : 5∈n.primeFactors) (uq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) :
    13∈ordinary n 41761 ∨ 19∈ordinary n 41761 ∨ 31∈ordinary n 41761 := by
  classical
  let S := ordinary n 41761
  obtain ⟨ord,close,uniq,one⟩ := ordinary_facts upn rep
  by_contra! absent
  let t := decide (79∈S)
  obtain ⟨K,k5,small,test⟩ := leastOrd_certificate t
  have o5 : 5∈S := by simpa [S,ordinary] using qm
  have short (p : ℕ) (hp : p∈S) (bound : p≤8191) (ex : p≠5)
      (next : ∀r∈S,r∣p+1 → r∈K) : p∈K := by
    obtain ⟨pp,p2,ep⟩ := ord p hp
    obtain ⟨pnz,hm⟩ := mem_erase.mp hp
    obtain ⟨p17,hm⟩ := mem_erase.mp hm
    have pn := mem_of_mem_erase hm
    have residue : p=3 ∨ p%3=1 ∨ p=5 := by
      by_cases d : 3∣p
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
      · have ne : p%3≠0 := fun h => d (Nat.dvd_of_mod_eq_zero h)
        have n2 : p%3≠2 := fun h => ex (uq p pn h (by simp [ep]))
        exact Or.inr (Or.inl (by omega))
    apply small p bound pp p2 p17 pnz residue ⟨fun eq => absent.1 (eq ▸ hp),fun eq => absent.2.1 (eq ▸ hp),fun eq => absent.2.2 (eq ▸ hp)⟩
    · by_cases hs : 79∈S
      · simp only [t,decide_eq_true hs,if_true]
        intro s
        exact uniq 5 o5 p hp 79 hs s (by decide)
      · simp only [t,decide_eq_false hs,if_false]
        exact fun eq => hs (eq ▸ hp)
    · intro r hr
      obtain ⟨rp,dd,_⟩ := Nat.mem_primeFactors.mp hr
      rcases close p hp r rp dd with e|e|e|rr
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr ⟨next _ rr dd,one p hp r rr⟩))
  have zp : Nat.Prime 41761 := ((rep 41761).mp (by simp)).1
  have ze := (zp.pow_dvd_iff_le_factorization upn.2.ne').mp (((rep 41761).mp (by simp)).2.2)
  have hzv : 625≤41761^(n.factorization 41761) :=
    le_trans (by decide : 625≤41761^2) (Nat.pow_le_pow_right (by decide) ze)
  apply mass_obstruction (q:=5) (K:=K) (Q:=1) upn aval rep zp (by decide) a4 (by omega) hzv le_rfl (Or.inl k5) short
  · exact fun p hp h => ordinary_smooth upn rep hp h zp (by decide)
  · exact SmoothTriple.smooth_tail (Or.inr rfl)
  · simpa only [mul_one] using test
end OMA.Endpoint

open Finset
open scoped Classical
namespace OMA.TwoPrimePhase

structure Hyp (n z q : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : ∀ p, p ∈ ({17,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n
  residue : q % 9 = 5
  simple_q : n.factorization q = 1
  unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q
  phase17 : padicValNat 2 (n.factorization 17) = 2

lemma core {n z q r : ℕ} (h : Hyp n z q) (hr : r ∈ ({17,z} : Finset ℕ)) : r ∣ n :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((h.kernel r).mp hr).2.2

lemma component {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (dr : r ∣ n) :
    r^(n.factorization r) + 1 ∣ 2*n := by
  rw [add_comm _ 1, ← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)

lemma push {n z q r p : ℕ} (h : Hyp n z q) (pr : r.Prime) (dr : r ∣ n)
    (pp : p.Prime) (ptwo : p ≠ 2) (edge : p ∣ r^(n.factorization r)+1) : p ∣ n := by
  have b := edge.trans (component h.perfect pr dr)
  exact (pp.dvd_mul.mp b).resolve_left (fun hh => ptwo ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hh))

lemma phase_edge {n z q b s p : ℕ} (h : Hyp n z q) (pb : b.Prime) (db : b ∣ n)
    (phase : padicValNat 2 (n.factorization b) = s) (cert : p ∣ b^(2^s)+1) :
    p ∣ b^(n.factorization b)+1 := by
  let e := n.factorization b
  have ep : 0 < e := pb.factorization_pos_of_dvd h.perfect.2.ne' db
  let u := e / 2 ^ (e.factorization 2)
  have nd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ep.ne'
  have eu : 2^s * u = e := by
    rw [← phase]
    simpa only [u,e,Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have d := hu.nat_add_dvd_pow_add_pow (b^(2^s)) 1
  rw [one_pow, ←pow_mul, eu] at d
  exact cert.trans d

lemma simple {n z q p : ℕ} (h : Hyp n z q) (pp : p.Prime) (pn : p ∣ n)
    (p2 : p ≠ 2) (p17 : p ≠ 17) (pz : p ≠ z) : n.factorization p = 1 := by
  have pos := pp.factorization_pos_of_dvd h.perfect.2.ne' pn
  have small : ¬ 2 ≤ n.factorization p := by
    intro le
    have ins := (h.kernel p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr le⟩
    simp [p17,pz] at ins
  omega

lemma simple_edge {n r p : ℕ} (one : n.factorization r = 1) (cert : p ∣ r+1) :
    p ∣ r^(n.factorization r)+1 := by simpa [one] using cert

lemma exceptional {n z q p : ℕ} (h : Hyp n z q) (pp : p.Prime) (pn : p ∣ n)
    (one : n.factorization p = 1) (cls : p % 3 = 2) : p = q :=
  h.unique p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩) cls (by simp [one])

lemma impossible_square {n z q p : ℕ} (h : Hyp n z q) (pp : p.Prime)
    (ptwo : p ≠ 2) (one : n.factorization p = 1) (dv : p ^ 2 ∣ 2 * n) : False := by
  have cp := ((Nat.coprime_primes pp Nat.prime_two).mpr ptwo).pow_left 2
  have bound := (pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp (cp.dvd_of_dvd_mul_left dv)
  omega

lemma two_inputs {n z q r s p : ℕ} (h : Hyp n z q) (rp : r.Prime) (rn : r ∣ n)
    (sp : s.Prime) (sn : s ∣ n) (rs : r ≠ s)
    (er : p ∣ r^(n.factorization r)+1) (es : p ∣ s^(n.factorization s)+1) : p^2 ∣ 2*n := by
  have sub : ({r,s} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨rp,rn,h.perfect.2.ne'⟩)
    (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨sp,sn,h.perfect.2.ne'⟩))
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h.perfect]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,pow_two,Nat.add_comm 1]
    using Nat.mul_dvd_mul er es

end OMA.TwoPrimePhase

namespace OMA.TwoPrimePhase.Survivor

namespace SeventeenPratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end SeventeenPratt

private theorem viaMod (p s : ℕ) (hp : 0 < p)
    (check : SeventeenPratt.modPow p 41761 (s+1) (2^s)+1 = p) : p ∣ 41761^(2^s)+1 := by
  have bound : 2^s < 2^(s+1) := by rw [pow_succ]; have := Nat.two_pow_pos s; omega
  rw [SeventeenPratt.modPow_correct _ _ _ _ hp bound] at check
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod (41761^(2^s)) p 1, check, Nat.mod_self]


private theorem pp2 : Nat.Prime 2 := by norm_num1

private theorem pp3 : Nat.Prime 3 := by norm_num1

private theorem pp5 : Nat.Prime 5 := by norm_num1

private theorem pp7 : Nat.Prime 7 := by norm_num1

private theorem pp11 : Nat.Prime 11 := by norm_num1

private theorem pp13 : Nat.Prime 13 := by norm_num1

private theorem pp17 : Nat.Prime 17 := by norm_num1

private theorem pp19 : Nat.Prime 19 := by norm_num1

private theorem pp29 : Nat.Prime 29 := by norm_num1

private theorem pp37 : Nat.Prime 37 := by norm_num1

private theorem pp97 : Nat.Prime 97 := by norm_num1

private theorem pp101 : Nat.Prime 101 := by norm_num1

private theorem pp131 : Nat.Prime 131 := by norm_num1

private theorem pp173 : Nat.Prime 173 := by norm_num1

private theorem pp257 : Nat.Prime 257 := by norm_num1

private theorem pp379 : Nat.Prime 379 := by norm_num1

private theorem pp383 : Nat.Prime 383 := by norm_num1

private theorem pp463 : Nat.Prime 463 := by norm_num1

private theorem pp503 : Nat.Prime 503 := by norm_num1

private theorem pp577 : Nat.Prime 577 := by norm_num1

private theorem pp1039 : Nat.Prime 1039 := by norm_num1

private theorem pp1117 : Nat.Prime 1117 := by norm_num1

private theorem pp1279 : Nat.Prime 1279 := by norm_num1

private theorem pp1451 : Nat.Prime 1451 := by norm_num1

private theorem pp1601 : Nat.Prime 1601 := by norm_num1

private theorem pp2287 : Nat.Prime 2287 := by norm_num1

private theorem pp2609 : Nat.Prime 2609 := by norm_num1

private theorem pp2861 : Nat.Prime 2861 := by norm_num1

private theorem pp19457 : Nat.Prime 19457 := by
  apply SeventeenPratt.certify 19457 3 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19] : List ℕ), r = 2 ∨ r = 19 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp19
  · decide +kernel

private theorem pp29633 : Nat.Prime 29633 := by
  apply SeventeenPratt.certify 29633 3 15 [2, 2, 2, 2, 2, 2, 463] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 463] : List ℕ), r = 2 ∨ r = 463 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp463
  · decide +kernel

private theorem pp36929 : Nat.Prime 36929 := by
  apply SeventeenPratt.certify 36929 3 16 [2, 2, 2, 2, 2, 2, 577] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 577] : List ℕ), r = 2 ∨ r = 577 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp577
  · decide +kernel

private theorem pp40933 : Nat.Prime 40933 := by
  apply SeventeenPratt.certify 40933 2 16 [2, 2, 3, 3, 3, 379] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 3, 3, 3, 379] : List ℕ), r = 2 ∨ r = 3 ∨ r = 379 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp379
  · decide +kernel

private theorem pp41761 : Nat.Prime 41761 := by
  apply SeventeenPratt.certify 41761 19 16 [2, 2, 2, 2, 2, 3, 3, 5, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 3, 3, 5, 29] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 29 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp5
    · exact pp29
  · decide +kernel

private theorem pp65537 : Nat.Prime 65537 := by
  apply SeventeenPratt.certify 65537 3 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ), r = 2 := by decide +kernel
    rcases cases r hr with rfl
    · exact pp2
  · decide +kernel

private theorem pp67073 : Nat.Prime 67073 := by
  apply SeventeenPratt.certify 67073 3 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 131] : List ℕ), r = 2 ∨ r = 131 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp131
  · decide +kernel

private theorem pp1132639 : Nat.Prime 1132639 := by
  apply SeventeenPratt.certify 1132639 3 21 [2, 3, 13, 13, 1117] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 3, 13, 13, 1117] : List ℕ), r = 2 ∨ r = 3 ∨ r = 13 ∨ r = 1117 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp13
    · exact pp1117
  · decide +kernel

private theorem pp6056251 : Nat.Prime 6056251 := by
  apply SeventeenPratt.certify 6056251 3 23 [2, 3, 5, 5, 5, 5, 5, 17, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 3, 5, 5, 5, 5, 5, 17, 19] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 17 ∨ r = 19 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp5
    · exact pp17
    · exact pp19
  · decide +kernel

private theorem pp7340033 : Nat.Prime 7340033 := by
  apply SeventeenPratt.certify 7340033 3 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] : List ℕ), r = 2 ∨ r = 7 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp7
  · decide +kernel

private theorem pp17273021 : Nat.Prime 17273021 := by
  apply SeventeenPratt.certify 17273021 2 25 [2, 2, 5, 17, 101, 503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 5, 17, 101, 503] : List ℕ), r = 2 ∨ r = 5 ∨ r = 17 ∨ r = 101 ∨ r = 503 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp5
    · exact pp17
    · exact pp101
    · exact pp503
  · decide +kernel

private theorem pp20141441 : Nat.Prime 20141441 := by
  apply SeventeenPratt.certify 20141441 3 25 [2, 2, 2, 2, 2, 2, 2, 5, 11, 2861] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 5, 11, 2861] : List ℕ), r = 2 ∨ r = 5 ∨ r = 11 ∨ r = 2861 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp5
    · exact pp11
    · exact pp2861
  · decide +kernel

private theorem pp20387503 : Nat.Prime 20387503 := by
  apply SeventeenPratt.certify 20387503 3 25 [2, 3, 3, 1132639] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 3, 3, 1132639] : List ℕ), r = 2 ∨ r = 3 ∨ r = 1132639 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp1132639
  · decide +kernel

private theorem pp36337507 : Nat.Prime 36337507 := by
  apply SeventeenPratt.certify 36337507 2 26 [2, 3, 6056251] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 3, 6056251] : List ℕ), r = 2 ∨ r = 3 ∨ r = 6056251 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp6056251
  · decide +kernel

private theorem pp72675013 : Nat.Prime 72675013 := by
  apply SeventeenPratt.certify 72675013 2 27 [2, 2, 3, 6056251] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 3, 6056251] : List ℕ), r = 2 ∨ r = 3 ∨ r = 6056251 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp6056251
  · decide +kernel

private theorem pp74905601 : Nat.Prime 74905601 := by
  apply SeventeenPratt.certify 74905601 3 27 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 11, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 11, 19] : List ℕ), r = 2 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 19 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp5
    · exact pp7
    · exact pp11
    · exact pp19
  · decide +kernel

private theorem pp190185473 : Nat.Prime 190185473 := by
  apply SeventeenPratt.certify 190185473 3 28 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1451] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1451] : List ℕ), r = 2 ∨ r = 1451 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp1451
  · decide +kernel

private theorem pp337575937 : Nat.Prime 337575937 := by
  apply SeventeenPratt.certify 337575937 5 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 101] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 101 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp17
    · exact pp101
  · decide +kernel

private theorem pp839385089 : Nat.Prime 839385089 := by
  apply SeventeenPratt.certify 839385089 3 30 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1601] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1601] : List ℕ), r = 2 ∨ r = 1601 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp1601
  · decide +kernel

private theorem pp998244353 : Nat.Prime 998244353 := by
  apply SeventeenPratt.certify 998244353 3 30 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 17] : List ℕ), r = 2 ∨ r = 7 ∨ r = 17 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl
    · exact pp2
    · exact pp7
    · exact pp17
  · decide +kernel

private theorem pp1889550337 : Nat.Prime 1889550337 := by
  apply SeventeenPratt.certify 1889550337 5 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 37, 1039] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 37, 1039] : List ℕ), r = 2 ∨ r = 3 ∨ r = 37 ∨ r = 1039 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp3
    · exact pp37
    · exact pp1039
  · decide +kernel

private theorem pp3221225473 : Nat.Prime 3221225473 := by
  apply SeventeenPratt.certify 3221225473 5 32 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] : List ℕ), r = 2 ∨ r = 3 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp3
  · decide +kernel

private theorem pp3892314113 : Nat.Prime 3892314113 := by
  apply SeventeenPratt.certify 3892314113 3 32 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29] : List ℕ), r = 2 ∨ r = 29 := by decide +kernel
    rcases cases r hr with rfl | rfl
    · exact pp2
    · exact pp29
  · decide +kernel

private theorem pp412649502569 : Nat.Prime 412649502569 := by
  apply SeventeenPratt.certify 412649502569 3 39 [2, 2, 2, 19, 29, 2287, 40933] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 19, 29, 2287, 40933] : List ℕ), r = 2 ∨ r = 19 ∨ r = 29 ∨ r = 2287 ∨ r = 40933 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp19
    · exact pp29
    · exact pp2287
    · exact pp40933
  · decide +kernel

private theorem pp89455004423659313 : Nat.Prime 89455004423659313 := by
  apply SeventeenPratt.certify 89455004423659313 3 57 [2, 2, 2, 2, 97, 1279, 2609, 17273021] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 97, 1279, 2609, 17273021] : List ℕ), r = 2 ∨ r = 97 ∨ r = 1279 ∨ r = 2609 ∨ r = 17273021 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp97
    · exact pp1279
    · exact pp2609
    · exact pp17273021
  · decide +kernel

private theorem pp131671504475737073 : Nat.Prime 131671504475737073 := by
  apply SeventeenPratt.certify 131671504475737073 3 57 [2, 2, 2, 2, 7, 7, 11, 37, 412649502569] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have cases : ∀ r ∈ ([2, 2, 2, 2, 7, 7, 11, 37, 412649502569] : List ℕ), r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 37 ∨ r = 412649502569 := by decide +kernel
    rcases cases r hr with rfl | rfl | rfl | rfl | rfl
    · exact pp2
    · exact pp7
    · exact pp11
    · exact pp37
    · exact pp412649502569
  · decide +kernel

private theorem forbid_2 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 2) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=89455004423659313) (viaMod 89455004423659313 2 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp89455004423659313 (by decide) de
  have u0 := simple h pp89455004423659313 d0 (by decide) (by decide) (by decide)
  exact (by decide : 89455004423659313 ≠ 5) (exceptional h pp89455004423659313 d0 u0 (by decide))

private theorem forbid_3 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 3) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=131671504475737073) (viaMod 131671504475737073 3 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp131671504475737073 (by decide) de
  have u0 := simple h pp131671504475737073 d0 (by decide) (by decide) (by decide)
  exact (by decide : 131671504475737073 ≠ 5) (exceptional h pp131671504475737073 d0 u0 (by decide))

private theorem forbid_4 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 4) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=36929) (viaMod 36929 4 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp36929 (by decide) de
  have u0 := simple h pp36929 d0 (by decide) (by decide) (by decide)
  exact (by decide : 36929 ≠ 5) (exceptional h pp36929 d0 u0 (by decide))

private theorem forbid_5 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 5) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=20141441) (viaMod 20141441 5 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp20141441 (by decide) de
  have u0 := simple h pp20141441 d0 (by decide) (by decide) (by decide)
  exact (by decide : 20141441 ≠ 5) (exceptional h pp20141441 d0 u0 (by decide))

private theorem forbid_6 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 6) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=19457) (viaMod 19457 6 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp19457 (by decide) de
  have u0 := simple h pp19457 d0 (by decide) (by decide) (by decide)
  exact (by decide : 19457 ≠ 5) (exceptional h pp19457 d0 u0 (by decide))

private theorem forbid_7 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 7) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=257) (viaMod 257 7 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp257 (by decide) de
  have u0 := simple h pp257 d0 (by decide) (by decide) (by decide)
  exact (by decide : 257 ≠ 5) (exceptional h pp257 d0 u0 (by decide))

private theorem forbid_8 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 8) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=67073) (viaMod 67073 8 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp67073 (by decide) de
  have u0 := simple h pp67073 d0 (by decide) (by decide) (by decide)
  exact (by decide : 67073 ≠ 5) (exceptional h pp67073 d0 u0 (by decide))

private theorem forbid_10 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 10) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=74905601) (viaMod 74905601 10 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp74905601 (by decide) de
  have u0 := simple h pp74905601 d0 (by decide) (by decide) (by decide)
  exact (by decide : 74905601 ≠ 5) (exceptional h pp74905601 d0 u0 (by decide))

private theorem forbid_11 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 11) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=190185473) (viaMod 190185473 11 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp190185473 (by decide) de
  have u0 := simple h pp190185473 d0 (by decide) (by decide) (by decide)
  exact (by decide : 190185473 ≠ 5) (exceptional h pp190185473 d0 u0 (by decide))

private theorem forbid_13 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 13) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=1889550337) (viaMod 1889550337 13 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp1889550337 (by decide) de
  have u0 := simple h pp1889550337 d0 (by decide) (by decide) (by decide)
  have d1 := push h pp1889550337 d0 pp72675013 (by decide) (simple_edge u0 (by decide +kernel : 72675013 ∣ 1889550337+1))
  have u1 := simple h pp72675013 d1 (by decide) (by decide) (by decide)
  have d2 := push h pp72675013 d1 pp36337507 (by decide) (simple_edge u1 (by decide +kernel : 36337507 ∣ 72675013+1))
  have u2 := simple h pp36337507 d2 (by decide) (by decide) (by decide)
  have d3 := push h pp36337507 d2 pp383 (by decide) (simple_edge u2 (by decide +kernel : 383 ∣ 36337507+1))
  have u3 := simple h pp383 d3 (by decide) (by decide) (by decide)
  exact (by decide : 383 ≠ 5) (exceptional h pp383 d3 u3 (by decide))

private theorem forbid_14 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 14) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=337575937) (viaMod 337575937 14 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp337575937 (by decide) de
  have u0 := simple h pp337575937 d0 (by decide) (by decide) (by decide)
  have d1 := push h pp337575937 d0 pp173 (by decide) (simple_edge u0 (by decide +kernel : 173 ∣ 337575937+1))
  have u1 := simple h pp173 d1 (by decide) (by decide) (by decide)
  exact (by decide : 173 ≠ 5) (exceptional h pp173 d1 u1 (by decide))

private theorem forbid_15 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 15) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=65537) (viaMod 65537 15 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp65537 (by decide) de
  have u0 := simple h pp65537 d0 (by decide) (by decide) (by decide)
  exact (by decide : 65537 ≠ 5) (exceptional h pp65537 d0 u0 (by decide))

private theorem forbid_17 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 17) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=839385089) (viaMod 839385089 17 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp839385089 (by decide) de
  have u0 := simple h pp839385089 d0 (by decide) (by decide) (by decide)
  exact (by decide : 839385089 ≠ 5) (exceptional h pp839385089 d0 u0 (by decide))

private theorem forbid_19 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 19) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=7340033) (viaMod 7340033 19 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp7340033 (by decide) de
  have u0 := simple h pp7340033 d0 (by decide) (by decide) (by decide)
  exact (by decide : 7340033 ≠ 5) (exceptional h pp7340033 d0 u0 (by decide))

private theorem forbid_22 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 22) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=998244353) (viaMod 998244353 22 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp998244353 (by decide) de
  have u0 := simple h pp998244353 d0 (by decide) (by decide) (by decide)
  exact (by decide : 998244353 ≠ 5) (exceptional h pp998244353 d0 u0 (by decide))

private theorem forbid_25 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 25) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=3892314113) (viaMod 3892314113 25 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp3892314113 (by decide) de
  have u0 := simple h pp3892314113 d0 (by decide) (by decide) (by decide)
  exact (by decide : 3892314113 ≠ 5) (exceptional h pp3892314113 d0 u0 (by decide))

private theorem forbid_28 {n : ℕ} (h : Hyp n 41761 5) (phase : padicValNat 2 (n.factorization 41761) = 28) : False := by
  have dz : 41761 ∣ n := core h (by decide)
  have de := phase_edge h pp41761 dz phase (p:=3221225473) (viaMod 3221225473 28 (by decide) (by decide +kernel))
  have d0 := push h pp41761 dz pp3221225473 (by decide) de
  have u0 := simple h pp3221225473 d0 (by decide) (by decide) (by decide)
  have d1 := push h pp3221225473 d0 pp20387503 (by decide) (simple_edge u0 (by decide +kernel : 20387503 ∣ 3221225473+1))
  have u1 := simple h pp20387503 d1 (by decide) (by decide) (by decide)
  have d2 := push h pp20387503 d1 pp29633 (by decide) (simple_edge u1 (by decide +kernel : 29633 ∣ 20387503+1))
  have u2 := simple h pp29633 d2 (by decide) (by decide) (by decide)
  exact (by decide : 29633 ≠ 5) (exceptional h pp29633 d2 u2 (by decide))

/-- The phase of the exponent of the second repeated odd prime is at least 9. -/
theorem phase_lower {n : ℕ} (h : Hyp n 41761 5) (low : 2 ≤ padicValNat 2 (n.factorization 41761)) : 9 ≤ padicValNat 2 (n.factorization 41761) := by
  by_contra! small
  have cases : padicValNat 2 (n.factorization 41761) = 2 ∨ padicValNat 2 (n.factorization 41761) = 3 ∨ padicValNat 2 (n.factorization 41761) = 4 ∨ padicValNat 2 (n.factorization 41761) = 5 ∨ padicValNat 2 (n.factorization 41761) = 6 ∨ padicValNat 2 (n.factorization 41761) = 7 ∨ padicValNat 2 (n.factorization 41761) = 8 := by omega
  rcases cases with c|c|c|c|c|c|c
  · exact forbid_2 h c
  · exact forbid_3 h c
  · exact forbid_4 h c
  · exact forbid_5 h c
  · exact forbid_6 h c
  · exact forbid_7 h c
  · exact forbid_8 h c

theorem exponent_dvd {n : ℕ} (h : Hyp n 41761 5) (low : 2 ≤ padicValNat 2 (n.factorization 41761)) : 512 ∣ n.factorization 41761 :=
  (pow_dvd_pow 2 (phase_lower h low)).trans pow_padicValNat_dvd

/-- Additional phases excluded by modular and prime-successor certificates. -/
theorem excluded {n : ℕ} (h : Hyp n 41761 5) : padicValNat 2 (n.factorization 41761) ∉ ([2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 22, 25, 28] : List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (h2|h3|h4|h5|h6|h7|h8|h10|h11|h13|h14|h15|h17|h19|h22|h25|h28)
  · exact forbid_2 h h2
  · exact forbid_3 h h3
  · exact forbid_4 h h4
  · exact forbid_5 h h5
  · exact forbid_6 h h6
  · exact forbid_7 h h7
  · exact forbid_8 h h8
  · exact forbid_10 h h10
  · exact forbid_11 h h11
  · exact forbid_13 h h13
  · exact forbid_14 h h14
  · exact forbid_15 h h15
  · exact forbid_17 h h17
  · exact forbid_19 h h19
  · exact forbid_22 h h22
  · exact forbid_25 h h25
  · exact forbid_28 h h28

end OMA.TwoPrimePhase.Survivor

namespace OMA.TwoPrimePhase.Survivor
open Finset

private theorem lift_order {G : Type*} [Monoid G] {x : G} {d t : ℕ}
    (ord : orderOf (x^(2^t)) = 2*d) : orderOf x=2^(t+1)*d := by
  induction t generalizing x with
  | zero => simpa using ord
  | succ t ih =>
    have sq : orderOf ((x^2)^(2^t)) = 2*d := by
      rwa [←pow_mul, Nat.mul_comm 2, ←pow_succ]
    have o : orderOf (x^2) = 2*(2^t*d) := by rw [ih sq,pow_succ]; ring
    have dv := orderOf_pow_dvd (x:=x) 2
    rw [o] at dv
    have two := (dvd_mul_right 2 (2^t*d)).trans dv
    have h := orderOf_pow_of_dvd (x:=x) (by decide : (2:ℕ)≠0) two
    rw [o] at h
    rw [pow_succ, pow_succ]
    obtain ⟨v,hv⟩ := two
    rw [hv] at h ⊢
    have hh : 2*v/2=v := by omega
    rw [hh] at h
    rw [←h]; ring

private theorem periodic_nondivisor {c x m e : ℕ}
    (h : x^m ≡ 1 [MOD c]) (d : m∣e) (no : ¬c∣2) : ¬c∣x^e+1 := by
  obtain ⟨t,rfl⟩ := d
  have eq : x^(m*t)+1 ≡ 2 [MOD c] := by
    simpa [pow_mul] using (h.pow t).add (Nat.ModEq.refl 1)
  exact fun dv => no (Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)))

/-- The second-core Euler component is squarefree and has a primitive, singly supplied
prime for every divisor of the odd part of its exponent. -/
theorem component_structure {n : ℕ} (h : Hyp n 41761 5)
    (hf : 8 ∣ n.factorization 41761) :
    let f := n.factorization 41761
    let t := padicValNat 2 f
    let u := f / 2^t
    let P := (((n.primeFactors.erase 2).erase 17).erase 41761)
    Squarefree (41761^f+1) ∧ u.Coprime (41761^f+1) ∧
    (∀ d, d∣u → ∃p∈P, p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1)*d ∧
      Nat.lcm 3 (2^(t+1)*d)∣p-1 ∧ p∣41761^f+1 ∧
      ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(n.factorization r)+1) := by
  intro f t u P
  have zp := ((h.kernel 41761).mp (by simp)).1
  have zd : 41761∣n := core h (by decide)
  have fp : 0<f := zp.factorization_pos_of_dvd h.perfect.2.ne' zd
  have fsplit : 2^t *u = f := by
    simpa only [t, u, ←Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self f 2
  have uodd : Odd u := by
    have hh := Nat.not_dvd_ordCompl Nat.prime_two fp.ne'
    change ¬2 ∣ f/2^(f.factorization 2) at hh
    rw [Nat.factorization_def _ Nat.prime_two] at hh
    exact Nat.odd_iff.mpr (by change (f/2^(padicValNat 2 f))%2=1; omega)
  have zbase : 41761∣41761^f := dvd_pow_self _ fp.ne'
  have znot : ¬41761∣41761^f+1 := by omega
  have n17 : ¬17∣41761^f+1 := periodic_nondivisor (by decide : 41761^8 ≡ 1 [MOD 17]) hf (by decide)
  have n3 : ¬3∣41761^f+1 := periodic_nondivisor (by decide : 41761^1 ≡ 1 [MOD 3]) (one_dvd _) (by decide)
  have n5 : ¬5∣41761^f+1 := periodic_nondivisor (by decide : 41761^1 ≡ 1 [MOD 5]) (one_dvd _) (by decide)
  have sq : Squarefree (41761^f+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    by_cases p2 : p=2
    · subst p
      exact periodic_nondivisor (by decide : 41761^1 ≡ 1 [MOD 4]) (one_dvd _) (by decide) sq
    rw [←pow_two] at sq
    have pd := (dvd_pow_self p (by decide : 2≠0)).trans sq
    have pz : p≠41761 := by rintro rfl; exact znot pd
    have ne17 : p≠17 := by rintro rfl; exact n17 pd
    have dn := push h zp zd pp p2 pd
    exact impossible_square h pp p2 (simple h pp dn p2 ne17 pz) (sq.trans (component h.perfect zp zd))
  let b := 41761^(2^t)
  have euler : b^u+1=41761^f+1 := by dsimp [b]; rw [←pow_mul,fsplit]
  have bs : Squarefree (b^u+1) := by rw [euler]; exact sq
  have big : 4≤b := le_trans (by decide : 4≤41761^1)
    (Nat.pow_le_pow_right (by decide) (Nat.two_pow_pos t))
  refine ⟨sq,?_,?_⟩
  · rw [←euler]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1.exponent_coprime uodd bs
  intro d dd
  obtain ⟨p,pp,p2,pin,po⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1.primitive_seeds big uodd bs d dd
  rw [euler] at pin
  have ne17 : p≠17 := by rintro rfl; exact n17 pin
  have neZ : p≠41761 := by rintro rfl; exact znot pin
  have pn := push h zp zd pp p2 pin
  have nm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩
  have one := simple h pp pn p2 ne17 neZ
  have mem : p∈P := mem_erase.mpr ⟨neZ,mem_erase.mpr ⟨ne17,mem_erase.mpr ⟨p2,nm⟩⟩⟩
  have p3 : p%3=1 := by
    by_cases hm : 3∣p
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hm
      subst p; exact (n3 pin).elim
    · have hz : p%3≠0 := fun eq => hm (Nat.dvd_of_mod_eq_zero eq)
      have h2 : p%3≠2 := by
        intro eq
        have pe := exceptional h pp pn one eq
        subst p; exact n5 pin
      omega
  have lifted : orderOf (41761 : ZMod p) = 2^(t+1)*d := by
    apply lift_order
    simpa only [b,Nat.cast_pow,Nat.cast_ofNat] using po
  let _ : Fact p.Prime := ⟨pp⟩
  have nzero : (41761:ZMod p)≠0 := by
    intro zero
    have divides : p∣41761 := (ZMod.natCast_eq_zero_iff 41761 p).mp (by exact_mod_cast zero)
    exact neZ ((Nat.prime_dvd_prime_iff_eq pp zp).mp divides)
  have bound := ZMod.orderOf_dvd_card_sub_one nzero
  have d3 : 3∣p-1 := by omega
  refine ⟨p,mem,p3,lifted,Nat.lcm_dvd d3 (lifted ▸ bound),pin,?_⟩
  intro r hr ne extra
  exact impossible_square h pp p2 one (two_inputs h zp zd (Nat.prime_of_mem_primeFactors hr)
    (Nat.dvd_of_mem_primeFactors hr) ne.symm pin extra)

end OMA.TwoPrimePhase.Survivor

namespace OMA.TwoPrimePhase.Survivor
open Finset

private def screened (t : ℕ) : Bool :=
  let stride := 3*2^(t+1)
  (List.range ((100000000/stride)/128+1)).all fun i =>
    (List.range' (128*i) 128).all fun k =>
      let p := stride*k+1
      decide (p=1 ∨ 100000000<p ∨ SeventeenPratt.modPow p 41761 (t+1) (2^t)+1≠p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem screen_ok : ∀t∈([9,12,16,18,20,21,23]:List ℕ), screened t = true := by decide +kernel

private theorem checked_size {p t : ℕ} (pp : p.Prime) (low : 9≤t)
    (off : t ∉ ([2,3,4,5,6,7,8,10,11,13,14,15,17,19,22,25,28]:List ℕ))
    (stride : 3*2^(t+1) ∣ p-1) (dv : p∣41761^(2^t)+1) : 100000000<p := by
  by_contra! small
  have pt := pp.two_le
  have bd := Nat.le_of_dvd (by omega : 0<p-1) stride
  have ts : t≤23 := by
    by_contra! ht
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 25≤t+1)
    norm_num1 at h
    omega
  have sel : t∈([9,12,16,18,20,21,23]:List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at off ⊢
    omega
  obtain ⟨k,hk⟩ := stride
  let s := 3*2^(t+1)
  have hn : p=s*k+1 := by change p=3*2^(t+1)*k+1; omega
  have sk : s*k≤100000000 := by omega
  have sp : 0<s := by dsimp [s]; positivity
  have km : k≤100000000/s := (Nat.le_div_iff_mul_le sp).mpr (by rwa [Nat.mul_comm])
  have chk := screen_ok t sel
  have kc : k/128 < (100000000/s)/128+1 := by omega
  have chunk := List.all_eq_true.mp chk (k/128) (List.mem_range.mpr kc)
  have row := List.all_eq_true.mp chunk k (List.mem_range'_1.mpr (by omega))
  change decide (s*k+1=1 ∨ 100000000<s*k+1 ∨ SeventeenPratt.modPow (s*k+1) 41761 (t+1) (2^t)+1 ≠ s*k+1) = true at row
  rw [←hn] at row
  have den := (of_decide_eq_true row).resolve_left (by omega) |>.resolve_left (by omega)
  have powbound : 2^t < 2^(t+1) := by rw [pow_succ]; have := Nat.two_pow_pos t; omega
  rw [SeventeenPratt.modPow_correct _ _ _ _ (by omega) powbound] at den
  have modz := Nat.mod_eq_zero_of_dvd dv
  rw [←Nat.mod_add_mod (41761^(2^t)) p 1] at modz
  have residue := Nat.mod_lt (41761^(2^t)) (by omega : 0<p)
  have lt : 41761^(2^t)%p+1<p := by omega
  rw [Nat.mod_eq_of_lt lt] at modz
  omega

/-- The primitive prime for the pure dyadic part exceeds one hundred million. -/
theorem large_prime {n : ℕ} (h : Hyp n 41761 5)
    (low : 2≤padicValNat 2 (n.factorization 41761)) :
    let f := n.factorization 41761
    let t := padicValNat 2 f
    let P := (((n.primeFactors.erase 2).erase 17).erase 41761)
    ∃p∈P, 100000000<p ∧ p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1) ∧
      p∣41761^(2^t)+1 ∧ ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(n.factorization r)+1 := by
  intro f t P
  have low9 := phase_lower h low
  have ed := exponent_dvd h low
  obtain ⟨_,_,prim⟩ := component_structure h ((by decide : 8∣512).trans ed)
  obtain ⟨p,pm,p3,ord,db,_,isol⟩ := prim 1 (one_dvd _)
  rw [mul_one] at ord db
  have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase pm)))
  let _ : Fact p.Prime := ⟨pp⟩
  let x : ZMod p := 41761
  have ord' : orderOf x=2^(t+1) := ord
  have two : (x^(2^t))^2=1 := by rw [←pow_mul,←pow_succ,←ord',pow_orderOf_eq_one]
  have non : x^(2^t)≠1 := by
    intro eq
    have le := Nat.le_of_dvd (Nat.two_pow_pos t) (orderOf_dvd_of_pow_eq_one eq)
    rw [ord',pow_succ] at le
    have := Nat.two_pow_pos t
    omega
  have neg := (sq_eq_one_iff.mp two).resolve_left non
  have pd : p∣41761^(2^t)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; change x^(2^t)+1=0; rw [neg]; simp)
  obtain ⟨d3,dt⟩ := Nat.lcm_dvd_iff.mp db
  have co : Nat.Coprime 3 (2^(t+1)) := (by decide : Nat.Coprime 3 2).pow_right _
  have bound := checked_size pp low9 (excluded h) (co.mul_dvd_of_dvd_of_dvd d3 dt) pd
  exact ⟨p,pm,bound,p3,ord,pd,isol⟩

end OMA.TwoPrimePhase.Survivor

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1.H3 := by
  intro n z q a P upn a4 big rep zp z17 qm qr qone uq ph ends zl ze
  obtain ⟨rfl,rfl⟩ := OMA.Endpoint.endpoint_core upn (a:=a) rfl a4 big rep zp z17 qm qr qone uq ph ends zl
  have rule (c : ℕ) (hc : c∈P) (bad : c%8≠1) := OMA.Endpoint.survivor_spine upn (a:=a) rfl a4 rep uq ph (ze rfl) hc bad
  let h : OMA.TwoPrimePhase.Hyp n 41761 5 := ⟨upn,rep,qr,qone,uq,ph⟩
  have ed : 0<n.factorization 41761 := zp.factorization_pos_of_dvd upn.2.ne' (OMA.TwoPrimePhase.core h (by decide))
  have low : 2≤padicValNat 2 (n.factorization 41761) := by
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ed.ne').mp (ze rfl)
  have strong := OMA.TwoPrimePhase.Survivor.exponent_dvd h low
  obtain ⟨sq,cop,prim⟩ := OMA.TwoPrimePhase.Survivor.component_structure h ((by decide : 8∣512).trans strong)
  have exceptional : (
      let f := n.factorization 41761
      let t := padicValNat 2 f
      let u := f/2^t
      512∣f ∧ t∉([2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 22, 25, 28] : List ℕ) ∧
      Squarefree (41761^f+1) ∧ u.Coprime (41761^f+1) ∧
      (∀d, d∣u → ∃p∈P, p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1)*d ∧
        Nat.lcm 3 (2^(t+1)*d)∣p-1 ∧ p∣41761^f+1 ∧
        ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(n.factorization r)+1) ∧
      (∃p∈P, 100000000<p ∧ p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1) ∧
        p∣41761^(2^t)+1 ∧ ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(n.factorization r)+1)) :=
    ⟨strong,OMA.TwoPrimePhase.Survivor.excluded h,sq,cop,prim,OMA.TwoPrimePhase.Survivor.large_prime h low⟩
  refine ⟨rfl,rfl,OMA.Endpoint.seven_forced upn (a:=a) rfl a4 big rep qm uq,
    OMA.Endpoint.least_forced upn (a:=a) rfl a4 big rep qm uq,exceptional,rule,?_⟩
  apply OMA.Endpoint.terminal_sources upn (a:=a) rfl rep uq
  intro c hc bad
  obtain ⟨p,hp,d,_⟩ := rule c hc bad
  exact ⟨p,hp,d⟩
