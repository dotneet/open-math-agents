import Mathlib

/-!
# OEIS A397823: the sixth power moment conjecture for the Riemann zeta function

Source: https://oeis.org/A397823
Credit: @dotneet

OEIS A397823 is the decimal expansion of the Euler product

  c = Product_{p prime} (1 - 1/p)^4 * (1 + 4/p + 1/p^2)

This constant is the arithmetic factor in the conjectured asymptotic formula
for the sixth power moment of the Riemann zeta function on the critical line:

  Integral_{t=0..T} |zeta(1/2 + i*t)|^6 dt ~ (42/9!) * c * T * (log T)^9

as `T → +∞`. The arithmetic factor was conjectured by Conrey and Ghosh (1989);
the geometric factor `42/9!` (with `42 = g_3`) was predicted by Keating and
Snaith (1998) via random matrix theory, and the full formula was also derived
heuristically by Conrey and Gonek (2001). Only the second moment (Hardy and
Littlewood) and the fourth moment (Ingham) are known; the sixth moment
asymptotic remains open.

Conventions:
* `riemannZeta` is Mathlib's Riemann zeta function on `ℂ` (analytically
  continued); on the critical line `1/2 + i t` it is the usual zeta function.
* The integral is the interval integral `∫ t in 0..T` with respect to Lebesgue
  measure, and the integrand is `‖ζ(1/2 + i t)‖ ^ 6`.
* The Euler product is a `tprod` over `Nat.Primes` (each factor is
  `1 - 9/p^2 + O(1/p^3)`, so the product converges absolutely and is positive).
* `log` is the natural logarithm `Real.log`.
* The relation `~` is formalized as `Asymptotics.IsEquivalent Filter.atTop`, i.e. the ratio
  tends to `1` as `T → +∞`.
-/

namespace OMA.S_oeis_a397823

/-- The constant of OEIS A397823:
`∏_{p prime} (1 - 1/p)^4 * (1 + 4/p + 1/p^2)`. -/
noncomputable def sixthMomentConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p : ℝ)) ^ 4 * (1 + 4 / (p : ℝ) + 1 / (p : ℝ) ^ 2)

/-- The sixth power moment conjecture (Conrey–Ghosh, Keating–Snaith,
Conrey–Gonek):
`∫_0^T |ζ(1/2 + i t)|^6 dt ~ (42/9!) * c * T * (log T)^9` as `T → +∞`,
where `c` is the constant of OEIS A397823. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun T : ℝ => ∫ t in (0 : ℝ)..T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 6)
      (fun T : ℝ => (42 : ℝ) / (Nat.factorial 9 : ℝ) * sixthMomentConstant * T *
        (Real.log T) ^ 9) := by
  sorry

end OMA.S_oeis_a397823
