# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `60`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem distinct_pos_real_power_ineq (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) (h : x ^ y = y ^ x) :
      Real.exp (x + y) < (x ^ x) * (y ^ y) := by
  have series : ∀ a : ℝ, 0 < a → 2 * (1 / (2 * a + 1)) < Real.log (1 + a⁻¹) := by
    intro a ha
    have hs := Real.hasSum_log_one_add_inv ha
    set z := 1 / (2 * a + 1) with hz
    have hz0 : 0 < z := by rw [hz]; positivity
    clear_value z
    have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
    norm_num [Finset.sum_range_succ] at h2
    nlinarith [pow_pos hz0 3]
  have key : ∀ t : ℝ, 1 < t → 2 * (t - 1) < (t + 1) * Real.log t := by
    intro t ht
    have ht1 : 0 < t - 1 := by linarith
    have hi := inv_pos.mpr ht1
    have h' := series (t - 1)⁻¹ hi
    rw [inv_inv, show 1 + (t - 1) = t by ring] at h'
    have hpos : 0 < 2 * (t - 1)⁻¹ + 1 := by linarith
    have hz1 : 1 / (2 * (t - 1)⁻¹ + 1) * (2 * (t - 1)⁻¹ + 1) = 1 :=
      one_div_mul_cancel hpos.ne'
    have hinv : (t - 1)⁻¹ * (t - 1) = 1 := inv_mul_cancel₀ ht1.ne'
    have hw : (2 * (t - 1)⁻¹ + 1) * (t - 1) = t + 1 := by
      linear_combination 2 * hinv
    have hzt : 1 / (2 * (t - 1)⁻¹ + 1) * (t + 1) = t - 1 := by
      rw [← hw, ← mul_assoc, hz1, one_mul]
    nlinarith [mul_lt_mul_of_pos_right h' (by linarith : (0:ℝ) < t + 1), hzt]
  have main : ∀ p q : ℝ, 0 < q → q < p → p ^ q = q ^ p →
      Real.exp (p + q) < p ^ p * q ^ q := by
    intro p q hq hpq hh
    have hp : 0 < p := by linarith
    have hlog := congrArg Real.log hh
    rw [Real.log_rpow hp, Real.log_rpow hq] at hlog
    have ht : 1 < p / q := (one_lt_div hq).mpr hpq
    have hk := key (p / q) ht
    rw [Real.log_div hp.ne' hq.ne'] at hk
    have hdiv : p / q * q = p := by field_simp
    have h1 := mul_lt_mul_of_pos_right hk hq
    have h5 : p / q * q * (Real.log p - Real.log q) = p * (Real.log p - Real.log q) := by
      rw [hdiv]
    have hA : 2 * (p - q) < (p + q) * (Real.log p - Real.log q) := by
      nlinarith [h1, hdiv, h5]
    have hB : p ^ 2 - q ^ 2 < (Real.log p - Real.log q) * (p ^ 2 + q ^ 2) := by
      nlinarith [mul_lt_mul_of_pos_right hA (by positivity : (0:ℝ) < p ^ 2 + q ^ 2),
        mul_nonneg (sub_nonneg.mpr hpq.le) (sq_nonneg (p - q)), add_pos hp hq]
    have hid : (p - q) * (p * Real.log p + q * Real.log q)
        = (Real.log p - Real.log q) * (p ^ 2 + q ^ 2) := by
      linear_combination (-(p + q)) * hlog
    have hC : p + q < p * Real.log p + q * Real.log q := by
      nlinarith [hid, hB, sub_pos.mpr hpq]
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    nlinarith [hC]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := main y x hx hlt h.symm
    rw [add_comm x y, mul_comm (x ^ x)]
    exact this
  · exact main x y hy hlt h
```
