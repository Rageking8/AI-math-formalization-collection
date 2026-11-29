# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `42`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem positive_real_inequality (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y)
      (h_sum : x ^ 2 + y ^ 2 = 1) :
      ((x ^ (2 * x)) / (3 * y)) + ((y ^ (2 * y)) / (3 * x)) > 1 / (x ^ 2 + y ^ 2 + 4 * x * y) := by
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have h2 : ∀ t : ℝ, 0 < t → t ≤ 1 → t ^ 2 ≤ t ^ (2 * t) := by
    intro t ht ht1
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show 2 * t ≤ (2:ℝ) by linarith)
    have e : t ^ (2:ℝ) = t ^ 2 := by
      first
        | exact Real.rpow_two t
        | norm_cast
        | simp
    rw [e] at h
    exact h
  have ha := h2 x hx hx1
  have hb := h2 y hy hy1
  have hxy : 0 < x * y := mul_pos hx hy
  have hp : x * y ≤ 1 / 2 := by nlinarith [sq_nonneg (x - y)]
  have hs : 1 < x + y := by nlinarith
  have hcube : x ^ 3 + y ^ 3 = (x + y) * (1 - x * y) := by
    have : x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 + y ^ 2 - x * y) := by ring
    rw [this, h_sum]
  have hQ : 3 * (x * y) ≤ (1 - x * y) * (1 + 4 * (x * y)) := by nlinarith
  have hQpos : 0 < (1 - x * y) * (1 + 4 * (x * y)) :=
    mul_pos (by linarith) (by linarith)
  have key : 3 * (x * y) < (x ^ 3 + y ^ 3) * (1 + 4 * (x * y)) := by
    rw [hcube]
    nlinarith [mul_lt_mul_of_pos_right hs hQpos]
  have step1 : x ^ 2 / (3 * y) + y ^ 2 / (3 * x)
      ≤ x ^ (2 * x) / (3 * y) + y ^ (2 * y) / (3 * x) := by
    have h3y : (0:ℝ) ≤ 3 * y := by linarith
    have h3x : (0:ℝ) ≤ 3 * x := by linarith
    exact add_le_add (div_le_div_of_nonneg_right ha h3y) (div_le_div_of_nonneg_right hb h3x)
  have step2 : 1 / (x ^ 2 + y ^ 2 + 4 * x * y) < x ^ 2 / (3 * y) + y ^ 2 / (3 * x) := by
    rw [h_sum, div_add_div _ _ (by linarith : (0:ℝ) < 3 * y).ne' (by linarith : (0:ℝ) < 3 * x).ne',
      div_lt_div_iff₀ (by nlinarith) (mul_pos (by linarith) (by linarith))]
    nlinarith [key]
  linarith
```
