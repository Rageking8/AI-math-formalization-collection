# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `50`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem unique_real_solution_nested_radical (x : ℝ) (hx : 0 ≤ x) :
    (19 * Real.sqrt (2 * x + 1) + 34 * Real.sqrt x) ^ (1 / 3 : ℝ) =
      Real.sqrt (2 * x + 1) + Real.sqrt x ↔ x = 4 := by
  set a := Real.sqrt (2 * x + 1) with ha_def
  set b := Real.sqrt x with hb_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * x + 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x := Real.sq_sqrt hx
  have hy : 0 ≤ 19 * a + 34 * b := by linarith
  constructor
  · intro h
    have h3 : (a + b) ^ 3 = 19 * a + 34 * b := by
      rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num
    have hkey : a * (5 * x - 18) = b * (31 - 7 * x) := by
      linear_combination h3 - a * ha2 - 3 * b * ha2 - 3 * a * hb2 - b * hb2
    have hsq : (2 * x + 1) * (5 * x - 18) ^ 2 = x * (31 - 7 * x) ^ 2 := by
      linear_combination (a * (5 * x - 18) + b * (31 - 7 * x)) * hkey
        - (5 * x - 18) ^ 2 * ha2 + (31 - 7 * x) ^ 2 * hb2
    have hpoly : (x - 4) * (x ^ 2 + 103 * x - 81) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hpoly with h1 | h1
    · linarith
    · exfalso
      have hx1 : x < 1 := by nlinarith [sq_nonneg x]
      have ha1 : 1 ≤ a := by nlinarith
      nlinarith [mul_nonneg hb0 (show (0:ℝ) ≤ 31 - 7 * x by linarith),
        mul_pos (show (0:ℝ) < a by linarith) (show (0:ℝ) < 18 - 5 * x by linarith)]
  · intro h
    have ha3 : a = 3 := by
      have h' : (a - 3) * (a + 3) = 0 := by
        rw [h] at ha2
        linear_combination ha2
      rcases mul_eq_zero.mp h' with h'' | h''
      · linarith
      · linarith
    have hb3 : b = 2 := by
      have h' : (b - 2) * (b + 2) = 0 := by
        rw [h] at hb2
        linear_combination hb2
      rcases mul_eq_zero.mp h' with h'' | h''
      · linarith
      · linarith
    rw [ha3, hb3]
    rw [show (19 * 3 + 34 * 2 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
```
