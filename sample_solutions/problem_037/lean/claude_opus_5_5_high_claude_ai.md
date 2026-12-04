# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `26 September 2026`\
Line count: `53`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem min_poly_eq_max_exp_iff_eq_two (x : ℝ) :
    min (x ^ 3 - 2 * x ^ 2 + 3) (x ^ 2 - 1) = max ((3 : ℝ) ^ x - 6) (7 - (2 : ℝ) ^ x) ↔ x = 2 := by
  constructor
  · intro h
    rcases lt_trichotomy x 2 with hlt | heq | hgt
    · exfalso
      have h1 : (2:ℝ) ^ x < 4 := by
        calc (2:ℝ) ^ x < (2:ℝ) ^ (2:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
          _ = 4 := by rw [Real.rpow_two]; norm_num
      have h2 : min (x ^ 3 - 2 * x ^ 2 + 3) (x ^ 2 - 1) < 3 := by
        by_cases hx : x < -1
        · have hq : 0 < x ^ 2 - 3 * x + 3 := by nlinarith [sq_nonneg (x - 3 / 2)]
          have hm := mul_neg_of_neg_of_pos (show x + 1 < 0 by linarith) hq
          have hp : x ^ 3 - 2 * x ^ 2 + 3 < 0 := by nlinarith
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        · push_neg at hx
          have hm := mul_pos (sub_pos.2 hlt) (show (0:ℝ) < x + 2 by linarith)
          exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
      have h3 : 3 < max ((3 : ℝ) ^ x - 6) (7 - (2 : ℝ) ^ x) :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
    · exact heq
    · exfalso
      have hL : 1 < Real.log 3 := by
        have h' : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have : Real.exp 1 < Real.exp (Real.log 3) := by
          rw [Real.exp_log (by norm_num)]; exact h'
        exact Real.exp_lt_exp.mp this
      have ha : 1 + Real.log 3 * (x - 2) / 2 ≤ Real.exp (Real.log 3 * (x - 2) / 2) := by
        have := Real.add_one_le_exp (Real.log 3 * (x - 2) / 2); linarith
      have hb : x / 2 ≤ Real.exp (Real.log 3 * (x - 2) / 2) := by
        nlinarith [mul_pos (sub_pos.2 hL) (sub_pos.2 hgt)]
      have hsplit : (3:ℝ) ^ x = 9 * (Real.exp (Real.log 3 * (x - 2) / 2)
          * Real.exp (Real.log 3 * (x - 2) / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have e : Real.log 3 * x = Real.log 3 + Real.log 3
            + (Real.log 3 * (x - 2) / 2 + Real.log 3 * (x - 2) / 2) := by ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
        ring
      have key : x ^ 2 + 5 < (3:ℝ) ^ x := by
        rw [hsplit]
        have hx2 : 0 ≤ x / 2 := by linarith
        nlinarith [mul_le_mul hb hb hx2 (le_trans hx2 hb),
          mul_pos (sub_pos.2 hgt) (show (0:ℝ) < x + 2 by linarith)]
      have h2 : min (x ^ 3 - 2 * x ^ 2 + 3) (x ^ 2 - 1) ≤ x ^ 2 - 1 := min_le_right _ _
      have h3 : (3:ℝ) ^ x - 6 ≤ max ((3 : ℝ) ^ x - 6) (7 - (2 : ℝ) ^ x) := le_max_left _ _
      linarith
  · rintro rfl
    have e1 : (3:ℝ) ^ (2:ℝ) = 9 := by rw [Real.rpow_two]; norm_num
    have e2 : (2:ℝ) ^ (2:ℝ) = 4 := by rw [Real.rpow_two]; norm_num
    rw [e1, e2]; norm_num
```
