# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `20`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem positive_solutions_sqrt_eq (x : ℝ) (hx : 0 < x) :
    Real.sqrt (2 * (x - 3) ^ 2 + 4) = Real.sqrt (12 / x) ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
  constructor
  · intro h
    have h1 : (0:ℝ) ≤ 2 * (x - 3) ^ 2 + 4 := by positivity
    have h2 : (0:ℝ) ≤ 12 / x := by positivity
    have h3 : 2 * (x - 3) ^ 2 + 4 = 12 / x := by
      rw [← Real.sq_sqrt h1, ← Real.sq_sqrt h2, h]
    have h4 : (2 * (x - 3) ^ 2 + 4) * x = 12 := by
      rw [h3]; field_simp [hx.ne']
    have h5 : (x - 1) * (x - 2) * (x - 3) = 0 := by
      linear_combination h4 / 2
    rcases mul_eq_zero.mp h5 with h6 | h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num
```
