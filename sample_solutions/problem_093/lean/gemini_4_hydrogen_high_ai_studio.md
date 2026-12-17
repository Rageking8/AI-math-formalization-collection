# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `17 December 2026`\
Line count: `103`\
Turn count: `1`

## Solution

```lean4
import Mathlib

def preconditions (a b : ℂ) : Prop :=
  ‖a ^ 3 + b ^ 3‖ = 2 ∧ 1 ≤ ‖a - b‖ ∧ ‖a - b‖ ≤ 2

theorem tight_lower_bound_complex_ratio :
    let bound := (Real.goldenRatio ^ (1 / 3 : ℝ) - (Real.goldenRatio - 1) ^ (1 / 3 : ℝ)) ^ 2;
      (∀ a b : ℂ, preconditions a b → bound ≤ ‖a + b‖ ^ 2 / ‖a - b‖ ^ 2) ∧
      (∃ a b : ℂ, preconditions a b ∧ ‖a + b‖ ^ 2 / ‖a - b‖ ^ 2 = bound) := by
  dsimp only
  set u : ℝ := Real.goldenRatio ^ (1 / 3 : ℝ)
  set v : ℝ := (Real.goldenRatio - 1) ^ (1 / 3 : ℝ)
  set r₀ : ℝ := u - v
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1_pos : 0 < Real.goldenRatio - 1 := sub_pos.mpr Real.one_lt_goldenRatio
  have hu3 : u ^ 3 = Real.goldenRatio := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hφ_pos.le]
    have h13 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [h13, Real.rpow_one]
  have hv3 : v ^ 3 = Real.goldenRatio - 1 := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hφ1_pos.le]
    have h13 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [h13, Real.rpow_one]
  have huv : u * v = 1 := by
    dsimp [u, v]
    rw [← Real.mul_rpow hφ_pos.le hφ1_pos.le]
    have hprod : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
      have hsq := Real.goldenRatio_sq
      linarith
    rw [hprod, Real.one_rpow]
  have hr0_pos : 0 < r₀ := by
    dsimp [r₀, u, v]
    exact sub_pos.mpr (Real.rpow_lt_rpow hφ1_pos.le (by linarith) (by norm_num))
  have hr0_eq : r₀ ^ 3 + 3 * r₀ = 1 := by
    calc r₀ ^ 3 + 3 * r₀
        = (u - v) ^ 3 + 3 * (u - v) := rfl
      _ = u ^ 3 - v ^ 3 - 3 * (u * v) * (u - v) + 3 * (u - v) := by ring
      _ = Real.goldenRatio - (Real.goldenRatio - 1) - 3 * 1 * (u - v) + 3 * (u - v) := by
            rw [hu3, hv3, huv]
      _ = 1 := by ring
  constructor
  · intro a b ⟨h1, h2, h3⟩
    have hid : (a + b) ^ 3 + 3 * (a + b) * (a - b) ^ 2 = 4 * (a ^ 3 + b ^ 3) := by ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have h3norm : ‖(3 : ℂ)‖ = 3 := by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have h8 : 8 ≤ ‖a + b‖ ^ 3 + 3 * ‖a + b‖ * ‖a - b‖ ^ 2 := by
      calc (8 : ℝ)
          = 4 * 2 := by norm_num
        _ = ‖(4 : ℂ)‖ * ‖a ^ 3 + b ^ 3‖ := by rw [h4, h1]
        _ = ‖(4 : ℂ) * (a ^ 3 + b ^ 3)‖ := by rw [norm_mul]
        _ = ‖(a + b) ^ 3 + 3 * (a + b) * (a - b) ^ 2‖ := by rw [hid]
        _ ≤ ‖(a + b) ^ 3‖ + ‖3 * (a + b) * (a - b) ^ 2‖ := norm_add_le _ _
        _ = ‖a + b‖ ^ 3 + ‖(3 : ℂ)‖ * ‖a + b‖ * ‖a - b‖ ^ 2 := by
              simp only [norm_pow, norm_mul]
        _ = ‖a + b‖ ^ 3 + 3 * ‖a + b‖ * ‖a - b‖ ^ 2 := by rw [h3norm]
    have hY2 : ‖a - b‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (a - b)]
    have hXY2 : ‖a + b‖ * ‖a - b‖ ^ 2 ≤ 4 * ‖a + b‖ := by
      nlinarith [norm_nonneg (a + b)]
    have h8' : 8 ≤ ‖a + b‖ ^ 3 + 12 * ‖a + b‖ := by linarith
    have hX_ge : 2 * r₀ ≤ ‖a + b‖ := by
      have hfactor :
          (‖a + b‖ - 2 * r₀) * (‖a + b‖ ^ 2 + ‖a + b‖ * (2 * r₀) + (2 * r₀) ^ 2 + 12) =
            (‖a + b‖ ^ 3 + 12 * ‖a + b‖) - 8 * (r₀ ^ 3 + 3 * r₀) := by ring
      have hpos : 0 < ‖a + b‖ ^ 2 + ‖a + b‖ * (2 * r₀) + (2 * r₀) ^ 2 + 12 := by
        nlinarith [norm_nonneg (a + b)]
      by_contra! hlt
      have hneg :
          (‖a + b‖ - 2 * r₀) * (‖a + b‖ ^ 2 + ‖a + b‖ * (2 * r₀) + (2 * r₀) ^ 2 + 12) < 0 := by
        nlinarith
      linarith
    have hX2_ge : 4 * r₀ ^ 2 ≤ ‖a + b‖ ^ 2 := by nlinarith
    have hY_pos : 0 < ‖a - b‖ := by linarith
    have hY2_pos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos hY_pos
    rw [le_div_iff₀ hY2_pos]
    nlinarith [sq_nonneg r₀]
  · have hnorm_sub : ‖((r₀ + 1 : ℝ) : ℂ) - ((r₀ - 1 : ℝ) : ℂ)‖ = 2 := by
      rw [show ((r₀ + 1 : ℝ) : ℂ) - ((r₀ - 1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hnorm_add : ‖((r₀ + 1 : ℝ) : ℂ) + ((r₀ - 1 : ℝ) : ℂ)‖ = 2 * r₀ := by
      rw [show ((r₀ + 1 : ℝ) : ℂ) + ((r₀ - 1 : ℝ) : ℂ) = ((2 * r₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨((r₀ + 1 : ℝ) : ℂ), ((r₀ - 1 : ℝ) : ℂ), ⟨?_, ?_, ?_⟩, ?_⟩
    · have hab_cube :
          (((r₀ + 1 : ℝ) : ℂ) ^ 3 + ((r₀ - 1 : ℝ) : ℂ) ^ 3) = ((2 : ℝ) : ℂ) := by
        have hreal : (r₀ + 1) ^ 3 + (r₀ - 1) ^ 3 = 2 := by
          calc (r₀ + 1) ^ 3 + (r₀ - 1) ^ 3
              = 2 * (r₀ ^ 3 + 3 * r₀) := by ring
            _ = 2 * 1 := by rw [hr0_eq]
            _ = 2 := by ring
        calc (((r₀ + 1 : ℝ) : ℂ) ^ 3 + ((r₀ - 1 : ℝ) : ℂ) ^ 3)
            = (((r₀ + 1) ^ 3 + (r₀ - 1) ^ 3 : ℝ) : ℂ) := by push_cast; ring
          _ = ((2 : ℝ) : ℂ) := by rw [hreal]
      rw [hab_cube, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    · linarith
    · linarith
    · rw [hnorm_add, hnorm_sub]
      ring
```
