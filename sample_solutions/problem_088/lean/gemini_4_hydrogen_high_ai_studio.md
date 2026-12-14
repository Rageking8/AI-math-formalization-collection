# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `14 December 2026`\
Line count: `102`\
Turn count: `2`

## Solution

```lean4
import Mathlib

theorem diophantine_set_eq :
    { x : ℤ | 0 < x ∧ ∃ (y z : ℤ), 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + 6 = x * y * z } =
      { x : ℤ | 0 < x ∧ IsSquare (15 * x ^ 2 - 6) } := by
  have z_eq_eight : ∀ {x₀ y₀ z : ℤ}, 0 < x₀ → 0 < y₀ → 0 < z →
      x₀ ^ 2 + y₀ ^ 2 + 6 = x₀ * y₀ * z → z = 8 := by
    intro x₀ y₀ z hx₀ hy₀ hz heq₀
    have main : ∀ (s : ℕ) (x₁ y₁ : ℤ), 0 < x₁ → 0 < y₁ → x₁ + y₁ ≤ s →
        x₁ ^ 2 + y₁ ^ 2 + 6 = x₁ * y₁ * z → z = 8 := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        have step : ∀ (x y : ℤ), 0 < x → 0 < y → x + y ≤ s → x ≤ y →
            x ^ 2 + y ^ 2 + 6 = x * y * z → z = 8 := by
          intro x y hx hy hs hxy heq
          have hprod : y * (x * z - y) = x ^ 2 + 6 := by
            calc y * (x * z - y) = x * y * z - y ^ 2 := by ring
              _ = x ^ 2 + y ^ 2 + 6 - y ^ 2 := by rw [← heq]
              _ = x ^ 2 + 6 := by ring
          have hy' : 0 < x * z - y := by nlinarith [sq_nonneg x]
          have heq' : x ^ 2 + (x * z - y) ^ 2 + 6 = x * (x * z - y) * z := by
            calc x ^ 2 + (x * z - y) ^ 2 + 6
                = (x ^ 2 + y ^ 2 + 6) + x * z * (x * z - 2 * y) := by ring
              _ = x * y * z + x * z * (x * z - 2 * y) := by rw [heq]
              _ = x * (x * z - y) * z := by ring
          by_cases hlt : x * z - y < y
          · let m : ℕ := (x + (x * z - y)).toNat
            have hm_eq : (m : ℤ) = x + (x * z - y) := Int.toNat_of_nonneg (by omega)
            have hm_lt : m < s := by omega
            exact ih m hm_lt x (x * z - y) hx hy' (by omega) heq'
          · have hle : y ≤ x * z - y := by omega
            have hsq : y ^ 2 ≤ x ^ 2 + 6 := by nlinarith
            rcases eq_or_lt_of_le hxy with hxy_eq | hlt_xy
            · rw [← hxy_eq] at heq
              by_cases hx1 : x = 1
              · subst hx1; linarith
              · by_cases hx2 : x = 2
                · subst hx2; omega
                · have hx3 : 3 ≤ x := by omega
                  have hx_sq : 9 ≤ x ^ 2 := by nlinarith
                  by_cases hz3 : 3 ≤ z
                  · have h1 : 3 * x ^ 2 ≤ x * x * z := by
                      calc 3 * x ^ 2 = x ^ 2 * 3 := by ring
                        _ ≤ x ^ 2 * z := mul_le_mul_of_nonneg_left hz3 (sq_nonneg x)
                        _ = x * x * z := by ring
                    linarith
                  · have hz2 : z ≤ 2 := by omega
                    have h1 : x * x * z ≤ 2 * x ^ 2 := by
                      calc x * x * z = x ^ 2 * z := by ring
                        _ ≤ x ^ 2 * 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg x)
                        _ = 2 * x ^ 2 := by ring
                    linarith
            · have hxy_sq : (x + 1) ^ 2 ≤ y ^ 2 := by
                have : x + 1 ≤ y := by omega
                nlinarith
              have hx2 : x ≤ 2 := by
                linarith [show (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 by ring]
              have hx12 : x = 1 ∨ x = 2 := by omega
              rcases hx12 with rfl | rfl
              · have hy2 : y = 2 := by
                  by_contra h
                  have : 3 ≤ y := by omega
                  have : 9 ≤ y ^ 2 := by nlinarith
                  linarith
                subst hy2
                omega
              · have hy3 : y = 3 := by
                  by_contra h
                  have : 4 ≤ y := by omega
                  have : 16 ≤ y ^ 2 := by nlinarith
                  linarith
                subst hy3
                omega
        intro x₁ y₁ hx₁ hy₁ hs₁ heq₁
        rcases le_total x₁ y₁ with hxy | hyx
        · exact step x₁ y₁ hx₁ hy₁ hs₁ hxy heq₁
        · exact step y₁ x₁ hy₁ hx₁ (by linarith) hyx
            (by rw [add_comm (y₁ ^ 2), mul_comm y₁ x₁]; exact heq₁)
    exact main (x₀ + y₀).toNat x₀ y₀ hx₀ hy₀ (by omega) heq₀
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, y, z, hy, hz, heq⟩
    refine ⟨hx, ?_⟩
    have hz8 : z = 8 := z_eq_eight hx hy hz heq
    subst hz8
    refine ⟨4 * x - y, ?_⟩
    calc 15 * x ^ 2 - 6
        = 16 * x ^ 2 - (x ^ 2 + 6) := by ring
      _ = 16 * x ^ 2 - (x * y * 8 - y ^ 2) := by
          rw [show x ^ 2 + 6 = x * y * 8 - y ^ 2 by linarith]
      _ = (4 * x - y) * (4 * x - y) := by ring
  · rintro ⟨hx, d, hd⟩
    refine ⟨hx, 4 * x + |d|, 8, by linarith [abs_nonneg d], by norm_num, ?_⟩
    have hd2 : |d| ^ 2 = 15 * x ^ 2 - 6 := by
      calc |d| ^ 2 = d * d := by rw [sq_abs, sq]
        _ = 15 * x ^ 2 - 6 := hd.symm
    calc x ^ 2 + (4 * x + |d|) ^ 2 + 6
        = 17 * x ^ 2 + 8 * x * |d| + |d| ^ 2 + 6 := by ring
      _ = 17 * x ^ 2 + 8 * x * |d| + (15 * x ^ 2 - 6) + 6 := by rw [hd2]
      _ = x * (4 * x + |d|) * 8 := by ring
```
