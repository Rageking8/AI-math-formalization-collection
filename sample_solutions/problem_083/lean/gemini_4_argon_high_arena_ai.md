# Gemini 4 Argon High (Arena AI)

Model: `gemini-4-argon-high` (via Arena AI)\
Date: `29 November 2026`\
Line count: `60`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem six_digit_triangular_digit_sum (a b : ℕ)
    (ha_digits : 10 ^ 5 ≤ a ∧ a < 10 ^ 6) (hb_digits : 10 ^ 5 ≤ b ∧ b < 10 ^ 6)
      (ha_tri : ∃ k : ℕ, a = k * (k + 1) / 2) (hb_tri : ∃ k : ℕ, b = k * (k + 1) / 2)
      (h_diff : b - a = 13761) (h_sum : (Nat.digits 10 (a * b)).sum = 54) :
      b = 299151 := by
  have even_mul_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    obtain ⟨q, rfl | rfl⟩ : ∃ q, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩
    · have : 2 * q * (2 * q + 1) = 2 * (q * (2 * q + 1)) := by ring
      omega
    · have : (2 * q + 1) * (2 * q + 1 + 1) = 2 * ((2 * q + 1) * (q + 1)) := by ring
      omega
  rcases ha_tri with ⟨j, ha⟩
  rcases hb_tri with ⟨k, hb⟩
  have hj2 : 2 * a = j * (j + 1) := by
    have := even_mul_succ j
    omega
  have hk2 : 2 * b = k * (k + 1) := by
    have := even_mul_succ k
    omega
  have hj_bound : 447 ≤ j := by
    by_contra h
    have hj1 : j ≤ 446 := by omega
    have hj2' : j + 1 ≤ 447 := by omega
    have : j * (j + 1) ≤ 446 * 447 := Nat.mul_le_mul hj1 hj2'
    omega
  have hk_bound : k ≤ 1413 := by
    by_contra h
    have hk1 : 1414 ≤ k := by omega
    have hk2' : 1415 ≤ k + 1 := by omega
    have : 1414 * 1415 ≤ k * (k + 1) := Nat.mul_le_mul hk1 hk2'
    omega
  have hjk_lt : j < k := by
    by_contra h
    have h1 : k ≤ j := by omega
    have h2 : k + 1 ≤ j + 1 := by omega
    have : k * (k + 1) ≤ j * (j + 1) := Nat.mul_le_mul h1 h2
    omega
  obtain ⟨d, hkd⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  have hd_pos : 1 ≤ d := by omega
  have hdj : 2 * d * j + d * (d + 1) = 27522 := by
    have h_expand : k * (k + 1) = j * (j + 1) + (2 * d * j + d * (d + 1)) := by
      rw [hkd]
      ring
    omega
  have hd_le : d ≤ 30 := by
    by_contra h
    have hd2 : 62 ≤ 2 * d := by omega
    have : 62 * 447 ≤ 2 * d * j := Nat.mul_le_mul hd2 hj_bound
    omega
  have hjk : (j = 614 ∧ k = 636) ∨ (j = 755 ∧ k = 773) ∨ (j = 1245 ∧ k = 1256) := by
    revert hdj hkd
    interval_cases d <;> omega
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ha, hb] at h_sum
    exact absurd h_sum (by decide)
  · omega
  · rw [ha, hb] at h_sum
    exact absurd h_sum (by decide)
```
