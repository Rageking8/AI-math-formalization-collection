# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `29 November 2026`\
Line count: `82`\
Turn count: `2`

## Solution

```lean4
import Mathlib

theorem six_digit_triangular_digit_sum (a b : ℕ)
    (ha_digits : 10 ^ 5 ≤ a ∧ a < 10 ^ 6) (hb_digits : 10 ^ 5 ≤ b ∧ b < 10 ^ 6)
      (ha_tri : ∃ k : ℕ, a = k * (k + 1) / 2) (hb_tri : ∃ k : ℕ, b = k * (k + 1) / 2)
      (h_diff : b - a = 13761) (h_sum : (Nat.digits 10 (a * b)).sum = 54) :
      b = 299151 := by
  norm_num at ha_digits hb_digits
  have two_mul_tri : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) := by
    intro k
    by_cases h : k % 2 = 0
    · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
      rw [ht]
      have : 2 * t * (2 * t + 1) = 2 * (t * (2 * t + 1)) := by ring
      rw [this]
      omega
    · obtain ⟨t, ht⟩ : ∃ t, k + 1 = 2 * t := ⟨(k + 1) / 2, by omega⟩
      rw [ht]
      have : k * (2 * t) = 2 * (k * t) := by ring
      rw [this]
      omega
  obtain ⟨m, hm⟩ := ha_tri
  obtain ⟨n, hn⟩ := hb_tri
  have ha2 : 2 * a = m * (m + 1) := by rw [hm, two_mul_tri]
  have hb2 : 2 * b = n * (n + 1) := by rw [hn, two_mul_tri]
  have hm_ge : 447 ≤ m := by
    by_contra! h
    have h1 : m * (m + 1) ≤ 446 * 447 := Nat.mul_le_mul (by omega) (by omega)
    norm_num at h1
    omega
  have hn_le : n ≤ 1413 := by
    by_contra! h
    have h1 : 1414 * 1415 ≤ n * (n + 1) := Nat.mul_le_mul h (by omega)
    norm_num at h1
    omega
  have hmn : m < n := by
    by_contra! h
    have h1 : n * (n + 1) ≤ m * (m + 1) := Nat.mul_le_mul h (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  have hd_pos : 1 ≤ d := by omega
  have h_eq : d * (2 * m + d + 1) = 27522 := by
    have h1 : n * (n + 1) = m * (m + 1) + 27522 := by omega
    rw [hd] at h1
    have h2 : (m + d) * (m + d + 1) = m * (m + 1) + d * (2 * m + d + 1) := by ring
    omega
  have hd_ge : 10 ≤ d := by
    by_contra! h
    have h1 : 2 * m + d + 1 ≤ 2826 := by omega
    have h2 : d * (2 * m + d + 1) ≤ 9 * 2826 := Nat.mul_le_mul (by omega) h1
    norm_num at h2
    omega
  have hd_le : d ≤ 30 := by
    by_contra! h
    have h1 : 31 * 896 ≤ d * (2 * m + d + 1) := Nat.mul_le_mul h (by omega)
    norm_num at h1
    omega
  have hd_cases : d = 11 ∨ d = 18 ∨ d = 22 := by
    have h_dvd : 27522 % d = 0 := Nat.mod_eq_zero_of_dvd ⟨2 * m + d + 1, h_eq.symm⟩
    have h_fin : ∀ x : Fin 31, 10 ≤ x.1 → 27522 % x.1 = 0 →
        x.1 = 11 ∨ x.1 = 18 ∨ x.1 = 22 := by decide
    exact h_fin ⟨d, by omega⟩ hd_ge h_dvd
  rcases hd_cases with rfl | rfl | rfl
  · have hm_val : m = 1245 := by omega
    have hn_val : n = 1256 := by omega
    have ha_val : a = 775635 := by rw [hm, hm_val]
    have hb_val : b = 789396 := by rw [hn, hn_val]
    have hab_digits : Nat.digits 10 (a * b) = [0, 6, 4, 6, 6, 1, 3, 8, 2, 2, 1, 6] := by
      rw [ha_val, hb_val]; norm_num
    rw [hab_digits] at h_sum
    exact absurd h_sum (by decide)
  · have hm_val : m = 755 := by omega
    have hn_val : n = 773 := by omega
    rw [hn, hn_val]
  · have hm_val : m = 614 := by omega
    have hn_val : n = 636 := by omega
    have ha_val : a = 188805 := by rw [hm, hm_val]
    have hb_val : b = 202566 := by rw [hn, hn_val]
    have hab_digits : Nat.digits 10 (a * b) = [0, 3, 6, 3, 7, 4, 5, 4, 2, 8, 3] := by
      rw [ha_val, hb_val]; norm_num
    rw [hab_digits] at h_sum
    exact absurd h_sum (by decide)
```
