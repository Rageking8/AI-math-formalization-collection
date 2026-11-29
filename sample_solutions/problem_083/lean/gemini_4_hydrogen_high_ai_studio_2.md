# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `29 November 2026`\
Line count: `38`\
Turn count: `2`

## Note

The model was explicitly told to golf the proof.

## Solution

```lean4
import Mathlib

theorem six_digit_triangular_digit_sum (a b : ℕ)
    (ha_digits : 10 ^ 5 ≤ a ∧ a < 10 ^ 6) (hb_digits : 10 ^ 5 ≤ b ∧ b < 10 ^ 6)
      (ha_tri : ∃ k : ℕ, a = k * (k + 1) / 2) (hb_tri : ∃ k : ℕ, b = k * (k + 1) / 2)
      (h_diff : b - a = 13761) (h_sum : (Nat.digits 10 (a * b)).sum = 54) :
      b = 299151 := by
  rcases ha_tri with ⟨m, rfl⟩
  rcases hb_tri with ⟨n, rfl⟩
  norm_num at ha_digits hb_digits
  have h2 k := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have := h2 m; have := h2 n
  have h_eq : n * (n + 1) = m * (m + 1) + 27522 := by omega
  rcases Nat.exists_eq_add_of_lt (by
    by_contra
    have := Nat.mul_le_mul (by omega : n ≤ m) (by omega : n + 1 ≤ m + 1)
    omega : m < n) with ⟨d, rfl⟩
  have : 447 ≤ m := by
    by_contra
    have := Nat.mul_le_mul (by omega : m ≤ 446) (by omega : m + 1 ≤ 447)
    omega
  have h_fac : (d + 1) * (2 * m + d + 2) = 27522 := by ring_nf at h_eq ⊢; linarith
  have hd : d < 30 := by
    by_contra
    have := Nat.mul_le_mul (by omega : 31 ≤ d + 1) (by omega : 926 ≤ 2 * m + d + 2)
    omega
  obtain rfl : m = (27522 / (d + 1) - d - 2) / 2 := by
    rw [← h_fac, Nat.mul_div_cancel_left _ (by omega : 0 < d + 1)]; omega
  have hd10 n : (Nat.digits 10 n).sum =
      if n = 0 then 0 else n % 10 + (Nat.digits 10 (n / 10)).sum := by
    cases n <;> simp [@Nat.digits_def' 10 (by decide), List.sum_cons, List.sum_nil, Nat.zero_lt_succ]
  rcases (by decide : ∀ d < 30, let m := (27522 / (d + 1) - d - 2) / 2;
      (d + 1) * (2 * m + d + 2) = 27522 → 100000 ≤ m * (m + 1) / 2 →
      (m + d + 1) * (m + d + 1 + 1) / 2 < 1000000 → d = 10 ∨ d = 17 ∨ d = 21)
      d hd h_fac ha_digits.1 hb_digits.2 with rfl | rfl | rfl <;>
    first | decide | (
      norm_num at h_sum
      repeat (rw [hd10] at h_sum; norm_num [ite_true, ite_false] at h_sum))
```
