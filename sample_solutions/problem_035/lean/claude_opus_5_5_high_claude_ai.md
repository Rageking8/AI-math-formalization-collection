# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `26 September 2026`\
Line count: `51`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem unique_pos_int_digit_length_ineq (n : ℕ) (hn : 0 < n) :
    n * (Nat.digits 10 n).length ≤ (Nat.digits 10 n.factorial).length ↔ n = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m ≠ 0 := by omega
    have key : ∀ k : ℕ, (k+1).factorial ≤ (k+1)^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, pow_succ]
        calc (k+1+1) * (k+1).factorial ≤ (k+1+1) * (k+1)^k := Nat.mul_le_mul_left _ ih
          _ ≤ (k+1+1) * (k+1+1)^k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = (k+1+1)^k * (k+1+1) := by ring
    obtain ⟨d, hdd⟩ : ∃ d, (Nat.digits 10 (m+1)).length = d := ⟨_, rfl⟩
    have hd : m + 1 < 10 ^ d := by
      rw [← hdd]
      first
      | exact Nat.lt_base_pow_length_digits (by norm_num)
      | exact Nat.lt_base_pow_length_digits' (b := 8)
    rw [hdd] at h
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        rw [pow_zero] at hd
        omega
      · exact h0
    have hpow : (m+1)^m < (10^d)^m := by
      first
      | exact Nat.pow_lt_pow_left hd hm
      | exact pow_lt_pow_left hd (by omega) hm
    have hlt : (m+1).factorial < 10 ^ (d*m) := by
      calc (m+1).factorial ≤ (m+1)^m := key m
        _ < (10^d)^m := hpow
        _ = 10^(d*m) := by rw [pow_mul]
    have hlen : (Nat.digits 10 (m+1).factorial).length ≤ d*m := by
      first
      | exact Nat.digits_length_le_iff_lt_base_pow.mpr hlt
      | exact (Nat.lt_base_pow_iff_digits_le 8 _).mp hlt
      | exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp
          (lt_of_le_of_lt (Nat.base_pow_length_digits_le 10 _ (by norm_num)
            (Nat.factorial_ne_zero _)) (by rw [pow_succ]; linarith)))
    nlinarith
  · rintro rfl
    rw [Nat.factorial_one, Nat.digits_of_lt 10 1 (by norm_num) (by norm_num)]
    simp
```
