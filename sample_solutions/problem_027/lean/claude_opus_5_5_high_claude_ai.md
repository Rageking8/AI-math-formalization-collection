# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `23`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem no_nat_satisfies_congruence :
    ¬ ∃ n : ℕ, (29 ^ n + 13 * n ^ 4 + 5 * n ^ 3) % 65 = 5 := by
  rintro ⟨n, hn⟩
  have h29 : 29 ^ n % 5 = 1 ∨ 29 ^ n % 5 = 4 := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · left
      rw [hk, pow_mul, Nat.pow_mod]
      norm_num
    · right
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
  have h4 : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4)
      with h | h | h | h | h <;> simp [h]
  revert hn h29 h4
  generalize 29 ^ n = a
  generalize n ^ 4 = b
  generalize n ^ 3 = c
  intro h1 h2 h3
  omega
```
