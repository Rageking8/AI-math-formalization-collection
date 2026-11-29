# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `23`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem gcd_prime_pow_sum_eq_one (x y : ℕ) (hx : Nat.Prime x) (hy : Nat.Prime y) (hne : x ≠ y) :
    Nat.gcd (x ^ (y - 1) + y ^ (x - 1)) (x * y) = 1 := by
  have h1 : Nat.Coprime x (x ^ (y - 1) + y ^ (x - 1)) := by
    rw [Nat.Prime.coprime_iff_not_dvd hx]
    intro h
    have hy1 : y - 1 ≠ 0 := by have := hy.two_le; omega
    have hd : x ∣ x ^ (y - 1) := dvd_pow_self x hy1
    have h2 : x ∣ y ^ (x - 1) := (Nat.dvd_add_right hd).mp h
    have h3 : x ∣ y := hx.dvd_of_dvd_pow h2
    exact hne ((Nat.prime_dvd_prime_iff_eq hx hy).mp h3)
  have h2 : Nat.Coprime y (x ^ (y - 1) + y ^ (x - 1)) := by
    rw [Nat.Prime.coprime_iff_not_dvd hy]
    intro h
    rw [add_comm] at h
    have hx1 : x - 1 ≠ 0 := by have := hx.two_le; omega
    have hd : y ∣ y ^ (x - 1) := dvd_pow_self y hx1
    have h2 : y ∣ x ^ (y - 1) := (Nat.dvd_add_right hd).mp h
    have h3 : y ∣ x := hy.dvd_of_dvd_pow h2
    exact hne ((Nat.prime_dvd_prime_iff_eq hy hx).mp h3).symm
  show Nat.Coprime _ _
  exact Nat.Coprime.mul_right h1.symm h2.symm
```
