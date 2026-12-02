# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `26 September 2026`\
Line count: `45`\
Turn count: `2`

## Solution

```lean4
import Mathlib

theorem abs_mod_mod_sub_mod_le (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    |((x % y % z : ℤ) - (x % z : ℤ))| ≤ (z : ℤ) - Nat.gcd y z := by
  try push_cast
  have key : ∀ a b : ℤ, a % b + b * (a / b) = a := by
    intro a b
    first
    | exact Int.emod_add_mul_ediv a b
    | linarith [Int.ediv_add_emod a b]
    | linarith [Int.mul_ediv_add_emod a b]
    | linarith [Int.emod_def a b]
    | linarith [EuclideanDomain.mod_add_div a b]
    | (rw [Int.emod_def]; ring)
  have hz' : (0:ℤ) < z := by exact_mod_cast hz
  have hy' : (0:ℤ) < y := by exact_mod_cast hy
  have hgy : ((Nat.gcd y z : ℕ) : ℤ) ∣ (y:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left y z)
  have hgz : ((Nat.gcd y z : ℕ) : ℤ) ∣ (z:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right y z)
  -- the difference is divisible by gcd y z
  have hd : ((Nat.gcd y z : ℕ) : ℤ) ∣ ((x:ℤ) % y % z - (x:ℤ) % z) := by
    have e1 := key ((x:ℤ) % y) z
    have e2 := key (x:ℤ) z
    have e3 := key (x:ℤ) y
    have h : (x:ℤ) % y % z - (x:ℤ) % z
        = -((y:ℤ) * ((x:ℤ) / y)) - (z:ℤ) * ((x:ℤ) % y / z) + (z:ℤ) * ((x:ℤ) / z) := by
      linarith
    rw [h]
    exact dvd_add
      (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hgy _)) (dvd_mul_of_dvd_left hgz _))
      (dvd_mul_of_dvd_left hgz _)
  -- the difference has absolute value < z
  have b1 : 0 ≤ (x:ℤ) % y % z := Int.emod_nonneg _ (ne_of_gt hz')
  have b2 : (x:ℤ) % y % z < z := Int.emod_lt_of_pos _ hz'
  have b3 : 0 ≤ (x:ℤ) % z := Int.emod_nonneg _ (ne_of_gt hz')
  have b4 : (x:ℤ) % z < z := Int.emod_lt_of_pos _ hz'
  have hlt : |(x:ℤ) % y % z - (x:ℤ) % z| < z :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  -- conclude
  have h2 : ((Nat.gcd y z : ℕ) : ℤ) ∣ (z:ℤ) - |(x:ℤ) % y % z - (x:ℤ) % z| :=
    dvd_sub hgz ((dvd_abs _ _).mpr hd)
  have h3 : 0 < (z:ℤ) - |(x:ℤ) % y % z - (x:ℤ) % z| := by linarith
  have h4 := Int.le_of_dvd h3 h2
  linarith
```
