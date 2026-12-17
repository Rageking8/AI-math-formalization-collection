# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `17 December 2026`\
Line count: `172`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem irrational_of_x_pow_x_pow_3n_1_eq_2n_pow_7_x (n : ℕ)
    (hn : 0 < n) (x : ℝ) (hx : 0 < x) (h : x ^ (x ^ (3 * n - 1)) =
      (2 * (n : ℝ)) ^ (7 - x)) : Irrational x := by
  have hpow6 : ∀ j : ℕ, j < 6 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ i ih =>
      have h1 : 1 ≤ 6 ^ i := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 6 ^ (i + 1) = 6 ^ i * 6 := pow_succ 6 i
      omega
  rintro ⟨c, rfl⟩
  have hNR : (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have h0 : (0 : ℕ) < 2 * n := by omega
    exact_mod_cast h0
  have hNlog : 0 < Real.log ((2 * n : ℕ) : ℝ) := by
    apply Real.log_pos
    have h1 : (1 : ℕ) < 2 * n := by omega
    exact_mod_cast h1
  obtain ⟨k, hk⟩ : ∃ k, 3 * n - 1 = k + 1 := ⟨3 * n - 2, by omega⟩
  rw [hNR, hk] at h
  have hlog : (c : ℝ) ^ (k + 1) * Real.log (c : ℝ)
      = (7 - (c : ℝ)) * Real.log ((2 * n : ℕ) : ℝ) := by
    have h2 := congrArg Real.log h
    rwa [Real.log_rpow hx, Real.log_rpow hNpos] at h2
  have hc7 : (c : ℝ) < 7 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (1 : ℝ) < (c : ℝ) := by linarith
    have h2 : 0 < Real.log (c : ℝ) := Real.log_pos h1
    have h3 : (0 : ℝ) < (c : ℝ) ^ (k + 1) := pow_pos hx _
    linarith [mul_pos h3 h2,
      mul_nonneg (show (0:ℝ) ≤ (c : ℝ) - 7 by linarith) hNlog.le]
  have hdpos : (0 : ℝ) < (c.den : ℝ) := by
    have h0 : 0 < c.den := Nat.pos_of_ne_zero c.den_nz
    exact_mod_cast h0
  have hdne : ((c.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hnumQ : ((c.num : ℚ)) = c * (c.den : ℚ) := (div_eq_iff hdne).mp (Rat.num_div_den c)
  have hnum : ((c.num : ℝ)) = (c : ℝ) * (c.den : ℝ) := by exact_mod_cast hnumQ
  have hnumpos : 0 < c.num := by
    have h0 : (0 : ℝ) < (c.num : ℝ) := by rw [hnum]; exact mul_pos hx hdpos
    exact_mod_cast h0
  have hnumlt : (c.num : ℝ) < 7 * (c.den : ℝ) := by
    rw [hnum]
    have h0 : (c : ℝ) * (c.den : ℝ) < 7 * (c.den : ℝ) :=
      mul_lt_mul_of_pos_right hc7 hdpos
    linarith
  have hu : ((c.num.toNat : ℕ) : ℝ) = (c.num : ℝ) := by
    have h0 : ((c.num.toNat : ℕ) : ℤ) = c.num := Int.toNat_of_nonneg hnumpos.le
    exact_mod_cast h0
  have hupos : 0 < c.num.toNat := by omega
  have hultd : c.num.toNat < 7 * c.den := by
    have h2 : ((c.num.toNat : ℕ) : ℝ) < ((7 * c.den : ℕ) : ℝ) := by
      rw [hu]; push_cast; exact hnumlt
    exact_mod_cast h2
  obtain ⟨P, Q, hPpos, key⟩ :
      ∃ P Q : ℕ, 0 < P ∧
        (P : ℝ) * Real.log (c : ℝ) = (Q : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    refine ⟨c.num.toNat ^ (k + 1), (7 * c.den - c.num.toNat) * c.den ^ k,
      pow_pos hupos _, ?_⟩
    have e1 : ((c.num.toNat ^ (k + 1) : ℕ) : ℝ) = ((c : ℝ) * (c.den : ℝ)) ^ (k + 1) := by
      rw [Nat.cast_pow, hu, hnum]
    have e2 : (((7 * c.den - c.num.toNat) * c.den ^ k : ℕ) : ℝ)
        = (7 * (c.den : ℝ) - (c : ℝ) * (c.den : ℝ)) * (c.den : ℝ) ^ k := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hultd.le, Nat.cast_mul, hu, hnum]
      push_cast
      ring
    rw [e1, e2]
    linear_combination ((c.den : ℝ)) ^ (k + 1) * hlog
  have hpow : (c : ℝ) ^ P = ((2 * n : ℕ) : ℝ) ^ Q := by
    have l1 : Real.log ((c : ℝ) ^ P) = Real.log (((2 * n : ℕ) : ℝ) ^ Q) := by
      rw [Real.log_pow, Real.log_pow]; exact key
    have l2 := congrArg Real.exp l1
    rwa [Real.exp_log (pow_pos hx P), Real.exp_log (pow_pos hNpos Q)] at l2
  have hpowQ : c ^ P = ((2 * n : ℕ) : ℚ) ^ Q := by exact_mod_cast hpow
  have hintQ : ((c.num : ℚ)) ^ P = ((2 * n : ℕ) : ℚ) ^ Q * ((c.den : ℚ)) ^ P := by
    rw [hnumQ, mul_pow, hpowQ]
  have hintZ : c.num ^ P = ((2 * n : ℕ) : ℤ) ^ Q * ((c.den : ℤ)) ^ P := by
    exact_mod_cast hintQ
  have hdvdZ : ((c.den : ℤ)) ^ P ∣ c.num ^ P :=
    ⟨((2 * n : ℕ) : ℤ) ^ Q, by rw [hintZ]; ring⟩
  have hdvdN : c.den ^ P ∣ c.num.natAbs ^ P := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_pow] using h1
  have hden1 : c.den = 1 := by
    have h2 : c.den ∣ c.num.natAbs := (Nat.pow_dvd_pow_iff (by omega : P ≠ 0)).mp hdvdN
    exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm c.reduced) h2
  have ha7 : c.num < 7 := by
    have h1 := hnumlt
    rw [hden1] at h1
    push_cast at h1
    exact_mod_cast h1
  obtain ⟨A, hA⟩ : ∃ A : ℕ, c.num = (A : ℤ) :=
    ⟨c.num.toNat, (Int.toNat_of_nonneg hnumpos.le).symm⟩
  have hcA : (c : ℝ) = (A : ℝ) := by
    have h1 : ((c.num : ℚ)) = c := by rw [hnumQ, hden1]; norm_num
    have h2 : ((A : ℤ) : ℚ) = c := by rw [← hA]; exact h1
    exact_mod_cast h2.symm
  have hA1 : 1 ≤ A := by omega
  have hA6 : A ≤ 6 := by omega
  have hnat : A ^ (A ^ (k + 1)) = (2 * n) ^ (7 - A) := by
    have e1 : ((A : ℝ)) ^ (k + 1) = ((A ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
    have e2 : (7 : ℝ) - (A : ℝ) = ((7 - A : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : A ≤ 7)]
      push_cast
      ring
    rw [hcA, e1, e2, Real.rpow_natCast, Real.rpow_natCast] at h
    exact_mod_cast h
  obtain ⟨d, hd⟩ : ∃ d : ℕ, 7 - A = d := ⟨_, rfl⟩
  rw [hd] at hnat
  have hd7 : A + d = 7 := by omega
  interval_cases A
  · -- A = 1 : 1 = (2n)^6
    have hd6 : d = 6 := by omega
    subst hd6
    have h3 : (2 * n) ^ 6 = 1 := by rw [← hnat]; simp
    have h5 : 2 ^ 6 ≤ (2 * n) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    rw [h3] at h5
    norm_num at h5
  · -- A = 2 : 2 ^ (2 ^ m) = (2n)^5, so 5 ∣ 2 ^ m
    have hd5 : d = 5 := by omega
    subst hd5
    have hdvd : (2 * n) ∣ 2 ^ (2 ^ (k + 1)) := by
      rw [hnat]; exact dvd_pow_self _ (by norm_num)
    obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [hieq, ← pow_mul] at hnat
    have h4 : 2 ^ (k + 1) = i * 5 := Nat.pow_right_injective (le_refl 2) hnat
    have h5 : (5 : ℕ) ∣ 2 ^ (k + 1) := ⟨i, by rw [h4]; ring⟩
    have h6 : (5 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5
    norm_num at h6
  · -- A = 3 : an even number cannot be a power of 3
    have hd4 : d = 4 := by omega
    subst hd4
    have hdvd : (2 : ℕ) ∣ 3 ^ (3 ^ (k + 1)) := by
      rw [hnat]; exact dvd_pow ⟨n, rfl⟩ (by norm_num)
    have h6 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
    norm_num at h6
  · -- A = 4 : 2 ^ (2 * 4 ^ m) = (2n)^3, so 3 ∣ 2 * 4 ^ m
    have hd3 : d = 3 := by omega
    subst hd3
    have e : (4 : ℕ) ^ (4 ^ (k + 1)) = 2 ^ (2 * 4 ^ (k + 1)) := by
      rw [pow_mul]; norm_num
    rw [e] at hnat
    have hdvd : (2 * n) ∣ 2 ^ (2 * 4 ^ (k + 1)) := by
      rw [hnat]; exact dvd_pow_self _ (by norm_num)
    obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [hieq, ← pow_mul] at hnat
    have h4 : 2 * 4 ^ (k + 1) = i * 3 := Nat.pow_right_injective (le_refl 2) hnat
    have h5 : (3 : ℕ) ∣ 2 * 4 ^ (k + 1) := ⟨i, by rw [h4]; ring⟩
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h5 with h6 | h6
    · norm_num at h6
    · have h9 : (3 : ℕ) ∣ 4 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h6
      norm_num at h9
  · -- A = 5 : an even number cannot be a power of 5
    have hd2 : d = 2 := by omega
    subst hd2
    have hdvd : (2 : ℕ) ∣ 5 ^ (5 ^ (k + 1)) := by
      rw [hnat]; exact dvd_pow ⟨n, rfl⟩ (by norm_num)
    have h6 : (2 : ℕ) ∣ 5 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
    norm_num at h6
  · -- A = 6 : 2n = 6 ^ (6 ^ (3n-1)) is far too large
    have hd1 : d = 1 := by omega
    subst hd1
    rw [pow_one] at hnat
    have h4 : k + 1 < 6 ^ (k + 1) := hpow6 (k + 1)
    have h5 : 3 * n ≤ 6 ^ (k + 1) := by omega
    have h6 : 6 ^ (3 * n) ≤ 6 ^ (6 ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) h5
    have h7 : 3 * n < 6 ^ (3 * n) := hpow6 (3 * n)
    omega
```
