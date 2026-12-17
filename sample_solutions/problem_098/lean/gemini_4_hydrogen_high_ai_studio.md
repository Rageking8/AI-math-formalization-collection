# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `17 December 2026`\
Line count: `186`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem irrational_of_x_pow_x_pow_3n_1_eq_2n_pow_7_x (n : ℕ)
    (hn : 0 < n) (x : ℝ) (hx : 0 < x) (h : x ^ (x ^ (3 * n - 1)) =
      (2 * (n : ℝ)) ^ (7 - x)) : Irrational x := by
  have hx1 : 1 < x := by
    by_contra hx_le
    push_neg at hx_le
    have h_lhs : x ^ (x ^ (3 * n - 1)) ≤ 1 :=
      Real.rpow_le_one hx.le hx_le (by positivity)
    have h2n : (1 : ℝ) < 2 * (n : ℝ) := by
      have hn1 : 1 ≤ n := hn
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h_rhs : 1 < (2 * (n : ℝ)) ^ (7 - x) :=
      Real.one_lt_rpow h2n (by linarith)
    linarith
  have hx7 : x < 7 := by
    by_contra hx_ge
    push_neg at hx_ge
    have h_lhs : 1 < x ^ (x ^ (3 * n - 1)) :=
      Real.one_lt_rpow (by linarith) (by positivity)
    have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have hn1 : 1 ≤ n := hn
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h_rhs : (2 * (n : ℝ)) ^ (7 - x) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h2n (by linarith)
    linarith
  rintro ⟨q, rfl⟩
  have hq_pos : 0 < q := by exact_mod_cast hx
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let p : ℕ := q.num.natAbs
  let d : ℕ := q.den
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (Rat.den_nz q)
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hp_int : (p : ℤ) = q.num := Int.natAbs_of_nonneg hq_num_pos.le
  have hp_coe : (p : ℝ) = (q.num : ℝ) := by exact_mod_cast hp_int
  have hq_eq : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
    calc (q : ℝ) = (((q.num : ℚ) / (q.den : ℚ) : ℚ) : ℝ) := by rw [Rat.num_div_den]
      _ = (q.num : ℝ) / (d : ℝ) := by push_cast; rfl
      _ = (p : ℝ) / (d : ℝ) := by rw [hp_coe]
  have hd_lt_p : d < p := by
    have h1 : (1 : ℝ) < (p : ℝ) / (d : ℝ) := hq_eq ▸ hx1
    have h2 : (d : ℝ) < (p : ℝ) := by
      have := mul_lt_mul_of_pos_right h1 hd_r
      rwa [one_mul, div_mul_cancel₀ _ hd_r.ne'] at this
    exact_mod_cast h2
  have hp_lt_7d : p < 7 * d := by
    have h1 : (p : ℝ) / (d : ℝ) < 7 := hq_eq ▸ hx7
    have h2 : (p : ℝ) < 7 * (d : ℝ) := by
      have := mul_lt_mul_of_pos_right h1 hd_r
      rwa [div_mul_cancel₀ _ hd_r.ne'] at this
    exact_mod_cast h2
  have hp_pos : 0 < p := by omega
  let m : ℕ := 3 * n - 1
  have hm_def : m = 3 * n - 1 := rfl
  have hm2 : 2 ≤ m := by omega
  have h_pow : (((p : ℝ) / (d : ℝ)) ^ (((p : ℝ) / (d : ℝ)) ^ m)) ^ (d ^ m) =
      ((2 * (n : ℝ)) ^ (7 - (p : ℝ) / (d : ℝ))) ^ (d ^ m) := by
    rw [← hq_eq]
    exact congrArg (· ^ (d ^ m)) h
  have h_lhs_eq : (((p : ℝ) / (d : ℝ)) ^ (((p : ℝ) / (d : ℝ)) ^ m)) ^ (d ^ m) =
      (p : ℝ) ^ (p ^ m) / (d : ℝ) ^ (p ^ m) := by
    have hpd_nonneg : (0 : ℝ) ≤ (p : ℝ) / (d : ℝ) := by positivity
    rw [← Real.rpow_natCast (((p : ℝ) / (d : ℝ)) ^ (((p : ℝ) / (d : ℝ)) ^ m)) (d ^ m)]
    rw [← Real.rpow_mul hpd_nonneg]
    have hexp : (((p : ℝ) / (d : ℝ)) ^ m) * ((d ^ m : ℕ) : ℝ) = ((p ^ m : ℕ) : ℝ) := by
      rw [div_pow]
      push_cast
      rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hd_r m))]
    rw [hexp, Real.rpow_natCast, div_pow]
  have h_rhs_eq : ((2 * (n : ℝ)) ^ (7 - (p : ℝ) / (d : ℝ))) ^ (d ^ m) =
      (2 * (n : ℝ)) ^ ((7 * d - p) * d ^ (m - 1)) := by
    have h2n_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    rw [← Real.rpow_natCast ((2 * (n : ℝ)) ^ (7 - (p : ℝ) / (d : ℝ))) (d ^ m)]
    rw [← Real.rpow_mul h2n_nonneg]
    have hm_split : m = (m - 1) + 1 := by omega
    have h7dp : p ≤ 7 * d := hp_lt_7d.le
    have hexp : (7 - (p : ℝ) / (d : ℝ)) * ((d ^ m : ℕ) : ℝ) =
        (((7 * d - p) * d ^ (m - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub h7dp]
      conv_lhs => rw [hm_split, pow_succ]
      push_cast
      calc (7 - (p : ℝ) / (d : ℝ)) * ((d : ℝ) ^ (m - 1) * (d : ℝ))
          = ((7 - (p : ℝ) / (d : ℝ)) * (d : ℝ)) * (d : ℝ) ^ (m - 1) := by ring
        _ = (7 * (d : ℝ) - (p : ℝ)) * (d : ℝ) ^ (m - 1) := by
            rw [sub_mul, div_mul_cancel₀ _ hd_r.ne']
    rw [hexp, Real.rpow_natCast]
  rw [h_lhs_eq, h_rhs_eq] at h_pow
  have h_eq_nat : p ^ (p ^ m) = (2 * n) ^ ((7 * d - p) * d ^ (m - 1)) * d ^ (p ^ m) := by
    have h1 : (p : ℝ) ^ (p ^ m) =
        (2 * (n : ℝ)) ^ ((7 * d - p) * d ^ (m - 1)) * (d : ℝ) ^ (p ^ m) := by
      have := congrArg (· * (d : ℝ) ^ (p ^ m)) h_pow
      rwa [div_mul_cancel₀ _ (ne_of_gt (pow_pos hd_r (p ^ m)))] at this
    exact_mod_cast h1
  have hd_one : d = 1 := by
    by_contra hd_ne
    set r := d.minFac
    have hr_prime : r.Prime := Nat.minFac_prime hd_ne
    have hr_dvd_d : r ∣ d := Nat.minFac_dvd d
    have hd_dvd_pow : d ∣ d ^ (p ^ m) := dvd_pow_self d (ne_of_gt (pow_pos hp_pos m))
    have hd_pow_dvd : d ^ (p ^ m) ∣ p ^ (p ^ m) :=
      ⟨(2 * n) ^ ((7 * d - p) * d ^ (m - 1)), by rw [h_eq_nat]; ring⟩
    have hr_dvd_pow : r ∣ p ^ (p ^ m) := dvd_trans hr_dvd_d (dvd_trans hd_dvd_pow hd_pow_dvd)
    have hr_dvd_p : r ∣ p := hr_prime.dvd_of_dvd_pow hr_dvd_pow
    have hr_dvd_1 : r ∣ 1 := by
      have := Nat.dvd_gcd hr_dvd_p hr_dvd_d
      rwa [Nat.Coprime.gcd_eq_one q.reduced] at this
    exact hr_prime.not_dvd_one hr_dvd_1
  have h_nat : p ^ (p ^ m) = (2 * n) ^ (7 - p) := by
    simpa [hd_one] using h_eq_nat
  have hlt2 : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpos : 0 < 2 ^ k := by positivity
      rw [pow_succ]
      omega
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp_cases with hp2 | hp3 | hp4 | hp5 | hp6
  · rw [hp2, show 7 - 2 = 5 by norm_num] at h_nat
    by_cases hn1 : n = 1
    · rw [hn1] at h_nat
      have hm2' : m = 2 := by omega
      rw [hm2'] at h_nat
      norm_num at h_nat
    · have hn2 : 2 ≤ n := by omega
      have h1 : 2 * n < 2 ^ (n + 1) := by
        rw [pow_succ]
        have := hlt2 n
        omega
      have h2 : (2 * n) ^ 5 < 2 ^ (5 * n + 5) := by
        calc (2 * n) ^ 5 < (2 ^ (n + 1)) ^ 5 := Nat.pow_lt_pow_left h1 (by norm_num)
          _ = 2 ^ (5 * n + 5) := by rw [← pow_mul, show (n + 1) * 5 = 5 * n + 5 by ring]
      have h3 : ∀ k : ℕ, 2 ≤ k → 5 * k + 5 ≤ 2 ^ (3 * k - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hpos : 0 < 2 ^ (3 * k - 1) := by positivity
          have hexp : 3 * (k + 1) - 1 = (3 * k - 1) + 3 := by omega
          rw [hexp, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
          omega
      have h4 : 2 ^ (5 * n + 5) ≤ 2 ^ (2 ^ m) :=
        Nat.pow_le_pow_right (by norm_num) (h3 n hn2)
      omega
  · rw [hp3, show 7 - 3 = 4 by norm_num] at h_nat
    have hdvd : 2 ∣ 3 ^ (3 ^ m) := ⟨8 * n ^ 4, by rw [h_nat]; ring⟩
    have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hdvd
    norm_num at h23
  · rw [hp4, show 7 - 4 = 3 by norm_num] at h_nat
    have h1 : 2 * n < 2 ^ (n + 1) := by
      rw [pow_succ]
      have := hlt2 n
      omega
    have h2 : (2 * n) ^ 3 < 4 ^ (3 * n + 3) := by
      calc (2 * n) ^ 3 < (2 ^ (n + 1)) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ = 2 ^ (3 * n + 3) := by rw [← pow_mul, show (n + 1) * 3 = 3 * n + 3 by ring]
        _ ≤ 4 ^ (3 * n + 3) := Nat.pow_le_pow_left (by norm_num) (3 * n + 3)
    have h3 : ∀ k : ℕ, 2 ≤ k → k + 4 ≤ 4 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hpos : 0 < 4 ^ k := by positivity
        rw [pow_succ]
        omega
    have hm_le : 3 * n + 3 ≤ 4 ^ m := by
      have := h3 m hm2
      omega
    have h4 : 4 ^ (3 * n + 3) ≤ 4 ^ (4 ^ m) :=
      Nat.pow_le_pow_right (by norm_num) hm_le
    omega
  · rw [hp5, show 7 - 5 = 2 by norm_num] at h_nat
    have hdvd : 2 ∣ 5 ^ (5 ^ m) := ⟨2 * n ^ 2, by rw [h_nat]; ring⟩
    have h25 : 2 ∣ 5 := Nat.prime_two.dvd_of_dvd_pow hdvd
    norm_num at h25
  · rw [hp6, show 7 - 6 = 1 by norm_num, pow_one] at h_nat
    have hlt6 : ∀ k : ℕ, k < 6 ^ k := fun k =>
      lt_of_lt_of_le (hlt2 k) (Nat.pow_le_pow_left (by norm_num) k)
    have h1 : 2 * n ≤ m := by omega
    have h2 : m < 6 ^ m := hlt6 m
    have h3 : 6 ^ m < 6 ^ (6 ^ m) := hlt6 (6 ^ m)
    omega
```
