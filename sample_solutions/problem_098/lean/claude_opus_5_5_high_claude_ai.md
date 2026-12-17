# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `17 December 2026`\
Line count: `109`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem irrational_of_x_pow_x_pow_3n_1_eq_2n_pow_7_x (n : ℕ)
    (hn : 0 < n) (x : ℝ) (hx : 0 < x) (h : x ^ (x ^ (3 * n - 1)) =
      (2 * (n : ℝ)) ^ (7 - x)) : Irrational x := by
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n : (1:ℝ) < 2 * n := by linarith
  -- 1 < x
  have hx1 : 1 < x := by
    by_contra hc
    push_neg at hc
    have h1 : x ^ (x ^ (3 * n - 1)) ≤ 1 :=
      Real.rpow_le_one hx.le hc (pow_nonneg hx.le _)
    have h2 : 1 < (2 * (n:ℝ)) ^ (7 - x) := Real.one_lt_rpow h2n (by linarith)
    linarith
  -- x < 7
  have hx7 : x < 7 := by
    by_contra hc
    push_neg at hc
    have h1 : 1 < x ^ (x ^ (3 * n - 1)) :=
      Real.one_lt_rpow hx1 (pow_pos hx _)
    have h2 : (2 * (n:ℝ)) ^ (7 - x) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h2n.le (by linarith)
    linarith
  -- suppose x = q is rational, q = a / b in lowest terms
  rintro ⟨q, rfl⟩
  have hq0 : 0 < q := by exact_mod_cast hx
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = q.num :=
    ⟨q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0.le)⟩
  have hbpos : 0 < q.den := q.den_pos
  have hcop : Nat.Coprime a q.den := by
    have := q.reduced
    rw [← ha] at this
    simpa using this
  have hqab : (q : ℝ) = (a : ℝ) / q.den := by
    rw [Rat.cast_def q, ← ha, Int.cast_natCast]
  set b := q.den with hb
  set k := 3 * n - 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast hbpos
  have hb0 : (b:ℝ) ≠ 0 := hbR.ne'
  rw [hqab] at hx1 hx7 h hx
  have ha1 : b < a := by
    rw [lt_div_iff₀ hbR] at hx1
    exact_mod_cast (by linarith : (b:ℝ) < a)
  have ha7 : a < 7 * b := by
    rw [div_lt_iff₀ hbR] at hx7
    exact_mod_cast hx7
  have hab : (a:ℝ) / b * b = a := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hb0, mul_one]
  -- raise both sides to the power b ^ k
  have key : (((a:ℝ) / b) ^ (((a:ℝ) / b) ^ k)) ^ ((b:ℝ) ^ k)
      = ((2 * (n:ℝ)) ^ (7 - (a:ℝ) / b)) ^ ((b:ℝ) ^ k) := by
    rw [h]
  rw [← Real.rpow_mul hx.le,
    ← Real.rpow_mul (x := 2 * (n:ℝ)) (by positivity)] at key
  have e1 : ((a:ℝ) / b) ^ k * (b:ℝ) ^ k = ((a ^ k : ℕ) : ℝ) := by
    rw [← mul_pow, hab, Nat.cast_pow]
  have e2 : (7 - (a:ℝ) / b) * (b:ℝ) ^ k
      = (((7 * b - a) * b ^ (k - 1) : ℕ) : ℝ) := by
    have hbk : (b:ℝ) ^ k = b * b ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    calc (7 - (a:ℝ) / b) * (b:ℝ) ^ k
        = (7 * b - (a:ℝ) / b * b) * (b:ℝ) ^ (k - 1) := by rw [hbk]; ring
      _ = (((7 * b - a) * b ^ (k - 1) : ℕ) : ℝ) := by
        rw [hab, Nat.cast_mul, Nat.cast_sub ha7.le] <;> push_cast <;> ring
  rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast, div_pow] at key
  set N := (7 * b - a) * b ^ (k - 1) with hN
  rw [div_eq_iff (pow_ne_zero _ hb0)] at key
  have key2 : (a:ℝ) ^ (a ^ k) = (b:ℝ) ^ (a ^ k) * (2 * (n:ℝ)) ^ N := by
    rw [key]; ring
  have key3 : a ^ (a ^ k) = b ^ (a ^ k) * (2 * n) ^ N := by
    exact_mod_cast key2
  -- the denominator must be 1
  have hb1 : b = 1 := by
    have h0 : 0 < a ^ k := pow_pos (by omega) k
    have hd : b ∣ a ^ (a ^ k) := by
      rw [key3]; exact Dvd.dvd.mul_right (dvd_pow_self b h0.ne') _
    exact Nat.Coprime.eq_one_of_dvd (hcop.symm.pow_right _) hd
  rw [hb1] at key3 ha1 ha7 hN
  simp only [one_pow, one_mul, mul_one] at key3 hN
  rw [hN] at key3
  -- now a ^ (a ^ k) = (2n) ^ (7 - a) with 2 ≤ a ≤ 6
  have ha2 : 2 ≤ a := by omega
  have ha6 : a ≤ 6 := by omega
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn' : n = 1 := by omega
    have hk2 : k = 2 := by omega
    rw [hk2, hn'] at key3
    interval_cases a <;> norm_num at key3
  · have c1 : 2 ^ (2 ^ k) ≤ a ^ (a ^ k) :=
      le_trans (Nat.pow_le_pow_left ha2 _)
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left ha2 _))
    have c2 : (2 * n) ^ (7 - a) ≤ (2 * n) ^ 5 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n < 2 ^ n := Nat.lt_two_pow_self
    have h4 : 2 * n < 2 ^ (n + 1) := by rw [pow_succ]; omega
    have c3 : (2 * n) ^ 5 < (2 ^ (n + 1)) ^ 5 :=
      Nat.pow_lt_pow_left h4 (by norm_num)
    have c4 : 2 ^ n * 8 ≤ 2 ^ k :=
      calc 2 ^ n * 8 = 2 ^ (n + 3) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c5 : 5 * (n + 1) < 2 ^ k := by omega
    have c6 : (2 ^ (n + 1)) ^ 5 < 2 ^ (2 ^ k) := by
      rw [← pow_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt : (2 * n) ^ (7 - a) < a ^ (a ^ k) :=
      lt_of_le_of_lt c2 (lt_of_lt_of_le (c3.trans c6) c1)
    rw [key3] at hlt
    exact lt_irrefl _ hlt
```
