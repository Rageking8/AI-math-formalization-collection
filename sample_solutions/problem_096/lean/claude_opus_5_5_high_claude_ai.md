# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `13 December 2026`\
Line count: `118`\
Turn count: `3`

## Solution

```lean4
import Mathlib

open Polynomial

theorem exists_poly_pos_int_n_pow_equation (n : ℕ) (hn : 0 < n) :
    ∃ P : ℝ[X], P ≠ 0 ∧ ∀ x : ℝ, x ≠ 0 → 7 * eval x P =
      x ^ n * eval (1 - 2 / x) P + 3 := by
  have hevC : ∀ (s : Finset ℕ) (g : ℕ → ℂ[X]) (y : ℂ),
      eval y (∑ i ∈ s, g i) = ∑ i ∈ s, eval y (g i) := fun s g y => by
    first
      | exact map_sum (Polynomial.evalRingHom y) g s
      | exact Polynomial.eval_finset_sum s g y
      | simp
  have hevR : ∀ (s : Finset ℕ) (g : ℕ → ℝ[X]) (y : ℝ),
      eval y (∑ i ∈ s, g i) = ∑ i ∈ s, eval y (g i) := fun s g y => by
    first
      | exact map_sum (Polynomial.evalRingHom y) g s
      | exact Polynomial.eval_finset_sum s g y
      | simp
  -- Step 1: a complex polynomial solving the equation for all complex x ≠ 0
  obtain ⟨Pc, hPc⟩ : ∃ Pc : ℂ[X], ∀ x : ℂ, x ≠ 0 →
      7 * eval x Pc = x ^ n * eval (1 - 2 / x) Pc + 3 := by
    have hs2 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    have hs0 : Real.sqrt 7 ≠ 0 := by
      intro h; rw [h] at hs2; norm_num at hs2
    -- z, zb are the fixed points of x ↦ 1 - 2/x
    obtain ⟨z, zb, h1, h2, hw, hnz, hnzb⟩ : ∃ z zb : ℂ, 1 - z - zb = 0 ∧ z * zb = 2 ∧
        zb - z ≠ 0 ∧ Complex.normSq z = 2 ∧ Complex.normSq zb = 2 := by
      refine ⟨⟨1/2, Real.sqrt 7 / 2⟩, ⟨1/2, -(Real.sqrt 7 / 2)⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]; push_cast; ring
      · rw [Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]; push_cast
        have hc : ((Real.sqrt 7 : ℝ) : ℂ) * ((Real.sqrt 7 : ℝ) : ℂ) = 7 := by
          exact_mod_cast hs2
        linear_combination (1/4 : ℂ) * hc - (((Real.sqrt 7 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq
      · intro h
        have := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.zero_im] at this
        exact hs0 (by linarith)
      · rw [Complex.normSq_mk]; linear_combination (1/4 : ℝ) * hs2
      · rw [Complex.normSq_mk]; linear_combination (1/4 : ℝ) * hs2
    have hden : ∀ k ≤ n, (7 : ℂ) - zb ^ k * z ^ (n - k) ≠ 0 := by
      intro k hk h
      have h' : zb ^ k * z ^ (n - k) = 7 := by linear_combination -h
      have h3 := congrArg Complex.normSq h'
      rw [map_mul, map_pow, map_pow, hnz, hnzb, ← pow_add, Nat.add_sub_of_le hk] at h3
      have h49 : Complex.normSq (7 : ℂ) = 49 := by norm_num [Complex.normSq_apply]
      rw [h49] at h3
      have h4 : (2 : ℕ) ^ n = 49 := by exact_mod_cast h3
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ] at h4
      omega
    let a : ℕ → ℂ := fun k =>
      3 * (n.choose k : ℂ) / ((zb - z) ^ n * (7 - zb ^ k * z ^ (n - k)))
    refine ⟨∑ k ∈ Finset.range (n + 1), C (a k) * (X - C z) ^ k * (C zb - X) ^ (n - k), ?_⟩
    intro x hx
    rw [hevC, hevC]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    have hxn : ∀ k ∈ Finset.range (n + 1),
        7 * (a k * (x - z) ^ k * (zb - x) ^ (n - k)) =
        x ^ n * (a k * (1 - 2 / x - z) ^ k * (zb - (1 - 2 / x)) ^ (n - k)) +
        3 / (zb - z) ^ n * ((x - z) ^ k * (zb - x) ^ (n - k) * (n.choose k : ℂ)) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hx2 : x * (2 / x) = 2 := mul_div_cancel₀ 2 hx
      have e2 : x * (1 - 2 / x - z) = zb * (x - z) := by
        linear_combination x * h1 - hx2 + h2
      have e3 : x * (zb - (1 - 2 / x)) = z * (zb - x) := by
        linear_combination (-x) * h1 + hx2 - h2
      have e1 : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk']
      have hak : a k * (7 - zb ^ k * z ^ (n - k)) = 3 / (zb - z) ^ n * (n.choose k : ℂ) := by
        have hD := hden k hk'
        show 3 * (n.choose k : ℂ) / ((zb - z) ^ n * (7 - zb ^ k * z ^ (n - k))) *
            (7 - zb ^ k * z ^ (n - k)) = 3 / (zb - z) ^ n * (n.choose k : ℂ)
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hD]
        ring
      have ht : x ^ n * (a k * (1 - 2 / x - z) ^ k * (zb - (1 - 2 / x)) ^ (n - k)) =
          a k * (zb ^ k * z ^ (n - k)) * ((x - z) ^ k * (zb - x) ^ (n - k)) := by
        rw [e1]
        calc x ^ k * x ^ (n - k) * (a k * (1 - 2 / x - z) ^ k * (zb - (1 - 2 / x)) ^ (n - k))
            = a k * (x * (1 - 2 / x - z)) ^ k * (x * (zb - (1 - 2 / x))) ^ (n - k) := by
              rw [mul_pow, mul_pow]; first | ac_rfl | ring
          _ = a k * (zb * (x - z)) ^ k * (z * (zb - x)) ^ (n - k) := by rw [e2, e3]
          _ = _ := by rw [mul_pow, mul_pow]; first | ac_rfl | ring
      rw [ht]
      linear_combination ((x - z) ^ k * (zb - x) ^ (n - k)) * hak
    have hsum : ∑ k ∈ Finset.range (n + 1),
        3 / (zb - z) ^ n * ((x - z) ^ k * (zb - x) ^ (n - k) * (n.choose k : ℂ)) = 3 := by
      rw [← Finset.mul_sum, ← add_pow]
      have hW : (zb - z) ^ n ≠ 0 := pow_ne_zero n hw
      have : x - z + (zb - x) = zb - z := by ring
      rw [this]
      field_simp
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl hxn, Finset.sum_add_distrib, hsum]
  -- Step 2: take real parts of the coefficients
  obtain ⟨P, hre⟩ : ∃ P : ℝ[X], ∀ y : ℝ, eval y P = (eval (y : ℂ) Pc).re := by
    refine ⟨∑ i ∈ Finset.range (Pc.natDegree + 1), C (Pc.coeff i).re * X ^ i, fun y => ?_⟩
    rw [eval_eq_sum_range (p := Pc), Complex.re_sum, hevR]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have key : ∀ x : ℝ, x ≠ 0 → 7 * eval x P = x ^ n * eval (1 - 2 / x) P + 3 := by
    intro x hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have h := congrArg Complex.re (hPc (x : ℂ) hx')
    rw [hre, hre]
    have hcast : (((1 - 2 / x : ℝ)) : ℂ) = 1 - 2 / (x : ℂ) := by push_cast; try ring
    rw [hcast]
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h
    have h7 : (7 * eval (x : ℂ) Pc).re = 7 * (eval (x : ℂ) Pc).re := by simp
    have h3 : (3 : ℂ).re = 3 := by norm_num
    linarith
  -- Step 3: P ≠ 0
  have hne : P ≠ 0 := by
    intro hP0
    have := key 1 one_ne_zero
    rw [hP0] at this
    simp at this
  exact ⟨P, hne, key⟩
```
