# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `17 December 2026`\
Line count: `209`\
Turn count: `2`

## Solution

```lean4
import Mathlib

def curve (a b c : ℕ) : Set (ℝ × ℝ) :=
  { p | p.1 = (p.2 ^ a - (b : ℝ)) / (c : ℝ) }

private lemma pow_four_ineq (a : ℕ) (ha : 4 ≤ a) :
    (7 * 4 ^ a + 2) ^ 2 * 4 ^ a ≤ 25 * 79 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    have h79 : 79 ^ (n + 1) = 79 * 79 ^ n := by rw [pow_succ]; ring
    have h1 : 7 * (4 * 4 ^ n) + 2 ≤ 4 * (7 * 4 ^ n + 2) := by omega
    have h2 : (7 * (4 * 4 ^ n) + 2) ^ 2 ≤ 16 * (7 * 4 ^ n + 2) ^ 2 := by
      calc
        (7 * (4 * 4 ^ n) + 2) ^ 2 ≤ (4 * (7 * 4 ^ n + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 16 * (7 * 4 ^ n + 2) ^ 2 := by ring
    calc
      (7 * 4 ^ (n + 1) + 2) ^ 2 * 4 ^ (n + 1)
        = (7 * (4 * 4 ^ n) + 2) ^ 2 * (4 * 4 ^ n) := by rw [h4]
      _ ≤ (16 * (7 * 4 ^ n + 2) ^ 2) * (4 * 4 ^ n) := by gcongr
      _ = 64 * ((7 * 4 ^ n + 2) ^ 2 * 4 ^ n) := by ring
      _ ≤ 64 * (25 * 79 ^ n) := by gcongr
      _ ≤ 79 * (25 * 79 ^ n) := by gcongr; norm_num
      _ = 25 * 79 ^ (n + 1) := by rw [h79]; ring

private lemma neg_one_pow_int (a : ℕ) : (-1 : ℤ) ^ a = 1 ∨ (-1 : ℤ) ^ a = -1 := by
  induction a with
  | zero => left; norm_num
  | succ n ih =>
    rcases ih with h | h <;> simp [pow_succ, h]

theorem exists_curve_a_b_c_avoiding_circle_iff (r : ℝ) (hr : 0 < r) :
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (-5, -1) ∈ curve a b c ∧
      (0, 4) ∈ curve a b c ∧ curve a b c ∩
      { p | (p.1 - 2) ^ 2 + p.2 ^ 2 = r ^ 2 } = ∅) ↔
      r < Real.sqrt 79 / 2 := by
  constructor
  · rintro ⟨a, b, c, ha, _, hc, h1, h2, h_empty⟩
    by_contra! h_ge
    have hr2 : 79 / 4 ≤ r ^ 2 := by
      have hsq : (Real.sqrt 79 / 2) ^ 2 = 79 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      calc
        79 / 4 = Real.sqrt 79 / 2 * (Real.sqrt 79 / 2) := by rw [← sq, hsq]
        _ ≤ r * r := mul_self_le_mul_self (by positivity) h_ge
        _ = r ^ 2 := (sq r).symm
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have h1' : (-5 : ℝ) * (c : ℝ) = (-1 : ℝ) ^ a - (b : ℝ) := by
      rw [curve, Set.mem_setOf_eq] at h1
      dsimp at h1
      have := congr_arg (· * (c : ℝ)) h1
      simpa [hc_ne] using this
    have h2' : (0 : ℝ) = (4 : ℝ) ^ a - (b : ℝ) := by
      rw [curve, Set.mem_setOf_eq] at h2
      dsimp at h2
      have := congr_arg (· * (c : ℝ)) h2
      simpa [hc_ne] using this
    have hb_eq : b = 4 ^ a := by
      have h_real : ((b : ℕ) : ℝ) = ((4 ^ a : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_injective h_real
    have hc_int : (-5 : ℤ) * (c : ℤ) = (-1 : ℤ) ^ a - (b : ℤ) := by
      have h_real : (((-5 : ℤ) * (c : ℤ) : ℤ) : ℝ) = ((((-1 : ℤ) ^ a - (b : ℤ)) : ℤ) : ℝ) := by
        push_cast
        exact h1'
      exact Int.cast_injective h_real
    have h_neg_one := neg_one_pow_int a
    let g : ℝ → ℝ := fun y => ((y ^ a - (b : ℝ)) / (c : ℝ) - 2) ^ 2 + y ^ 2
    have hy₀_exists : ∃ y₀ : ℝ, g y₀ ≤ 79 / 4 := by
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | rfl | ha4
      · norm_num at hb_eq hc_int
        have hc1 : c = 1 := by omega
        refine ⟨3, ?_⟩
        dsimp [g]
        rw [hb_eq, hc1]
        norm_num
      · norm_num at hb_eq hc_int
        have hc2 : c = 3 := by omega
        refine ⟨Real.sqrt (35 / 2), ?_⟩
        have hsq : Real.sqrt (35 / 2) ^ 2 = 35 / 2 := Real.sq_sqrt (by norm_num)
        dsimp [g]
        rw [hb_eq, hc2, hsq]
        norm_num
      · norm_num at hb_eq hc_int
        have hc3 : c = 13 := by omega
        refine ⟨17 / 4, ?_⟩
        dsimp [g]
        rw [hb_eq, hc3]
        norm_num
      · let x : ℝ := ((b + 2 * c : ℕ) : ℝ)
        let y₀ : ℝ := x ^ ((a : ℝ)⁻¹)
        have hx_nonneg : 0 ≤ x := by positivity
        have hy₀_pow : y₀ ^ a = x := by
          dsimp [y₀]
          rw [← Real.rpow_natCast (x ^ (a : ℝ)⁻¹) a, ← Real.rpow_mul hx_nonneg,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha.ne'), Real.rpow_one]
        have h_zero : (x - (b : ℝ)) / (c : ℝ) - 2 = 0 := by
          have hx_eq : x = (b : ℝ) + 2 * (c : ℝ) := by dsimp [x]; push_cast; ring
          rw [hx_eq]
          field_simp
          ring
        have hb_int : (b : ℤ) = (4 : ℤ) ^ a := by
          rw [hb_eq]
          push_cast
          rfl
        have h5bc : 5 * ((b : ℤ) + 2 * (c : ℤ)) ≤ 7 * (4 : ℤ) ^ a + 2 := by
          rcases h_neg_one with h | h <;> linarith
        have h25_int : 25 * ((b : ℤ) + 2 * (c : ℤ)) ^ 2 ≤ (7 * (4 : ℤ) ^ a + 2) ^ 2 := by
          have h_a : 0 ≤ (7 * (4 : ℤ) ^ a + 2) - 5 * ((b : ℤ) + 2 * (c : ℤ)) := by linarith
          have h_b : 0 ≤ (7 * (4 : ℤ) ^ a + 2) + 5 * ((b : ℤ) + 2 * (c : ℤ)) := by positivity
          have h_prod := mul_nonneg h_a h_b
          have h_id : ((7 * (4 : ℤ) ^ a + 2) - 5 * ((b : ℤ) + 2 * (c : ℤ))) *
              ((7 * (4 : ℤ) ^ a + 2) + 5 * ((b : ℤ) + 2 * (c : ℤ))) =
              (7 * (4 : ℤ) ^ a + 2) ^ 2 - 25 * ((b : ℤ) + 2 * (c : ℤ)) ^ 2 := by ring
          linarith
        have h25_nat : 25 * (b + 2 * c) ^ 2 ≤ (7 * 4 ^ a + 2) ^ 2 := by
          zify
          linarith
        have h_nat : (b + 2 * c) ^ 2 * 4 ^ a ≤ 79 ^ a := by
          have h_aux := pow_four_ineq a ha4
          have h_mul : 25 * ((b + 2 * c) ^ 2 * 4 ^ a) ≤ 25 * 79 ^ a := by
            calc
              25 * ((b + 2 * c) ^ 2 * 4 ^ a)
                = (25 * (b + 2 * c) ^ 2) * 4 ^ a := by ring
              _ ≤ (7 * 4 ^ a + 2) ^ 2 * 4 ^ a := by gcongr
              _ ≤ 25 * 79 ^ a := h_aux
          exact Nat.le_of_mul_le_mul_left h_mul (by norm_num)
        have h_real_pow : x ^ 2 ≤ (79 / 4 : ℝ) ^ a := by
          have h_cast : (((b + 2 * c) ^ 2 * 4 ^ a : ℕ) : ℝ) ≤ ((79 ^ a : ℕ) : ℝ) :=
            Nat.cast_le.mpr h_nat
          rw [div_pow, le_div_iff₀ (by positivity)]
          dsimp [x]
          push_cast at h_cast ⊢
          exact h_cast
        have hy₀_sq : y₀ ^ 2 ≤ 79 / 4 := by
          have h_rpow : (x ^ 2) ^ ((a : ℝ)⁻¹) ≤ ((79 / 4 : ℝ) ^ a) ^ ((a : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h_real_pow (by positivity)
          have h_lhs : (x ^ 2) ^ ((a : ℝ)⁻¹) = y₀ ^ 2 := by
            dsimp [y₀]
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_nonneg,
                ← Real.rpow_natCast (x ^ (a : ℝ)⁻¹) 2, ← Real.rpow_mul hx_nonneg, mul_comm]
          have h_rhs : ((79 / 4 : ℝ) ^ a) ^ ((a : ℝ)⁻¹) = 79 / 4 := by
            rw [← Real.rpow_natCast (79 / 4 : ℝ) a, ← Real.rpow_mul (by norm_num),
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ha.ne'), Real.rpow_one]
          linarith
        refine ⟨y₀, ?_⟩
        dsimp [g]
        rw [hy₀_pow, h_zero]
        norm_num
        exact hy₀_sq
    rcases hy₀_exists with ⟨y₀, hy₀_le⟩
    let y₁ := max y₀ r
    have hy₀_le_y₁ : y₀ ≤ y₁ := le_max_left y₀ r
    have hr_le_y₁ : r ≤ y₁ := le_max_right y₀ r
    have hy₁_ge : r ^ 2 ≤ g y₁ := by
      dsimp [g]
      have hsq_r : r ^ 2 ≤ y₁ ^ 2 := by
        calc
          r ^ 2 = r * r := sq r
          _ ≤ y₁ * y₁ := mul_self_le_mul_self hr.le hr_le_y₁
          _ = y₁ ^ 2 := (sq y₁).symm
      have hsq_nonneg : 0 ≤ ((y₁ ^ a - (b : ℝ)) / (c : ℝ) - 2) ^ 2 := sq_nonneg _
      linarith
    have hg_cont : Continuous g :=
      (((continuous_id.pow a).sub continuous_const).div_const (c : ℝ) |>.sub
        continuous_const |>.pow 2).add (continuous_id.pow 2)
    have h_mem : r ^ 2 ∈ g '' Set.Icc y₀ y₁ :=
      intermediate_value_Icc hy₀_le_y₁ hg_cont.continuousOn ⟨le_trans hy₀_le hr2, hy₁_ge⟩
    rcases h_mem with ⟨y, -, hy_eq⟩
    have h_in : (((y ^ a - (b : ℝ)) / (c : ℝ)), y) ∈
        curve a b c ∩ { p | (p.1 - 2) ^ 2 + p.2 ^ 2 = r ^ 2 } := by
      refine ⟨?_, ?_⟩
      · rfl
      · rw [Set.mem_setOf_eq]
        exact hy_eq
    rw [h_empty] at h_in
    exact h_in
  · intro hr_lt
    refine ⟨2, 16, 3, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [curve, Set.mem_setOf_eq]
      norm_num
    · rw [curve, Set.mem_setOf_eq]
      norm_num
    · ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx_curve h_circle
      rw [curve, Set.mem_setOf_eq] at hx_curve
      rw [Set.mem_setOf_eq] at h_circle
      dsimp at hx_curve h_circle
      norm_num at hx_curve
      have h_ge : 79 / 4 ≤ r ^ 2 := by
        have h_id : ((y ^ 2 - 16) / 3 - 2) ^ 2 + y ^ 2 =
            (y ^ 2 - 35 / 2) ^ 2 / 9 + 79 / 4 := by ring
        have h_nonneg : 0 ≤ (y ^ 2 - 35 / 2) ^ 2 / 9 := by positivity
        rw [hx_curve] at h_circle
        linarith
      have h_lt : r ^ 2 < 79 / 4 := by
        have hsq : (Real.sqrt 79 / 2) ^ 2 = 79 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        have h_pos : 0 < (Real.sqrt 79 / 2 - r) * (Real.sqrt 79 / 2 + r) :=
          mul_pos (by linarith) (by linarith)
        have h_id : (Real.sqrt 79 / 2 - r) * (Real.sqrt 79 / 2 + r) =
            (Real.sqrt 79 / 2) ^ 2 - r ^ 2 := by ring
        linarith
      linarith
```
