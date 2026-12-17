# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `17 December 2026`\
Line count: `94`\
Turn count: `1`

## Solution

```lean4
import Mathlib

def curve (a b c : ℕ) : Set (ℝ × ℝ) :=
  { p | p.1 = (p.2 ^ a - (b : ℝ)) / (c : ℝ) }

theorem exists_curve_a_b_c_avoiding_circle_iff (r : ℝ) (hr : 0 < r) :
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (-5, -1) ∈ curve a b c ∧
      (0, 4) ∈ curve a b c ∧ curve a b c ∩
      { p | (p.1 - 2) ^ 2 + p.2 ^ 2 = r ^ 2 } = ∅) ↔
      r < Real.sqrt 79 / 2 := by
  have key : r ^ 2 < 79 / 4 ↔ r < Real.sqrt 79 / 2 := by
    rw [show (79:ℝ) / 4 = (Real.sqrt 79 / 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact pow_lt_pow_iff_left₀ hr.le (by positivity) two_ne_zero
  rw [← key]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩
    by_contra hcon
    push_neg at hcon
    simp only [curve, Set.mem_setOf_eq] at h1 h2
    have hc' : (0:ℝ) < c := by exact_mod_cast hc
    have hb' : (b:ℝ) = 4 ^ a := by
      have := h2.symm
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · linarith
      · linarith
    have hc2 : (c:ℝ) = (4 ^ a - (-1) ^ a) / 5 := by
      rw [eq_div_iff hc'.ne'] at h1
      rw [hb'] at h1
      linarith
    set g : ℝ → ℝ := fun y => (y ^ a - b) / c with hg
    have hmem : ∀ y, (g y, y) ∈ curve a b c := fun y => by simp [curve, g]
    have hf : ∀ y, (g y - 2) ^ 2 + y ^ 2 ≠ r ^ 2 := by
      intro y hy
      have : (g y, y) ∈ curve a b c ∩ {p | (p.1 - 2) ^ 2 + p.2 ^ 2 = r ^ 2} := ⟨hmem y, hy⟩
      rw [h3] at this
      exact this
    have hgc : Continuous g := by
      simp only [hg]
      fun_prop
    obtain ⟨y0, hy0⟩ : ∃ y0, (g y0 - 2) ^ 2 + y0 ^ 2 ≤ 79 / 4 := by
      rcases Nat.lt_or_ge a 3 with h | h
      · obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
        · refine ⟨3, ?_⟩
          simp only [hg, hb', hc2]
          norm_num
        · refine ⟨Real.sqrt (35 / 2), ?_⟩
          simp only [hg, hb', hc2]
          rw [Real.sq_sqrt (by norm_num)]
          norm_num
      · have hpow : ∀ n, 3 ≤ n → (6:ℝ) * 4 ^ n + 1 ≤ 5 * (433 / 100) ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            rw [pow_succ, pow_succ]
            have : (0:ℝ) ≤ 4 ^ n := by positivity
            nlinarith
        have h433 : 1 ≤ g (433 / 100) := by
          simp only [hg]
          rw [le_div_iff₀ hc', hb', hc2]
          have := hpow a h
          rcases neg_one_pow_eq_or ℝ a with h' | h' <;> rw [h'] <;> linarith
        have h4 : g 4 = 0 := by
          simp only [hg, hb', sub_self, zero_div]
        have hmemI : (1:ℝ) ∈ Set.Icc (g 4) (g (433 / 100)) := ⟨by rw [h4]; norm_num, h433⟩
        obtain ⟨y0, ⟨hy1, hy2⟩, hy⟩ :=
          intermediate_value_Icc (by norm_num : (4:ℝ) ≤ 433 / 100) hgc.continuousOn hmemI
        refine ⟨y0, ?_⟩
        rw [hy]
        nlinarith
    set Y := |y0| + r
    have hyY : y0 ≤ Y := by have := le_abs_self y0; linarith
    have hFc : Continuous (fun y => (g y - 2) ^ 2 + y ^ 2) := by fun_prop
    have hmemI : r ^ 2 ∈ Set.Icc ((g y0 - 2) ^ 2 + y0 ^ 2) ((g Y - 2) ^ 2 + Y ^ 2) := by
      constructor
      · linarith
      · have : r ≤ Y := by have := abs_nonneg y0; linarith
        have : r ^ 2 ≤ Y ^ 2 := by nlinarith
        nlinarith [sq_nonneg (g Y - 2)]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hyY hFc.continuousOn hmemI
    exact hf y hy
  · intro h
    refine ⟨2, 16, 3, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simp only [curve, Set.mem_setOf_eq]; norm_num
    · simp only [curve, Set.mem_setOf_eq]; norm_num
    · ext ⟨x, y⟩
      simp only [curve, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hx hc
      push_cast at hx
      have hy : y ^ 2 = 3 * x + 16 := by rw [hx]; ring
      nlinarith [sq_nonneg (x - 1 / 2)]
```
