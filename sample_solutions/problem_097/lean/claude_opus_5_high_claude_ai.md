# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `17 December 2026`\
Line count: `140`\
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
  have hsnn : (0:ℝ) ≤ Real.sqrt 79 := Real.sqrt_nonneg 79
  have hsq : Real.sqrt 79 * Real.sqrt 79 = 79 := Real.mul_self_sqrt (by norm_num)
  constructor
  · -- Forward direction: any admissible curve passes within `√79 / 2` of `(2, 0)`,
    -- so if it misses the circle of radius `r`, then `r < √79 / 2`.
    rintro ⟨a, b, c, ha, hb, hc, h1, h2, hempty⟩
    by_contra hcon
    have hcon' : Real.sqrt 79 / 2 ≤ r := not_lt.mp hcon
    have hr2 : (79:ℝ) / 4 ≤ r ^ 2 := by
      have h' : Real.sqrt 79 ≤ 2 * r := by linarith
      have h'' : Real.sqrt 79 * Real.sqrt 79 ≤ (2 * r) * (2 * r) :=
        mul_self_le_mul_self hsnn h'
      nlinarith [h'', hsq]
    -- The two interpolation conditions, as equations between real numbers.
    have h1' : (-5 : ℝ) = ((-1 : ℝ) ^ a - (b : ℝ)) / (c : ℝ) := h1
    have h2' : (0 : ℝ) = ((4 : ℝ) ^ a - (b : ℝ)) / (c : ℝ) := h2
    have hc0 : (c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have hcpos : (0:ℝ) < (c:ℝ) := by exact_mod_cast hc
    have hbpos : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
    -- Passing through `(0, 4)` forces `b = 4 ^ a`, and then `(-5, -1)` forces `5 * c = 4 ^ a - (-1) ^ a`.
    have hb4 : (b:ℝ) = 4 ^ a := by
      have h := h2'.symm
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · linarith
      · exact absurd h hc0
    have hc5 : 5 * (c:ℝ) = 4 ^ a - (-1 : ℝ) ^ a := by
      rw [eq_div_iff hc0] at h1'
      linarith
    -- Key step: the curve always has a point at distance `≤ √79 / 2` from `(2, 0)`.
    have key : ∃ y0 : ℝ, ((y0 ^ a - (b:ℝ)) / (c:ℝ) - 2) ^ 2 + y0 ^ 2 ≤ 79 / 4 := by
      rcases le_or_gt a 3 with h3 | h4
      · interval_cases a
        · -- a = 1, hence b = 4, c = 1: the line `x = y - 4`; take y = 3.
          have hbv : (b:ℝ) = 4 := by rw [hb4]; norm_num
          have hcv : (c:ℝ) = 1 := by
            have h5 : (5:ℝ) * (c:ℝ) = 5 := by rw [hc5]; norm_num
            linarith
          exact ⟨3, by rw [hbv, hcv]; norm_num⟩
        · -- a = 2, hence b = 16, c = 3: the parabola `x = (y ^ 2 - 16) / 3`,
          -- whose closest point to `(2, 0)` is at distance exactly `√79 / 2`.
          have hbv : (b:ℝ) = 16 := by rw [hb4]; norm_num
          have hcv : (c:ℝ) = 3 := by
            have h5 : (5:ℝ) * (c:ℝ) = 15 := by rw [hc5]; norm_num
            linarith
          refine ⟨Real.sqrt (35 / 2), ?_⟩
          have hs : Real.sqrt (35 / 2) ^ 2 = 35 / 2 := Real.sq_sqrt (by norm_num)
          rw [hbv, hcv, hs]
          norm_num
        · -- a = 3, hence b = 64, c = 13; take y = 17/4.
          have hbv : (b:ℝ) = 64 := by rw [hb4]; norm_num
          have hcv : (c:ℝ) = 13 := by
            have h5 : (5:ℝ) * (c:ℝ) = 65 := by rw [hc5]; norm_num
            linarith
          exact ⟨17 / 4, by rw [hbv, hcv]; norm_num⟩
      · -- a ≥ 4: the curve crosses the line `x = 2` at some `0 ≤ y ≤ 111/25 < √79 / 2`.
        have ha4 : 4 ≤ a := h4
        have ha0 : a ≠ 0 := by omega
        have h4a : (4:ℝ) ≤ 4 ^ a := le_self_pow₀ (by norm_num) ha0
        have hAle : (b:ℝ) + 2 * (c:ℝ) ≤ 3 / 2 * 4 ^ a := by
          rcases neg_one_pow_eq_or ℝ a with h | h <;> rw [h] at hc5 <;> linarith
        have hMa : (b:ℝ) + 2 * (c:ℝ) ≤ (111 / 25 : ℝ) ^ a := by
          have e : ((111:ℝ) / 25) ^ a = (111 / 100 : ℝ) ^ a * 4 ^ a := by
            rw [← mul_pow]; norm_num
          have h32 : (3:ℝ) / 2 ≤ (111 / 100 : ℝ) ^ a :=
            le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) ha4)
          have h4p : (0:ℝ) < 4 ^ a := by positivity
          rw [e]
          nlinarith [h32, h4p]
        have hcont : ContinuousOn (fun y : ℝ => (y ^ a - (b:ℝ)) / (c:ℝ))
            (Set.Icc 0 (111 / 25)) := Continuous.continuousOn (by fun_prop)
        have hmem : (2:ℝ) ∈ Set.Icc (((0:ℝ) ^ a - (b:ℝ)) / (c:ℝ))
            ((((111:ℝ) / 25) ^ a - (b:ℝ)) / (c:ℝ)) := by
          constructor
          · rw [zero_pow ha0, div_le_iff₀ hcpos]
            linarith
          · rw [le_div_iff₀ hcpos]
            linarith
        obtain ⟨y0, hy0mem, hy0⟩ :=
          intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 111 / 25) hcont hmem
        have hy0' : (y0 ^ a - (b:ℝ)) / (c:ℝ) = 2 := hy0
        refine ⟨y0, ?_⟩
        rw [hy0']
        have hsq0 : y0 ^ 2 ≤ (111 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hy0mem.1 hy0mem.2 2
        nlinarith [hsq0]
    -- The distance function along the curve is continuous, is `≤ r` somewhere and `≥ r`
    -- somewhere, so it equals `r` somewhere: the curve meets the circle, a contradiction.
    obtain ⟨y0, hy0⟩ := key
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ y : ℝ, f y = ((y ^ a - (b:ℝ)) / (c:ℝ) - 2) ^ 2 + y ^ 2 :=
      ⟨_, fun _ => rfl⟩
    have hfe : f = fun y : ℝ => ((y ^ a - (b:ℝ)) / (c:ℝ) - 2) ^ 2 + y ^ 2 := funext hf
    have hcont : Continuous f := by rw [hfe]; fun_prop
    have hle1 : f y0 ≤ r ^ 2 := by rw [hf]; linarith [hy0, hr2]
    have hle2 : r ^ 2 ≤ f r := by
      rw [hf]; nlinarith [sq_nonneg ((r ^ a - (b:ℝ)) / (c:ℝ) - 2)]
    have hmem : r ^ 2 ∈ Set.uIcc (f y0) (f r) := Set.mem_uIcc.mpr (Or.inl ⟨hle1, hle2⟩)
    obtain ⟨y, -, hy⟩ := intermediate_value_uIcc hcont.continuousOn hmem
    rw [hf] at hy
    have hcurve : (((y ^ a - (b:ℝ)) / (c:ℝ)), y) ∈ curve a b c := rfl
    have hcircle : (((y ^ a - (b:ℝ)) / (c:ℝ)), y) ∈
        { p : ℝ × ℝ | (p.1 - 2) ^ 2 + p.2 ^ 2 = r ^ 2 } := hy
    have hbad : (((y ^ a - (b:ℝ)) / (c:ℝ)), y) ∈ (∅ : Set (ℝ × ℝ)) := by
      rw [← hempty]; exact Set.mem_inter hcurve hcircle
    exact hbad
  · -- Reverse direction: `a = 2, b = 16, c = 3`, i.e. the parabola `x = (y ^ 2 - 16) / 3`,
    -- stays at distance `≥ √79 / 2` from `(2, 0)`.
    intro hlt
    have hr2 : r ^ 2 < 79 / 4 := by
      have h' : 2 * r < Real.sqrt 79 := by linarith
      have h'' : (2 * r) * (2 * r) < Real.sqrt 79 * Real.sqrt 79 :=
        mul_self_lt_mul_self (by linarith) h'
      nlinarith [h'', hsq]
    refine ⟨2, 16, 3, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · show (-5 : ℝ) = ((-1 : ℝ) ^ 2 - ((16:ℕ) : ℝ)) / ((3:ℕ) : ℝ)
      norm_num
    · show (0 : ℝ) = ((4 : ℝ) ^ 2 - ((16:ℕ) : ℝ)) / ((3:ℕ) : ℝ)
      norm_num
    · ext p
      constructor
      · rintro ⟨hp1, hp2⟩
        exfalso
        have hp1' : p.1 = (p.2 ^ 2 - ((16:ℕ) : ℝ)) / ((3:ℕ) : ℝ) := hp1
        have hp2' : (p.1 - 2) ^ 2 + p.2 ^ 2 = r ^ 2 := hp2
        have h3 : p.2 ^ 2 = 3 * p.1 + 16 := by
          push_cast at hp1'
          rw [eq_div_iff (by norm_num : (3:ℝ) ≠ 0)] at hp1'
          linarith
        nlinarith [sq_nonneg (p.1 - 1 / 2), hp2', h3, hr2]
      · intro h
        exact h.elim
```
