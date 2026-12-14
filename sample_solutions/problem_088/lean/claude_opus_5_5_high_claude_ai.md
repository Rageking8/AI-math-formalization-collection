# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `14 December 2026`\
Line count: `69`\
Turn count: `1`

## Solution

```lean4
import Mathlib

theorem diophantine_set_eq :
    { x : ℤ | 0 < x ∧ ∃ (y z : ℤ), 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + 6 = x * y * z } =
      { x : ℤ | 0 < x ∧ IsSquare (15 * x ^ 2 - 6) } := by
  -- Key fact (Vieta jumping): every positive solution has z = 8.
  have key : ∀ n : ℕ, ∀ x y z : ℤ, 0 < x → 0 < y → x + y ≤ (n : ℤ) →
      x ^ 2 + y ^ 2 + 6 = x * y * z → z = 8 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z hx hy hn h
      have main : ∀ a b : ℤ, 0 < a → 0 < b → a ≤ b → a + b ≤ (n : ℤ) →
          a ^ 2 + b ^ 2 + 6 = a * b * z → z = 8 := by
        intro a b ha hb hab habn hab_eq
        rcases lt_or_eq_of_le hab with hlt | heq
        · by_cases hsmall : b ^ 2 ≤ a ^ 2 + 6
          · -- finitely many small cases
            have h1 : (a + 1) * (a + 1) ≤ b * b :=
              mul_self_le_mul_self (by linarith) (by linarith)
            have ha2 : a ≤ 2 := by nlinarith
            have ha4 : a * a ≤ 4 := by nlinarith [mul_le_mul ha2 ha2 ha.le (by norm_num)]
            have hb3 : b ≤ 3 := by nlinarith
            interval_cases a <;> interval_cases b <;>
              first | omega | (norm_num at hab_eq ⊢ <;> omega)
          · -- jump: replace b by c = a*z - b, which is positive and smaller
            push_neg at hsmall
            obtain ⟨c, hc⟩ : ∃ c : ℤ, c = a * z - b := ⟨_, rfl⟩
            have hbc : b * c = a ^ 2 + 6 := by linear_combination b * hc - hab_eq
            have hc0 : 0 < c := by
              by_contra hneg
              push_neg at hneg
              have : b * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hneg
              nlinarith [sq_nonneg a]
            have hcb : c < b := by
              by_contra hneg
              push_neg at hneg
              have : b * b ≤ b * c := mul_le_mul_of_nonneg_left hneg hb.le
              nlinarith
            have hm : (a + c).toNat < n := by omega
            exact ih _ hm a c z ha hc0 (by omega)
              (by linear_combination (c - b) * hc + hab_eq)
        · -- the case a = b forces a = 1, z = 8
          subst heq
          have hz3 : 3 ≤ z := by
            by_contra hcon
            push_neg at hcon
            have : a * a * z ≤ a * a * 2 :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            nlinarith
          have h6 : a * a ≤ 6 := by
            nlinarith [mul_le_mul_of_nonneg_left hz3 (mul_pos ha ha).le]
          have ha2 : a ≤ 2 := by nlinarith
          interval_cases a <;> first | omega | (norm_num at hab_eq ⊢ <;> omega)
      rcases le_total x y with hxy | hxy
      · exact main x y hx hy hxy hn h
      · exact main y x hy hx hxy (by linarith) (by linear_combination h)
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, y, z, hy, _hz, h⟩
    have hz8 : z = 8 := key (x + y).toNat x y z hx hy (by omega) h
    subst hz8
    exact ⟨hx, y - 4 * x, by linear_combination (-1 : ℤ) * h⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨hx, 4 * x + |k|, 8, ?_, by norm_num, ?_⟩
    · have := abs_nonneg k
      linarith
    · linear_combination (abs_mul_abs_self k) - hk
```
