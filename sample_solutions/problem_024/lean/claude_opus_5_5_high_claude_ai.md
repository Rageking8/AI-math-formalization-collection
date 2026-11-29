# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `184`\
Turn count: `1`

## Solution

```lean4
import Mathlib

lemma digitSum_le_pow (k : ℕ) : ∀ n : ℕ, n < 10 ^ k → (Nat.digits 10 n).sum ≤ 9 * k := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have e : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
        Nat.digits_def' (by norm_num) h
      rw [e, List.sum_cons]
      have h1 : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
      have h2 : n / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at hn
        exact hn
      have := ih (n / 10) h2
      omega

lemma digitSum_le_log (n : ℕ) : (Nat.digits 10 n).sum ≤ 9 * (Nat.log 2 n + 1) := by
  apply digitSum_le_pow
  calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    _ ≤ 10 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_left (by norm_num) _

lemma digitSum_aux (n : ℕ) :
    (Nat.digits 10 (100 * n + 11)).sum = (Nat.digits 10 n).sum + 2 := by
  have e1 : Nat.digits 10 (100 * n + 11)
      = (100 * n + 11) % 10 :: Nat.digits 10 ((100 * n + 11) / 10) :=
    Nat.digits_def' (by norm_num) (by omega)
  have e2 : Nat.digits 10 (10 * n + 1)
      = (10 * n + 1) % 10 :: Nat.digits 10 ((10 * n + 1) / 10) :=
    Nat.digits_def' (by norm_num) (by omega)
  have h1 : (100 * n + 11) % 10 = 1 := by omega
  have h2 : (100 * n + 11) / 10 = 10 * n + 1 := by omega
  have h3 : (10 * n + 1) % 10 = 1 := by omega
  have h4 : (10 * n + 1) / 10 = n := by omega
  rw [e1, h1, h2, e2, h3, h4, List.sum_cons, List.sum_cons]
  omega

noncomputable def gAux (n : ℕ) : ℝ :=
  1 / (111 * (n : ℝ) * (11 * ((Nat.log 2 n : ℝ) + 1)) * Real.log (11 * ((Nat.log 2 n : ℝ) + 1)))

noncomputable def hAux (k : ℕ) : ℝ :=
  1 / (1221 * (k : ℝ) * Real.log (11 * (k : ℝ)))

lemma gAux_nonneg (n : ℕ) : 0 ≤ gAux n := by
  unfold gAux
  have h0 : (0:ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have hpos : 0 < Real.log (11 * ((Nat.log 2 n : ℝ) + 1)) := Real.log_pos (by linarith)
  exact div_nonneg zero_le_one (mul_nonneg (by positivity) hpos.le)

lemma gAux_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → gAux n ≤ gAux m := by
  intro m n hm hmn
  unfold gAux
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hlog : ((Nat.log 2 m : ℕ) : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right hmn
  have h0 : (0:ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
  have hpos : 0 < Real.log (11 * ((Nat.log 2 m : ℝ) + 1)) := Real.log_pos (by linarith)
  have hL : 11 * ((Nat.log 2 m : ℝ) + 1) ≤ 11 * ((Nat.log 2 n : ℝ) + 1) := by linarith
  have hC : Real.log (11 * ((Nat.log 2 m : ℝ) + 1)) ≤ Real.log (11 * ((Nat.log 2 n : ℝ) + 1)) :=
    Real.log_le_log (by linarith) hL
  apply one_div_le_one_div_of_le
  · exact mul_pos (mul_pos (by linarith) (by linarith)) hpos
  · exact mul_le_mul (mul_le_mul (by linarith) hL (by linarith) (by linarith)) hC hpos.le
      (by nlinarith)

lemma hAux_nonneg (k : ℕ) : 0 ≤ hAux k := by
  unfold hAux
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hpos : 0 < Real.log (11 * (k:ℝ)) := Real.log_pos (by linarith)
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) hpos.le)

lemma hAux_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → hAux n ≤ hAux m := by
  intro m n hm hmn
  unfold hAux
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hpos : 0 < Real.log (11 * (m:ℝ)) := Real.log_pos (by linarith)
  have hC : Real.log (11 * (m:ℝ)) ≤ Real.log (11 * (n:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  apply one_div_le_one_div_of_le
  · exact mul_pos (by linarith) hpos
  · exact mul_le_mul (by linarith) hC hpos.le (by linarith)

theorem digit_sum_series_diverges :
    ¬ Summable (fun n : ℕ =>
      if n ≥ 3 ∧ (Nat.digits 10 n).sum ≥ 2 then
      1 / ((n : ℝ) * ((Nat.digits 10 n).sum : ℝ) * Real.log ((Nat.digits 10 n).sum : ℝ))
      else 0) := by
  intro hF
  set F : ℕ → ℝ := (fun n : ℕ =>
      if n ≥ 3 ∧ (Nat.digits 10 n).sum ≥ 2 then
      1 / ((n : ℝ) * ((Nat.digits 10 n).sum : ℝ) * Real.log ((Nat.digits 10 n).sum : ℝ))
      else 0) with hFdef
  have hval : ∀ n : ℕ, F (100 * n + 11) =
      1 / (((100 * n + 11 : ℕ) : ℝ) * (((Nat.digits 10 n).sum + 2 : ℕ) : ℝ)
        * Real.log (((Nat.digits 10 n).sum + 2 : ℕ) : ℝ)) := by
    intro n
    simp only [hFdef]
    rw [digitSum_aux, if_pos ⟨by omega, by omega⟩]
  have hinj : Function.Injective (fun n : ℕ => 100 * n + 11) := by
    intro a b h
    simp only at h
    omega
  have h1 : Summable (fun n : ℕ => F (100 * n + 11)) := hF.comp_injective hinj
  have key : ∀ n : ℕ, gAux n ≤ F (100 * n + 11) := by
    intro n
    rw [hval n]
    have hs_le := digitSum_le_log n
    set s := (Nat.digits 10 n).sum with hs
    have ha : (0:ℝ) < ((100 * n + 11 : ℕ) : ℝ) := by positivity
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have hb : (2:ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hc : 0 < Real.log ((s + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hden : 0 < ((100 * n + 11 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ) * Real.log ((s + 2 : ℕ) : ℝ) :=
      mul_pos (mul_pos ha (by linarith)) hc
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have : gAux n = 0 := by rw [hn]; simp [gAux]
      rw [this]
      exact (div_pos one_pos hden).le
    · unfold gAux
      apply one_div_le_one_div_of_le hden
      have hl0 : (0:ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
      have hL : ((s + 2 : ℕ) : ℝ) ≤ 11 * ((Nat.log 2 n : ℝ) + 1) := by
        have : (s:ℝ) ≤ 9 * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hs_le
        push_cast
        linarith
      have hA : ((100 * n + 11 : ℕ) : ℝ) ≤ 111 * (n:ℝ) := by
        have : (1:ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        linarith
      have hC : Real.log ((s + 2 : ℕ) : ℝ) ≤ Real.log (11 * ((Nat.log 2 n : ℝ) + 1)) :=
        Real.log_le_log (by linarith) hL
      exact mul_le_mul (mul_le_mul hA hL (by linarith) (by positivity)) hC hc.le (by positivity)
  have h2 : Summable gAux := Summable.of_nonneg_of_le gAux_nonneg key h1
  have h3 : Summable (fun k : ℕ => (2:ℝ) ^ k * gAux (2 ^ k)) :=
    (summable_condensed_iff_of_nonneg gAux_nonneg gAux_anti).mpr h2
  have h4 : Summable (fun k : ℕ => hAux (k + 1)) := by
    refine h3.congr (fun k => ?_)
    have hk : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
    unfold gAux hAux
    rw [hk]
    push_cast
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hpos : 0 < Real.log (11 * ((k:ℝ) + 1)) := Real.log_pos (by linarith)
    have hne : Real.log (11 * ((k:ℝ) + 1)) ≠ 0 := hpos.ne'
    field_simp
    ring
  have h5 : Summable hAux := (summable_nat_add_iff 1).mp h4
  have h6 : Summable (fun j : ℕ => (2:ℝ) ^ j * hAux (2 ^ j)) :=
    (summable_condensed_iff_of_nonneg hAux_nonneg hAux_anti).mpr h5
  have h7 : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (h6.mul_left 12210)
    unfold hAux
    push_cast
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have h2j : (1:ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.one_le_two_pow
    have hpos : 0 < Real.log (11 * 2 ^ j) := Real.log_pos (by linarith)
    have hne : Real.log (11 * 2 ^ j) ≠ 0 := hpos.ne'
    have hlog : Real.log (11 * 2 ^ j) ≤ 10 * ((j:ℝ) + 1) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 11 by norm_num)
      have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      nlinarith
    have e : (12210:ℝ) * (2 ^ j * (1 / (1221 * 2 ^ j * Real.log (11 * 2 ^ j))))
        = 1 / (Real.log (11 * 2 ^ j) / 10) := by
      field_simp
      ring
    rw [e]
    apply one_div_le_one_div_of_le (div_pos hpos (by norm_num))
    linarith
  have h8 : Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ))) := by
    refine h7.congr (fun j => ?_)
    push_cast
    rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h8)
```
