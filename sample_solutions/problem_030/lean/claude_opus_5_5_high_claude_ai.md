# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `203`\
Turn count: `4`

## Solution

```lean4
import Mathlib

lemma oddDS_step (n : ℕ) (hn : 0 < n) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  rw [Nat.digits_def' (by norm_num : 1 < 10) hn, List.sum_cons]

lemma oddDS_mod9 (n : ℕ) : (Nat.digits 10 n).sum % 9 = n % 9 :=
  (Nat.modEq_nine_digits_sum n).symm

lemma oddDS_pos (n : ℕ) (hn : Odd n) : 1 ≤ (Nat.digits 10 n).sum := by
  obtain ⟨k, hk⟩ := hn
  have := oddDS_step n (by omega)
  omega

lemma oddDS_two (n : ℕ) (hn : 0 < n) :
    n % 10 ≤ (Nat.digits 10 n).sum ∧ (Nat.digits 10 n).sum ≤ n % 10 + n / 10 := by
  have h1 := oddDS_step n hn
  have h2 := Nat.digit_sum_le 10 (n / 10)
  omega

lemma oddDS_le_of_lt (k : ℕ) : ∀ n : ℕ, n < 10 ^ k → (Nat.digits 10 n).sum ≤ 9 * k := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by rw [pow_zero] at hn; omega
    subst this
    simp
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [oddDS_step n hpos]
      have h1 : n / 10 < 10 ^ k := by
        rw [pow_succ] at hn
        omega
      have := ih (n / 10) h1
      have : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
      omega

lemma oddDS_pow (n : ℕ) : 162 * (n + 5) ^ 2 < 10 ^ (n + 4) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e1 : (k + 1 + 5) ^ 2 = k * k + 12 * k + 36 := by ring
    have e2 : (k + 5) ^ 2 = k * k + 10 * k + 25 := by ring
    have h3 : 10 ^ (k + 1 + 4) = 10 ^ (k + 4) * 10 := by ring
    rw [h3, e1]
    rw [e2] at ih
    omega

lemma oddDS_small (z : ℕ) (hz : 0 < z) (h : z ≤ 2 * (Nat.digits 10 z).sum ^ 2) :
    (Nat.digits 10 z).sum ≤ 36 := by
  have h1 : z < 10 ^ (Nat.log 10 z + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
  have h2 : 10 ^ Nat.log 10 z ≤ z := Nat.pow_log_le_self 10 (by omega)
  have h3 := oddDS_le_of_lt (Nat.log 10 z + 1) z h1
  by_contra hc
  push_neg at hc
  obtain ⟨n, hn⟩ : ∃ n, Nat.log 10 z = n + 4 := ⟨Nat.log 10 z - 4, by omega⟩
  rw [hn] at h2 h3
  have h4 : (Nat.digits 10 z).sum ^ 2 ≤ (9 * (n + 4 + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
  have h5 := oddDS_pow n
  nlinarith [h4, h5, h, h2]

lemma oddDS_three (x y z : ℕ)
    (h : x * (Nat.digits 10 x).sum + y * (Nat.digits 10 y).sum
      + z * (Nat.digits 10 z).sum = x * y * z) :
    3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
  have hx := Nat.modEq_three_digits_sum x
  have hy := Nat.modEq_three_digits_sum y
  have hz := Nat.modEq_three_digits_sum z
  have e1 : x * y * z ≡ x * x + y * y + z * z [MOD 3] := by
    rw [← h]
    exact (((Nat.ModEq.refl x).mul hx.symm).add ((Nat.ModEq.refl y).mul hy.symm)).add
      ((Nat.ModEq.refl z).mul hz.symm)
  have ha := Nat.mod_modEq x 3
  have hb := Nat.mod_modEq y 3
  have hc := Nat.mod_modEq z 3
  have e2 : x % 3 * (y % 3) * (z % 3) ≡
      x % 3 * (x % 3) + y % 3 * (y % 3) + z % 3 * (z % 3) [MOD 3] :=
    (((ha.mul hb).mul hc).trans e1).trans (((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).symm
  have key : ∀ a b c : ℕ, a < 3 → b < 3 → c < 3 →
      a * b * c % 3 = (a * a + b * b + c * c) % 3 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c ha hb hc habc
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  obtain ⟨h1, h2, h3⟩ := key (x % 3) (y % 3) (z % 3) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) e2
  exact ⟨Nat.dvd_of_mod_eq_zero h1, Nat.dvd_of_mod_eq_zero h2, Nat.dvd_of_mod_eq_zero h3⟩

lemma oddDS_core (x y z Sx Sy Sz : ℕ) (hx3 : 3 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hxo : Odd x) (hyo : Odd y) (hzo : Odd z) (h3x : 3 ∣ x) (h3y : 3 ∣ y) (h3z : 3 ∣ z)
    (hSxle : Sx ≤ x) (hSyle : Sy ≤ y) (hSx1 : 1 ≤ Sx)
    (hSx9 : Sx % 9 = x % 9) (hSy9 : Sy % 9 = y % 9) (hSz9 : Sz % 9 = z % 9)
    (hy2 : y % 10 ≤ Sy ∧ Sy ≤ y % 10 + y / 10)
    (hsmall : z ≤ 2 * Sz ^ 2 → Sz ≤ 36)
    (h : x * Sx + y * Sy + z * Sz = x * y * z) :
    x = 3 ∧ y = 3 ∧ z = 3 := by
  have hz0 : 0 < z := by omega
  have h1 : x * x ≤ y * z := Nat.mul_le_mul hxy (le_trans hxy hyz)
  have h2 : y * y ≤ y * z := Nat.mul_le_mul le_rfl hyz
  have h3 : x * Sx ≤ x * x := Nat.mul_le_mul le_rfl hSxle
  have h4 : y * Sy ≤ y * y := Nat.mul_le_mul le_rfl hSyle
  have h5 : z * (x * y) ≤ z * (2 * y + Sz) := by nlinarith [h, h1, h2, h3, h4]
  have hA : x * y ≤ 2 * y + Sz := Nat.le_of_mul_le_mul_left h5 hz0
  have h6 : 3 * y ≤ x * y := Nat.mul_le_mul hx3 le_rfl
  have hyS : y ≤ Sz := by omega
  have h7 : 1 ≤ x * Sx := by
    have := Nat.mul_le_mul (show 1 ≤ x by omega) hSx1
    omega
  have hlt : Sz + 1 ≤ x * y := by
    by_contra hc
    push_neg at hc
    have h8 : x * y * z ≤ Sz * z := Nat.mul_le_mul (by omega) le_rfl
    nlinarith [h, h7, h8, Nat.zero_le (y * Sy)]
  have h9 : z * (Sz + 1) ≤ z * (x * y) := Nat.mul_le_mul le_rfl hlt
  have hzb : z ≤ x * Sx + y * Sy := by nlinarith [h, h9]
  have h10 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  have h11 : y * y ≤ Sz * Sz := Nat.mul_le_mul hyS hyS
  have hz2 : z ≤ 2 * Sz ^ 2 := by nlinarith [hzb, h3, h4, h10, h11]
  have hS36 := hsmall hz2
  clear hsmall
  have hx9 : x < 9 := by
    by_contra hc
    push_neg at hc
    have : 9 * y ≤ x * y := Nat.mul_le_mul hc le_rfl
    omega
  have hx : x = 3 := by
    obtain ⟨a, ha⟩ := hxo
    obtain ⟨b, hb⟩ := h3x
    omega
  subst hx
  have hSx : Sx = 3 := by omega
  subst hSx
  have hy36 : y ≤ 36 := by omega
  obtain ⟨a, ha⟩ := hyo
  obtain ⟨b, hb⟩ := h3y
  obtain ⟨c, hc⟩ := hzo
  obtain ⟨d, hd⟩ := h3z
  obtain ⟨hy2a, hy2b⟩ := hy2
  interval_cases y <;> try omega
  all_goals (interval_cases Sz <;> omega)

lemma oddDS_full (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hxo : Odd x) (hyo : Odd y) (hzo : Odd z) (h3x : 3 ∣ x) (h3y : 3 ∣ y) (h3z : 3 ∣ z)
    (h : x * (Nat.digits 10 x).sum + y * (Nat.digits 10 y).sum
      + z * (Nat.digits 10 z).sum = x * y * z) :
    x = 3 ∧ y = 3 ∧ z = 3 := by
  have hx3 : 3 ≤ x := by
    obtain ⟨a, ha⟩ := hxo
    obtain ⟨b, hb⟩ := h3x
    omega
  exact oddDS_core x y z _ _ _ hx3 hxy hyz hxo hyo hzo h3x h3y h3z
    (Nat.digit_sum_le 10 x) (Nat.digit_sum_le 10 y) (oddDS_pos x hxo)
    (oddDS_mod9 x) (oddDS_mod9 y) (oddDS_mod9 z) (oddDS_two y (by omega))
    (oddDS_small z (by omega)) h

lemma oddDS_swap12 (a b c A B C : ℕ) (h : a * A + b * B + c * C = a * b * c) :
    b * B + a * A + c * C = b * a * c := by
  rw [Nat.add_comm (b * B) (a * A), Nat.mul_comm b a]
  exact h

lemma oddDS_swap23 (a b c A B C : ℕ) (h : a * A + b * B + c * C = a * b * c) :
    a * A + c * C + b * B = a * c * b := by
  rw [Nat.add_right_comm (a * A) (c * C) (b * B), Nat.mul_right_comm a c b]
  exact h

theorem odd_digit_sum_eq_xyz_iff (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxo : Odd x) (hyo : Odd y) (hzo : Odd z) :
      x * (Nat.digits 10 x).sum + y * (Nat.digits 10 y).sum + z * (Nat.digits 10 z).sum = x * y * z ↔
      x = 3 ∧ y = 3 ∧ z = 3 := by
  constructor
  · intro h
    obtain ⟨h3x, h3y, h3z⟩ := oddDS_three x y z h
    have e2 := oddDS_swap23 _ _ _ _ _ _ h
    have e3 := oddDS_swap12 _ _ _ _ _ _ h
    have e4 := oddDS_swap23 _ _ _ _ _ _ e3
    have e5 := oddDS_swap12 _ _ _ _ _ _ e2
    have e6 := oddDS_swap12 _ _ _ _ _ _ e4
    rcases le_total x y with hxy | hxy
    · rcases le_total y z with hyz | hyz
      · -- x ≤ y ≤ z
        exact oddDS_full x y z hxy hyz hxo hyo hzo h3x h3y h3z h
      · rcases le_total x z with hxz | hxz
        · -- x ≤ z ≤ y
          obtain ⟨h1, h2, h4⟩ := oddDS_full x z y hxz hyz hxo hzo hyo h3x h3z h3y e2
          omega
        · -- z ≤ x ≤ y
          obtain ⟨h1, h2, h4⟩ := oddDS_full z x y hxz hxy hzo hxo hyo h3z h3x h3y e5
          omega
    · rcases le_total x z with hxz | hxz
      · -- y ≤ x ≤ z
        obtain ⟨h1, h2, h4⟩ := oddDS_full y x z hxy hxz hyo hxo hzo h3y h3x h3z e3
        omega
      · rcases le_total y z with hyz | hyz
        · -- y ≤ z ≤ x
          obtain ⟨h1, h2, h4⟩ := oddDS_full y z x hyz hxz hyo hzo hxo h3y h3z h3x e4
          omega
        · -- z ≤ y ≤ x
          obtain ⟨h1, h2, h4⟩ := oddDS_full z y x hyz hxy hzo hyo hxo h3z h3y h3x e6
          omega
  · rintro ⟨rfl, rfl, rfl⟩
    have h1 := oddDS_two 3 (by norm_num)
    have h2 : (Nat.digits 10 3).sum = 3 := by omega
    omega
```
