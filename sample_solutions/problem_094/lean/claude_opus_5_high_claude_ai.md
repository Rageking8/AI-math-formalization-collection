# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `9 December 2026`\
Line count: `372`\
Turn count: `2`

## Solution

```lean4
import Mathlib

def tetrate (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a ^ (tetrate a n)

namespace Tetr

/-! ### Basic facts about `tetrate` -/

theorem tetrate_zero (a : ℕ) : tetrate a 0 = 1 := by
  first
    | rfl
    | simp [tetrate]

theorem tetrate_succ (a n : ℕ) : tetrate a (n + 1) = a ^ tetrate a n := by
  first
    | rfl
    | simp [tetrate]

theorem tetrate_pos (a c : ℕ) (ha : 1 ≤ a) : 1 ≤ tetrate a c := by
  induction c with
  | zero =>
    have h := tetrate_zero a
    omega
  | succ k ih =>
    have h := tetrate_succ a k
    have h2 : 1 ≤ a ^ tetrate a k := Nat.one_le_pow _ _ (by omega)
    omega

/-! ### Powers modulo a fixed number -/

theorem pow_succ_mod (n a j : ℕ) : a ^ (j + 1) % n = a ^ j % n * (a % n) % n := by
  rw [pow_succ, Nat.mul_mod]

theorem pow_mod_one_two (a j : ℕ) (h : a % 2 = 1) : a ^ j % 2 = 1 := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have hs := pow_succ_mod 2 a k
    rw [h] at hs
    omega

theorem pow_mod_one_ten (a j : ℕ) (h : a % 10 = 1) : a ^ j % 10 = 1 := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have hs := pow_succ_mod 10 a k
    rw [h] at hs
    omega

theorem pow_mod_nine_ten (x j : ℕ) (hx : x % 10 = 9) :
    x ^ j % 10 = 1 ∨ x ^ j % 10 = 9 := by
  induction j with
  | zero => left; norm_num
  | succ k ih =>
    have hs := pow_succ_mod 10 x k
    rw [hx] at hs
    rcases ih with h | h <;> omega

theorem pow_mod_four_ten (k : ℕ) : 4 ^ (k + 1) % 10 = 4 ∨ 4 ^ (k + 1) % 10 = 6 := by
  induction k with
  | zero => left; norm_num
  | succ j ih =>
    have hs := pow_succ_mod 10 4 (j + 1)
    rcases ih with h | h <;> omega

theorem pow_mod_five_ten (k : ℕ) : 5 ^ (k + 1) % 10 = 5 := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    have hs := pow_succ_mod 10 5 (j + 1)
    omega

theorem sq_mod_ten (a : ℕ) : a ^ 2 % 10 = a % 10 * (a % 10) % 10 := by
  have h : a ^ 2 = a * a := by ring
  rw [h, Nat.mul_mod]

theorem odd_pow_mod_ten (a j : ℕ) :
    a ^ (2 * j + 1) % 10 = (a ^ 2) ^ j % 10 * (a % 10) % 10 := by
  have h : a ^ (2 * j + 1) = (a ^ 2) ^ j * a := by
    first
      | rw [pow_succ, pow_mul]
      | ring
  rw [h, Nat.mul_mod]

theorem two_pow_mod_two (t : ℕ) (ht : 1 ≤ t) : (2 : ℕ) ^ t % 2 = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [hs, pow_succ]
  omega

theorem two_pow_even (k : ℕ) : (2 : ℕ) ^ (2 * (k + 1)) = 4 ^ (k + 1) := by
  have h : (4 : ℕ) = 2 ^ 2 := by norm_num
  first
    | rw [h, ← pow_mul]
    | (rw [h]; ring)
    | ring

/-! ### Digit sums -/

theorem ofDigits_eq_zero : ∀ l : List ℕ, l.sum = 0 → Nat.ofDigits 10 l = 0 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons d L ih =>
    intro h
    rw [List.sum_cons] at h
    have hd : d = 0 := by omega
    have hL : L.sum = 0 := by omega
    simp [Nat.ofDigits_cons, hd, ih hL]

/-- A positive number has positive digit sum. -/
theorem ds_pos (x : ℕ) (hx : 0 < x) : 0 < (Nat.digits 10 x).sum := by
  rcases Nat.eq_zero_or_pos (Nat.digits 10 x).sum with h | h
  · have h2 := Nat.ofDigits_digits 10 x
    rw [ofDigits_eq_zero _ h] at h2
    omega
  · exact h

/-- Splitting off the last digit. -/
theorem ds_split (N : ℕ) (h : 0 < N) :
    (Nat.digits 10 N).sum = N % 10 + (Nat.digits 10 (N / 10)).sum := by
  rw [Nat.digits_def' (by norm_num : (1 : ℕ) < 10) h, List.sum_cons]

theorem key0 (N : ℕ) (h : 0 < N) : N % 10 ≤ (Nat.digits 10 N).sum := by
  rw [ds_split N h]
  omega

theorem key1 (N : ℕ) (h : 10 ≤ N) : N % 10 + 1 ≤ (Nat.digits 10 N).sum := by
  rw [ds_split N (by omega)]
  have h1 : 0 < N / 10 := Nat.div_pos h (by norm_num)
  have h2 := ds_pos _ h1
  omega

/-- A number whose digit sum is `1` is a power of ten. -/
theorem ds_eq_one_aux : ∀ n x : ℕ, x ≤ n → (Nat.digits 10 x).sum = 1 → ∃ e, x = 10 ^ e := by
  intro n
  induction n with
  | zero =>
    intro x hx h
    have hx0 : x = 0 := by omega
    rw [hx0] at h
    simp [Nat.digits_zero] at h
  | succ k ih =>
    intro x hx h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h' | h'
      · rw [h'] at h
        simp [Nat.digits_zero] at h
      · exact h'
    rw [ds_split x hx0] at h
    rcases Nat.eq_zero_or_pos (x % 10) with h0 | h0
    · have hdiv : x / 10 ≤ k := by omega
      obtain ⟨e, he⟩ := ih (x / 10) hdiv (by omega)
      refine ⟨e + 1, ?_⟩
      rw [pow_succ]
      omega
    · have hz : (Nat.digits 10 (x / 10)).sum = 0 := by
        rcases Nat.eq_zero_or_pos (Nat.digits 10 (x / 10)).sum with h' | h'
        · exact h'
        · omega
      have hxd : x / 10 = 0 := by
        rcases Nat.eq_zero_or_pos (x / 10) with h' | h'
        · exact h'
        · have := ds_pos _ h'
          omega
      refine ⟨0, ?_⟩
      rw [pow_zero]
      omega

theorem ds_eq_one (x : ℕ) (h : (Nat.digits 10 x).sum = 1) : ∃ e, x = 10 ^ e :=
  ds_eq_one_aux x x le_rfl h

/-! ### The geometric sum -/

/-- If `10 ∣ c`, then writing `(c+1)^j = c * S + 1` we get `S ≡ j [MOD 10]`. -/
theorem geom_exists (c : ℕ) (hc : c % 10 = 0) (j : ℕ) :
    ∃ S, (c + 1) ^ j = c * S + 1 ∧ S % 10 = j % 10 := by
  induction j with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S, h1, h2⟩ := ih
    refine ⟨(c + 1) * S + 1, ?_, ?_⟩
    · rw [pow_succ, h1]
      ring
    · obtain ⟨T, hT⟩ : ∃ T, (c + 1) * S = T := ⟨_, rfl⟩
      have h3 : (T + 1) % 10 = ((c + 1) % 10 * (S % 10) % 10 + 1 % 10) % 10 := by
        rw [← hT, Nat.add_mod, Nat.mul_mod]
      have h4 : (c + 1) % 10 = 1 := by omega
      rw [h4, h2] at h3
      rw [hT]
      omega

/-- An odd number not divisible by `5` and not ending in `9` ends in `1`, `3` or `7`. -/
theorem mod_ten_cases (a : ℕ) (h2 : a % 2 = 1) (h5 : a % 5 ≠ 0) (h9 : a % 10 ≠ 9) :
    a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 := by
  have hall : a % 10 = 0 ∨ a % 10 = 1 ∨ a % 10 = 2 ∨ a % 10 = 3 ∨ a % 10 = 4 ∨
      a % 10 = 5 ∨ a % 10 = 6 ∨ a % 10 = 7 ∨ a % 10 = 8 ∨ a % 10 = 9 := by omega
  have e2 : a % 10 % 2 = a % 2 := Nat.mod_mod_of_dvd a (by norm_num)
  have e5 : a % 10 % 5 = a % 5 := Nat.mod_mod_of_dvd a (by norm_num)
  rcases hall with h | h | h | h | h | h | h | h | h | h <;> rw [h] at e2 e5 <;> omega

/-! ### The main estimate -/

theorem core (a m : ℕ) (ha : Nat.Prime a) (ha9 : a % 10 ≠ 9) (hm1 : 2 ≤ m)
    (hodd : a % 2 = 1 → m % 2 = 1) (heven : a = 2 → m % 2 = 0)
    (h10 : a % 10 = 1 → m % 10 = 1) :
    5 ≤ (Nat.digits 10 (a ^ m + 1)).sum := by
  have ha2 : 2 ≤ a := ha.two_le
  rcases eq_or_ne a 2 with rfl | hane2
  · -- `a = 2`: the last digit of `2 ^ m + 1` is `5` or `7`
    have hm2 : m % 2 = 0 := heven rfl
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * (k + 1) := ⟨m / 2 - 1, by omega⟩
    have h2m : (2 : ℕ) ^ m = 4 ^ (k + 1) := by
      rw [hk]
      exact two_pow_even k
    have h4 := pow_mod_four_ten k
    have hkey := key0 ((2 : ℕ) ^ m + 1) (by first | exact Nat.succ_pos _ | positivity | simp)
    rw [h2m] at hkey
    rw [h2m]
    omega
  · have haodd : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two hane2)
    have hmodd : m % 2 = 1 := hodd haodd
    obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
    rcases eq_or_ne a 5 with rfl | hane5
    · -- `a = 5`: the last digit of `5 ^ m + 1` is `6`
      obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      have h5 : (5 : ℕ) ^ m % 10 = 5 := by
        rw [hi]
        exact pow_mod_five_ten i
      have hkey := key0 ((5 : ℕ) ^ m + 1) (by first | exact Nat.succ_pos _ | positivity | simp)
      omega
    · -- `a` odd and `a ≠ 5`, hence `a % 10 ∈ {1, 3, 7}`
      have h5d : a % 5 ≠ 0 := by
        intro h
        have hdvd5 : (5 : ℕ) ∣ a := Nat.dvd_of_mod_eq_zero h
        have h5a : (5 : ℕ) = a := (Nat.prime_dvd_prime_iff_eq (by norm_num) ha).mp hdvd5
        exact hane5 h5a.symm
      have hr : a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 := mod_ten_cases a haodd h5d ha9
      rcases hr with h1 | h3 | h7
      · -- `a % 10 = 1`: the main case
        have ha11 : 11 ≤ a := by omega
        have hm10 : m % 10 = 1 := h10 h1
        have hx1 : a ^ m % 10 = 1 := pow_mod_one_ten a m h1
        have hge : 10 ≤ a ^ m + 1 := by
          have hh : (121 : ℕ) ≤ a ^ m := by
            calc (121 : ℕ) = 11 ^ 2 := by norm_num
              _ ≤ a ^ 2 := Nat.pow_le_pow_left ha11 2
              _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm1
          omega
        by_contra hcon
        push_neg at hcon
        have hkey := key1 (a ^ m + 1) hge
        have h99 : (a ^ m + 1) % 9 = (Nat.digits 10 (a ^ m + 1)).sum % 9 := by
          first
            | exact Nat.modEq_nine_digits_sum (a ^ m + 1)
            | exact Nat.modEq_digits_sum 9 10 (by norm_num) (a ^ m + 1)
        have hds : (Nat.digits 10 (a ^ m + 1)).sum = 3 ∨
            (Nat.digits 10 (a ^ m + 1)).sum = 4 := by omega
        rcases hds with hds | hds
        · -- digit sum `3` would force `a ^ m = 10 ^ (e+1) + 1`
          have hsp := ds_split (a ^ m + 1) (by first | exact Nat.succ_pos _ | omega)
          have hd1 : (Nat.digits 10 ((a ^ m + 1) / 10)).sum = 1 := by omega
          obtain ⟨e, he⟩ := ds_eq_one _ hd1
          have hps : (10 : ℕ) ^ (e + 1) = 10 ^ e * 10 := pow_succ 10 e
          have hE : a ^ m = 10 ^ (e + 1) + 1 := by omega
          obtain ⟨c, hc⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
          have hc0 : c % 10 = 0 := by omega
          obtain ⟨S, hS1, hS2⟩ := geom_exists c hc0 m
          rw [← hc] at hS1
          have hprod : c * S = 10 ^ (e + 1) := by
            have h' : c * S + 1 = 10 ^ (e + 1) + 1 := by
              rw [← hS1]
              exact hE
            exact Nat.add_right_cancel h'
          have hSm : S % 10 = 1 := by
            rw [hS2]
            exact hm10
          have hdvd : S ∣ 10 ^ (e + 1) := ⟨c, by rw [← hprod]; exact Nat.mul_comm c S⟩
          have hrec : Nat.gcd 10 S = Nat.gcd (S % 10) 10 := Nat.gcd_rec 10 S
          rw [hSm] at hrec
          have hone : Nat.gcd 1 10 = 1 := by
            first
              | exact Nat.gcd_one_left 10
              | exact Nat.coprime_one_left 10
              | simp
              | norm_num
          have hcomm : Nat.gcd S 10 = Nat.gcd 10 S := Nat.gcd_comm S 10
          have hgcd1 : Nat.Coprime S 10 := hcomm.trans (hrec.trans hone)
          have hg1 : Nat.gcd S (10 ^ (e + 1)) = 1 := by
            first
              | exact Nat.Coprime.pow_right _ hgcd1
              | exact hgcd1.pow_right _
          have hg2 : Nat.gcd S (10 ^ (e + 1)) = S := Nat.gcd_eq_left hdvd
          have hSone : S = 1 := hg2.symm.trans hg1
          have hcc : c = 10 ^ (e + 1) := by
            rw [hSone, mul_one] at hprod
            exact hprod
          have hpow : a ^ m = a ^ 1 := by
            first
              | rw [pow_one, hE, hc, hcc]
              | (rw [pow_one]; omega)
          have hm' : m = 1 := Nat.pow_right_injective ha2 hpow
          rw [hm'] at hm1
          exact absurd hm1 (by norm_num)
        · -- digit sum `4` is impossible modulo `9`
          have hx9 : a ^ m % 9 = 3 := by omega
          have hmm := Nat.mod_mod_of_dvd (a ^ m) (show (3 : ℕ) ∣ 9 by norm_num)
          have hx3 : a ^ m % 3 = 0 := by omega
          have hdd : (3 : ℕ) ∣ a :=
            Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Nat.dvd_of_mod_eq_zero hx3)
          have ha3 : a = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp hdd).symm
          omega
      · -- `a % 10 = 3`: the last digit of `a ^ m + 1` is `4` or `8`
        have hsq := sq_mod_ten a
        have hsplit := odd_pow_mod_ten a j
        rw [← hj] at hsplit
        rw [h3] at hsq hsplit
        have h9 : a ^ 2 % 10 = 9 := by omega
        have hcyc := pow_mod_nine_ten (a ^ 2) j h9
        have hge : 10 ≤ a ^ m + 1 := by
          have hh : (9 : ℕ) ≤ a ^ m := by
            calc (9 : ℕ) = 3 ^ 2 := by norm_num
              _ ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
              _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm1
          omega
        have hkey := key1 (a ^ m + 1) hge
        omega
      · -- `a % 10 = 7`: the last digit of `a ^ m + 1` is `8` or `4`
        have hsq := sq_mod_ten a
        have hsplit := odd_pow_mod_ten a j
        rw [← hj] at hsplit
        rw [h7] at hsq hsplit
        have h9 : a ^ 2 % 10 = 9 := by omega
        have hcyc := pow_mod_nine_ten (a ^ 2) j h9
        have hge : 10 ≤ a ^ m + 1 := by
          have hh : (9 : ℕ) ≤ a ^ m := by
            calc (9 : ℕ) = 3 ^ 2 := by norm_num
              _ ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
              _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm1
          omega
        have hkey := key1 (a ^ m + 1) hge
        omega

end Tetr

theorem digit_sum_tetrate_add_one_ge_five (a b : ℕ)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (ha9 : a % 10 ≠ 9) :
      (Nat.digits 10 (tetrate a b + 1)).sum ≥ 5 := by
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 + 1 := ⟨b - 2, by omega⟩
  have hT : tetrate a (c + 1 + 1) = a ^ a ^ tetrate a c := by
    first
      | rw [Tetr.tetrate_succ, Tetr.tetrate_succ]
      | rfl
      | simp [tetrate]
  have ht1 : 1 ≤ tetrate a c := Tetr.tetrate_pos a c (by omega)
  obtain ⟨t, ht, hte⟩ : ∃ t, 1 ≤ t ∧ tetrate a c = t := ⟨tetrate a c, ht1, rfl⟩
  rw [hT, hte]
  have hm1 : 2 ≤ a ^ t := by
    calc (2 : ℕ) ≤ a := ha2
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ t := Nat.pow_le_pow_right (by omega) ht
  have hodd : a % 2 = 1 → a ^ t % 2 = 1 := fun h => Tetr.pow_mod_one_two a t h
  have h10 : a % 10 = 1 → a ^ t % 10 = 1 := fun h => Tetr.pow_mod_one_ten a t h
  have heven : a = 2 → a ^ t % 2 = 0 := by
    intro h
    rw [h]
    exact Tetr.two_pow_mod_two t ht
  have hmain := Tetr.core a (a ^ t) ha ha9 hm1 hodd heven h10
  omega
```
