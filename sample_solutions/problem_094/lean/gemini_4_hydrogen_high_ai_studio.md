# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `9 December 2026`\
Line count: `315`\
Turn count: `2`

## Solution

```lean4
import Mathlib

def tetrate (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a ^ (tetrate a n)

private lemma digits_sum_pos (n : ℕ) (hn : 0 < n) : 1 ≤ (Nat.digits 10 n).sum := by
  revert hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [Nat.digits_def' (by decide) hn, List.sum_cons]
    by_cases h10 : n < 10
    · rw [Nat.mod_eq_of_lt h10]
      omega
    · have hdiv : 0 < n / 10 := by omega
      have hlt : n / 10 < n := Nat.div_lt_self hn (by decide)
      have := ih (n / 10) hlt hdiv
      omega

private lemma digits_sum_eq_one (n : ℕ) (h : (Nat.digits 10 n).sum = 1) :
    ∃ x : ℕ, n = 10 ^ x := by
  revert h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      simp at h
    rw [Nat.digits_def' (by decide) hn, List.sum_cons] at h
    by_cases h10 : n < 10
    · have hdiv : n / 10 = 0 := Nat.div_eq_of_lt h10
      rw [hdiv, Nat.digits_zero, List.sum_nil] at h
      have hmod : n % 10 = n := Nat.mod_eq_of_lt h10
      refine ⟨0, ?_⟩
      simp
      omega
    · have hdiv : 0 < n / 10 := by omega
      have hs := digits_sum_pos (n / 10) hdiv
      have hmod : n % 10 = 0 := by omega
      have hsum : (Nat.digits 10 (n / 10)).sum = 1 := by omega
      have hlt : n / 10 < n := Nat.div_lt_self hn (by decide)
      obtain ⟨x, hx⟩ := ih (n / 10) hlt hsum
      refine ⟨x + 1, ?_⟩
      rw [Nat.pow_succ, mul_comm, ← hx]
      omega

private lemma digits_sum_ge_mod {n : ℕ} (hn : 0 < n) : n % 10 ≤ (Nat.digits 10 n).sum := by
  rw [Nat.digits_def' (by decide) hn, List.sum_cons]
  omega

private lemma digits_sum_ge_five_of_mod_four {n : ℕ} (hn : 10 ≤ n) (h4 : n % 10 = 4) :
    5 ≤ (Nat.digits 10 n).sum := by
  rw [Nat.digits_def' (by decide) (by omega), List.sum_cons]
  have := digits_sum_pos (n / 10) (by omega)
  omega

private lemma tetrate_pos {a : ℕ} (ha : 0 < a) : ∀ n, 0 < tetrate a n
  | 0 => by simp [tetrate]
  | n + 1 => by
    rw [tetrate]
    exact Nat.pow_pos ha

private lemma le_tetrate {a : ℕ} (ha : 0 < a) : ∀ n, 1 ≤ n → a ≤ tetrate a n
  | 0, h => by omega
  | n + 1, _ => by
    rw [tetrate]
    exact Nat.le_self_pow (Nat.ne_of_gt (tetrate_pos ha n)) a

private lemma pow_mod_eq_one {a m : ℕ} (h : a % m = 1) : ∀ k, a ^ k % m = 1
  | 0 => by
    rw [Nat.pow_zero]
    conv_lhs => rw [← h]
    rw [Nat.mod_mod, h]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_eq_one h k, h, one_mul]
    conv_lhs => rw [← h]
    rw [Nat.mod_mod, h]

private lemma tetrate_mod_ten_eq_one {a : ℕ} (h1 : a % 10 = 1) : ∀ n, tetrate a n % 10 = 1
  | 0 => by simp [tetrate]
  | n + 1 => by
    rw [tetrate]
    exact pow_mod_eq_one h1 (tetrate a n)

private lemma tetrate_mod_four_eq_one {a : ℕ} (h1 : a % 4 = 1) : ∀ n, tetrate a n % 4 = 1
  | 0 => by simp [tetrate]
  | n + 1 => by
    rw [tetrate]
    exact pow_mod_eq_one h1 (tetrate a n)

private lemma pow_mod_four_of_odd {a : ℕ} (h3 : a % 4 = 3) :
    ∀ k, k % 2 = 1 → a ^ k % 4 = 3 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  induction m with
  | zero => simpa using h3
  | succ m ih =>
    have h2 : a ^ (2 * m + 1) % 4 = 3 := ih (by omega)
    have hmul : a ^ (2 * (m + 1) + 1) = a ^ (2 * m + 1) * a * a := by ring
    rw [hmul, Nat.mul_mod (a ^ (2 * m + 1) * a) a 4, Nat.mul_mod (a ^ (2 * m + 1)) a 4, h2, h3]
    try decide

private lemma tetrate_mod_four_eq_three {a : ℕ} (h3 : a % 4 = 3) :
    ∀ n, 1 ≤ n → tetrate a n % 4 = 3
  | 0, h => by omega
  | 1, _ => by simpa [tetrate] using h3
  | n + 2, _ => by
    rw [tetrate]
    have ih := tetrate_mod_four_eq_three h3 (n + 1) (by omega)
    exact pow_mod_four_of_odd h3 (tetrate a (n + 1)) (by omega)

private lemma pow_mod_ten_of_pow_four {a : ℕ} (ha4 : a ^ 4 % 10 = 1) (m r : ℕ) :
    a ^ (4 * m + r) % 10 = a ^ r % 10 := by
  rw [pow_add, pow_mul, Nat.mul_mod, pow_mod_eq_one ha4 m, one_mul, Nat.mod_mod]

private lemma geom_sum_props {a : ℕ} (ha1 : a % 10 = 1) (ha_pos : 0 < a) :
    ∀ n, ∃ S : ℕ, (a - 1) * S + 1 = a ^ n ∧ S % 10 = n % 10 ∧ n ≤ S
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
    obtain ⟨S, hS1, hS2, hS3⟩ := geom_sum_props ha1 ha_pos n
    refine ⟨S + a ^ n, ?_, ?_, ?_⟩
    · have h1a : 1 + (a - 1) = a := by omega
      calc (a - 1) * (S + a ^ n) + 1
          = ((a - 1) * S + 1) + (a - 1) * a ^ n := by ring
        _ = a ^ n + (a - 1) * a ^ n := by rw [hS1]
        _ = (1 + (a - 1)) * a ^ n := by ring
        _ = a * a ^ n := by rw [h1a]
        _ = a ^ (n + 1) := by rw [Nat.pow_succ, mul_comm]
    · rw [Nat.add_mod, hS2, pow_mod_eq_one ha1 n]
      omega
    · have : 1 ≤ a ^ n := Nat.one_le_pow n a ha_pos
      omega

theorem digit_sum_tetrate_add_one_ge_five (a b : ℕ)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (ha9 : a % 10 ≠ 9) :
      (Nat.digits 10 (tetrate a b + 1)).sum ≥ 5 := by
  by_cases ha2 : a = 2
  · subst ha2
    by_cases hb2 : b = 2
    · subst hb2
      have hpos : 0 < tetrate 2 2 + 1 := by decide
      have hmod : (tetrate 2 2 + 1) % 10 = 5 := by rfl
      have := digits_sum_ge_mod hpos
      omega
    · have hb3 : 3 ≤ b := by
        have := hb.two_le
        omega
      have hle : 2 ≤ tetrate 2 (b - 2) := le_tetrate (by decide) (b - 2) (by omega)
      obtain ⟨c, hc⟩ : ∃ c, tetrate 2 (b - 2) = c + 2 := ⟨tetrate 2 (b - 2) - 2, by omega⟩
      have hb1 : b - 1 = (b - 2) + 1 := by omega
      have hb0 : b = (b - 1) + 1 := by omega
      have he4 : tetrate 2 (b - 1) = 4 * 2 ^ c := by
        rw [hb1, tetrate, hc, pow_add]
        ring
      have h2c : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ c = m + 1 := ⟨2 ^ c - 1, by omega⟩
      have ht : tetrate 2 b = 16 ^ (m + 1) := by
        rw [hb0, tetrate, he4, hm, pow_mul, show (2 : ℕ) ^ 4 = 16 by rfl]
      have h16 : ∀ k, 16 ^ (k + 1) % 10 = 6 := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          rw [Nat.pow_succ, Nat.mul_mod, ih]
          try decide
      have hmod : (tetrate 2 b + 1) % 10 = 7 := by
        rw [Nat.add_mod, ht, h16 m]
        try decide
      have := digits_sum_ge_mod (by omega : 0 < tetrate 2 b + 1)
      omega
  by_cases ha5 : a = 5
  · subst ha5
    have hb2 : 2 ≤ b := hb.two_le
    have hb0 : b = (b - 1) + 1 := by omega
    have hpos : 1 ≤ tetrate 5 (b - 1) := tetrate_pos (by decide) (b - 1)
    obtain ⟨c, hc⟩ : ∃ c, tetrate 5 (b - 1) = c + 1 := ⟨tetrate 5 (b - 1) - 1, by omega⟩
    have h5 : ∀ k, 5 ^ (k + 1) % 10 = 5 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
        try decide
    have ht : tetrate 5 b % 10 = 5 := by
      rw [hb0, tetrate, hc, h5 c]
    have hmod : (tetrate 5 b + 1) % 10 = 6 := by
      rw [Nat.add_mod, ht]
      try decide
    have := digits_sum_ge_mod (by omega : 0 < tetrate 5 b + 1)
    omega
  have ha_odd : a % 2 = 1 := ha.eq_two_or_odd.resolve_left ha2
  have ha_not5 : a % 5 ≠ 0 := by
    intro h0
    have h5dvd : 5 ∣ a := Nat.dvd_of_mod_eq_zero h0
    have h5eq : 5 = a := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) ha).mp h5dvd
    exact ha5 h5eq.symm
  have ha_mod10 : a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 := by omega
  have ha3 : 3 ≤ a := by
    have := ha.two_le
    omega
  have hb2 : 2 ≤ b := hb.two_le
  have hb0 : b = (b - 1) + 1 := by omega
  let E := tetrate a (b - 1)
  have hT_eq : tetrate a b = a ^ E := by rw [hb0, tetrate]
  have hE3 : 3 ≤ E := le_trans ha3 (le_tetrate (by omega) (b - 1) (by omega))
  obtain ⟨k, hk⟩ : ∃ k, E = k + 2 := ⟨E - 2, by omega⟩
  have h10 : 10 ≤ tetrate a b + 1 := by
    have hpow : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have h9 : 9 ≤ a ^ k * a * a := by
      have h1 : 1 * 3 * 3 ≤ a ^ k * a * a :=
        Nat.mul_le_mul (Nat.mul_le_mul hpow ha3) ha3
      omega
    have hmul : a ^ k * a * a = tetrate a b := by
      rw [hT_eq, hk, pow_add, pow_two]
      ring
    omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases ha_mod10 with ha10 | ha10 | ha10
  · have hT10 : tetrate a b % 10 = 1 := tetrate_mod_ten_eq_one ha10 b
    have hE10 : E % 10 = 1 := tetrate_mod_ten_eq_one ha10 (b - 1)
    have hTpos : 0 < tetrate a b := by omega
    have hTdiv_pos : 0 < tetrate a b / 10 := by omega
    have hdiv_ge : 1 ≤ (Nat.digits 10 (tetrate a b / 10)).sum :=
      digits_sum_pos (tetrate a b / 10) hTdiv_pos
    have hN_sum : (Nat.digits 10 (tetrate a b + 1)).sum =
        2 + (Nat.digits 10 (tetrate a b / 10)).sum := by
      rw [Nat.digits_def' (by decide) (by omega : 0 < tetrate a b + 1), List.sum_cons]
      have h1 : (tetrate a b + 1) % 10 = 2 := by omega
      have h2 : (tetrate a b + 1) / 10 = tetrate a b / 10 := by omega
      rw [h1, h2]
    by_contra hlt
    have hdiv_cases :
        (Nat.digits 10 (tetrate a b / 10)).sum = 1 ∨
        (Nat.digits 10 (tetrate a b / 10)).sum = 2 := by omega
    rcases hdiv_cases with hsum1 | hsum2
    · obtain ⟨x, hx⟩ := digits_sum_eq_one (tetrate a b / 10) hsum1
      have hTx : tetrate a b = 10 ^ (x + 1) + 1 := by
        rw [Nat.pow_succ, mul_comm, ← hx]
        omega
      obtain ⟨S, hS1, hS2, hS3⟩ := geom_sum_props ha10 (by omega) E
      have hSE : (a - 1) * S = 10 ^ (x + 1) := by
        rw [← hT_eq, hTx] at hS1
        omega
      have hSdvd : S ∣ 10 ^ (x + 1) := ⟨a - 1, by rw [mul_comm]; exact hSE.symm⟩
      have hSne1 : S ≠ 1 := by omega
      let q := S.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hSne1
      have hq_dvd_S : q ∣ S := Nat.minFac_dvd S
      have hq_dvd_pow : q ∣ 10 ^ (x + 1) := dvd_trans hq_dvd_S hSdvd
      have hq_dvd_ten : q ∣ 2 * 5 := by
        change q ∣ 10
        exact hq_prime.dvd_of_dvd_pow hq_dvd_pow
      rcases hq_prime.dvd_mul.mp hq_dvd_ten with hq2 | hq5
      · have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime (by decide : Nat.Prime 2)).mp hq2
        have h2S : 2 ∣ S := by rw [← hq_eq]; exact hq_dvd_S
        have : S % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2S
        omega
      · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq_prime (by decide : Nat.Prime 5)).mp hq5
        have h5S : 5 ∣ S := by rw [← hq_eq]; exact hq_dvd_S
        have : S % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5S
        omega
    · have hT_sum : (Nat.digits 10 (tetrate a b)).sum = 3 := by
        rw [Nat.digits_def' (by decide) hTpos, List.sum_cons, hT10, hsum2]
      have h3T : 3 ∣ tetrate a b := (Nat.three_dvd_iff (tetrate a b)).mpr (by rw [hT_sum])
      have h3T_pow : 3 ∣ a ^ E := by rw [← hT_eq]; exact h3T
      have h3a : 3 ∣ a := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3T_pow
      have h3eq : 3 = a := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h3a
      omega
  · have ha4pow : a ^ 4 % 10 = 1 := by
      rw [Nat.pow_mod, ha10]
      try decide
    rcases ha4 with ha4_1 | ha4_3
    · have hE4 : E % 4 = 1 := tetrate_mod_four_eq_one ha4_1 (b - 1)
      obtain ⟨m, hm⟩ : ∃ m, E = 4 * m + 1 := ⟨E / 4, by omega⟩
      have ht10 : tetrate a b % 10 = 3 := by
        rw [hT_eq, hm, pow_mod_ten_of_pow_four ha4pow m 1, pow_one, ha10]
      have hmod4 : (tetrate a b + 1) % 10 = 4 := by
        rw [Nat.add_mod, ht10]
        try decide
      exact digits_sum_ge_five_of_mod_four h10 hmod4
    · have hE4 : E % 4 = 3 := tetrate_mod_four_eq_three ha4_3 (b - 1) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, E = 4 * m + 3 := ⟨E / 4, by omega⟩
      have ht10 : tetrate a b % 10 = 7 := by
        rw [hT_eq, hm, pow_mod_ten_of_pow_four ha4pow m 3, Nat.pow_mod, ha10]
        try decide
      have hmod8 : (tetrate a b + 1) % 10 = 8 := by
        rw [Nat.add_mod, ht10]
        try decide
      have := digits_sum_ge_mod (by omega : 0 < tetrate a b + 1)
      omega
  · have ha4pow : a ^ 4 % 10 = 1 := by
      rw [Nat.pow_mod, ha10]
      try decide
    rcases ha4 with ha4_1 | ha4_3
    · have hE4 : E % 4 = 1 := tetrate_mod_four_eq_one ha4_1 (b - 1)
      obtain ⟨m, hm⟩ : ∃ m, E = 4 * m + 1 := ⟨E / 4, by omega⟩
      have ht10 : tetrate a b % 10 = 7 := by
        rw [hT_eq, hm, pow_mod_ten_of_pow_four ha4pow m 1, pow_one, ha10]
      have hmod8 : (tetrate a b + 1) % 10 = 8 := by
        rw [Nat.add_mod, ht10]
        try decide
      have := digits_sum_ge_mod (by omega : 0 < tetrate a b + 1)
      omega
    · have hE4 : E % 4 = 3 := tetrate_mod_four_eq_three ha4_3 (b - 1) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, E = 4 * m + 3 := ⟨E / 4, by omega⟩
      have ht10 : tetrate a b % 10 = 3 := by
        rw [hT_eq, hm, pow_mod_ten_of_pow_four ha4pow m 3, Nat.pow_mod, ha10]
        try decide
      have hmod4 : (tetrate a b + 1) % 10 = 4 := by
        rw [Nat.add_mod, ht10]
        try decide
      exact digits_sum_ge_five_of_mod_four h10 hmod4
```
