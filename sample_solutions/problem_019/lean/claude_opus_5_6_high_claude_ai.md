# Claude Opus 5.6 High (Claude AI)

Model: `Claude Opus 5.6 High` (via Claude AI)\
Date: `22 December 2026`\
Line count: `400`\
Turn count: `1`

## Version

```txt
Checked using live.lean-lang.org
Latest Mathlib with Lean v4.38.0-rc2

Lean version: 4.38.0-rc2
Lean git hash: f0762daa887268d43a6198ba4c4eed7f8e3ad59b

Mathlib version: master
Mathlib git hash: 5159a472ee098f02aac7e2a09a2849a51a57ecff
```

## Solution

```lean4
import Mathlib

namespace SeriesLcm

/-- Partial fractions for three numbers `a, a+1, a+2` (`x, y, z` are their inverses). -/
theorem pf_one_aux (a b c x y z : ℝ) (hb : b = a + 1) (hc : c = a + 2)
    (hx : a * x = 1) (hy : b * y = 1) (hz : c * z = 1) :
    a * c * (x * y * z) ^ 2 = 1 / 2 * (x - z) - y ^ 2 := by
  linear_combination
    (c * z * (x * z * y ^ 2) - y ^ 2 * c * z - 1 / 2 * z) * hx
      + (x * z * y ^ 2 - y ^ 2 + 1 / 2 * x) * hz
      + (x * z * (b * y + 1)) * hy
      - (x * z * y ^ 2 * (b + a + 1)) * hb
      + (a * x * z * y ^ 2 - 1 / 2 * (x * z)) * hc

/-- Partial fractions for three numbers `a, a+2, a+4` (`x, y, z` are their inverses). -/
theorem pf_two_aux (a b c x y z : ℝ) (hb : b = a + 2) (hc : c = a + 4)
    (hx : a * x = 1) (hy : b * y = 1) (hz : c * z = 1) :
    a * c * (x * y * z) ^ 2 = 1 / 16 * (x - z) - 1 / 4 * y ^ 2 := by
  linear_combination
    (c * z * (x * z * y ^ 2) - 1 / 4 * (y ^ 2 * c * z) - 1 / 16 * z) * hx
      + (x * z * y ^ 2 - 1 / 4 * y ^ 2 + 1 / 16 * x) * hz
      + (1 / 4 * (x * z * (b * y + 1))) * hy
      - (1 / 4 * (x * z * y ^ 2 * (b + a + 2))) * hb
      + (1 / 4 * (a * x * z * y ^ 2) - 1 / 16 * (x * z)) * hc

theorem div_aux (X a b c : ℝ) :
    X / (a * b * c) ^ 2 = X * (a⁻¹ * b⁻¹ * c⁻¹) ^ 2 := by
  rw [div_eq_mul_inv, ← inv_pow, mul_inv, mul_inv]

theorem div_aux4 (X a b c : ℝ) :
    X / (4 * (a * b * c)) ^ 2 = X * (4⁻¹ * (a⁻¹ * b⁻¹ * c⁻¹)) ^ 2 := by
  rw [div_eq_mul_inv, ← inv_pow, mul_inv, mul_inv, mul_inv]

theorem pfA_aux (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : b = a + 2) (hac : c = a + 4) :
    a * c / (a * b * c) ^ 2 = 1 / 16 * (1 / a - 1 / c) - 1 / 4 * (1 / b ^ 2) := by
  have h := pf_two_aux a b c a⁻¹ b⁻¹ c⁻¹ hab hac
    (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb) (mul_inv_cancel₀ hc)
  rw [div_aux]
  linear_combination h

theorem pfB_aux (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 2 * b = a + 1) (hac : c = a + 2) :
    2 * a * (2 * c) / (4 * (a * b * c)) ^ 2
      = 1 / 2 * (1 / a - 1 / c) - 1 / 4 * (1 / b ^ 2) := by
  have hy : 2 * b * (b⁻¹ / 2) = 1 := by linear_combination mul_inv_cancel₀ hb
  have h := pf_one_aux a (2 * b) c a⁻¹ (b⁻¹ / 2) c⁻¹ hab hac
    (mul_inv_cancel₀ ha) hy (mul_inv_cancel₀ hc)
  rw [div_aux4]
  linear_combination h

theorem pfC_aux (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : b = 2 * a + 1) (hac : 2 * c = 2 * a + 2) :
    4 * a * (4 * c) / (4 * (a * b * c)) ^ 2
      = (1 / a - 1 / c) - 4 * (1 / b ^ 2) := by
  have hx : 2 * a * (a⁻¹ / 2) = 1 := by linear_combination mul_inv_cancel₀ ha
  have hz : 2 * c * (c⁻¹ / 2) = 1 := by linear_combination mul_inv_cancel₀ hc
  have h := pf_one_aux (2 * a) b (2 * c) (a⁻¹ / 2) b⁻¹ (c⁻¹ / 2) hab hac
    hx (mul_inv_cancel₀ hb) hz
  rw [div_aux4]
  linear_combination 4 * h

/-- Telescoping: if `u` is antitone and tends to `0`, then `∑ (u k - u (k+1)) = u 0`. -/
theorem telescope_aux (u : ℕ → ℝ) (hu : ∀ k, u (k + 1) ≤ u k)
    (h0 : Filter.Tendsto u Filter.atTop (nhds 0)) :
    HasSum (fun k : ℕ => u k - u (k + 1)) (u 0) := by
  have hnn : ∀ k : ℕ, 0 ≤ u k - u (k + 1) := fun k => sub_nonneg.mpr (hu k)
  have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, (u i - u (i + 1)) = u 0 - u n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hc : Filter.Tendsto (fun _ : ℕ => u 0) Filter.atTop (nhds (u 0)) := tendsto_const_nhds
  have h : Filter.Tendsto (fun n : ℕ => u 0 - u n) Filter.atTop (nhds (u 0 - 0)) := hc.sub h0
  rw [sub_zero] at h
  exact (hasSum_iff_tendsto_nat_of_nonneg (f := fun k : ℕ => u k - u (k + 1)) hnn (u 0)).mpr
    (Filter.Tendsto.congr (fun n => (hs n).symm) h)

/-- Splitting a series into its even and odd terms. -/
theorem split_aux (g : ℕ → ℝ) {a b : ℝ} (he : HasSum (fun k : ℕ => g (2 * k)) a)
    (ho : HasSum (fun k : ℕ => g (2 * k + 1)) b) : HasSum g (a + b) :=
  HasSum.even_add_odd he ho

/-- Dropping the zeroth term. -/
theorem shift_aux (g : ℕ → ℝ) {a : ℝ} (h : HasSum g a) :
    HasSum (fun k : ℕ => g (k + 1)) (a - g 0) := by
  have h1 := (hasSum_nat_add_iff' (f := g) 1).mpr h
  rw [Finset.sum_range_one] at h1
  exact h1

theorem cast_aux1 (k : ℕ) : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by
  rw [Nat.cast_add, Nat.cast_one]; ring

theorem cast_aux3 (k : ℕ) : 2 * ((k + 1 : ℕ) : ℝ) + 3 = 2 * (k : ℝ) + 5 := by
  rw [Nat.cast_add, Nat.cast_one]; ring

theorem cast_aux2 (k : ℕ) : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
  rw [Nat.cast_add, Nat.cast_one]; ring

theorem tendsto_succ_aux :
    Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_odd_aux :
    Filter.Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have h1 : ∀ k : ℕ, 0 ≤ 1 / (2 * (k : ℝ) + 1) := fun k => by positivity
  have h2 : ∀ k : ℕ, 1 / (2 * (k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  exact squeeze_zero h1 h2 tendsto_succ_aux

theorem tendsto_odd_aux' :
    Filter.Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 3)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun k : ℕ => 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1))
      Filter.atTop (nhds 0) :=
    tendsto_odd_aux.comp (Filter.tendsto_add_atTop_nat 1)
  have hc : ∀ k : ℕ, 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) = 1 / (2 * (k : ℝ) + 3) := by
    intro k
    rw [cast_aux1 k]
  exact Filter.Tendsto.congr hc h

/-- `∑ (1/(2k+1) - 1/(2k+3)) = 1`. -/
theorem tel_two_aux :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3)) 1 := by
  have hu : ∀ k : ℕ, 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / (2 * (k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [cast_aux1 k]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h : HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1))
      (1 / (2 * ((0 : ℕ) : ℝ) + 1)) :=
    telescope_aux (fun k : ℕ => 1 / (2 * (k : ℝ) + 1)) hu tendsto_odd_aux
  have e : (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3))
      = fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
    funext k
    rw [cast_aux1 k]
  have v : 1 / (2 * ((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
  rw [v] at h
  rw [e]
  exact h

/-- `∑ (1/(2k+3) - 1/(2k+5)) = 1/3`. -/
theorem tel_two_aux' :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 3) - 1 / (2 * (k : ℝ) + 5)) (1 / 3) := by
  have hu : ∀ k : ℕ, 1 / (2 * ((k + 1 : ℕ) : ℝ) + 3) ≤ 1 / (2 * (k : ℝ) + 3) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [cast_aux3 k]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h : HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 3) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 3))
      (1 / (2 * ((0 : ℕ) : ℝ) + 3)) :=
    telescope_aux (fun k : ℕ => 1 / (2 * (k : ℝ) + 3)) hu tendsto_odd_aux'
  have e : (fun k : ℕ => 1 / (2 * (k : ℝ) + 3) - 1 / (2 * (k : ℝ) + 5))
      = fun k : ℕ => 1 / (2 * (k : ℝ) + 3) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 3) := by
    funext k
    rw [cast_aux3 k]
  have v : 1 / (2 * ((0 : ℕ) : ℝ) + 3) = 1 / 3 := by norm_num
  rw [v] at h
  rw [e]
  exact h

/-- `∑ (1/(k+1) - 1/(k+2)) = 1`. -/
theorem tel_one_aux :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
  have hu : ∀ k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [cast_aux2 k]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1))
      (1 / (((0 : ℕ) : ℝ) + 1)) :=
    telescope_aux (fun k : ℕ => 1 / ((k : ℝ) + 1)) hu tendsto_succ_aux
  have e : (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
      = fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    funext k
    rw [cast_aux2 k]
  have v : 1 / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
  rw [v] at h
  rw [e]
  exact h

theorem coprime_aux (a b : ℕ) (x y : ℤ) (h : x * (a : ℤ) + y * (b : ℤ) = 1) :
    Nat.Coprime a b :=
  Nat.isCoprime_iff_coprime.mp ⟨x, y, h⟩

/-- `n = 2k+1`. -/
theorem lcm_odd_aux (k : ℕ) :
    Nat.lcm (Nat.lcm (2 * k + 1) (2 * k + 1 + 2)) (2 * k + 1 + 4)
      = (2 * k + 1) * (2 * k + 1 + 2) * (2 * k + 1 + 4) := by
  have h1 : Nat.Coprime (2 * k + 1) (2 * k + 1 + 2) :=
    coprime_aux _ _ ((k : ℤ) + 1) (-(k : ℤ)) (by push_cast <;> ring)
  have h2 : Nat.Coprime ((2 * k + 1) * (2 * k + 1 + 2)) (2 * k + 1 + 4) :=
    coprime_aux _ _ (-((k : ℤ) + 2) ^ 3)
      (((k : ℤ) + 2) ^ 3 * (2 * (k : ℤ) - 1) + (2 * (k : ℤ) + 5) ^ 2
        - 3 * (2 * (k : ℤ) + 5) + 3) (by push_cast <;> ring)
  rw [h1.lcm_eq_mul, h2.lcm_eq_mul]

/-- `n = 4k+2`. -/
theorem lcm_two_mod_four_aux (k : ℕ) :
    Nat.lcm (Nat.lcm (4 * k + 2) (4 * k + 2 + 2)) (4 * k + 2 + 4)
      = 4 * ((2 * k + 1) * (k + 1) * (2 * k + 3)) := by
  have h1 : Nat.Coprime (2 * k + 1) (2 * k + 2) :=
    coprime_aux _ _ (-1) 1 (by push_cast <;> ring)
  have h2 : Nat.Coprime ((2 * k + 1) * (2 * k + 2)) (2 * k + 3) :=
    coprime_aux _ _ ((k : ℤ) + 2) (1 - 2 * ((k : ℤ) + 1) ^ 2) (by push_cast <;> ring)
  have e1 : 4 * k + 2 = 2 * (2 * k + 1) := by omega
  have e2 : 4 * k + 2 + 2 = 2 * (2 * k + 2) := by omega
  have e3 : 4 * k + 2 + 4 = 2 * (2 * k + 3) := by omega
  rw [e3, e2, e1, Nat.lcm_mul_left, Nat.lcm_mul_left, h1.lcm_eq_mul, h2.lcm_eq_mul]
  ring

/-- `n = 4k+4`. -/
theorem lcm_zero_mod_four_aux (k : ℕ) :
    Nat.lcm (Nat.lcm (4 * k + 4) (4 * k + 4 + 2)) (4 * k + 4 + 4)
      = 4 * ((k + 1) * (2 * k + 3) * (k + 2)) := by
  have h1 : Nat.Coprime (2 * (k + 1)) (2 * k + 3) :=
    coprime_aux _ _ (-1) 1 (by push_cast <;> ring)
  have h2 : Nat.Coprime ((k + 1) * (2 * k + 3)) (k + 2) :=
    coprime_aux _ _ 1 (-(2 * (k : ℤ) + 1)) (by push_cast <;> ring)
  have e1 : 4 * k + 4 = 2 * (2 * (k + 1)) := by omega
  have e2 : 4 * k + 4 + 2 = 2 * (2 * k + 3) := by omega
  have e3 : 4 * k + 4 + 4 = 2 * (2 * (k + 2)) := by omega
  have e4 : 2 * (k + 1) * (2 * k + 3) = 2 * ((k + 1) * (2 * k + 3)) := by ring
  rw [e3, e2, e1, Nat.lcm_mul_left, Nat.lcm_mul_left, h1.lcm_eq_mul, e4,
    Nat.lcm_mul_left, h2.lcm_eq_mul]
  ring

/-- The summand, indexed from `0`. -/
noncomputable def termAux (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 4)) /
    ((Nat.lcm (Nat.lcm (n + 1) (n + 1 + 2)) (n + 1 + 4) : ℕ) : ℝ) ^ 2

theorem termA_aux (k : ℕ) : termAux (2 * k)
    = 1 / 16 * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 5))
      - 1 / 4 * (1 / (2 * (k : ℝ) + 3) ^ 2) := by
  have ha : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hb : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  have hc : 2 * (k : ℝ) + 5 ≠ 0 := by positivity
  have hn : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by norm_num
  have hn4 : 2 * (k : ℝ) + 1 + 4 = 2 * (k : ℝ) + 5 := by ring
  have hl : ((Nat.lcm (Nat.lcm (2 * k + 1) (2 * k + 1 + 2)) (2 * k + 1 + 4) : ℕ) : ℝ)
      = (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 5) := by
    rw [lcm_odd_aux]
    push_cast <;> ring
  unfold termAux
  rw [hl, hn, hn4]
  exact pfA_aux _ _ _ ha hb hc (by ring) (by ring)

theorem termB_aux (k : ℕ) : termAux (2 * (2 * k) + 1)
    = 1 / 2 * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3))
      - 1 / 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
  have ha : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hb : (k : ℝ) + 1 ≠ 0 := by positivity
  have hc : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  have hi : 2 * (2 * k) + 1 + 1 = 4 * k + 2 := by omega
  have hn : ((4 * k + 2 : ℕ) : ℝ) = 2 * (2 * (k : ℝ) + 1) := by
    push_cast <;> ring
  have hn4 : 2 * (2 * (k : ℝ) + 1) + 4 = 2 * (2 * (k : ℝ) + 3) := by ring
  have hl : ((Nat.lcm (Nat.lcm (4 * k + 2) (4 * k + 2 + 2)) (4 * k + 2 + 4) : ℕ) : ℝ)
      = 4 * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
    rw [lcm_two_mod_four_aux]
    push_cast <;> ring
  unfold termAux
  rw [hi, hl, hn, hn4]
  exact pfB_aux _ _ _ ha hb hc (by ring) (by ring)

theorem termC_aux (k : ℕ) : termAux (2 * (2 * k + 1) + 1)
    = (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) - 4 * (1 / (2 * (k : ℝ) + 3) ^ 2) := by
  have ha : (k : ℝ) + 1 ≠ 0 := by positivity
  have hb : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  have hc : (k : ℝ) + 2 ≠ 0 := by positivity
  have hi : 2 * (2 * k + 1) + 1 + 1 = 4 * k + 4 := by omega
  have hn : ((4 * k + 4 : ℕ) : ℝ) = 4 * ((k : ℝ) + 1) := by
    push_cast <;> ring
  have hn4 : 4 * ((k : ℝ) + 1) + 4 = 4 * ((k : ℝ) + 2) := by ring
  have hl : ((Nat.lcm (Nat.lcm (4 * k + 4) (4 * k + 4 + 2)) (4 * k + 4 + 4) : ℕ) : ℝ)
      = 4 * (((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * ((k : ℝ) + 2)) := by
    rw [lcm_zero_mod_four_aux]
    push_cast <;> ring
  unfold termAux
  rw [hi, hl, hn, hn4]
  exact pfC_aux _ _ _ ha hb hc (by ring) (by ring)

/-- `∑ 1/(2k+1)^2 = P^2/8`, from the Basel sum. -/
theorem odd_squares_aux (P : ℝ)
    (hP : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (P ^ 2 / 6)) :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) (P ^ 2 / 8) := by
  have e : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2)
      = fun k : ℕ => 1 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    funext k
    have hn : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by norm_num
    rw [hn]
    ring
  have hev : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (1 / 4 * (P ^ 2 / 6)) := by
    rw [e]
    exact hP.mul_left (1 / 4)
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b hab
    have hab' : 2 * a + 1 = 2 * b + 1 := hab
    omega
  have hso : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hP.summable.comp_injective hinj
  obtain ⟨O, hO⟩ : ∃ O : ℝ, HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) O :=
    ⟨_, hso.hasSum⟩
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (1 / 4 * (P ^ 2 / 6) + O) :=
    split_aux (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) hev hO
  have h2 : 1 / 4 * (P ^ 2 / 6) + O = P ^ 2 / 6 := h1.unique hP
  have h3 : O = P ^ 2 / 8 := by linarith
  have e' : (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2)
      = fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    funext k
    have hn : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by norm_num
    rw [hn]
  rw [e', ← h3]
  exact hO

/-- The whole computation, with the Basel sum as a hypothesis. -/
theorem termAux_hasSum (P : ℝ)
    (hP : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (P ^ 2 / 6)) :
    HasSum termAux ((35 / 6 : ℝ) - ((55 * P ^ 2) / 96)) := by
  -- `∑ 1/(k+1)^2 = P^2/6`
  have hall : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (P ^ 2 / 6) := by
    have h : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
        (P ^ 2 / 6 - 1 / ((0 : ℕ) : ℝ) ^ 2) :=
      shift_aux (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) hP
    have e : (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)
        = fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      funext k
      rw [Nat.cast_add, Nat.cast_one]
    have v : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
    rw [v, sub_zero] at h
    rw [e]
    exact h
  have hodd := odd_squares_aux P hP
  -- `∑ 1/(2k+3)^2 = P^2/8 - 1`
  have hodd' : HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 3) ^ 2) (P ^ 2 / 8 - 1) := by
    have h : HasSum (fun k : ℕ => 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2)
        (P ^ 2 / 8 - 1 / (2 * ((0 : ℕ) : ℝ) + 1) ^ 2) :=
      shift_aux (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) hodd
    have e : (fun k : ℕ => 1 / (2 * (k : ℝ) + 3) ^ 2)
        = fun k : ℕ => 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      funext k
      rw [cast_aux1 k]
    have v : 1 / (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    rw [v] at h
    rw [e]
    exact h
  have t1 : HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 5))
      (1 + 1 / 3) := by
    have e : (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 5))
        = fun k : ℕ => (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3))
          + (1 / (2 * (k : ℝ) + 3) - 1 / (2 * (k : ℝ) + 5)) := by
      funext k
      exact (sub_add_sub_cancel _ _ _).symm
    rw [e]
    exact tel_two_aux.add tel_two_aux'
  have sA : HasSum (fun k : ℕ => termAux (2 * k))
      (1 / 16 * (1 + 1 / 3) - 1 / 4 * (P ^ 2 / 8 - 1)) := by
    have e : (fun k : ℕ => termAux (2 * k)) = fun k : ℕ =>
        1 / 16 * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 5))
          - 1 / 4 * (1 / (2 * (k : ℝ) + 3) ^ 2) :=
      funext termA_aux
    rw [e]
    exact (t1.mul_left (1 / 16)).sub (hodd'.mul_left (1 / 4))
  have sB : HasSum (fun k : ℕ => termAux (2 * (2 * k) + 1))
      (1 / 2 * 1 - 1 / 4 * (P ^ 2 / 6)) := by
    have e : (fun k : ℕ => termAux (2 * (2 * k) + 1)) = fun k : ℕ =>
        1 / 2 * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3))
          - 1 / 4 * (1 / ((k : ℝ) + 1) ^ 2) :=
      funext termB_aux
    rw [e]
    exact (tel_two_aux.mul_left (1 / 2)).sub (hall.mul_left (1 / 4))
  have sC : HasSum (fun k : ℕ => termAux (2 * (2 * k + 1) + 1))
      (1 - 4 * (P ^ 2 / 8 - 1)) := by
    have e : (fun k : ℕ => termAux (2 * (2 * k + 1) + 1)) = fun k : ℕ =>
        (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) - 4 * (1 / (2 * (k : ℝ) + 3) ^ 2) :=
      funext termC_aux
    rw [e]
    exact tel_one_aux.sub (hodd'.mul_left 4)
  have hO := split_aux (fun k : ℕ => termAux (2 * k + 1)) sB sC
  have hF := split_aux termAux sA hO
  have hv : (35 / 6 : ℝ) - ((55 * P ^ 2) / 96)
      = 1 / 16 * (1 + 1 / 3) - 1 / 4 * (P ^ 2 / 8 - 1)
        + (1 / 2 * 1 - 1 / 4 * (P ^ 2 / 6) + (1 - 4 * (P ^ 2 / 8 - 1))) := by
    ring
  rw [hv]
  exact hF

end SeriesLcm

theorem series_lcm_converges :
    HasSum (fun (n : ℕ) =>
      let n' := n + 1
      ((n' : ℝ) * (n' + 4)) / ((Nat.lcm (Nat.lcm n' (n' + 2)) (n' + 4) : ℝ) ^ 2))
      ((35 / 6 : ℝ) - ((55 * Real.pi ^ 2) / 96)) := by
  exact SeriesLcm.termAux_hasSum Real.pi hasSum_zeta_two
```
