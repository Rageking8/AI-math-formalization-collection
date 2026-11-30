# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `24 September 2026`\
Line count: `204`\
Turn count: `2`

## Solution

```lean4
import Mathlib

theorem sum_n_arctan_eq_pi :
    tsum (fun (n : ℤ) => (n : ℝ) * Real.arctan ((4 * (n : ℝ) + 2) /
      (4 * (n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 + 1))) = Real.pi := by
  have hatn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.arctan x := fun x hx => by
    have := Real.arctan_strictMono.monotone hx
    rwa [Real.arctan_zero] at this
  have harc : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := by
    intro x hx
    have h2 := Real.arctan_lt_pi_div_two x
    have h0 := hatn x hx
    rcases h0.eq_or_lt with h | h
    · rw [← h]; exact hx
    · first
        | (have h3 := Real.le_tan h.le h2; rwa [Real.tan_arctan] at h3)
        | (have h3 := Real.lt_tan h h2; rw [Real.tan_arctan] at h3; exact h3.le)
  have hG : ∀ y : ℝ, Real.arctan (2*y^2)
      = Real.pi/2 - (Real.arctan (2*y+1) - Real.arctan (2*y-1)) := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · have e1 : (2:ℝ) * 0^2 = 0 := by norm_num
      have e2 : (2:ℝ) * 0 + 1 = 1 := by norm_num
      have e3 : (2:ℝ) * 0 - 1 = -1 := by norm_num
      rw [e1, e2, e3, Real.arctan_zero, Real.arctan_neg, Real.arctan_one]
      ring
    · have hy2 : 0 < y^2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
      have h1 : (2*y+1) * (-(2*y-1)) < 1 := by nlinarith
      have h2 : Real.arctan (2*y+1) - Real.arctan (2*y-1) = Real.arctan ((2*y^2)⁻¹) := by
        rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add h1]
        congr 1
        first
          | ring
          | (rw [show (2*y+1 + -(2*y-1)) = (2:ℝ) by ring,
                show (1 - (2*y+1) * -(2*y-1)) = 4*y^2 by ring]; field_simp; ring)
      have hpos : (0:ℝ) < 2*y^2 := by linarith
      rw [h2, Real.arctan_inv_of_pos hpos]
      ring
  have hstep : ∀ y : ℝ, Real.arctan ((4*y+2)/(4*y^4+8*y^3+4*y^2+1))
      = Real.arctan (2*(y+1)^2) - Real.arctan (2*y^2) := by
    intro y
    have h1 : 2*(y+1)^2 * (-(2*y^2)) < 1 := by nlinarith [sq_nonneg (y*(y+1))]
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add h1]
    congr 1
    first
      | ring
      | (rw [show (2*(y+1)^2 + -(2*y^2)) = 4*y+2 by ring,
            show (1 - 2*(y+1)^2 * -(2*y^2)) = 4*y^4+8*y^3+4*y^2+1 by ring])
  have hterm : ∀ y : ℝ, Real.arctan ((4*y+2)/(4*y^4+8*y^3+4*y^2+1)) =
      (Real.arctan (2*y+1) - Real.arctan (2*y-1))
        - (Real.arctan (2*y+3) - Real.arctan (2*y+1)) := by
    intro y
    rw [hstep y, hG (y+1), hG y,
      show (2*(y+1)+1 : ℝ) = 2*y+3 by ring, show (2*(y+1)-1 : ℝ) = 2*y+1 by ring]
    ring
  have hP1 : ∀ N : ℕ, Finset.sum (Finset.range N) (fun k : ℕ => (k:ℝ) *
      ((Real.arctan (2*(k:ℝ)+1) - Real.arctan (2*(k:ℝ)-1))
        - (Real.arctan (2*(k:ℝ)+3) - Real.arctan (2*(k:ℝ)+1))))
      = Real.arctan (2*(N:ℝ)+1) - Real.arctan 1
        - (N:ℝ) * (Real.arctan (2*(N:ℝ)+1) - Real.arctan (2*(N:ℝ)-1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [show (2*((N:ℝ)+1)+1) = 2*(N:ℝ)+3 by ring,
        show (2*((N:ℝ)+1)-1) = 2*(N:ℝ)+1 by ring]
      ring
  have hP2 : ∀ N : ℕ, Finset.sum (Finset.range N) (fun k : ℕ => ((k:ℝ)+1) *
      ((Real.arctan (2*(k:ℝ)+1) - Real.arctan (2*(k:ℝ)-1))
        - (Real.arctan (2*(k:ℝ)+3) - Real.arctan (2*(k:ℝ)+1))))
      = Real.arctan (2*(N:ℝ)-1) + Real.arctan 1
        - (N:ℝ) * (Real.arctan (2*(N:ℝ)+1) - Real.arctan (2*(N:ℝ)-1)) := by
    intro N
    induction N with
    | zero => simp [Real.arctan_neg]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [show (2*((N:ℝ)+1)+1) = 2*(N:ℝ)+3 by ring,
        show (2*((N:ℝ)+1)-1) = 2*(N:ℝ)+1 by ring]
      ring
  have hND : Filter.Tendsto (fun N : ℕ => (N:ℝ) *
      (Real.arctan (2*(N:ℝ)+1) - Real.arctan (2*(N:ℝ)-1))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_) tendsto_one_div_atTop_nhds_zero_nat
    · exact mul_nonneg (Nat.cast_nonneg N)
        (sub_nonneg.mpr (Real.arctan_strictMono.monotone (by linarith)))
    · show (N:ℝ) * (Real.arctan (2*(N:ℝ)+1) - Real.arctan (2*(N:ℝ)-1)) ≤ 1/(N:ℝ)
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · have hNpos : (0:ℝ) < N := by exact_mod_cast h
        have hN0 : (N:ℝ) ≠ 0 := hNpos.ne'
        have hx : (0:ℝ) < 2*(N:ℝ)^2 := by have := pow_pos hNpos 2; linarith
        have hD : Real.arctan (2*(N:ℝ)+1) - Real.arctan (2*(N:ℝ)-1)
            = Real.arctan ((2*(N:ℝ)^2)⁻¹) := by
          rw [Real.arctan_inv_of_pos hx, hG (N:ℝ)]; ring
        rw [hD]
        have hb := harc _ (le_of_lt (inv_pos.mpr hx))
        have e : (N:ℝ) * (2*(N:ℝ)^2)⁻¹ = 1/(2*(N:ℝ)) := by
          first
            | (field_simp; ring)
            | field_simp
            | (rw [eq_div_iff (mul_ne_zero two_ne_zero hN0)]; field_simp; ring)
        calc (N:ℝ) * Real.arctan ((2*(N:ℝ)^2)⁻¹) ≤ (N:ℝ) * (2*(N:ℝ)^2)⁻¹ :=
              mul_le_mul_of_nonneg_left hb hNpos.le
          _ = 1/(2*(N:ℝ)) := e
          _ ≤ 1/(N:ℝ) := one_div_le_one_div_of_le hNpos (by linarith)
  have hlin1 : Filter.Tendsto (fun N : ℕ => 2*(N:ℝ)+1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⌈b⌉₊, fun a ha => ?_⟩
    have h1 : ((⌈b⌉₊ : ℕ) : ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have h2 := Nat.le_ceil b
    have h3 : (0:ℝ) ≤ (a:ℝ) := Nat.cast_nonneg a
    show b ≤ 2*(a:ℝ)+1
    linarith
  have hlin2 : Filter.Tendsto (fun N : ℕ => 2*(N:ℝ)-1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⌈b+1⌉₊, fun a ha => ?_⟩
    have h1 : ((⌈b+1⌉₊ : ℕ) : ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have h2 := Nat.le_ceil (b+1)
    have h3 : (0:ℝ) ≤ (a:ℝ) := Nat.cast_nonneg a
    show b ≤ 2*(a:ℝ)-1
    linarith
  have hA1 : Filter.Tendsto (fun N : ℕ => Real.arctan (2*(N:ℝ)+1)) Filter.atTop
      (nhds (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin1
  have hA2 : Filter.Tendsto (fun N : ℕ => Real.arctan (2*(N:ℝ)-1)) Filter.atTop
      (nhds (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin2
  have h1 : HasSum (fun k : ℕ => (k:ℝ) * Real.arctan ((4*(k:ℝ)+2)/
      (4*(k:ℝ)^4+8*(k:ℝ)^3+4*(k:ℝ)^2+1))) (Real.pi/4) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => ?_) _).mpr ?_
    · exact mul_nonneg (Nat.cast_nonneg k)
        (hatn _ (div_nonneg (by positivity) (by positivity)))
    · have hps : ∀ N : ℕ, Finset.sum (Finset.range N) (fun k : ℕ => (k:ℝ) *
          Real.arctan ((4*(k:ℝ)+2)/(4*(k:ℝ)^4+8*(k:ℝ)^3+4*(k:ℝ)^2+1)))
          = Real.arctan (2*(N:ℝ)+1) - Real.arctan 1
            - (N:ℝ) * (Real.arctan (2*(N:ℝ)+1) - Real.arctan (2*(N:ℝ)-1)) := by
        intro N
        rw [← hP1 N]
        first
          | simp only [hterm]
          | (apply Finset.sum_congr rfl; intro k _; rw [hterm])
      refine (Filter.tendsto_congr hps).mpr ?_
      have key : Real.pi/4 = Real.pi/2 - Real.arctan 1 - 0 := by
        rw [Real.arctan_one]; ring
      rw [key]
      exact (hA1.sub tendsto_const_nhds).sub hND
  have h2 : HasSum (fun k : ℕ => ((k:ℝ)+1) * Real.arctan ((4*(k:ℝ)+2)/
      (4*(k:ℝ)^4+8*(k:ℝ)^3+4*(k:ℝ)^2+1))) (3*Real.pi/4) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => ?_) _).mpr ?_
    · exact mul_nonneg (by positivity)
        (hatn _ (div_nonneg (by positivity) (by positivity)))
    · have hps : ∀ N : ℕ, Finset.sum (Finset.range N) (fun k : ℕ => ((k:ℝ)+1) *
          Real.arctan ((4*(k:ℝ)+2)/(4*(k:ℝ)^4+8*(k:ℝ)^3+4*(k:ℝ)^2+1)))
          = Real.arctan (2*(N:ℝ)-1) + Real.arctan 1
            - (N:ℝ) * (Real.arctan (2*(N:ℝ)+1) - Real.arctan (2*(N:ℝ)-1)) := by
        intro N
        rw [← hP2 N]
        first
          | simp only [hterm]
          | (apply Finset.sum_congr rfl; intro k _; rw [hterm])
      refine (Filter.tendsto_congr hps).mpr ?_
      have key2 : 3*Real.pi/4 = Real.pi/2 + Real.arctan 1 - 0 := by
        rw [Real.arctan_one]; ring
      rw [key2]
      exact (hA2.add tendsto_const_nhds).sub hND
  have hsame : ∀ y z : ℝ, z = y →
      z * Real.arctan ((4*z+2)/(4*z^4+8*z^3+4*z^2+1))
        = y * Real.arctan ((4*y+2)/(4*y^4+8*y^3+4*y^2+1)) := by
    intro y z h; subst h; rfl
  have hneg : ∀ y z : ℝ, z = -(y+1) →
      z * Real.arctan ((4*z+2)/(4*z^4+8*z^3+4*z^2+1))
        = (y+1) * Real.arctan ((4*y+2)/(4*y^4+8*y^3+4*y^2+1)) := by
    intro y z h
    subst h
    have e : (4*(-(y+1))+2)/(4*(-(y+1))^4+8*(-(y+1))^3+4*(-(y+1))^2+1)
        = -((4*y+2)/(4*y^4+8*y^3+4*y^2+1)) := by
      rw [← neg_div]; congr 1 <;> ring
    rw [e, Real.arctan_neg]; ring
  have h1' : HasSum (fun k : ℕ => (fun n : ℤ => (n : ℝ) * Real.arctan ((4 * (n : ℝ) + 2) /
      (4 * (n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 + 1))) (k:ℤ)) (Real.pi/4) := by
    convert h1 using 1
    all_goals
      first
        | (funext k; exact hsame (k:ℝ) _ (by first | norm_cast | simp | push_cast))
        | exact hsame _ _ (by first | norm_cast | simp | push_cast)
  have h2' : HasSum (fun k : ℕ => (fun n : ℤ => (n : ℝ) * Real.arctan ((4 * (n : ℝ) + 2) /
      (4 * (n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 + 1))) (-((k:ℤ)+1)))
      (3*Real.pi/4) := by
    convert h2 using 1
    all_goals
      first
        | (funext k; exact hneg (k:ℝ) _ (by first | (push_cast; ring) | push_cast | simp))
        | exact hneg _ _ (by first | (push_cast; ring) | push_cast | simp)
  have key : HasSum (fun n : ℤ => (n : ℝ) * Real.arctan ((4 * (n : ℝ) + 2) /
      (4 * (n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 + 1)))
      (Real.pi/4 + 3*Real.pi/4) :=
    HasSum.of_nat_of_neg_add_one h1' h2'
  rw [key.tsum_eq]
  ring
```
