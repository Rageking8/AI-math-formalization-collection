# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `13 December 2026`\
Line count: `323`\
Turn count: `2`

## Solution

```lean4
import Mathlib

open Polynomial

namespace SevenEq

noncomputable section

/-! ### The twisting operator `P ↦ xᵐ * P (1 - 2/x)` -/

/-- The linear operator which, on polynomials of degree `≤ m`, represents
`P ↦ xᵐ * P (1 - 2/x)`. -/
def T (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1),
    (Polynomial.lcoeff ℝ i).smulRight (X ^ (m - i) * (X - C 2) ^ i)

lemma T_apply (m : ℕ) (P : ℝ[X]) :
    T m P = ∑ i ∈ Finset.range (m + 1), C (P.coeff i) * (X ^ (m - i) * (X - C 2) ^ i) := by
  simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply, Polynomial.lcoeff_apply,
    Polynomial.smul_eq_C_mul]

lemma T_natDegree_le (m : ℕ) (P : ℝ[X]) : (T m P).natDegree ≤ m := by
  rw [T_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h1 : (C (P.coeff i)).natDegree = 0 := Polynomial.natDegree_C _
  have h2 : ((X : ℝ[X]) ^ (m - i) * (X - C 2) ^ i).natDegree ≤ m := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h3 : ((X : ℝ[X]) ^ (m - i)).natDegree = m - i := Polynomial.natDegree_X_pow _
    have h4 : (((X : ℝ[X]) - C 2) ^ i).natDegree ≤ i := by
      have h5 := Polynomial.natDegree_pow_le (p := (X : ℝ[X]) - C 2) (n := i)
      rwa [Polynomial.natDegree_X_sub_C, mul_one] at h5
    omega
  omega

lemma T_eval {m : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ m) {x : ℝ} (hx : x ≠ 0) :
    (T m P).eval x = x ^ m * P.eval (1 - 2 / x) := by
  have hxy : x * (1 - 2 / x) = x - 2 := by
    linear_combination (-2 : ℝ) * mul_inv_cancel₀ hx
  rw [T_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (show P.natDegree < m + 1 by omega) (1 - 2 / x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hxm : x ^ m = x ^ (m - i) * x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  have hpow : x ^ i * (1 - 2 / x) ^ i = (x - 2) ^ i := by
    rw [← mul_pow, hxy]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub]
  rw [← hpow, hxm]
  ring

lemma T_aeval {m : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ m) {z : ℂ} (hz : z - 2 = z ^ 2) :
    Polynomial.aeval z (T m P) = z ^ m * Polynomial.aeval z P := by
  rw [T_apply, map_sum,
    Polynomial.aeval_eq_sum_range' (show P.natDegree < m + 1 by omega) z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hexp : m - i + 2 * i = m + i := by omega
  simp only [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
    Complex.coe_algebraMap, Complex.ofReal_ofNat, Complex.real_smul]
  rw [hz, ← pow_mul, ← pow_add, hexp, pow_add]
  ring

/-! ### The root `λ = (1 + i√7)/2` of `z ^ 2 - z + 2` -/

/-- A (non-real) root of `z ^ 2 - z + 2`. -/
def lam : ℂ := ⟨1 / 2, Real.sqrt 7 / 2⟩

lemma lam_re : lam.re = 1 / 2 := rfl

lemma lam_im : lam.im = Real.sqrt 7 / 2 := rfl

lemma sqrt7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)

lemma lam_im_ne : lam.im ≠ 0 := by
  rw [lam_im]
  have h : (0:ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  exact div_ne_zero (ne_of_gt h) two_ne_zero

lemma lam_sq : lam - 2 = lam ^ 2 := by
  rw [pow_two, Complex.ext_iff]
  constructor
  · simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, lam_re, lam_im]
    linear_combination sqrt7 / 4
  · simp only [Complex.sub_im, Complex.mul_im, Complex.im_ofNat, lam_re, lam_im]
    ring

lemma lam_normSq : Complex.normSq lam = 2 := by
  rw [Complex.normSq_apply, lam_re, lam_im]
  linear_combination sqrt7 / 4

/-- `c * λ ^ m = 7` would force `c ^ 2 * 2 ^ m = 49`, since `|λ| ^ 2 = 2`. -/
lemma lam_pow_ne {c : ℝ} {m : ℕ} (hc : c ^ 2 * 2 ^ m ≠ 49) : (c : ℂ) * lam ^ m ≠ 7 := by
  intro hcon
  apply hc
  have h1 : Complex.normSq ((c : ℂ) * lam ^ m) = Complex.normSq 7 := by rw [hcon]
  rw [map_mul, map_pow, lam_normSq, Complex.normSq_ofReal] at h1
  have h2 : Complex.normSq (7 : ℂ) = 49 := by
    rw [Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  rw [h2] at h1
  linear_combination h1

/-! ### Every solution vanishes at `λ` -/

lemma root_lam {m : ℕ} {c : ℝ} {P : ℝ[X]} (hdeg : P.natDegree ≤ m) (hc : c ^ 2 * 2 ^ m ≠ 49)
    (hrel : ∀ x : ℝ, x ≠ 0 → 7 * P.eval x = c * x ^ m * P.eval (1 - 2 / x)) :
    Polynomial.aeval lam P = 0 := by
  have hpoly : C (7 : ℝ) * P = C c * T m P := by
    have hzero : (C (7 : ℝ) * P - C c * T m P) * X = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have h1 := hrel x hx
        have h2 := T_eval hdeg hx
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X, h2]
        linear_combination x * h1
    rcases mul_eq_zero.mp hzero with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h Polynomial.X_ne_zero
  have h1 : Polynomial.aeval lam (C (7 : ℝ) * P) = Polynomial.aeval lam (C c * T m P) := by
    rw [hpoly]
  rw [map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, T_aeval hdeg lam_sq] at h1
  simp only [Complex.coe_algebraMap, Complex.ofReal_ofNat] at h1
  have h2 : ((c : ℂ) * lam ^ m - 7) * Polynomial.aeval lam P = 0 := by
    linear_combination -h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (sub_eq_zero.mp h) (lam_pow_ne hc)
  · exact h

/-- A polynomial of degree `≤ 1` having the non-real root `λ` is zero. -/
lemma lam_base (Q : ℝ[X]) (hQ : Q.natDegree ≤ 1) (h0 : Polynomial.aeval lam Q = 0) : Q = 0 := by
  have hQeq : Q = C (Q.coeff 1) * X + C (Q.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.natDegree_le_iff_degree_le.mp hQ)
  rw [hQeq] at h0
  rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at h0
  simp only [Complex.coe_algebraMap] at h0
  have him : Q.coeff 1 * lam.im = 0 := by
    have h := congrArg Complex.im h0
    simpa [Complex.add_im, Complex.mul_im] using h
  have h1 : Q.coeff 1 = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exact absurd h lam_im_ne
  have h2 : Q.coeff 0 = 0 := by
    rw [h1] at h0
    simpa using h0
  rw [hQeq, h1, h2]
  simp

/-! ### Injectivity of `7 - T` -/

lemma key_aux : ∀ k : ℕ, ∀ m : ℕ, m ≤ k → ∀ c : ℝ, ∀ P : ℝ[X], P.natDegree ≤ m →
    c ^ 2 * 2 ^ m ≠ 49 →
    (∀ x : ℝ, x ≠ 0 → 7 * P.eval x = c * x ^ m * P.eval (1 - 2 / x)) → P = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm c P hdeg hc hrel
    exact lam_base P (by omega) (root_lam hdeg hc hrel)
  | succ k IH =>
    intro m hm c P hdeg hc hrel
    have hroot := root_lam hdeg hc hrel
    rcases le_or_gt m 1 with hm1 | hm2
    · exact lam_base P (le_trans hdeg hm1) hroot
    · have hm2' : 2 ≤ m := by omega
      have hgmonic : ((X : ℝ[X]) ^ 2 - X + C 2).Monic := by monicity!
      have hgnat : ((X : ℝ[X]) ^ 2 - X + C 2).natDegree = 2 := by compute_degree!
      have hgdeg : ((X : ℝ[X]) ^ 2 - X + C 2).degree = 2 := by compute_degree!
      have hgaeval : Polynomial.aeval lam ((X : ℝ[X]) ^ 2 - X + C 2) = 0 := by
        simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          Complex.coe_algebraMap, Complex.ofReal_ofNat]
        linear_combination -lam_sq
      have hdvd : ((X : ℝ[X]) ^ 2 - X + C 2) ∣ P := by
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hgmonic]
        refine lam_base _ ?_ ?_
        · have h := Polynomial.degree_modByMonic_lt P hgmonic
          rw [hgdeg] at h
          rcases eq_or_ne (P %ₘ ((X : ℝ[X]) ^ 2 - X + C 2)) 0 with h0 | h0
          · simp [h0]
          · have h2 : (P %ₘ ((X : ℝ[X]) ^ 2 - X + C 2)).natDegree < 2 := by
              rw [Polynomial.natDegree_lt_iff_degree_lt h0]
              exact_mod_cast h
            omega
        · have hadd := Polynomial.modByMonic_add_div P ((X : ℝ[X]) ^ 2 - X + C 2)
          calc Polynomial.aeval lam (P %ₘ ((X : ℝ[X]) ^ 2 - X + C 2))
              = Polynomial.aeval lam (P %ₘ ((X : ℝ[X]) ^ 2 - X + C 2))
                + Polynomial.aeval lam ((X : ℝ[X]) ^ 2 - X + C 2)
                  * Polynomial.aeval lam (P /ₘ ((X : ℝ[X]) ^ 2 - X + C 2)) := by
                rw [hgaeval]; ring
            _ = Polynomial.aeval lam P := by rw [← map_mul, ← map_add, hadd]
            _ = 0 := hroot
      obtain ⟨Q, hQ⟩ := hdvd
      have hQdeg : Q.natDegree ≤ m - 2 := by
        rcases eq_or_ne Q 0 with rfl | hQ0
        · simp
        · have h1 : P.natDegree = 2 + Q.natDegree := by
            rw [hQ, hgmonic.natDegree_mul' hQ0, hgnat]
          omega
      have hQrel : ∀ x : ℝ, x ≠ 0 →
          7 * Q.eval x = (2 * c) * x ^ (m - 2) * Q.eval (1 - 2 / x) := by
        intro x hx
        have hxy : x * (1 - 2 / x) = x - 2 := by
          linear_combination (-2 : ℝ) * mul_inv_cancel₀ hx
        have hupos : (0:ℝ) < x ^ 2 - x + 2 := by nlinarith [sq_nonneg (2 * x - 1)]
        have h1 := hrel x hx
        rw [hQ] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h1
        have hxm : x ^ m = x ^ (m - 2) * x ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hm2']
        rw [hxm] at h1
        have hne : (x ^ 2 - x + 2) * x ^ 2 ≠ 0 :=
          mul_ne_zero (ne_of_gt hupos) (pow_ne_zero _ hx)
        refine mul_left_cancel₀ hne ?_
        linear_combination (x ^ 2) * h1 +
          (c * x ^ (m - 2) * x ^ 2 * Q.eval (1 - 2 / x) * (x * (1 - 2 / x) - 2)) * hxy
      have hpow : (2:ℝ) ^ (m - 2) * 4 = 2 ^ m := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hm2']
      have hc' : (2 * c) ^ 2 * 2 ^ (m - 2) ≠ 49 := by
        intro hcon
        apply hc
        rw [← hpow]
        linear_combination hcon
      have hQ0 : Q = 0 := IH (m - 2) (by omega) (2 * c) Q hQdeg hc' hQrel
      rw [hQ, hQ0, mul_zero]

/-! ### Finite-dimensional linear algebra -/

lemma mem_degreeLT_succ {m : ℕ} {P : ℝ[X]} (h : P.natDegree ≤ m) :
    P ∈ Polynomial.degreeLT ℝ (m + 1) := by
  rw [Polynomial.mem_degreeLT]
  refine lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.mp h) ?_
  exact_mod_cast Nat.lt_succ_self m

lemma natDegree_le_of_mem_degreeLT {m : ℕ} {P : ℝ[X]}
    (h : P ∈ Polynomial.degreeLT ℝ (m + 1)) : P.natDegree ≤ m := by
  rw [Polynomial.mem_degreeLT] at h
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have h2 : P.natDegree < m + 1 := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hP]
      exact_mod_cast h
    omega

/-- `L n P = 7 * P - xⁿ * P (1 - 2/x)`. -/
def L (n : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] := (7 : ℝ) • LinearMap.id - T n

lemma L_apply (n : ℕ) (P : ℝ[X]) : L n P = (7 : ℝ) • P - T n P := by
  simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]

lemma L_mem (n : ℕ) :
    ∀ P ∈ Polynomial.degreeLT ℝ (n + 1), L n P ∈ Polynomial.degreeLT ℝ (n + 1) := by
  intro P hP
  rw [L_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (mem_degreeLT_succ (T_natDegree_le n P))

/-- `L n`, restricted to the polynomials of degree `< n + 1`. -/
def Lr (n : ℕ) :
    (Polynomial.degreeLT ℝ (n + 1)) →ₗ[ℝ] (Polynomial.degreeLT ℝ (n + 1)) :=
  LinearMap.restrict (L n) (L_mem n)

lemma Lr_val (n : ℕ) (P : Polynomial.degreeLT ℝ (n + 1)) :
    (Lr n P).val = L n P.val := rfl

end

end SevenEq

open SevenEq in
theorem exists_poly_pos_int_n_pow_equation (n : ℕ) (hn : 0 < n) :
    ∃ P : ℝ[X], P ≠ 0 ∧ ∀ x : ℝ, x ≠ 0 → 7 * eval x P =
      x ^ n * eval (1 - 2 / x) P + 3 := by
  haveI : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (n + 1)) :=
    LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℝ (n + 1)).symm
  have h49 : (1:ℝ) ^ 2 * 2 ^ n ≠ 49 := by
    intro hcon
    rw [one_pow, one_mul] at hcon
    have h4 : (2:ℕ) ^ n = 49 := by exact_mod_cast hcon
    have h5 : (2:ℕ) ∣ 49 := by
      rw [← h4]
      exact dvd_pow_self 2 hn.ne'
    norm_num at h5
  have hinj : Function.Injective (Lr n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP0
    have h1 : L n P.val = 0 := by
      have h := congrArg Subtype.val hP0
      rwa [Lr_val] at h
    rw [L_apply] at h1
    have hdeg : P.val.natDegree ≤ n := natDegree_le_of_mem_degreeLT P.2
    have hrel : ∀ x : ℝ, x ≠ 0 →
        7 * P.val.eval x = 1 * x ^ n * P.val.eval (1 - 2 / x) := by
      intro x hx
      have h2 := congrArg (Polynomial.eval x) h1
      rw [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_zero,
        T_eval hdeg hx] at h2
      simp only [smul_eq_mul] at h2
      linear_combination h2
    exact Subtype.ext (key_aux n n le_rfl 1 P.val hdeg h49 hrel)
  have hsurj : Function.Surjective (Lr n) := LinearMap.injective_iff_surjective.mp hinj
  have h3mem : (C (3:ℝ)) ∈ Polynomial.degreeLT ℝ (n + 1) := mem_degreeLT_succ (by simp)
  obtain ⟨P, hP⟩ := hsurj ⟨C 3, h3mem⟩
  have hval : L n P.val = C 3 := by
    have h := congrArg Subtype.val hP
    rwa [Lr_val] at h
  rw [L_apply] at hval
  have hdeg : P.val.natDegree ≤ n := natDegree_le_of_mem_degreeLT P.2
  refine ⟨P.val, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero, smul_zero, sub_zero] at hval
    have h4 := congrArg (Polynomial.eval (0:ℝ)) hval
    simp at h4
  · intro x hx
    have h2 := congrArg (Polynomial.eval x) hval
    rw [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_C, T_eval hdeg hx] at h2
    simp only [smul_eq_mul] at h2
    linear_combination h2
```
