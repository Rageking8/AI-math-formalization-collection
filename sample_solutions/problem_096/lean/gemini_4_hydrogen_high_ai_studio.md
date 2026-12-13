# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `13 December 2026`\
Line count: `416`\
Turn count: `4`

## Solution

```lean4
import Mathlib

open Polynomial

private lemma coeff_mul_eq_zero {R : Type} [Semiring R] {p q : R[X]} {d₁ d₂ : ℕ}
    (hp : ∀ i, d₁ < i → p.coeff i = 0) (hq : ∀ i, d₂ < i → q.coeff i = 0)
    (j : ℕ) (hj : d₁ + d₂ < j) : (p * q).coeff j = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rcases Nat.lt_or_ge d₁ x.1 with h1 | h1
  · simp [hp x.1 h1]
  · have h2 : d₂ < x.2 := by omega
    simp [hq x.2 h2]

private lemma coeff_pow_eq_zero {R : Type} [Semiring R] {p : R[X]} {d : ℕ}
    (hp : ∀ i, d < i → p.coeff i = 0) :
    ∀ k j, k * d < j → (p ^ k).coeff j = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [zero_mul] at hj
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    intro j hj
    rw [pow_succ]
    refine coeff_mul_eq_zero ih hp j ?_
    simpa [Nat.succ_mul] using hj

private lemma coeff_term_eq_zero {R : Type} [Ring R] (n : ℕ) (a : R)
    (k : Fin (n + 1)) (j : ℕ) (hj : n < j) :
    (C a * (X - C 2) ^ (k : ℕ) * X ^ (n - (k : ℕ))).coeff j = 0 := by
  have hC : ∀ i, 0 < i → (C a).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_C]
    split_ifs <;> first | rfl | omega
  have hX2 : ∀ i, 1 < i → ((X - C (2 : R))).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp
  have hX2k : ∀ i, (k : ℕ) < i → ((X - C (2 : R)) ^ (k : ℕ)).coeff i = 0 := by
    intro i hi
    exact coeff_pow_eq_zero hX2 (k : ℕ) i (by simpa using hi)
  have hCk : ∀ i, (k : ℕ) < i → (C a * (X - C (2 : R)) ^ (k : ℕ)).coeff i = 0 := by
    intro i hi
    exact coeff_mul_eq_zero hC hX2k i (by simpa using hi)
  have hXnk : ∀ i, n - (k : ℕ) < i → (X ^ (n - (k : ℕ)) : R[X]).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> first | rfl | omega
  refine coeff_mul_eq_zero hCk hXnk j ?_
  have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  omega

private lemma zmod7_linear_indep (n : ℕ) (b : Fin (n + 1) → ZMod 7)
    (hsum : ∑ k : Fin (n + 1), C (b k) * (X - C 2) ^ (k : ℕ) * X ^ (n - (k : ℕ)) = 0) :
    ∀ k : Fin (n + 1), b k = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h_ind : ∀ m : ℕ, m ≤ n + 1 → ∀ k : Fin (n + 1), (k : ℕ) < m → b k = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ k hk
      omega
    | succ m ih =>
      intro hm k hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | hkm_eq
      · exact ih (Nat.le_of_succ_le hm) k hkm
      · have hih := ih (Nat.le_of_succ_le hm)
        have hfactor : (X - C (2 : ZMod 7)) ^ (k : ℕ) *
            ∑ i : Fin (n + 1),
              (if (k : ℕ) ≤ (i : ℕ) then
                C (b i) * (X - C 2) ^ ((i : ℕ) - (k : ℕ)) * X ^ (n - (i : ℕ))
              else 0) = 0 := by
          rw [Finset.mul_sum]
          trans ∑ i : Fin (n + 1), C (b i) * (X - C 2) ^ (i : ℕ) * X ^ (n - (i : ℕ))
          · refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hki
            · have hpow : (X - C (2 : ZMod 7)) ^ (i : ℕ) =
                  (X - C (2 : ZMod 7)) ^ (k : ℕ) * (X - C (2 : ZMod 7)) ^ ((i : ℕ) - (k : ℕ)) := by
                rw [← pow_add, Nat.add_sub_cancel' hki]
              rw [hpow]
              ring
            · have hik : (i : ℕ) < m := by omega
              simp [hih i hik]
          · exact hsum
        have hne : (X - C (2 : ZMod 7)) ^ (k : ℕ) ≠ 0 :=
          pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 2)
        have hsum2 : ∑ i : Fin (n + 1),
            (if (k : ℕ) ≤ (i : ℕ) then
              C (b i) * (X - C 2) ^ ((i : ℕ) - (k : ℕ)) * X ^ (n - (i : ℕ))
            else 0) = 0 :=
          (mul_eq_zero.mp hfactor).resolve_left hne
        have heval_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → (ZMod 7)[X]),
            eval (2 : ZMod 7) (∑ i ∈ s, f i) = ∑ i ∈ s, eval (2 : ZMod 7) (f i) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs => simp [ha, ihs]
        have heval := congr_arg (eval (2 : ZMod 7)) hsum2
        rw [heval_sum, Polynomial.eval_zero] at heval
        have hsingle : ∑ i : Fin (n + 1),
            eval (2 : ZMod 7)
              (if (k : ℕ) ≤ (i : ℕ) then
                C (b i) * (X - C 2) ^ ((i : ℕ) - (k : ℕ)) * X ^ (n - (i : ℕ))
              else 0) =
            b k * (2 : ZMod 7) ^ (n - (k : ℕ)) := by
          rw [Finset.sum_eq_single k]
          · simp [Nat.sub_self]
          · intro i _ hik
            split_ifs with hki
            · have hgt : 0 < (i : ℕ) - (k : ℕ) := by
                have : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h)
                omega
              simp [zero_pow hgt.ne']
            · simp
          · intro hkmem
            exact False.elim (hkmem (Finset.mem_univ k))
        rw [hsingle] at heval
        have h2ne : (2 : ZMod 7) ≠ 0 := by
          intro h
          have hd : (7 : ℤ) ∣ (2 : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd 2 7).mp (by simpa using h)
          norm_num at hd
        have h2pow : (2 : ZMod 7) ^ (n - (k : ℕ)) ≠ 0 := pow_ne_zero _ h2ne
        exact (mul_eq_zero.mp heval).resolve_right h2pow
  intro k
  exact h_ind (n + 1) le_rfl k k.isLt

private noncomputable def T_lin (n : ℕ) : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ) where
  toFun c j := 7 * c j - ∑ k : Fin (n + 1),
    c k * ((X - C (2 : ℚ)) ^ (k : ℕ) * X ^ (n - (k : ℕ))).coeff (j : ℕ)
  map_add' c₁ c₂ := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r c := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring

private lemma int_ker_zero (n : ℕ) : ∀ M : ℕ, ∀ a : Fin (n + 1) → ℤ,
    (∑ k : Fin (n + 1), (a k).natAbs) ≤ M →
    T_lin n (fun k => (a k : ℚ)) = 0 → a = 0 := by
  intro M
  induction M with
  | zero =>
    intro a hS _
    ext k
    have hle : (a k).natAbs ≤ ∑ i : Fin (n + 1), (a i).natAbs :=
      Finset.single_le_sum (fun i _ => Nat.zero_le ((a i).natAbs)) (Finset.mem_univ k)
    have h0 : (a k).natAbs = 0 := by omega
    exact Int.natAbs_eq_zero.mp h0
  | succ M ih =>
    intro a hS ha
    by_cases ha0 : a = 0
    · exact ha0
    · let P_Z : ℤ[X] := ∑ k : Fin (n + 1), C (a k) * X ^ (k : ℕ)
      let Q_Z : ℤ[X] := ∑ k : Fin (n + 1), C (a k) * (X - C 2) ^ (k : ℕ) * X ^ (n - (k : ℕ))
      have hPQ : C (7 : ℤ) * P_Z = Q_Z := by
        ext j
        by_cases hj : j < n + 1
        · let j' : Fin (n + 1) := ⟨j, hj⟩
          have hTj := congr_fun ha j'
          simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hTj
          have hPQ_cast : ((C (7 : ℤ) * P_Z).coeff j : ℚ) = (Q_Z.coeff j : ℚ) := by
            have hP_coeff : P_Z.coeff j = a j' := by
              dsimp [P_Z]
              rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j']
              · rw [Polynomial.coeff_C_mul_X_pow]
                exact if_pos rfl
              · intro k _ hkj
                rw [Polynomial.coeff_C_mul_X_pow]
                exact if_neg (fun h => hkj (Fin.ext h.symm))
              · intro hmem
                exact False.elim (hmem (Finset.mem_univ j'))
            have hQ_coeff : (Q_Z.coeff j : ℚ) = ∑ k : Fin (n + 1),
                (a k : ℚ) * ((X - C (2 : ℚ)) ^ (k : ℕ) * X ^ (n - (k : ℕ))).coeff j := by
              dsimp [Q_Z]
              rw [Polynomial.finsetSum_coeff, Int.cast_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_assoc, Polynomial.coeff_C_mul, Int.cast_mul]
              congr 1
              have hmap : (((X - C (2 : ℤ)) ^ (k : ℕ) * X ^ (n - (k : ℕ))).map
                  (Int.castRingHom ℚ)) = (X - C (2 : ℚ)) ^ (k : ℕ) * X ^ (n - (k : ℕ)) := by
                simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
                  Polynomial.map_X, Polynomial.map_C]
                have h2q : Int.castRingHom ℚ 2 = 2 := by simp
                rw [h2q]
              rw [← hmap, Polynomial.coeff_map]
              rfl
            rw [Polynomial.coeff_C_mul, hP_coeff, Int.cast_mul, Int.cast_ofNat, hQ_coeff]
            linarith
          exact Int.cast_injective hPQ_cast
        · have hP0 : (C (7 : ℤ) * P_Z).coeff j = 0 := by
            rw [Polynomial.coeff_C_mul]
            have hP_coeff0 : P_Z.coeff j = 0 := by
              dsimp [P_Z]
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero fun k _ => ?_
              rw [Polynomial.coeff_C_mul_X_pow]
              exact if_neg (by have := k.isLt; omega)
            rw [hP_coeff0, mul_zero]
          have hQ0 : Q_Z.coeff j = 0 := by
            dsimp [Q_Z]
            rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun k _ => ?_
            exact coeff_term_eq_zero n (a k) k j (by omega)
          rw [hP0, hQ0]
      have hPQ_mod : (C (7 : ℤ) * P_Z).map (Int.castRingHom (ZMod 7)) =
          Q_Z.map (Int.castRingHom (ZMod 7)) :=
        congr_arg (Polynomial.map (Int.castRingHom (ZMod 7))) hPQ
      have hLHS0 : (C (7 : ℤ) * P_Z).map (Int.castRingHom (ZMod 7)) = 0 := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        have h70 : Int.castRingHom (ZMod 7) 7 = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd 7 7).mpr (dvd_refl 7)
        rw [h70, Polynomial.C_0, zero_mul]
      have hRHS_eq : Q_Z.map (Int.castRingHom (ZMod 7)) =
          ∑ k : Fin (n + 1), C ((a k : ZMod 7)) * (X - C 2) ^ (k : ℕ) * X ^ (n - (k : ℕ)) := by
        dsimp [Q_Z]
        rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C]
        have h2z : Int.castRingHom (ZMod 7) 2 = 2 := by simp
        rw [h2z]
        rfl
      have hb0 : ∀ k : Fin (n + 1), (a k : ZMod 7) = 0 :=
        zmod7_linear_indep n (fun k => (a k : ZMod 7)) (by rw [← hRHS_eq, ← hPQ_mod, hLHS0])
      have hdvd : ∀ k : Fin (n + 1), ∃ y : ℤ, a k = 7 * y := fun k =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a k) 7).mp (hb0 k)
      choose b hb using hdvd
      have hb_ker : T_lin n (fun k => (b k : ℚ)) = 0 := by
        have ha_eq : (fun k => (a k : ℚ)) = (7 : ℚ) • (fun k => (b k : ℚ)) := by
          ext k
          simp [hb k]
        rw [ha_eq, map_smul] at ha
        exact (smul_eq_zero.mp ha).resolve_left (by norm_num)
      have hsb_sum : ∑ k : Fin (n + 1), (a k).natAbs = 7 * ∑ k : Fin (n + 1), (b k).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hbk := hb k
        omega
      have hsb_pos : 1 ≤ ∑ k : Fin (n + 1), (b k).natAbs := by
        by_contra hlt
        have h0 : ∑ k : Fin (n + 1), (b k).natAbs = 0 := by omega
        apply ha0
        ext k
        have hle : (b k).natAbs ≤ ∑ i : Fin (n + 1), (b i).natAbs :=
          Finset.single_le_sum (fun i _ => Nat.zero_le ((b i).natAbs)) (Finset.mem_univ k)
        have hbk0 : (b k).natAbs = 0 := by omega
        have hbk_eq0 : b k = 0 := Int.natAbs_eq_zero.mp hbk0
        rw [hb k, hbk_eq0, mul_zero]
        rfl
      have hb_zero : b = 0 := ih b (by omega) hb_ker
      exact False.elim (ha0 (by
        ext k
        simp [hb k, hb_zero]))

private lemma rat_ker_zero (n : ℕ) (c : Fin (n + 1) → ℚ) (hc : T_lin n c = 0) : c = 0 := by
  let D : ℤ := ∏ k : Fin (n + 1), ((c k).den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos fun k _ =>
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Rat.den_nz (c k)))
  have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  let a : Fin (n + 1) → ℤ := fun k => (c k).num * ∏ i ∈ Finset.univ.erase k, ((c i).den : ℤ)
  have ha_cast : (fun k => (a k : ℚ)) = (D : ℚ) • c := by
    ext k
    simp only [a, D, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    have hmul : ((c k).den : ℚ) * ∏ i ∈ Finset.univ.erase k, ((c i).den : ℚ) =
        ∏ i : Fin (n + 1), ((c i).den : ℚ) :=
      Finset.mul_prod_erase Finset.univ (fun i => ((c i).den : ℚ)) (Finset.mem_univ k)
    have hden : ((c k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz (c k))
    have hrat : ((c k).den : ℚ) * c k = (c k).num := by
      nth_rw 2 [← Rat.num_div_den (c k)]
      exact mul_div_cancel₀ _ hden
    calc ((c k).num : ℚ) * ∏ i ∈ Finset.univ.erase k, ((c i).den : ℚ)
        = (((c k).den : ℚ) * c k) * ∏ i ∈ Finset.univ.erase k, ((c i).den : ℚ) := by rw [hrat]
      _ = (((c k).den : ℚ) * ∏ i ∈ Finset.univ.erase k, ((c i).den : ℚ)) * c k := by ring
      _ = (∏ i : Fin (n + 1), ((c i).den : ℚ)) * c k := by rw [hmul]
  have ha_ker : T_lin n (fun k => (a k : ℚ)) = 0 := by
    rw [ha_cast, map_smul, hc, smul_zero]
  have ha_zero : a = 0 := int_ker_zero n (∑ k : Fin (n + 1), (a k).natAbs) a le_rfl ha_ker
  have hDc0 : (D : ℚ) • c = 0 := by
    rw [← ha_cast, ha_zero]
    ext k
    simp
  exact (smul_eq_zero.mp hDc0).resolve_left hD_ne

theorem exists_poly_pos_int_n_pow_equation (n : ℕ) (hn : 0 < n) :
    ∃ P : ℝ[X], P ≠ 0 ∧ ∀ x : ℝ, x ≠ 0 → 7 * eval x P =
      x ^ n * eval (1 - 2 / x) P + 3 := by
  have hT_inj : Function.Injective (T_lin n) := by
    intro c₁ c₂ h
    have hsub : T_lin n (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (rat_ker_zero n (c₁ - c₂) hsub)
  have hT_surj : Function.Surjective (T_lin n) := LinearMap.surjective_of_injective hT_inj
  obtain ⟨c, hc⟩ := hT_surj (fun j => if (j : ℕ) = 0 then 3 else 0)
  let P_Q : ℚ[X] := ∑ k : Fin (n + 1), C (c k) * X ^ (k : ℕ)
  let Q_Q : ℚ[X] := ∑ k : Fin (n + 1), C (c k) * (X - C 2) ^ (k : ℕ) * X ^ (n - (k : ℕ))
  have hPQ_Q : C (7 : ℚ) * P_Q = Q_Q + C (3 : ℚ) := by
    ext j
    by_cases hj : j < n + 1
    · let j' : Fin (n + 1) := ⟨j, hj⟩
      have hTj := congr_fun hc j'
      simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk] at hTj
      have hP_coeff : P_Q.coeff j = c j' := by
        dsimp [P_Q]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j']
        · rw [Polynomial.coeff_C_mul_X_pow]
          exact if_pos rfl
        · intro k _ hkj
          rw [Polynomial.coeff_C_mul_X_pow]
          exact if_neg (fun h => hkj (Fin.ext h.symm))
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j'))
      have hQ_coeff : Q_Q.coeff j = ∑ k : Fin (n + 1),
          c k * ((X - C (2 : ℚ)) ^ (k : ℕ) * X ^ (n - (k : ℕ))).coeff j := by
        dsimp [Q_Q]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hP_coeff, hQ_coeff, Polynomial.coeff_C]
      by_cases hj0 : j = 0
      · have h_if : (if (j' : ℕ) = 0 then (3 : ℚ) else 0) = 3 := if_pos hj0
        rw [h_if] at hTj
        rw [if_pos hj0]
        linarith
      · have h_if : (if (j' : ℕ) = 0 then (3 : ℚ) else 0) = 0 := if_neg hj0
        rw [h_if] at hTj
        rw [if_neg hj0]
        linarith
    · have hP0 : (C (7 : ℚ) * P_Q).coeff j = 0 := by
        rw [Polynomial.coeff_C_mul]
        have hP_coeff0 : P_Q.coeff j = 0 := by
          dsimp [P_Q]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          exact if_neg (by have := k.isLt; omega)
        rw [hP_coeff0, mul_zero]
      have hQ0 : Q_Q.coeff j = 0 := by
        dsimp [Q_Q]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k _ => ?_
        exact coeff_term_eq_zero n (c k) k j (by omega)
      have hC0 : (C (3 : ℚ)).coeff j = 0 := by
        rw [Polynomial.coeff_C]
        split_ifs <;> first | rfl | omega
      rw [Polynomial.coeff_add, hP0, hQ0, hC0, add_zero]
  let P : ℝ[X] := P_Q.map (algebraMap ℚ ℝ)
  have hP_formula : P = ∑ k : Fin (n + 1), C (algebraMap ℚ ℝ (c k)) * X ^ (k : ℕ) := by
    dsimp [P, P_Q]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  have hQ_R : Q_Q.map (algebraMap ℚ ℝ) =
      ∑ k : Fin (n + 1), C (algebraMap ℚ ℝ (c k)) * (X - C 2) ^ (k : ℕ) * X ^ (n - (k : ℕ)) := by
    dsimp [Q_Q]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    have h2 : algebraMap ℚ ℝ 2 = 2 := by rw [eq_ratCast]; norm_num
    rw [h2]
  have hPQ_R : C (7 : ℝ) * P =
      (∑ k : Fin (n + 1), C (algebraMap ℚ ℝ (c k)) * (X - C 2) ^ (k : ℕ) * X ^ (n - (k : ℕ))) +
        C (3 : ℝ) := by
    have hmap := congr_arg (Polynomial.map (algebraMap ℚ ℝ)) hPQ_Q
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_C] at hmap
    have h7 : algebraMap ℚ ℝ 7 = 7 := by rw [eq_ratCast]; norm_num
    have h3 : algebraMap ℚ ℝ 3 = 3 := by rw [eq_ratCast]; norm_num
    rw [h7, h3] at hmap
    rw [← hQ_R]
    exact hmap
  have hP_eq : ∀ x : ℝ, x ≠ 0 → 7 * eval x P = x ^ n * eval (1 - 2 / x) P + 3 := by
    intro x hx
    have heval_sum : ∀ (s : Finset (Fin (n + 1))) (y : ℝ) (f : Fin (n + 1) → ℝ[X]),
        eval y (∑ k ∈ s, f k) = ∑ k ∈ s, eval y (f k) := by
      intro s y f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs => simp [ha, ihs]
    have h1 := congr_arg (eval x) hPQ_R
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_C,
      heval_sum] at h1
    rw [h1]
    congr 1
    rw [hP_formula, heval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have hk_eq : (x - 2) ^ (k : ℕ) * x ^ (n - (k : ℕ)) = x ^ n * (1 - 2 / x) ^ (k : ℕ) := by
      have hdiv : 1 - 2 / x = (x - 2) / x := by
        rw [sub_div, div_self hx]
      have hpow : x ^ n = x ^ (k : ℕ) * x ^ (n - (k : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
      rw [hdiv, div_pow, hpow]
      calc (x - 2) ^ (k : ℕ) * x ^ (n - (k : ℕ))
          = (x ^ (k : ℕ) * ((x - 2) ^ (k : ℕ) / x ^ (k : ℕ))) * x ^ (n - (k : ℕ)) := by
            rw [mul_div_cancel₀ _ (pow_ne_zero _ hx)]
        _ = (x ^ (k : ℕ) * x ^ (n - (k : ℕ))) * ((x - 2) ^ (k : ℕ) / x ^ (k : ℕ)) := by ring
    rw [mul_assoc, hk_eq]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := hP_eq 1 one_ne_zero
    rw [h0] at h1
    simp only [Polynomial.eval_zero, mul_zero, zero_add] at h1
    norm_num at h1
  exact ⟨P, hP_ne, hP_eq⟩
```
