# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `14 December 2026`\
Line count: `346`\
Turn count: `2`

## Solution

```lean4
import Mathlib

theorem cos_eq_solutions_count :
    Set.ncard { x : ℝ | Real.cos (100 * Real.pi * x ^ 2) = 2.01 * x ^ 2 - 1 } = 198 := by
  let F : ℝ → ℝ := fun z => Real.cos (Real.pi * z) - (0.0201 * z - 1)
  have hF_cont : Continuous F :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
      ((continuous_const.mul continuous_id).sub continuous_const)

  have h_ge_99 : ∀ z : ℝ, 99 ≤ z → F z ≠ 0 := by
    intro z hz
    rcases lt_or_ge z 99.5 with hz1 | hz1
    · have hcos : Real.cos (Real.pi * z) = -Real.cos (Real.pi * (z - 99)) := by
        have harg : Real.pi * z = Real.pi * (z - 99) + ↑(99 : ℕ) * Real.pi := by
          push_cast; ring
        rw [harg, Real.cos_add_nat_mul_pi]
        norm_num
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi * (z - 99)) := by
        apply Real.cos_nonneg_of_mem_Icc
        exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      exact ne_of_lt (by dsimp [F]; linarith)
    · rcases le_or_gt z 99.505 with hz2 | hz2
      · have hcos : Real.cos (Real.pi * z) = Real.sin (Real.pi * (z - 99.5)) := by
          have harg : Real.pi * z = (Real.pi * (z - 99.5) + Real.pi / 2) + ↑(99 : ℕ) * Real.pi := by
            push_cast; ring
          rw [harg, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
          norm_num
        have hsin_le : Real.sin (Real.pi * (z - 99.5)) ≤ Real.pi * (z - 99.5) :=
          Real.sin_le (mul_nonneg Real.pi_pos.le (by linarith))
        have hpi_le : Real.pi * (z - 99.5) ≤ 0.02 := by
          nlinarith [Real.pi_lt_four]
        exact ne_of_lt (by dsimp [F]; linarith)
      · have hcos : Real.cos (Real.pi * z) ≤ 1 := Real.cos_le_one _
        exact ne_of_lt (by dsimp [F]; linarith)

  have h_nat_ne : ∀ n : ℕ, F (n : ℝ) ≠ 0 := by
    intro n
    by_cases hn : 99 ≤ n
    · exact h_ge_99 n (by exact_mod_cast hn)
    · have hcos : Real.cos (Real.pi * (n : ℝ)) = (-1) ^ n := by
        rw [mul_comm, Real.cos_nat_mul_pi]
      rcases Nat.even_or_odd n with he | ho
      · have h1 : (-1 : ℝ) ^ n = 1 := he.neg_one_pow
        have hn98 : (n : ℝ) ≤ 98 := by exact_mod_cast (by omega : n ≤ 98)
        exact ne_of_gt (by dsimp [F]; linarith)
      · have h1 : (-1 : ℝ) ^ n = -1 := ho.neg_one_pow
        have hn1 : (1 : ℝ) ≤ n := by
          exact_mod_cast (by obtain ⟨k, rfl⟩ := ho; omega : 1 ≤ n)
        exact ne_of_lt (by dsimp [F]; linarith)

  have h_in_interval :
      ∀ z : ℝ, 0 ≤ z → F z = 0 → ∃ n : ℕ, n < 99 ∧ z ∈ Set.Ioo (n : ℝ) (n + 1) := by
    intro z hz0 hzF
    have hz99 : z < 99 := by
      by_contra h
      push_neg at h
      exact h_ge_99 z h hzF
    refine ⟨Nat.floor z, (Nat.floor_lt hz0).mpr hz99, ?_, Nat.lt_floor_add_one z⟩
    refine lt_of_le_of_ne (Nat.floor_le hz0) ?_
    intro h
    rw [← h] at hzF
    exact h_nat_ne (Nat.floor z) hzF

  have h_unique : ∀ n : ℕ, n < 99 → ∃! z : ℝ, z ∈ Set.Ioo (n : ℝ) (n + 1) ∧ F z = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · have hF_anti : StrictAntiOn F (Set.Icc (n : ℝ) (n + 1)) := by
        intro x hx y hy hxy
        have hcos_x : Real.cos (Real.pi * x) = Real.cos (Real.pi * (x - n)) := by
          have harg : Real.pi * x = Real.pi * (x - n) + ↑n * Real.pi := by ring
          rw [harg, Real.cos_add_nat_mul_pi, hn_even.neg_one_pow, one_mul]
        have hcos_y : Real.cos (Real.pi * y) = Real.cos (Real.pi * (y - n)) := by
          have harg : Real.pi * y = Real.pi * (y - n) + ↑n * Real.pi := by ring
          rw [harg, Real.cos_add_nat_mul_pi, hn_even.neg_one_pow, one_mul]
        have hcos_lt : Real.cos (Real.pi * y) < Real.cos (Real.pi * x) := by
          rw [hcos_x, hcos_y]
          apply Real.strictAntiOn_cos
          · exact ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
          · exact ⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos, hy.2]⟩
          · exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
        dsimp [F]
        linarith
      have hFn : 0 < F (n : ℝ) := by
        have hcos : Real.cos (Real.pi * (n : ℝ)) = 1 := by
          rw [mul_comm, Real.cos_nat_mul_pi, hn_even.neg_one_pow]
        have hn98 : (n : ℝ) ≤ 98 := by exact_mod_cast (by omega : n ≤ 98)
        dsimp [F]
        linarith
      have hFn1 : F ((n : ℝ) + 1) < 0 := by
        have hcos : Real.cos (Real.pi * ((n : ℝ) + 1)) = -1 := by
          have harg : Real.pi * ((n : ℝ) + 1) = ↑(n + 1) * Real.pi := by push_cast; ring
          rw [harg, Real.cos_nat_mul_pi, pow_succ, hn_even.neg_one_pow]
          norm_num
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        dsimp [F]
        linarith
      have h_ivt := intermediate_value_Icc' (by linarith : (n : ℝ) ≤ n + 1) hF_cont.continuousOn
      obtain ⟨z, hz_icc, hz_eq⟩ := h_ivt ⟨hFn1.le, hFn.le⟩
      have hz_ioo : z ∈ Set.Ioo (n : ℝ) (n + 1) := by
        refine ⟨lt_of_le_of_ne hz_icc.1 ?_, lt_of_le_of_ne hz_icc.2 ?_⟩
        · intro h; rw [← h] at hz_eq; linarith
        · intro h; rw [h] at hz_eq; linarith
      refine ⟨z, ⟨hz_ioo, hz_eq⟩, ?_⟩
      intro y ⟨hy_ioo, hy_eq⟩
      rcases lt_trichotomy y z with hlt | rfl | hgt
      · have := hF_anti ⟨hy_ioo.1.le, hy_ioo.2.le⟩ ⟨hz_ioo.1.le, hz_ioo.2.le⟩ hlt
        linarith
      · rfl
      · have := hF_anti ⟨hz_ioo.1.le, hz_ioo.2.le⟩ ⟨hy_ioo.1.le, hy_ioo.2.le⟩ hgt
        linarith
    · have hn_le98 : n + 1 ≤ 98 := by obtain ⟨k, rfl⟩ := hn_odd; omega
      have hn_pos : (0 : ℝ) < n := by
        exact_mod_cast (by obtain ⟨k, rfl⟩ := hn_odd; omega : 0 < n)
      let g : ℝ → ℝ := fun t => -Real.cos (Real.pi * t) - (0.0201 * ((n : ℝ) + t) - 1)
      have hg_eq : ∀ t : ℝ, F ((n : ℝ) + t) = g t := by
        intro t
        have harg : Real.pi * ((n : ℝ) + t) = Real.pi * t + ↑n * Real.pi := by ring
        dsimp [F, g]
        rw [harg, Real.cos_add_nat_mul_pi, hn_odd.neg_one_pow]
        ring
      have hg_cont : Continuous g :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.sub
          ((continuous_const.mul (continuous_const.add continuous_id)).sub continuous_const)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.pi * Real.sin (Real.pi * t) - 0.0201) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => Real.pi * s) (Real.pi * 1) t :=
          (hasDerivAt_id t).const_mul Real.pi
        have h2 : HasDerivAt (fun s : ℝ => -Real.cos (Real.pi * s))
            (-(-Real.sin (Real.pi * t) * (Real.pi * 1))) t :=
          ((Real.hasDerivAt_cos (Real.pi * t)).comp t h1).neg
        have h3 : HasDerivAt (fun s : ℝ => 0.0201 * ((n : ℝ) + s) - 1) (0.0201 * 1) t :=
          (((hasDerivAt_id t).const_add (n : ℝ)).const_mul 0.0201).sub_const 1
        convert h2.sub h3 using 1
        ring
      have h_ratio_pos : 0 < 0.0201 / Real.pi := div_pos (by norm_num) Real.pi_pos
      have h_ratio_lt : 0.0201 / Real.pi < 1 := by
        have hmul : (0.0201 / Real.pi) * Real.pi = 0.0201 := div_mul_cancel₀ _ Real.pi_pos.ne'
        by_contra h
        push_neg at h
        nlinarith [Real.pi_gt_three]
      let t₁ : ℝ := Real.arcsin (0.0201 / Real.pi) / Real.pi
      let t₂ : ℝ := 1 - t₁
      have ht₁_pos : 0 < t₁ := div_pos (Real.arcsin_pos.mpr h_ratio_pos) Real.pi_pos
      have ht₁_lt : t₁ < 1 / 2 := by
        have h1 : Real.arcsin (0.0201 / Real.pi) < Real.pi / 2 :=
          Real.arcsin_lt_pi_div_two.mpr h_ratio_lt
        have h2 : t₁ * Real.pi = Real.arcsin (0.0201 / Real.pi) :=
          div_mul_cancel₀ _ Real.pi_pos.ne'
        by_contra h
        push_neg at h
        nlinarith [Real.pi_pos]
      have ht₁_lt_t₂ : t₁ < t₂ := by dsimp [t₂]; linarith
      have ht₂_lt_one : t₂ < 1 := by dsimp [t₂]; linarith
      have h_sin_t₁ : Real.sin (Real.pi * t₁) = 0.0201 / Real.pi := by
        have hmul : Real.pi * t₁ = Real.arcsin (0.0201 / Real.pi) :=
          mul_div_cancel₀ _ Real.pi_pos.ne'
        rw [hmul, Real.sin_arcsin' ⟨by linarith, by linarith⟩]
      have hg_anti1 : StrictAntiOn g (Set.Icc 0 t₁) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 t₁) hg_cont.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have hlt : Real.sin (Real.pi * t) < Real.sin (Real.pi * t₁) := by
          apply Real.strictMonoOn_sin
          · exact ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2, ht₁_lt]⟩
          · exact ⟨by nlinarith [Real.pi_pos, ht₁_pos], by nlinarith [Real.pi_pos, ht₁_lt]⟩
          · exact mul_lt_mul_of_pos_left ht.2 Real.pi_pos
        rw [h_sin_t₁] at hlt
        have hlt2 := mul_lt_mul_of_pos_left hlt Real.pi_pos
        rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at hlt2
        linarith
      have hg_anti2 : StrictAntiOn g (Set.Icc t₂ 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc t₂ 1) hg_cont.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have hlt : Real.sin (Real.pi * t) < Real.sin (Real.pi * t₁) := by
          rw [← Real.sin_pi_sub (Real.pi * t), show Real.pi - Real.pi * t = Real.pi * (1 - t) by ring]
          apply Real.strictMonoOn_sin
          · exact ⟨by nlinarith [Real.pi_pos, ht.2], by nlinarith [Real.pi_pos, ht.1, ht₁_lt]⟩
          · exact ⟨by nlinarith [Real.pi_pos, ht₁_pos], by nlinarith [Real.pi_pos, ht₁_lt]⟩
          · exact mul_lt_mul_of_pos_left (by dsimp [t₂] at ht; linarith [ht.1]) Real.pi_pos
        rw [h_sin_t₁] at hlt
        have hlt2 := mul_lt_mul_of_pos_left hlt Real.pi_pos
        rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at hlt2
        linarith
      have hg_mono : StrictMonoOn g (Set.Icc t₁ t₂) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂) hg_cont.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have hgt : Real.sin (Real.pi * t₁) < Real.sin (Real.pi * t) := by
          rcases le_or_gt t (1 / 2) with ht_half | ht_half
          · apply Real.strictMonoOn_sin
            · exact ⟨by nlinarith [Real.pi_pos, ht₁_pos], by nlinarith [Real.pi_pos, ht₁_lt]⟩
            · exact ⟨by nlinarith [Real.pi_pos, ht.1, ht₁_pos], by nlinarith [Real.pi_pos, ht_half]⟩
            · exact mul_lt_mul_of_pos_left ht.1 Real.pi_pos
          · rw [← Real.sin_pi_sub (Real.pi * t), show Real.pi - Real.pi * t = Real.pi * (1 - t) by ring]
            apply Real.strictMonoOn_sin
            · exact ⟨by nlinarith [Real.pi_pos, ht₁_pos], by nlinarith [Real.pi_pos, ht₁_lt]⟩
            · exact ⟨by nlinarith [Real.pi_pos, ht.2, ht₂_lt_one], by nlinarith [Real.pi_pos, ht_half]⟩
            · exact mul_lt_mul_of_pos_left (by dsimp [t₂] at ht; linarith [ht.2]) Real.pi_pos
        rw [h_sin_t₁] at hgt
        have hgt2 := mul_lt_mul_of_pos_left hgt Real.pi_pos
        rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at hgt2
        linarith
      have hg0 : g 0 < 0 := by
        dsimp [g]
        rw [mul_zero, Real.cos_zero]
        linarith
      have hg_neg1 : ∀ t ∈ Set.Icc 0 t₁, g t < 0 := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | h0t
        · exact hg0
        · exact (hg_anti1 ⟨le_rfl, ht₁_pos.le⟩ ht h0t).trans hg0
      have hg1 : 0 < g 1 := by
        dsimp [g]
        rw [mul_one, Real.cos_pi]
        have hn1_le : (n : ℝ) + 1 ≤ 98 := by exact_mod_cast hn_le98
        linarith
      have hg_pos2 : ∀ t ∈ Set.Icc t₂ 1, 0 < g t := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact hg1
        · exact hg1.trans (hg_anti2 ht ⟨ht₂_lt_one.le, le_rfl⟩ ht1)
      have h_ivt := intermediate_value_Icc ht₁_lt_t₂.le hg_cont.continuousOn
      obtain ⟨t, ht_icc, ht_eq⟩ := h_ivt
        ⟨(hg_neg1 t₁ ⟨ht₁_pos.le, le_rfl⟩).le, (hg_pos2 t₂ ⟨le_rfl, ht₂_lt_one.le⟩).le⟩
      have ht_ioo : t ∈ Set.Ioo 0 1 :=
        ⟨lt_of_lt_of_le ht₁_pos ht_icc.1, lt_of_le_of_lt ht_icc.2 ht₂_lt_one⟩
      refine ⟨(n : ℝ) + t, ⟨⟨by linarith [ht_ioo.1], by linarith [ht_ioo.2]⟩, by rw [hg_eq, ht_eq]⟩, ?_⟩
      intro y ⟨hy_ioo, hy_eq⟩
      let s : ℝ := y - n
      have hs_ioo : s ∈ Set.Ioo 0 1 := ⟨by dsimp [s]; linarith [hy_ioo.1], by dsimp [s]; linarith [hy_ioo.2]⟩
      have hs_eq : g s = 0 := by
        rw [← hg_eq]
        convert hy_eq using 2
        dsimp [s]; ring
      have hs1 : t₁ < s := by
        by_contra h
        push_neg at h
        exact (hg_neg1 s ⟨hs_ioo.1.le, h⟩).ne hs_eq
      have hs2 : s < t₂ := by
        by_contra h
        push_neg at h
        exact (hg_pos2 s ⟨h, hs_ioo.2.le⟩).ne' hs_eq
      have hs_eq_t : s = t := by
        rcases lt_trichotomy s t with hlt | rfl | hgt
        · have := hg_mono ⟨hs1.le, hs2.le⟩ ht_icc hlt
          linarith
        · rfl
        · have := hg_mono ht_icc ⟨hs1.le, hs2.le⟩ hgt
          linarith
      dsimp [s] at hs_eq_t
      linarith

  let z : ℕ → ℝ := fun n => if h : n < 99 then (h_unique n h).exists.choose else 0
  have hz_mem : ∀ {n : ℕ}, n < 99 → z n ∈ Set.Ioo (n : ℝ) (n + 1) := by
    intro n hn
    dsimp [z]
    rw [dif_pos hn]
    exact ((h_unique n hn).exists.choose_spec).1
  have hz_root : ∀ {n : ℕ}, n < 99 → F (z n) = 0 := by
    intro n hn
    dsimp [z]
    rw [dif_pos hn]
    exact ((h_unique n hn).exists.choose_spec).2
  have hz_pos : ∀ {n : ℕ}, n < 99 → 0 < z n := fun {n} hn =>
    lt_of_le_of_lt (Nat.cast_nonneg n) (hz_mem hn).1

  let f : (i : ℕ) → i < 198 → ℝ := fun i _ =>
    if i < 99 then Real.sqrt (z i / 100) else -Real.sqrt (z (i - 99) / 100)

  have h_sqrt_eq : ∀ {a b : ℕ}, a < 99 → b < 99 →
      Real.sqrt (z a / 100) = Real.sqrt (z b / 100) → a = b := by
    intro a b ha hb heq
    have hsq : Real.sqrt (z a / 100) ^ 2 = Real.sqrt (z b / 100) ^ 2 := by rw [heq]
    rw [Real.sq_sqrt (by linarith [hz_pos ha]), Real.sq_sqrt (by linarith [hz_pos hb])] at hsq
    have hzab : z a = z b := by linarith
    have hab1 : (a : ℝ) < (b : ℝ) + 1 := by
      linarith [(hz_mem ha).1, (hz_mem hb).2]
    have hba1 : (b : ℝ) < (a : ℝ) + 1 := by
      linarith [(hz_mem hb).1, (hz_mem ha).2]
    have hab_nat : a < b + 1 := by exact_mod_cast hab1
    have hba_nat : b < a + 1 := by exact_mod_cast hba1
    omega

  apply Set.ncard_eq_of_bijective f
  · intro x hx
    change Real.cos (100 * Real.pi * x ^ 2) = 2.01 * x ^ 2 - 1 at hx
    have hFx : F (100 * x ^ 2) = 0 := by
      dsimp [F]
      rw [show Real.pi * (100 * x ^ 2) = 100 * Real.pi * x ^ 2 by ring,
          show 0.0201 * (100 * x ^ 2) - 1 = 2.01 * x ^ 2 - 1 by ring]
      linarith
    obtain ⟨n, hn, hn_mem⟩ := h_in_interval (100 * x ^ 2) (by positivity) hFx
    have h_eq : 100 * x ^ 2 = z n :=
      (h_unique n hn).unique ⟨hn_mem, hFx⟩ ⟨hz_mem hn, hz_root hn⟩
    rcases le_or_gt 0 x with hx0 | hx0
    · refine ⟨n, by omega, ?_⟩
      dsimp [f]
      rw [if_pos hn, show z n / 100 = x ^ 2 by linarith, Real.sqrt_sq hx0]
    · refine ⟨n + 99, by omega, ?_⟩
      dsimp [f]
      rw [show n + 99 - 99 = n by omega,
          show z n / 100 = (-x) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      ring
  · intro i hi
    change Real.cos (100 * Real.pi * f i hi ^ 2) = 2.01 * f i hi ^ 2 - 1
    by_cases hi99 : i < 99
    · have hsq : f i hi ^ 2 = z i / 100 := by
        dsimp [f]
        rw [if_pos hi99, Real.sq_sqrt (by linarith [hz_pos hi99])]
      have hroot := hz_root hi99
      dsimp [F] at hroot
      rw [hsq, show 100 * Real.pi * (z i / 100) = Real.pi * z i by ring,
          show 2.01 * (z i / 100) - 1 = 0.0201 * z i - 1 by ring]
      linarith
    · have hi_sub : i - 99 < 99 := by omega
      have hsq : f i hi ^ 2 = z (i - 99) / 100 := by
        dsimp [f]
        rw [if_neg hi99, neg_sq, Real.sq_sqrt (by linarith [hz_pos hi_sub])]
      have hroot := hz_root hi_sub
      dsimp [F] at hroot
      rw [hsq, show 100 * Real.pi * (z (i - 99) / 100) = Real.pi * z (i - 99) by ring,
          show 2.01 * (z (i - 99) / 100) - 1 = 0.0201 * z (i - 99) - 1 by ring]
      linarith
  · intro i j hi hj heq
    dsimp [f] at heq
    by_cases hi99 : i < 99 <;> by_cases hj99 : j < 99
    · rw [if_pos hi99, if_pos hj99] at heq
      exact h_sqrt_eq hi99 hj99 heq
    · rw [if_pos hi99, if_neg hj99] at heq
      have hpos : 0 < Real.sqrt (z i / 100) := Real.sqrt_pos.mpr (by linarith [hz_pos hi99])
      have hneg : -Real.sqrt (z (j - 99) / 100) < 0 :=
        neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith [hz_pos (show j - 99 < 99 by omega)]))
      linarith
    · rw [if_neg hi99, if_pos hj99] at heq
      have hneg : -Real.sqrt (z (i - 99) / 100) < 0 :=
        neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith [hz_pos (show i - 99 < 99 by omega)]))
      have hpos : 0 < Real.sqrt (z j / 100) := Real.sqrt_pos.mpr (by linarith [hz_pos hj99])
      linarith
    · rw [if_neg hi99, if_neg hj99] at heq
      have heq' : Real.sqrt (z (i - 99) / 100) = Real.sqrt (z (j - 99) / 100) := by linarith
      have hsub := h_sqrt_eq (show i - 99 < 99 by omega) (show j - 99 < 99 by omega) heq'
      omega
```
