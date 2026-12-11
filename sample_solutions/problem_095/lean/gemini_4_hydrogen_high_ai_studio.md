# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `11 December 2026`\
Line count: `268`\
Turn count: `3`

## Solution

```lean4
import Mathlib

def tetrate (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a ^ (tetrate a n)

private lemma exists_nat_cube_root
    (g : ℕ → ℕ)
    (hg_mono : StrictMono g)
    (hg_gt : ∀ n, n < g n)
    (hg_gap : ∀ n, 0 < n → g n + 1 < g (n + 1)) :
    ∃ f : ℕ → ℕ, ∀ n, f^[3] n = g n := by
  let R : Set ℕ := {r | r ∉ Set.range g}
  have hR_inf : R.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro m
    refine ⟨g (m + 1) + 1, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      rcases le_or_gt x (m + 1) with hle | hlt
      · have h1 := hg_mono.monotone hle
        omega
      · have h1 := hg_gap (m + 1) (Nat.succ_pos m)
        have h2 := hg_mono.monotone (by omega : m + 1 + 1 ≤ x)
        omega
    · have h1 := hg_gt (m + 1)
      omega
  haveI : Infinite ↑R := Set.infinite_coe_iff.mpr hR_inf
  let e1 : Fin 3 × ℕ ≃ ℕ :=
    { toFun := fun (i, m) => 3 * m + i.val
      invFun := fun n => (⟨n % 3, Nat.mod_lt n (by decide)⟩, n / 3)
      left_inv := fun ⟨⟨i, hi⟩, m⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
      right_inv := fun n => by dsimp; omega }
  let e2 : ℕ ≃ ↑R := (Nat.Subtype.orderIsoOfNat R).toEquiv
  let toNat : ↑R × ℕ → ℕ := fun p => g^[p.2] p.1.1
  have hbij : Function.Bijective toNat := by
    constructor
    · rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h
      dsimp [toNat] at h
      have hk : k₁ = k₂ ∧ r₁ = r₂ := by
        induction k₁ generalizing k₂ with
        | zero =>
          cases k₂ with
          | zero =>
            simp only [Function.iterate_zero, id_eq] at h
            exact ⟨rfl, Subtype.ext h⟩
          | succ k₂' =>
            simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at h
            exact absurd ⟨_, h.symm⟩ r₁.2
        | succ k₁' ih =>
          cases k₂ with
          | zero =>
            simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at h
            exact absurd ⟨_, h⟩ r₂.2
          | succ k₂' =>
            simp only [Function.iterate_succ_apply'] at h
            obtain ⟨hk', hr'⟩ := ih k₂' (hg_mono.injective h)
            exact ⟨congrArg Nat.succ hk', hr'⟩
      exact Prod.ext hk.2 hk.1
    · intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n ∈ Set.range g
        · rcases hn with ⟨m, hm⟩
          have hmn : m < n := hm ▸ hg_gt m
          obtain ⟨⟨r, k⟩, hrk⟩ := ih m hmn
          dsimp [toNat] at hrk
          refine ⟨⟨r, k + 1⟩, ?_⟩
          change g^[k + 1] r.1 = n
          rw [Function.iterate_succ_apply', hrk, hm]
        · exact ⟨⟨⟨n, hn⟩, 0⟩, rfl⟩
  let e_prod : ↑R × ℕ ≃ ℕ := Equiv.ofBijective toNat hbij
  let E : (Fin 3 × ℕ) × ℕ ≃ ℕ :=
    ((e1.trans e2).prodCongr (Equiv.refl ℕ)).trans e_prod
  let step : (Fin 3 × ℕ) × ℕ → (Fin 3 × ℕ) × ℕ := fun ((i, m), k) =>
    if i.val = 0 then ((1, m), k)
    else if i.val = 1 then ((2, m), k)
    else ((0, m), k + 1)
  have hstep3 : ∀ i : Fin 3, ∀ m k : ℕ, step (step (step ((i, m), k))) = ((i, m), k + 1) := by
    intro ⟨i, hi⟩ m k
    interval_cases i <;> simp [step] <;> rfl
  have hE_succ : ∀ i : Fin 3, ∀ m k : ℕ, E ((i, m), k + 1) = g (E ((i, m), k)) := by
    intro i m k
    change g^[k + 1] (e2 (e1 (i, m))).1 = g (g^[k] (e2 (e1 (i, m))).1)
    exact Function.iterate_succ_apply' g k _
  let f : ℕ → ℕ := fun n => E (step (E.symm n))
  refine ⟨f, fun n => ?_⟩
  change f (f (f n)) = g n
  obtain ⟨⟨⟨i, m⟩, k⟩, hp⟩ : ∃ p, E.symm n = p := ⟨E.symm n, rfl⟩
  have hn : n = E ((i, m), k) := by rw [← hp, Equiv.apply_symm_apply]
  rw [hn]
  simp only [f, Equiv.symm_apply_apply]
  rw [hstep3, hE_succ]

private lemma exists_int_cube_root
    (g : ℕ → ℕ)
    (hg_mono : StrictMono g)
    (hg_gt : ∀ n, 0 < n → n < g n)
    (hg_gap : ∀ n, 0 < n → g n + 1 < g (n + 1)) :
    ∃ f : ℤ → ℤ, ∀ z : ℤ, f^[3] z = (g z.natAbs : ℤ) := by
  by_cases hg0 : g 0 = 0
  · let g' : ℕ → ℕ := fun n => g (n + 1) - 1
    have hg'_mono : StrictMono g' := strictMono_nat_of_lt_succ fun n => by
      have h1 : 1 ≤ g (n + 1) := by
        have := hg_gt (n + 1) (Nat.succ_pos n)
        omega
      have h2 : g (n + 1) < g (n + 1 + 1) := hg_mono (by omega)
      change g (n + 1) - 1 < g (n.succ + 1) - 1
      have h3 : n.succ + 1 = n + 1 + 1 := by omega
      rw [h3]
      omega
    have hg'_gt : ∀ n, n < g' n := fun n => by
      have h1 := hg_gt (n + 1) (Nat.succ_pos n)
      dsimp [g']
      omega
    have hg'_gap : ∀ n, 0 < n → g' n + 1 < g' (n + 1) := fun n _ => by
      have h1 : 1 ≤ g (n + 1) := by
        have := hg_gt (n + 1) (Nat.succ_pos n)
        omega
      have h2 : g (n + 1) + 1 < g (n + 1 + 1) := hg_gap (n + 1) (Nat.succ_pos n)
      change g (n + 1) - 1 + 1 < g (n + 1 + 1) - 1
      omega
    obtain ⟨f', hf'⟩ := exists_nat_cube_root g' hg'_mono hg'_gt hg'_gap
    let f : ℤ → ℤ := fun z => if z = 0 then 0 else ((f' (z.natAbs - 1) + 1 : ℕ) : ℤ)
    refine ⟨f, fun z => ?_⟩
    change f (f (f z)) = (g z.natAbs : ℤ)
    by_cases hz : z = 0
    · simp [f, hz, hg0]
    · have hz1 : 0 < z.natAbs := Int.natAbs_pos.mpr hz
      have hf_succ : ∀ m : ℕ, f ((m + 1 : ℕ) : ℤ) = ((f' m + 1 : ℕ) : ℤ) := by
        intro m
        have hnat : ((m + 1 : ℕ) : ℤ).natAbs = m + 1 := Int.natAbs_natCast (m + 1)
        have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
        change (if ((m + 1 : ℕ) : ℤ) = 0 then 0 else
          ((f' (((m + 1 : ℕ) : ℤ).natAbs - 1) + 1 : ℕ) : ℤ)) = ((f' m + 1 : ℕ) : ℤ)
        rw [if_neg hne, hnat, Nat.add_sub_cancel]
      have hfz : f z = ((f' (z.natAbs - 1) + 1 : ℕ) : ℤ) := by
        change (if z = 0 then 0 else ((f' (z.natAbs - 1) + 1 : ℕ) : ℤ)) = _
        rw [if_neg hz]
      rw [hfz, hf_succ, hf_succ]
      have h3 : f' (f' (f' (z.natAbs - 1))) = g' (z.natAbs - 1) := hf' (z.natAbs - 1)
      rw [h3]
      have hgt : z.natAbs < g z.natAbs := hg_gt z.natAbs hz1
      have hsub : z.natAbs - 1 + 1 = z.natAbs := Nat.sub_add_cancel hz1
      dsimp [g']
      rw [hsub]
      have hsub_g : g z.natAbs - 1 + 1 = g z.natAbs := Nat.sub_add_cancel (by omega)
      have hcast : ((g z.natAbs - 1 : ℕ) : ℤ) + 1 = ((g z.natAbs - 1 + 1 : ℕ) : ℤ) := by
        push_cast
        rfl
      rw [hcast, hsub_g]
  · have hg_gt_all : ∀ n, n < g n := fun n => by
      cases n with
      | zero => omega
      | succ k => exact hg_gt (k + 1) (Nat.succ_pos k)
    obtain ⟨f', hf'⟩ := exists_nat_cube_root g hg_mono hg_gt_all hg_gap
    let f : ℤ → ℤ := fun z => (f' z.natAbs : ℤ)
    refine ⟨f, fun z => ?_⟩
    change f (f (f z)) = (g z.natAbs : ℤ)
    have h3 : f (f (f z)) = (f' (f' (f' z.natAbs)) : ℤ) := rfl
    rw [h3]
    exact congrArg Nat.cast (hf' z.natAbs)

theorem exists_f_iter_three_eq_tetrate (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c > 4) :
      ∃ f : ℤ → ℤ, ∀ n : ℤ, f^[3] n =
      (tetrate b (n.natAbs + a) : ℤ) + (c : ℤ) - 4 := by
  by_cases hb1 : b = 1
  · subst hb1
    have h1 : ∀ k : ℕ, tetrate 1 k = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [tetrate, ih]
    refine ⟨fun _ => 1 + (c : ℤ) - 4, fun n => ?_⟩
    change (1 + (c : ℤ) - 4) = (tetrate 1 (n.natAbs + a) : ℤ) + (c : ℤ) - 4
    rw [h1]
    simp
  · have hb2 : 2 ≤ b := by omega
    have hlt_pow : ∀ k : ℕ, k < b ^ k := fun k => Nat.lt_pow_self (by omega : 1 < b)
    have ht_mono : StrictMono (tetrate b) :=
      strictMono_nat_of_lt_succ fun k => by
        rw [tetrate]
        exact hlt_pow (tetrate b k)
    have hle4 : ∀ n : ℕ, 4 ≤ tetrate b (n + a) + c := by
      intro n
      have hna : tetrate b a ≤ tetrate b (n + a) := ht_mono.monotone (by omega)
      rcases eq_or_lt_of_le hb2 with rfl | hb3
      · by_cases ha1 : a = 1
        · subst ha1
          have h21 : tetrate 2 1 = 2 := by simp [tetrate]
          omega
        · have h2a : tetrate 2 2 ≤ tetrate 2 a := ht_mono.monotone (by omega)
          have h22 : tetrate 2 2 = 4 := by decide
          omega
      · have hba : tetrate b 1 ≤ tetrate b a := ht_mono.monotone (by omega)
        have hb1_eq : tetrate b 1 = b := by simp [tetrate]
        omega
    have hg1 : 6 ≤ tetrate b (1 + a) + c := by
      rcases eq_or_lt_of_le hb2 with rfl | hb3
      · by_cases ha1 : a = 1
        · subst ha1
          have h22 : tetrate 2 (1 + 1) = 4 := by decide
          omega
        · have h2a : tetrate 2 3 ≤ tetrate 2 (1 + a) := ht_mono.monotone (by omega)
          have h23 : tetrate 2 3 = 16 := by decide
          omega
      · have hb2a : tetrate b 2 ≤ tetrate b (1 + a) := ht_mono.monotone (by omega)
        have hb2_eq : tetrate b 2 = b ^ b := by simp [tetrate]
        have h27 : 27 ≤ b ^ b := by
          have h1 : 3 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : b ^ 3 ≤ b ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        omega
    have hpow_gap : ∀ m : ℕ, 2 ≤ m → m + 1 < b ^ m := by
      intro m hm
      have h2m : m + 1 < 2 ^ m := by
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : 2 ≤ k
          · have ihk := ih hk
            have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
              rw [Nat.pow_succ]; omega
            omega
          · have hk1 : k = 1 := by omega
            subst hk1
            decide
      have h2b : 2 ^ m ≤ b ^ m := Nat.pow_le_pow_left hb2 m
      omega
    let g : ℕ → ℕ := fun n => tetrate b (n + a) + c - 4
    have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n => by
      have h1 := hle4 n
      have h2 := ht_mono (by omega : n + a < n + 1 + a)
      dsimp [g]
      omega
    have hg_gt : ∀ n, 0 < n → n < g n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk
          dsimp [g]
          omega
        · have ihk := ih (by omega)
          have hmono : g k < g (k + 1) := hg_mono (by omega : k < k + 1)
          omega
    have hg_gap : ∀ n, 0 < n → g n + 1 < g (n + 1) := by
      intro n hn
      have hle := hle4 n
      have hm2 : 2 ≤ tetrate b (n + a) := by
        have h1 : tetrate b 2 ≤ tetrate b (n + a) := ht_mono.monotone (by omega)
        have h2 : tetrate b 2 = b ^ b := by simp [tetrate]
        have h3 : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb2 2
        have h4 : b ^ 2 ≤ b ^ b := Nat.pow_le_pow_right (by omega) hb2
        omega
      have hstep : tetrate b (n + a) + 1 < tetrate b (n + 1 + a) := by
        have heq : n + 1 + a = (n + a) + 1 := by omega
        rw [heq, tetrate]
        exact hpow_gap _ hm2
      dsimp [g]
      omega
    obtain ⟨f, hf⟩ := exists_int_cube_root g hg_mono hg_gt hg_gap
    refine ⟨f, fun n => ?_⟩
    rw [hf n]
    have hle := hle4 n.natAbs
    dsimp [g]
    omega
```
