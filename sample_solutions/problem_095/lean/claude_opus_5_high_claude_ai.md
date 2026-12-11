# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `11 December 2026`\
Line count: `539`\
Turn count: `3`

## Solution

```lean4
import Mathlib

def tetrate (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a ^ (tetrate a n)

namespace CubeRootAux

/-! ## A free 3-cycle on ℕ -/

def shift3 (n : ℕ) : ℕ := if n % 3 = 2 then n - 2 else n + 1

lemma shift3_mod (n : ℕ) : shift3 n % 3 = (n % 3 + 1) % 3 := by
  unfold shift3; split_ifs <;> omega

lemma shift3_three (n : ℕ) : shift3 (shift3 (shift3 n)) = n := by
  unfold shift3; split_ifs <;> omega

/-! ## The structure map -/

open Classical in
/-- `(W G ν col x).1` is the value of the cube root at `x`, `(W G ν col x).2` its lane. -/
noncomputable def W (G ν col : ℕ → ℕ) (x : ℕ) : ℕ × ℕ :=
  if h : ∃ y, y < x ∧ G y = x then
    (G (W G ν col h.choose).1, (W G ν col h.choose).2)
  else if ∃ y, G y = x then (0, 2)
  else ((if col x = 0 then G (ν x) else ν x), col x)
termination_by x
decreasing_by all_goals exact h.choose_spec.1

noncomputable def Fn (G ν col : ℕ → ℕ) (x : ℕ) : ℕ := (W G ν col x).1
noncomputable def Sl (G ν col : ℕ → ℕ) (x : ℕ) : ℕ := (W G ν col x).2

section
variable {G ν col : ℕ → ℕ}

lemma W_pred (hinj : ∀ y z, G y = G z → y = z) {x y : ℕ} (hy : y < x) (hGy : G y = x) :
    W G ν col x = (G (W G ν col y).1, (W G ν col y).2) := by
  have h : ∃ y, y < x ∧ G y = x := ⟨y, hy, hGy⟩
  have hch : h.choose = y := hinj _ _ ((h.choose_spec.2).trans hGy.symm)
  rw [W.eq_def, dif_pos h, hch]

lemma W_root {x : ℕ} (hx : ∀ y, G y ≠ x) :
    W G ν col x = ((if col x = 0 then G (ν x) else ν x), col x) := by
  have h1 : ¬ ∃ y, y < x ∧ G y = x := by rintro ⟨y, -, hy⟩; exact hx y hy
  have h2 : ¬ ∃ y, G y = x := by rintro ⟨y, hy⟩; exact hx y hy
  rw [W.eq_def, dif_neg h1, if_neg h2]

lemma W_fix (h0 : G 0 = 0) : W G ν col 0 = (0, 2) := by
  have h1 : ¬ ∃ y, y < 0 ∧ G y = 0 := by rintro ⟨y, hy, -⟩; omega
  have h2 : ∃ y, G y = 0 := ⟨0, h0⟩
  rw [W.eq_def, dif_neg h1, if_pos h2]

lemma Fn_pred (hinj : ∀ y z, G y = G z → y = z) {x y : ℕ} (hy : y < x) (hGy : G y = x) :
    Fn G ν col x = G (Fn G ν col y) := by
  unfold Fn; rw [W_pred hinj hy hGy]

lemma Sl_pred (hinj : ∀ y z, G y = G z → y = z) {x y : ℕ} (hy : y < x) (hGy : G y = x) :
    Sl G ν col x = Sl G ν col y := by
  unfold Sl; rw [W_pred hinj hy hGy]

lemma Fn_root {x : ℕ} (hx : ∀ y, G y ≠ x) :
    Fn G ν col x = if col x = 0 then G (ν x) else ν x := by
  unfold Fn; rw [W_root hx]

lemma Sl_root {x : ℕ} (hx : ∀ y, G y ≠ x) : Sl G ν col x = col x := by
  unfold Sl; rw [W_root hx]

lemma Fn_fix (h0 : G 0 = 0) : Fn G ν col 0 = 0 := by unfold Fn; rw [W_fix h0]

lemma Sl_fix (h0 : G 0 = 0) : Sl G ν col 0 = 2 := by unfold Sl; rw [W_fix h0]

lemma fix_of_hole {x : ℕ} (hlt : ∀ z, 0 < z → z < G z)
    (h1 : ¬ ∃ y, y < x ∧ G y = x) (h2 : ∃ y, G y = x) : x = 0 ∧ G 0 = 0 := by
  obtain ⟨y, hy⟩ := h2
  have hyx : ¬ y < x := fun hl => h1 ⟨y, hl, hy⟩
  have hle : y ≤ G y := by
    rcases Nat.eq_zero_or_pos y with rfl | hp
    · exact Nat.zero_le _
    · exact Nat.le_of_lt (hlt y hp)
  have hyx' : y = x := by omega
  subst hyx'
  rcases Nat.eq_zero_or_pos y with rfl | hp
  · exact ⟨rfl, hy⟩
  · exfalso; have := hlt y hp; omega

lemma W_apply_G (hinj : ∀ y z, G y = G z → y = z) (hlt : ∀ z, 0 < z → z < G z) (z : ℕ) :
    W G ν col (G z) = (G (W G ν col z).1, (W G ν col z).2) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rcases Nat.eq_zero_or_pos (G 0) with h0 | h0
    · have hw : W G ν col 0 = (0, 2) := W_fix h0
      rw [h0, hw]; simp [h0]
    · exact W_pred hinj h0 rfl
  · exact W_pred hinj (hlt z hz) rfl

lemma Fn_apply_G (hinj : ∀ y z, G y = G z → y = z) (hlt : ∀ z, 0 < z → z < G z) (z : ℕ) :
    Fn G ν col (G z) = G (Fn G ν col z) := by
  unfold Fn; rw [W_apply_G hinj hlt z]

lemma Sl_apply_G (hinj : ∀ y z, G y = G z → y = z) (hlt : ∀ z, 0 < z → z < G z) (z : ℕ) :
    Sl G ν col (G z) = Sl G ν col z := by
  unfold Sl; rw [W_apply_G hinj hlt z]

end

end CubeRootAux

namespace CubeRootAux

section
variable {G ν col : ℕ → ℕ}

lemma Sl_lt_three (hinj : ∀ y z, G y = G z → y = z) (hlt : ∀ z, 0 < z → z < G z)
    (hc3 : ∀ x, col x < 3) : ∀ x, Sl G ν col x < 3 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x IH =>
    by_cases h1 : ∃ y, y < x ∧ G y = x
    · obtain ⟨y, hy, hGy⟩ := h1
      rw [Sl_pred hinj hy hGy]
      exact IH y hy
    · by_cases h2 : ∃ y, G y = x
      · obtain ⟨hx0, hG0⟩ := fix_of_hole hlt h1 h2
        subst hx0
        rw [Sl_fix hG0]; omega
      · rw [Sl_root (fun y hy => h2 ⟨y, hy⟩)]
        exact hc3 x

lemma Fn_cube (hinj : ∀ y z, G y = G z → y = z) (hlt : ∀ z, 0 < z → z < G z)
    (hnu : ∀ x, (∀ y, G y ≠ x) →
      ((∀ y, G y ≠ ν x) ∧ col (ν x) = (col x + 1) % 3 ∧ ν (ν (ν x)) = x))
    (hc3 : ∀ x, col x < 3) :
    ∀ x, Fn G ν col (Fn G ν col (Fn G ν col x)) = G x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x IH =>
    by_cases h1 : ∃ y, y < x ∧ G y = x
    · obtain ⟨y, hy, hGy⟩ := h1
      have e1 : Fn G ν col x = G (Fn G ν col y) := Fn_pred hinj hy hGy
      calc Fn G ν col (Fn G ν col (Fn G ν col x))
          = Fn G ν col (Fn G ν col (G (Fn G ν col y))) := by rw [e1]
        _ = Fn G ν col (G (Fn G ν col (Fn G ν col y))) := by rw [Fn_apply_G hinj hlt]
        _ = G (Fn G ν col (Fn G ν col (Fn G ν col y))) := by rw [Fn_apply_G hinj hlt]
        _ = G (G y) := by rw [IH y hy]
        _ = G x := by rw [hGy]
    · by_cases h2 : ∃ y, G y = x
      · obtain ⟨hx0, hG0⟩ := fix_of_hole hlt h1 h2
        subst hx0
        rw [Fn_fix hG0, Fn_fix hG0, Fn_fix hG0, hG0]
      · have hRt : ∀ y, G y ≠ x := fun y hy => h2 ⟨y, hy⟩
        obtain ⟨hr1, hr2, hr3⟩ := hnu x hRt
        obtain ⟨hr1', hr2', -⟩ := hnu (ν x) hr1
        have hcx := hc3 x
        have e0 : Fn G ν col x = if col x = 0 then G (ν x) else ν x := Fn_root hRt
        have e1 : Fn G ν col (ν x) = if col (ν x) = 0 then G (ν (ν x)) else ν (ν x) :=
          Fn_root hr1
        have e2 : Fn G ν col (ν (ν x)) =
            if col (ν (ν x)) = 0 then G (ν (ν (ν x))) else ν (ν (ν x)) := Fn_root hr1'
        rcases (show col x = 0 ∨ col x = 1 ∨ col x = 2 by omega) with hx | hx | hx
        · have c1 : col (ν x) = 1 := by omega
          have c2 : col (ν (ν x)) = 2 := by omega
          have f1 : Fn G ν col x = G (ν x) := by rw [e0, if_pos hx]
          have f2 : Fn G ν col (ν x) = ν (ν x) := by
            rw [e1, if_neg (by omega : ¬ col (ν x) = 0)]
          have f3 : Fn G ν col (ν (ν x)) = x := by
            rw [e2, if_neg (by omega : ¬ col (ν (ν x)) = 0), hr3]
          calc Fn G ν col (Fn G ν col (Fn G ν col x))
              = Fn G ν col (Fn G ν col (G (ν x))) := by rw [f1]
            _ = Fn G ν col (G (Fn G ν col (ν x))) := by rw [Fn_apply_G hinj hlt]
            _ = Fn G ν col (G (ν (ν x))) := by rw [f2]
            _ = G (Fn G ν col (ν (ν x))) := by rw [Fn_apply_G hinj hlt]
            _ = G x := by rw [f3]
        · have c1 : col (ν x) = 2 := by omega
          have c2 : col (ν (ν x)) = 0 := by omega
          have f1 : Fn G ν col x = ν x := by rw [e0, if_neg (by omega : ¬ col x = 0)]
          have f2 : Fn G ν col (ν x) = ν (ν x) := by
            rw [e1, if_neg (by omega : ¬ col (ν x) = 0)]
          have f3 : Fn G ν col (ν (ν x)) = G x := by rw [e2, if_pos c2, hr3]
          calc Fn G ν col (Fn G ν col (Fn G ν col x))
              = Fn G ν col (Fn G ν col (ν x)) := by rw [f1]
            _ = Fn G ν col (ν (ν x)) := by rw [f2]
            _ = G x := f3
        · have c1 : col (ν x) = 0 := by omega
          have c2 : col (ν (ν x)) = 1 := by omega
          have f1 : Fn G ν col x = ν x := by rw [e0, if_neg (by omega : ¬ col x = 0)]
          have f2 : Fn G ν col (ν x) = G (ν (ν x)) := by rw [e1, if_pos c1]
          have f3 : Fn G ν col (ν (ν x)) = x := by
            rw [e2, if_neg (by omega : ¬ col (ν (ν x)) = 0), hr3]
          calc Fn G ν col (Fn G ν col (Fn G ν col x))
              = Fn G ν col (Fn G ν col (ν x)) := by rw [f1]
            _ = Fn G ν col (G (ν (ν x))) := by rw [f2]
            _ = G (Fn G ν col (ν (ν x))) := by rw [Fn_apply_G hinj hlt]
            _ = G x := by rw [f3]

lemma Sl_shift (hinj : ∀ y z, G y = G z → y = z) (hlt : ∀ z, 0 < z → z < G z)
    (hnu : ∀ x, (∀ y, G y ≠ x) →
      ((∀ y, G y ≠ ν x) ∧ col (ν x) = (col x + 1) % 3 ∧ ν (ν (ν x)) = x))
    (hc3 : ∀ x, col x < 3) :
    ∀ x, Sl G ν col x ≠ 2 → Sl G ν col (Fn G ν col x) = (Sl G ν col x + 1) % 3 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x IH =>
    intro hx2
    by_cases h1 : ∃ y, y < x ∧ G y = x
    · obtain ⟨y, hy, hGy⟩ := h1
      have e1 : Fn G ν col x = G (Fn G ν col y) := Fn_pred hinj hy hGy
      have e2 : Sl G ν col x = Sl G ν col y := Sl_pred hinj hy hGy
      rw [e1, Sl_apply_G hinj hlt, IH y hy (by rw [← e2]; exact hx2), e2]
    · by_cases h2 : ∃ y, G y = x
      · obtain ⟨hx0, hG0⟩ := fix_of_hole hlt h1 h2
        subst hx0
        rw [Sl_fix hG0] at hx2
        exact absurd rfl hx2
      · have hRt : ∀ y, G y ≠ x := fun y hy => h2 ⟨y, hy⟩
        obtain ⟨hr1, hr2, hr3⟩ := hnu x hRt
        have hsx : Sl G ν col x = col x := Sl_root hRt
        have e0 : Fn G ν col x = if col x = 0 then G (ν x) else ν x := Fn_root hRt
        have hcx := hc3 x
        rcases (show col x = 0 ∨ col x = 1 ∨ col x = 2 by omega) with hx | hx | hx
        · have f1 : Fn G ν col x = G (ν x) := by rw [e0, if_pos hx]
          rw [f1, Sl_apply_G hinj hlt, Sl_root hr1, hr2, hsx]
        · have f1 : Fn G ν col x = ν x := by rw [e0, if_neg (by omega : ¬ col x = 0)]
          rw [f1, Sl_root hr1, hr2, hsx]
        · exfalso; rw [hsx] at hx2; exact hx2 hx

end

end CubeRootAux

namespace CubeRootAux

/-! ## The cube root on ℤ -/

noncomputable def ff (G ν col : ℕ → ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (Fn G ν col n.natAbs : ℤ)
  else if Sl G ν col n.natAbs = 2 then (Fn G ν col n.natAbs : ℤ)
  else -(Fn G ν col n.natAbs : ℤ)

section
variable {G ν col : ℕ → ℕ}

lemma ff_nat (k : ℕ) : ff G ν col (k : ℤ) = (Fn G ν col k : ℤ) := by
  have h : (0:ℤ) ≤ (k:ℤ) := by positivity
  unfold ff
  rw [if_pos h]
  simp

lemma ff_neg (k : ℕ) (hk : k ≠ 0) :
    ff G ν col (-(k:ℤ)) =
      if Sl G ν col k = 2 then (Fn G ν col k : ℤ) else -(Fn G ν col k : ℤ) := by
  have hpos : 0 < (k:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h0 : ¬ (0:ℤ) ≤ -(k:ℤ) := by omega
  have hna : (-(k:ℤ)).natAbs = k := by simp
  unfold ff
  rw [if_neg h0, hna]

lemma ff_cube (hinj : ∀ y z, G y = G z → y = z) (hlt : ∀ z, 0 < z → z < G z)
    (hnu : ∀ x, (∀ y, G y ≠ x) →
      ((∀ y, G y ≠ ν x) ∧ col (ν x) = (col x + 1) % 3 ∧ ν (ν (ν x)) = x))
    (hc3 : ∀ x, col x < 3) (n : ℤ) :
    ff G ν col (ff G ν col (ff G ν col n)) = (G n.natAbs : ℤ) := by
  have hcube : ∀ k : ℕ, Fn G ν col (Fn G ν col (Fn G ν col k)) = G k :=
    Fn_cube hinj hlt hnu hc3
  have hB : ∀ k : ℕ, ff G ν col (ff G ν col (k:ℤ)) = (Fn G ν col (Fn G ν col k) : ℤ) := by
    intro k; rw [ff_nat, ff_nat]
  by_cases hn : (0:ℤ) ≤ n
  · have e : ff G ν col n = (Fn G ν col n.natAbs : ℤ) := by unfold ff; rw [if_pos hn]
    rw [e, hB, hcube]
  · have hm0 : n.natAbs ≠ 0 := by simp only [ne_eq, Int.natAbs_eq_zero]; omega
    have h0 : ¬ (0:ℤ) ≤ n := hn
    have hfn : ff G ν col n =
        if Sl G ν col n.natAbs = 2 then (Fn G ν col n.natAbs : ℤ)
        else -(Fn G ν col n.natAbs : ℤ) := by unfold ff; rw [if_neg h0]
    by_cases hs : Sl G ν col n.natAbs = 2
    · rw [hfn, if_pos hs, hB, hcube]
    · rw [hfn, if_neg hs]
      by_cases h1 : Fn G ν col n.natAbs = 0
      · have hz : -((Fn G ν col n.natAbs : ℕ) : ℤ) = ((0:ℕ) : ℤ) := by rw [h1]; simp
        rw [hz, hB]
        have hh : Fn G ν col (Fn G ν col 0) = G n.natAbs := by
          have h := hcube n.natAbs
          rw [h1] at h
          exact h
        rw [hh]
      · have hsl1 : Sl G ν col (Fn G ν col n.natAbs) = (Sl G ν col n.natAbs + 1) % 3 :=
          Sl_shift hinj hlt hnu hc3 n.natAbs hs
        rw [ff_neg _ h1]
        by_cases hs2 : Sl G ν col (Fn G ν col n.natAbs) = 2
        · rw [if_pos hs2, ff_nat, hcube]
        · rw [if_neg hs2]
          by_cases h2 : Fn G ν col (Fn G ν col n.natAbs) = 0
          · have hz : -((Fn G ν col (Fn G ν col n.natAbs) : ℕ) : ℤ) = ((0:ℕ) : ℤ) := by
              rw [h2]; simp
            rw [hz, ff_nat]
            have hh : Fn G ν col 0 = G n.natAbs := by
              have h := hcube n.natAbs
              rw [h2] at h
              exact h
            rw [hh]
          · have hsl2 : Sl G ν col (Fn G ν col (Fn G ν col n.natAbs)) = 2 := by
              have hA := Sl_shift hinj hlt hnu hc3 (Fn G ν col n.natAbs) hs2
              have hB3 : Sl G ν col n.natAbs < 3 :=
                Sl_lt_three hinj hlt hc3 n.natAbs
              omega
            rw [ff_neg _ h2, if_pos hsl2, hcube]

end

/-- Any `G` which is injective, strictly increasing away from `0` and whose complement
of the range is infinite admits a cube root of `n ↦ G |n|` on `ℤ`. -/
theorem exists_cube_root (G : ℕ → ℕ)
    (hinj : ∀ y z, G y = G z → y = z)
    (hlt : ∀ z, 0 < z → z < G z)
    (hinf : {x : ℕ | ∀ y, G y ≠ x}.Infinite) :
    ∃ f : ℤ → ℤ, ∀ n : ℤ, f^[3] n = (G n.natAbs : ℤ) := by
  classical
  obtain ⟨ν, col, hnu, hc3⟩ :
      ∃ ν col : ℕ → ℕ,
        (∀ x, (∀ y, G y ≠ x) →
          ((∀ y, G y ≠ ν x) ∧ col (ν x) = (col x + 1) % 3 ∧ ν (ν (ν x)) = x)) ∧
        (∀ x, col x < 3) := by
    refine ⟨fun x => Nat.nth (fun t => ∀ y, G y ≠ t)
              (shift3 (Nat.count (fun t => ∀ y, G y ≠ t) x)),
            fun x => Nat.count (fun t => ∀ y, G y ≠ t) x % 3, ?_, ?_⟩
    · intro x hx
      refine ⟨Nat.nth_mem_of_infinite hinf _, ?_, ?_⟩
      · simp only [Nat.count_nth_of_infinite hinf]
        exact shift3_mod _
      · simp only [Nat.count_nth_of_infinite hinf, shift3_three]
        exact Nat.nth_count hx
    · intro x; exact Nat.mod_lt _ (by omega)
  refine ⟨ff G ν col, fun n => ?_⟩
  show ff G ν col (ff G ν col (ff G ν col n)) = (G n.natAbs : ℤ)
  exact ff_cube hinj hlt hnu hc3 n

end CubeRootAux

namespace CubeRootAux

/-! ## Elementary facts about tetration -/

lemma tet_zero_eq (b : ℕ) : tetrate b 0 = 1 := rfl
lemma tet_succ_eq (b m : ℕ) : tetrate b (m + 1) = b ^ tetrate b m := rfl

lemma pow2_ge (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : (2:ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma two_mul_le_pow2 (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := pow2_ge m
  have h2 : (2:ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

variable {b : ℕ}

lemma tet_pos (hb : 2 ≤ b) (m : ℕ) : 1 ≤ tetrate b m := by
  induction m with
  | zero => norm_num [tet_zero_eq]
  | succ k ih => rw [tet_succ_eq]; exact Nat.one_le_pow _ _ (by omega)

lemma tet_succ_le (hb : 2 ≤ b) (m : ℕ) : m + 1 ≤ tetrate b m := by
  induction m with
  | zero => norm_num [tet_zero_eq]
  | succ k ih =>
    rw [tet_succ_eq]
    have h1 : 2 ^ tetrate b k ≤ b ^ tetrate b k := Nat.pow_le_pow_left hb _
    have h2 := pow2_ge (tetrate b k)
    omega

lemma tet_double (hb : 2 ≤ b) (m : ℕ) : 2 * tetrate b m ≤ tetrate b (m + 1) := by
  rw [tet_succ_eq]
  have h1 : 2 * tetrate b m ≤ 2 ^ tetrate b m := two_mul_le_pow2 _ (tet_pos hb m)
  have h2 : 2 ^ tetrate b m ≤ b ^ tetrate b m := Nat.pow_le_pow_left hb _
  omega

lemma tet_mono (hb : 2 ≤ b) : ∀ m k, m ≤ k → tetrate b m ≤ tetrate b k := by
  have key : ∀ d m, tetrate b m ≤ tetrate b (m + d) := by
    intro d
    induction d with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have h1 := ih m
      have h2 := tet_double hb (m + k)
      have h3 := tet_pos hb (m + k)
      have h4 : m + (k + 1) = (m + k) + 1 := by omega
      rw [h4]
      omega
  intro m k hmk
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  exact key d m

lemma tet_strict (hb : 2 ≤ b) : ∀ m k, m < k → tetrate b m < tetrate b k := by
  intro m k hmk
  have h1 : tetrate b (m + 1) ≤ tetrate b k := tet_mono hb _ _ (by omega)
  have h2 := tet_double hb m
  have h3 := tet_pos hb m
  omega

lemma tet_pow (hb : 2 ≤ b) (m : ℕ) : 2 ^ m ≤ tetrate b m := by
  induction m with
  | zero => norm_num [tet_zero_eq]
  | succ k ih =>
    rw [tet_succ_eq]
    have h1 : (2:ℕ) ^ (k + 1) ≤ 2 ^ (tetrate b k) :=
      Nat.pow_le_pow_right (by omega) (tet_succ_le hb k)
    have h2 : (2:ℕ) ^ (tetrate b k) ≤ b ^ (tetrate b k) := Nat.pow_le_pow_left hb _
    omega

lemma tet_shift (hb : 2 ≤ b) (a : ℕ) : ∀ z, 2 ^ z * tetrate b a ≤ tetrate b (z + a) := by
  intro z
  induction z with
  | zero => simp
  | succ k ih =>
    have h3 : k + 1 + a = (k + a) + 1 := by omega
    rw [h3]
    calc (2:ℕ) ^ (k + 1) * tetrate b a = 2 * (2 ^ k * tetrate b a) := by ring
      _ ≤ 2 * tetrate b (k + a) := Nat.mul_le_mul (Nat.le_refl 2) ih
      _ ≤ tetrate b ((k + a) + 1) := tet_double hb (k + a)

end CubeRootAux

/-! ## The theorem -/

theorem exists_f_iter_three_eq_tetrate (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c > 4) :
      ∃ f : ℤ → ℤ, ∀ n : ℤ, f^[3] n =
      (tetrate b (n.natAbs + a) : ℤ) + (c : ℤ) - 4 := by
  rcases (show b < 2 ∨ 2 ≤ b by omega) with hb1 | hb2
  · -- `b = 1` : the right-hand side is constant
    have hb1' : b = 1 := by omega
    subst hb1'
    have ht : ∀ m, tetrate 1 m = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => rw [CubeRootAux.tet_succ_eq, ih]; simp
    refine ⟨fun _ => (c : ℤ) - 3, fun n => ?_⟩
    show (c : ℤ) - 3 = _
    rw [ht]
    push_cast
    ring
  · -- `2 ≤ b`
    have hbase : 4 ≤ tetrate b a + c := by
      rcases (show a < 2 ∨ 2 ≤ a by omega) with ha1 | ha2
      · have ha' : a = 1 := by omega
        subst ha'
        have h1 : tetrate b 1 = b := by
          rw [CubeRootAux.tet_succ_eq, CubeRootAux.tet_zero_eq, pow_one]
        omega
      · have h1 : (4:ℕ) ≤ 2 ^ a := by
          calc (4:ℕ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2
        have h2 := CubeRootAux.tet_pow hb2 a
        omega
    have hsafe : ∀ k, 4 ≤ tetrate b (k + a) + c := by
      intro k
      have h1 := CubeRootAux.tet_mono hb2 a (k + a) (by omega)
      omega
    have hmono : ∀ k l, k < l → tetrate b (k + a) + c - 4 < tetrate b (l + a) + c - 4 := by
      intro k l hkl
      have h1 := CubeRootAux.tet_strict hb2 (k + a) (l + a) (by omega)
      have h2 := hsafe k
      omega
    have hinj : ∀ y z, tetrate b (y + a) + c - 4 = tetrate b (z + a) + c - 4 → y = z := by
      intro y z hyz
      rcases (show y < z ∨ y = z ∨ z < y by omega) with hl | he | hg
      · have := hmono y z hl; omega
      · exact he
      · have := hmono z y hg; omega
    have hAge2 : 2 ≤ tetrate b a := by
      have e1 : (2:ℕ) ≤ 2 ^ a := by
        calc (2:ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
      have e2 := CubeRootAux.tet_pow hb2 a
      omega
    have hlt : ∀ z, 0 < z → z < tetrate b (z + a) + c - 4 := by
      intro z hz
      have h4 : 2 * z + tetrate b a ≤ tetrate b (z + a) := by
        have h1 := CubeRootAux.tet_shift hb2 a z
        have h2 := CubeRootAux.pow2_ge z
        have h5 : 2 * z ≤ z * tetrate b a := by
          calc 2 * z = z * 2 := by ring
            _ ≤ z * tetrate b a := Nat.mul_le_mul (Nat.le_refl z) hAge2
        calc 2 * z + tetrate b a ≤ z * tetrate b a + tetrate b a :=
              Nat.add_le_add_right h5 _
          _ = (z + 1) * tetrate b a := by ring
          _ ≤ 2 ^ z * tetrate b a := Nat.mul_le_mul h2 (Nat.le_refl _)
          _ ≤ tetrate b (z + a) := h1
      omega
    have hge : ∀ n, n ≤ tetrate b (n + a) + c - 4 := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · omega
      · exact Nat.le_of_lt (hlt n hp)
    have hgap : ∀ n, (tetrate b (n + a) + c - 4) + 2 ≤ tetrate b ((n + 1) + a) + c - 4 := by
      intro n
      have h1 := CubeRootAux.tet_double hb2 (n + a)
      have h2 := CubeRootAux.tet_succ_le hb2 (n + a)
      have h3 : (n + 1) + a = (n + a) + 1 := by omega
      rw [h3]
      have h4 := hsafe n
      omega
    have hroots : ∀ n k, tetrate b (k + a) + c - 4 ≠ (tetrate b (n + a) + c - 4) + 1 := by
      intro n k hk
      rcases (show k < n + 1 ∨ k = n + 1 ∨ n + 1 < k by omega) with hl | he | hg
      · have hle : tetrate b (k + a) + c - 4 ≤ tetrate b (n + a) + c - 4 := by
          rcases (show k < n ∨ n ≤ k by omega) with h' | h'
          · exact Nat.le_of_lt (hmono k n h')
          · have hkn' : k = n := by omega
            rw [hkn']
        omega
      · rw [he] at hk
        have := hgap n
        omega
      · have h1 := hmono (n + 1) k hg
        have h2 := hgap n
        omega
    have hinfset : {x : ℕ | ∀ y, tetrate b (y + a) + c - 4 ≠ x}.Infinite := by
      intro hfin
      obtain ⟨M, hM⟩ := hfin.bddAbove
      have hmem : (tetrate b (M + a) + c - 4) + 1 ∈
          {x : ℕ | ∀ y, tetrate b (y + a) + c - 4 ≠ x} := fun y => hroots M y
      have h1 := hM hmem
      have h2 := hge M
      omega
    obtain ⟨f, hf⟩ := CubeRootAux.exists_cube_root (fun k => tetrate b (k + a) + c - 4)
      hinj hlt hinfset
    refine ⟨f, fun n => ?_⟩
    rw [hf n]
    have hs := hsafe n.natAbs
    show ((tetrate b (n.natAbs + a) + c - 4 : ℕ) : ℤ) = _
    rw [Nat.cast_sub hs]
    push_cast
    ring
```
