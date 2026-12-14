# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `14 December 2026`\
Line count: `185`\
Turn count: `3`

## Solution

```lean4
import Mathlib

private inductive Op
  | add | sub | mul | div
  deriving DecidableEq

private noncomputable def Op.eval : Op → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

private lemma Op.eval_add : Op.eval .add = (· + ·) := rfl
private lemma Op.eval_sub : Op.eval .sub = (· - ·) := rfl
private lemma Op.eval_mul : Op.eval .mul = (· * ·) := rfl
private lemma Op.eval_div : Op.eval .div = (· / ·) := rfl

private lemma Op.eval_injective : Function.Injective Op.eval := by
  intro a b h
  have h32 : Op.eval a 3 2 = Op.eval b 3 2 := congrFun (congrFun h 3) 2
  cases a <;> cases b <;> first
    | rfl
    | (simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h32; norm_num at h32)

private noncomputable def eval5 (q : Op × Op × Op × Op × Op) :
    (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (q.1.eval, q.2.1.eval, q.2.2.1.eval, q.2.2.2.1.eval, q.2.2.2.2.eval)

private lemma eval5_injective : Function.Injective eval5 := by
  rintro ⟨a₁, b₁, c₁, d₁, e₁⟩ ⟨a₂, b₂, c₂, d₂, e₂⟩ h
  simp only [eval5, Prod.mk.injEq] at h
  rcases h with ⟨ha, hb, hc, hd, he⟩
  rw [Op.eval_injective ha, Op.eval_injective hb, Op.eval_injective hc,
    Op.eval_injective hd, Op.eval_injective he]

private lemma mem_ops_iff (f : ℝ → ℝ → ℝ) :
    f ∈ ({ (· + ·), (· - ·), (· * ·), (· / ·) } : Set (ℝ → ℝ → ℝ)) ↔ ∃ op : Op, op.eval = f := by
  constructor
  · intro hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨.add, rfl⟩
    · exact ⟨.sub, rfl⟩
    · exact ⟨.mul, rfl⟩
    · exact ⟨.div, rfl⟩
  · rintro ⟨op, rfl⟩
    cases op <;> simp [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div]

private def IsValid (q : Op × Op × Op × Op × Op) : Prop :=
  let (a, b, c, d, e) := q
  ∀ x : ℝ, x > 1 →
    c.eval ((a.eval (x ^ 3) 1) / (b.eval x 1)) (b.eval x 1) = d.eval x (e.eval x 1)

private def validFinset : Finset (Op × Op × Op × Op × Op) :=
  { (.mul, .mul, .add, .mul, .add),
    (.mul, .div, .add, .mul, .add),
    (.div, .mul, .add, .mul, .add),
    (.div, .div, .add, .mul, .add),
    (.mul, .mul, .sub, .mul, .sub),
    (.mul, .div, .sub, .mul, .sub),
    (.div, .mul, .sub, .mul, .sub),
    (.div, .div, .sub, .mul, .sub) }

private lemma isValid_iff_mem_validFinset (q : Op × Op × Op × Op × Op) :
    IsValid q ↔ q ∈ validFinset := by
  rcases q with ⟨a, b, c, d, e⟩
  constructor
  · intro hq
    have h10 := hq 10 (by norm_num)
    have h2 := hq 2 (by norm_num)
    have h3 := hq 3 (by norm_num)
    have h4 := hq 4 (by norm_num)
    have ha10 : 999 ≤ a.eval (10 ^ 3) 1 ∧ a.eval (10 ^ 3) 1 ≤ 1001 := by
      cases a <;> simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] <;> norm_num
    have hb10 : 9 ≤ b.eval 10 1 ∧ b.eval 10 1 ≤ 11 := by
      cases b <;> simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] <;> norm_num
    have he10 : 9 ≤ e.eval 10 1 ∧ e.eval 10 1 ≤ 11 := by
      cases e <;> simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] <;> norm_num
    have hb10_pos : 0 < b.eval 10 1 := by linarith [hb10.1]
    have he10_pos : 0 < e.eval 10 1 := by linarith [he10.1]
    have hq10_lo : (90 : ℝ) < a.eval (10 ^ 3) 1 / b.eval 10 1 := by
      rw [lt_div_iff₀ hb10_pos]
      linarith [ha10.1, hb10.2]
    have hq10_hi : a.eval (10 ^ 3) 1 / b.eval 10 1 ≤ 112 := by
      rw [div_le_iff₀ hb10_pos]
      linarith [ha10.2, hb10.1]
    have hc : c = .add ∨ c = .sub := by
      cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp only [Op.eval_mul] at h10
        rw [div_mul_cancel₀ _ (ne_of_gt hb10_pos)] at h10
        have hd10 : d.eval 10 (e.eval 10 1) ≤ 110 := by
          cases d <;> simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div]
          · linarith [he10.2]
          · linarith [he10.1]
          · linarith [he10.2]
          · rw [div_le_iff₀ he10_pos]; linarith [he10.1]
        linarith [ha10.1, hd10, h10]
      · simp only [Op.eval_div] at h10
        have h_lo : (8 : ℝ) < d.eval 10 (e.eval 10 1) := by
          rw [← h10, lt_div_iff₀ hb10_pos]
          linarith [hb10.2, hq10_lo]
        have h_hi : d.eval 10 (e.eval 10 1) < 13 := by
          rw [← h10, div_lt_iff₀ hb10_pos]
          linarith [hb10.1, hq10_hi]
        cases d <;> simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h_lo h_hi
        · linarith [he10.1]
        · linarith [he10.1]
        · linarith [he10.1]
        · rw [lt_div_iff₀ he10_pos] at h_lo; linarith [he10.1]
    have hd : d = .mul := by
      have hc10 : (79 : ℝ) < d.eval 10 (e.eval 10 1) := by
        rw [← h10]
        rcases hc with rfl | rfl <;> simp only [Op.eval_add, Op.eval_sub]
        · linarith [hq10_lo, hb10.1]
        · linarith [hq10_lo, hb10.2]
      cases d
      · simp only [Op.eval_add] at hc10; linarith [he10.2]
      · simp only [Op.eval_sub] at hc10; linarith [he10.1]
      · rfl
      · simp only [Op.eval_div] at hc10
        rw [lt_div_iff₀ he10_pos] at hc10
        linarith [he10.1]
    subst hd
    cases b
    · rcases hc with rfl | rfl
      · cases a <;> cases e <;>
          simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h2 h3 <;>
          norm_num at h2 <;> norm_num at h3
      · cases a <;> cases e <;>
          simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h2 <;>
          norm_num at h2
    · rcases hc with rfl | rfl
      · cases a <;> cases e <;>
          simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h3 <;>
          norm_num at h3
      · cases a <;> cases e <;>
          simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h3 h4 <;>
          norm_num at h3 <;> norm_num at h4
    · rcases hc with rfl | rfl <;> cases a <;> cases e <;>
        simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h2 <;>
        norm_num at h2 <;> simp [validFinset]
    · rcases hc with rfl | rfl <;> cases a <;> cases e <;>
        simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] at h2 <;>
        norm_num at h2 <;> simp [validFinset]
  · intro hq x hx
    have hx_pos : 0 < x := by linarith
    simp only [validFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp only [Op.eval_add, Op.eval_sub, Op.eval_mul, Op.eval_div] <;>
      field_simp <;> ring

theorem op_quintuples_count_exactly_eight :
    let ops : Set (ℝ → ℝ → ℝ) := { (· + ·), (· - ·), (· * ·), (· / ·) };
      Set.ncard { q ∈ ops ×ˢ ops ×ˢ ops ×ˢ ops ×ˢ ops |
      let (a, b, c, d, e) := q
      ∀ x : ℝ, x > 1 →
      c ((a (x ^ 3) 1) / (b x 1)) (b x 1) = d x (e x 1) } = 8 := by
  intro ops
  have hset : { q ∈ ops ×ˢ ops ×ˢ ops ×ˢ ops ×ˢ ops |
      let (a, b, c, d, e) := q
      ∀ x : ℝ, x > 1 →
      c ((a (x ^ 3) 1) / (b x 1)) (b x 1) = d x (e x 1) } =
      eval5 '' (validFinset : Set (Op × Op × Op × Op × Op)) := by
    ext ⟨a, b, c, d, e⟩
    simp only [Set.mem_sep_iff, Set.mem_prod, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd, he⟩, hP⟩
      obtain ⟨a', rfl⟩ := (mem_ops_iff a).mp ha
      obtain ⟨b', rfl⟩ := (mem_ops_iff b).mp hb
      obtain ⟨c', rfl⟩ := (mem_ops_iff c).mp hc
      obtain ⟨d', rfl⟩ := (mem_ops_iff d).mp hd
      obtain ⟨e', rfl⟩ := (mem_ops_iff e).mp he
      exact ⟨(a', b', c', d', e'), (isValid_iff_mem_validFinset _).mp hP, rfl⟩
    · rintro ⟨⟨a', b', c', d', e'⟩, hmem, heq⟩
      simp only [eval5, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (isValid_iff_mem_validFinset _).mpr hmem⟩
      all_goals exact (mem_ops_iff _).mpr ⟨_, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ eval5_injective, Set.ncard_coe_finset]
  decide
```
