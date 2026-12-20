# Gemini Helium High (AI Studio)

Model: `Gemini Helium High` (via AI Studio)\
Date: `20 December 2026`\
Line count: `108`\
Turn count: `4`

## Version

```txt
Rocq-Platform~9.1~2026.01
The Rocq Prover, version 9.1.0
compiled with OCaml 4.14.2
```

## Solution

```rocq
From Stdlib Require Import Arith.

Theorem no_mod_mod_mod_eq_gcd (x y z : nat)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      ((x mod y) mod z) * ((y mod z) mod x) * ((z mod x) mod y) <>
      Nat.gcd (Nat.gcd x y) z.
Proof.
  intro Heq.
  set (a := (x mod y) mod z) in *.
  set (b := (y mod z) mod x) in *.
  set (c := (z mod x) mod y) in *.
  set (g := Nat.gcd (Nat.gcd x y) z) in *.

  assert (hg : 0 < g).
  { apply Nat.neq_0_lt_0.
    intro Hg0.
    unfold g in Hg0.
    apply Nat.gcd_eq_0_r in Hg0.
    subst z.
    exact (Nat.lt_irrefl 0 hz). }

  assert (hmod_div : forall d u v,
             Nat.divide d u -> Nat.divide d v -> Nat.divide d (u mod v)).
  { intros d u v Hu Hv.
    apply (Nat.divide_add_cancel_r d (v * (u / v)) (u mod v)).
    - apply Nat.divide_mul_l.
      exact Hv.
    - rewrite <- Nat.div_mod_eq.
      exact Hu. }

  assert (hgx : Nat.divide g x).
  { eapply Nat.divide_trans.
    - apply Nat.gcd_divide_l.
    - apply Nat.gcd_divide_l. }
  assert (hgy : Nat.divide g y).
  { eapply Nat.divide_trans.
    - apply Nat.gcd_divide_l.
    - apply Nat.gcd_divide_r. }
  assert (hgz : Nat.divide g z).
  { apply Nat.gcd_divide_r. }

  assert (hga : Nat.divide g a) by (apply hmod_div; [apply hmod_div |]; assumption).
  assert (hgb : Nat.divide g b) by (apply hmod_div; [apply hmod_div |]; assumption).
  assert (hgc : Nat.divide g c) by (apply hmod_div; [apply hmod_div |]; assumption).

  assert (habc : 0 < a * b * c) by (rewrite Heq; exact hg).
  apply Nat.lt_0_mul' in habc as [hab hc].
  apply Nat.lt_0_mul' in hab as [ha hb].

  assert (hlea : g <= a) by exact (Nat.divide_pos_le g a ha hga).
  assert (hleb : g <= b) by exact (Nat.divide_pos_le g b hb hgb).
  assert (hlec : g <= c) by exact (Nat.divide_pos_le g c hc hgc).

  assert (hcube_le_1 : forall n, 0 < n -> n * n * n <= n -> n = 1).
  { intros [| [| k]] hn hcube.
    - exfalso. exact (Nat.lt_irrefl 0 hn).
    - reflexivity.
    - exfalso.
      set (m := S (S k)) in *.
      assert (hm_pos : 0 < m) by apply Nat.lt_0_succ.
      assert (hm1 : 1 < m) by exact (proj1 (Nat.succ_lt_mono 0 (S k)) (Nat.lt_0_succ k)).
      assert (hsq : 1 < m * m).
      { change 1 with (1 * 1).
        apply Nat.mul_lt_mono; exact hm1. }
      rewrite (Nat.mul_comm (m * m) m) in hcube.
      assert (hlt : m * 1 < m * (m * m)).
      { exact (proj1 (Nat.mul_lt_mono_pos_l m 1 (m * m) hm_pos) hsq). }
      rewrite Nat.mul_1_r in hlt.
      exact (Nat.lt_irrefl m (Nat.lt_le_trans _ _ _ hlt hcube)). }

  assert (hg1 : g = 1).
  { apply hcube_le_1; [exact hg |].
    apply (Nat.le_trans (g * g * g) (a * b * c) g).
    - apply Nat.mul_le_mono; [apply Nat.mul_le_mono |]; assumption.
    - rewrite Heq. apply Nat.le_refl. }

  rewrite hg1 in Heq.
  apply Nat.eq_mul_1 in Heq as [Hab Hc].
  apply Nat.eq_mul_1 in Hab as [Ha Hb].

  assert (hmin : forall u v w,
             u <= v -> u <= w ->
             (u mod v) mod w = 1 ->
             (v mod w) mod u = 1 ->
             False).
  { intros u v w huv huw h1 h2.
    apply Nat.lt_eq_cases in huv as [huv | huv].
    - rewrite (Nat.mod_small u v huv) in h1.
      apply Nat.lt_eq_cases in huw as [huw | huw].
      + rewrite (Nat.mod_small u w huw) in h1.
        rewrite h1, Nat.mod_1_r in h2.
        discriminate.
      + subst w.
        rewrite (Nat.Div0.mod_same u) in h1.
        discriminate.
    - subst v.
      rewrite (Nat.Div0.mod_same u), (Nat.Div0.mod_0_l w) in h1.
      discriminate. }

  unfold a, b, c in Ha, Hb, Hc.
  destruct (Nat.le_ge_cases x y) as [hxy | hyx].
  - destruct (Nat.le_ge_cases x z) as [hxz | hzx].
    + exact (hmin x y z hxy hxz Ha Hb).
    + exact (hmin z x y hzx (Nat.le_trans z x y hzx hxy) Hc Ha).
  - destruct (Nat.le_ge_cases y z) as [hyz | hzy].
    + exact (hmin y z x hyz hyx Hb Hc).
    + exact (hmin z x y (Nat.le_trans z y x hzy hyx) hzy Hc Ha).
Qed.
```
