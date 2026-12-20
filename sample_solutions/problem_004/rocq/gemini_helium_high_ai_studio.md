# Gemini Helium High (AI Studio)

Model: `Gemini Helium High` (via AI Studio)\
Date: `20 December 2026`\
Line count: `77`\
Turn count: `1`

## Version

```txt
Rocq-Platform~9.1~2026.01
The Rocq Prover, version 9.1.0
compiled with OCaml 4.14.2
```

## Solution

```rocq
From Stdlib Require Import Reals.
Open Scope R_scope.

Theorem log_abs_sum_lower_bound (x y : R) (hx : 0 < x) (hy : 0 < y) :
    Rabs (ln x) + Rabs (ln y) >= 2 * ln ((x + y) / (2 * sqrt (x * y))).
Proof.
  apply Rle_ge.
  assert (Hxy : 0 < x * y) by (apply Rmult_lt_0_compat; assumption).
  assert (Hsqrt : 0 < sqrt (x * y)) by (apply sqrt_lt_R0; exact Hxy).
  assert (Hsum : 0 < x + y) by (apply Rplus_lt_0_compat; assumption).
  assert (H2sqrt : 0 < 2 * sqrt (x * y)).
  { apply Rmult_lt_0_compat; [apply Rlt_0_2 | exact Hsqrt]. }
  assert (Hu : 0 < (x + y) / (2 * sqrt (x * y))) by (apply Rdiv_lt_0_compat; assumption).
  assert (Hlog : 2 * ln ((x + y) / (2 * sqrt (x * y))) =
                 ln ((x + y) * (x + y) / (4 * (x * y)))).
  { replace (2 * ln ((x + y) / (2 * sqrt (x * y))))
      with (ln ((x + y) / (2 * sqrt (x * y))) + ln ((x + y) / (2 * sqrt (x * y)))) by ring.
    rewrite <- ln_mult; [| exact Hu | exact Hu].
    f_equal.
    unfold Rdiv.
    replace ((x + y) * / (2 * sqrt (x * y)) * ((x + y) * / (2 * sqrt (x * y))))
      with ((x + y) * (x + y) * (/ (2 * sqrt (x * y)) * / (2 * sqrt (x * y)))) by ring.
    rewrite <- Rinv_mult.
    replace (2 * sqrt (x * y) * (2 * sqrt (x * y)))
      with (4 * (sqrt (x * y) * sqrt (x * y))) by ring.
    rewrite sqrt_sqrt; [reflexivity | apply Rlt_le; exact Hxy]. }
  rewrite Hlog.
  assert (Haux : forall a b : R, 0 < a -> 0 < b -> a <= b ->
      ln ((a + b) * (a + b) / (4 * (a * b))) <= Rabs (ln a) + Rabs (ln b)).
  { intros a b ha hb hab.
    assert (hab_pos : 0 < a * b) by (apply Rmult_lt_0_compat; assumption).
    assert (H4_pos : 0 < 4).
    { replace 4 with (2 * 2) by ring.
      apply Rmult_lt_0_compat; apply Rlt_0_2. }
    assert (Hden : 0 < 4 * (a * b)) by (apply Rmult_lt_0_compat; assumption).
    assert (Hlhs : 0 < (a + b) * (a + b) / (4 * (a * b))).
    { apply Rdiv_lt_0_compat; [| exact Hden].
      apply Rmult_lt_0_compat; apply Rplus_lt_0_compat; assumption. }
    assert (Hle_frac : (a + b) * (a + b) / (4 * (a * b)) <= b / a).
    { apply Rmult_le_reg_r with (r := 4 * (a * b)).
      - exact Hden.
      - unfold Rdiv.
        rewrite Rmult_assoc.
        rewrite Rinv_l; [| exact (Rgt_not_eq _ _ Hden)].
        rewrite Rmult_1_r.
        replace (b * / a * (4 * (a * b))) with (4 * b * b * (/ a * a)) by ring.
        rewrite Rinv_l; [| exact (Rgt_not_eq _ _ ha)].
        rewrite Rmult_1_r.
        assert (Hsq : (a + b) * (a + b) <= (b + b) * (b + b)).
        { apply Rmult_le_compat.
          - apply Rlt_le; apply Rplus_lt_0_compat; assumption.
          - apply Rlt_le; apply Rplus_lt_0_compat; assumption.
          - apply Rplus_le_compat_r; exact hab.
          - apply Rplus_le_compat_r; exact hab. }
        replace ((b + b) * (b + b)) with (4 * b * b) in Hsq by ring.
        exact Hsq. }
    assert (Hln_le : ln ((a + b) * (a + b) / (4 * (a * b))) <= ln (b / a)).
    { destruct Hle_frac as [Hlt | Heq].
      - left; apply ln_increasing; assumption.
      - rewrite Heq; apply Rle_refl. }
    apply Rle_trans with (r2 := ln (b / a)).
    - exact Hln_le.
    - unfold Rdiv.
      rewrite ln_mult; [| exact hb | apply Rinv_0_lt_compat; exact ha].
      rewrite ln_Rinv; [| exact ha].
      rewrite Rplus_comm.
      apply Rplus_le_compat.
      + rewrite <- (Rabs_Ropp (ln a)).
        apply Rle_abs.
      + apply Rle_abs. }
  destruct (Rle_or_lt x y) as [Hle | Hlt].
  - apply Haux; assumption.
  - rewrite (Rplus_comm x y).
    rewrite (Rmult_comm x y).
    rewrite (Rplus_comm (Rabs (ln x)) (Rabs (ln y))).
    apply Haux; [exact hy | exact hx | apply Rlt_le; exact Hlt].
Qed.
```
