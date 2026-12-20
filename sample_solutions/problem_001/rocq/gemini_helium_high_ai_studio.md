# Gemini Helium High (AI Studio)

Model: `Gemini Helium High` (via AI Studio)\
Date: `20 December 2026`\
Line count: `122`\
Turn count: `1`

## Version

```txt
Rocq-Platform~9.1~2026.01
The Rocq Prover, version 9.1.0
compiled with OCaml 4.14.2
```

## Solution

```rocq
From Stdlib Require Import Reals ZArith.
Open Scope R_scope.

Theorem ceil_pow_expr_odd : forall x : nat,
    Z.Odd (Zceil (((5 + sqrt 17) / 2) ^ x)).
Proof.
  intro x.
  destruct x as [| n].
  - simpl pow.
    rewrite (Zceil_eq 1%Z 1).
    + exists 0%Z. reflexivity.
    + split.
      * replace (IZR 1 - 1) with 0 by ring.
        exact Rlt_0_1.
      * apply Req_le. ring.
  - set (alpha := (5 + sqrt 17) / 2).
    set (beta := (5 - sqrt 17) / 2).
    assert (Hsq : sqrt 17 * sqrt 17 = 17).
    { apply sqrt_def.
      apply (IZR_le 0 17); discriminate. }
    assert (Hsum : alpha + beta = IZR 5).
    { unfold alpha, beta. field. }
    assert (Hprod : alpha * beta = IZR 2).
    { unfold alpha, beta.
      replace ((5 + sqrt 17) / 2 * ((5 - sqrt 17) / 2))
        with ((25 - sqrt 17 * sqrt 17) / 4) by field.
      rewrite Hsq. field. }
    assert (Hsqrt_lt_5 : sqrt 17 < 5).
    { replace 5 with (sqrt (5 * 5))
        by (apply sqrt_square; apply (IZR_le 0 5); discriminate).
      apply sqrt_lt_1_alt. split.
      - apply (IZR_le 0 17); discriminate.
      - replace (5 * 5) with (IZR 25) by ring.
        apply (IZR_lt 17 25); reflexivity. }
    assert (Hsqrt_gt_3 : 3 < sqrt 17).
    { replace 3 with (sqrt (3 * 3))
        by (apply sqrt_square; apply (IZR_le 0 3); discriminate).
      apply sqrt_lt_1_alt. split.
      - replace (3 * 3) with (IZR 9) by ring.
        apply (IZR_le 0 9); discriminate.
      - replace (3 * 3) with (IZR 9) by ring.
        apply (IZR_lt 9 17); reflexivity. }
    assert (Hbpos : 0 < beta).
    { unfold beta.
      apply Rdiv_lt_0_compat.
      - apply Rlt_Rminus. exact Hsqrt_lt_5.
      - apply (IZR_lt 0 2); reflexivity. }
    assert (Hblt1 : beta < 1).
    { apply (Rmult_lt_reg_r 2).
      - apply (IZR_lt 0 2); reflexivity.
      - replace (beta * 2) with (5 - sqrt 17) by (unfold beta; field).
        replace (1 * 2) with (5 - 3) by ring.
        unfold Rminus.
        apply Rplus_lt_compat_l.
        apply Ropp_lt_contravar.
        exact Hsqrt_gt_3. }
    assert (Hbp_bound : forall m : nat, 0 < beta ^ m /\ beta ^ m <= 1).
    { intro m. induction m as [| m [Hpos Hle]].
      - simpl pow. split.
        + exact Rlt_0_1.
        + apply Rle_refl.
      - simpl pow. split.
        + apply Rmult_lt_0_compat; assumption.
        + apply (Rle_trans _ (1 * beta ^ m)).
          * apply Rmult_le_compat_r.
            -- apply Rlt_le. exact Hpos.
            -- apply Rlt_le. exact Hblt1.
          * rewrite Rmult_1_l. exact Hle. }
    assert (Hrec : forall m : nat,
      exists a b : Z,
        alpha ^ S m + beta ^ S m = IZR a /\
        alpha ^ S (S m) + beta ^ S (S m) = IZR b /\
        Z.Odd a /\
        Z.Odd b).
    { intro m. induction m as [| m [a [b [Ha [Hb [Hoa Hob]]]]]].
      - exists 5%Z, 21%Z. repeat split.
        + simpl pow.
          replace (alpha * 1 + beta * 1) with (alpha + beta) by ring.
          exact Hsum.
        + simpl pow.
          replace (alpha * (alpha * 1) + beta * (beta * 1))
            with ((alpha + beta) * (alpha + beta) - IZR 2 * (alpha * beta))
            by ring.
          rewrite Hsum, Hprod. ring.
        + exists 2%Z. reflexivity.
        + exists 10%Z. reflexivity.
      - exists b, (5 * b - 2 * a)%Z. repeat split.
        + exact Hb.
        + rewrite minus_IZR, !mult_IZR.
          rewrite <- Ha, <- Hb, <- Hsum, <- Hprod.
          simpl pow. ring.
        + exact Hob.
        + destruct Hob as [k Hk]. subst b.
          exists (5 * k - a + 2)%Z. ring. }
    destruct (Hrec n) as [a [_ [Ha [_ [Hoa _]]]]].
    destruct (Hbp_bound n) as [Hpos Hle].
    assert (Hbp_pos : 0 < beta ^ S n).
    { simpl pow. apply Rmult_lt_0_compat; assumption. }
    assert (Hbp_lt1 : beta ^ S n < 1).
    { simpl pow.
      apply (Rlt_le_trans _ (1 * beta ^ n)).
      - apply Rmult_lt_compat_r; assumption.
      - rewrite Rmult_1_l. exact Hle. }
    change (Z.Odd (Zceil (alpha ^ S n))).
    rewrite (Zceil_eq a (alpha ^ S n)).
    + exact Hoa.
    + split.
      * replace (alpha ^ S n) with (IZR a - beta ^ S n)
          by (rewrite <- Ha; ring).
        unfold Rminus.
        apply Rplus_lt_compat_l.
        apply Ropp_lt_contravar.
        exact Hbp_lt1.
      * replace (alpha ^ S n) with (IZR a - beta ^ S n)
          by (rewrite <- Ha; ring).
        replace (IZR a) with (IZR a - 0) at 2 by ring.
        unfold Rminus.
        apply Rplus_le_compat_l.
        apply Ropp_le_contravar.
        apply Rlt_le.
        exact Hbp_pos.
Qed.
```
