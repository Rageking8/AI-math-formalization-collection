# Gemini Helium High (AI Studio)

Model: `Gemini Helium High` (via AI Studio)\
Date: `20 December 2026`\
Line count: `65`\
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

Theorem sin_mul_upper_bound : forall x y z : R,
    x + y + z = PI ->
      sin x * sin y * sin z <= 3 * sqrt 3 / 8.
Proof.
  intros x y z Hsum.
  assert (Hkey : forall s c : R,
             Rsqr s + Rsqr c = 1 ->
             4 * (s * (1 + c)) <= 3 * sqrt 3).
  { intros s c Hsc.
    apply Rsqr_incr_0_var.
    - assert (Hs : Rsqr s = 1 - Rsqr c).
      { apply Rplus_eq_reg_r with (Rsqr c). rewrite Hsc. ring. }
      apply Rplus_le_reg_r with (- Rsqr (4 * (s * (1 + c)))).
      replace (Rsqr (4 * (s * (1 + c))) + - Rsqr (4 * (s * (1 + c)))) with 0 by ring.
      replace (Rsqr (3 * sqrt 3) + - Rsqr (4 * (s * (1 + c))))
        with (Rsqr (2 * c - 1) * (Rsqr (2 * c + 3) + 2)).
      + apply Rmult_le_pos.
        * apply Rle_0_sqr.
        * apply Rplus_le_le_0_compat.
          -- apply Rle_0_sqr.
          -- apply Rlt_le, (IZR_lt 0 2); reflexivity.
      + repeat rewrite Rsqr_mult.
        rewrite Rsqr_sqrt; [| apply Rlt_le, (IZR_lt 0 3); reflexivity].
        rewrite Hs.
        unfold Rsqr; ring.
    - apply Rmult_le_pos.
      + apply Rlt_le, (IZR_lt 0 3); reflexivity.
      + apply sqrt_pos. }
  apply Rmult_le_reg_r with 8; [apply (IZR_lt 0 8); reflexivity |].
  assert (Hrhs : 3 * sqrt 3 / 8 * 8 = 3 * sqrt 3).
  { unfold Rdiv.
    rewrite Rmult_assoc, Rinv_l.
    - apply Rmult_1_r.
    - apply not_eq_sym, Rlt_not_eq, (IZR_lt 0 8); reflexivity. }
  rewrite Hrhs; clear Hrhs.
  assert (Hprod : sin x * sin y * sin z * 8 = 4 * (sin z * (cos (x - y) + cos z))).
  { assert (Hxy : x + y = PI - z).
    { apply Rplus_eq_reg_r with z. rewrite Hsum. ring. }
    assert (Hcz : cos (x + y) = - cos z).
    { rewrite Hxy, cos_minus, cos_PI, sin_PI. ring. }
    assert (H1 : cos (x - y) - cos (x + y) = 2 * sin x * sin y).
    { rewrite cos_minus, cos_plus. ring. }
    assert (H2sin : 2 * sin x * sin y = cos (x - y) + cos z).
    { rewrite <- H1, Hcz. ring. }
    rewrite <- H2sin. ring. }
  rewrite Hprod; clear Hprod.
  destruct (COS_bound (x - y)) as [Hcb_l Hcb_u].
  destruct (Rle_or_lt 0 (sin z)) as [Hsin_pos | Hsin_neg].
  - apply Rle_trans with (4 * (sin z * (1 + cos z))).
    + apply Rmult_le_compat_l; [apply Rlt_le, (IZR_lt 0 4); reflexivity |].
      apply Rmult_le_compat_l; [exact Hsin_pos |].
      apply Rplus_le_compat_r; exact Hcb_u.
    + apply Hkey, sin2_cos2.
  - apply Rle_trans with (4 * ((- sin z) * (1 + - cos z))).
    + apply Rmult_le_compat_l; [apply Rlt_le, (IZR_lt 0 4); reflexivity |].
      replace ((- sin z) * (1 + - cos z)) with (sin z * (-1 + cos z)) by ring.
      apply Rmult_le_compat_neg_l; [apply Rlt_le; exact Hsin_neg |].
      apply Rplus_le_compat_r; exact Hcb_l.
    + apply Hkey.
      repeat rewrite <- Rsqr_neg.
      apply sin2_cos2.
Qed.
```
