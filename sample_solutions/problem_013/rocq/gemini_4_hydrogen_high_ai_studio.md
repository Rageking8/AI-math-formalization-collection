# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `10 December 2026`\
Line count: `211`\
Turn count: `3`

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

Theorem ceil_floor_eq_solutions (x : R) (hx : 0 < x) :
    powerRZ x (Zceil x) = powerRZ (IZR (Zceil x)) (Zfloor x) + 1 <->
      x = sqrt 3 \/ x = Rpower 10 (/ 3).
Proof.
  assert (Hpow3 : Rpower 10 (/ 3) ^ 3 = 10).
  { rewrite <- Rpower_pow; [| unfold Rpower; apply exp_pos].
    rewrite Rpower_mult.
    replace (/ 3 * INR 3) with 1.
    - apply Rpower_1, IZR_lt; exact eq_refl.
    - replace (INR 3) with 3 by (simpl; ring).
      symmetry; apply Rinv_l, not_0_IZR; discriminate. }
  split.
  - intro Heq.
    assert (Hpow_lt : forall a b n, (0 < n)%nat -> 0 < a -> a < b -> a ^ n < b ^ n).
    { intros a b n Hn Ha Hab.
      induction n as [| n IH]; [exfalso; exact (Nat.lt_irrefl 0 Hn) |].
      destruct n as [| n'].
      - simpl; rewrite !Rmult_1_r; exact Hab.
      - simpl in *.
        eapply Rlt_trans.
        + apply Rmult_lt_compat_l; [exact Ha | apply IH, Nat.lt_0_succ].
        + apply Rmult_lt_compat_r; [| exact Hab].
          change (b * b ^ n') with (b ^ S n').
          apply pow_lt; eapply Rlt_trans; [exact Ha | exact Hab]. }
    assert (Hbound_aux : forall m n, (n <= m)%nat ->
      (INR m + 1) ^ n * INR m ^ 2 <=
      (INR m ^ 2 + INR n * INR m + INR n ^ 2) * INR m ^ n).
    { intros m n Hnm.
      induction n as [| n IH].
      - assert (Heq0 : (INR m + 1) ^ 0 * INR m ^ 2 =
                       (INR m ^ 2 + INR 0 * INR m + INR 0 ^ 2) * INR m ^ 0)
          by (simpl; ring).
        rewrite Heq0; apply Rle_refl.
      - assert (Hnm' : (n <= m)%nat)
          by (eapply Nat.le_trans; [apply Nat.le_succ_diag_r | exact Hnm]).
        specialize (IH Hnm').
        assert (Hm0 : 0 <= INR m) by apply pos_INR.
        assert (Hm1 : 0 <= INR m + 1)
          by (apply Rplus_le_le_0_compat; [exact Hm0 | apply Rle_0_1]).
        assert (Hstep1 : (INR m + 1) ^ S n * INR m ^ 2 <=
                         (INR m ^ 2 + INR n * INR m + INR n ^ 2) * INR m ^ n * (INR m + 1)).
        { replace ((INR m + 1) ^ S n * INR m ^ 2)
            with ((INR m + 1) ^ n * INR m ^ 2 * (INR m + 1)) by (simpl; ring).
          apply Rmult_le_compat_r; [exact Hm1 | exact IH]. }
        eapply Rle_trans; [exact Hstep1 |].
        assert (Hdiff : 0 <= (INR (S n) * INR m - INR n * INR n) * INR m ^ n).
        { apply Rmult_le_pos.
          - assert (HSn_m : INR (S n) <= INR m) by (apply le_INR; exact Hnm).
            assert (Hpos_Sn : 0 <= INR (S n)) by apply pos_INR.
            assert (Hsq : INR n * INR n <= INR (S n) * INR (S n))
              by (apply Rmult_le_compat; try apply pos_INR; apply le_INR, Nat.le_succ_diag_r).
            assert (Hprod : INR (S n) * INR (S n) <= INR (S n) * INR m)
              by (apply Rmult_le_compat_l; [exact Hpos_Sn | exact HSn_m]).
            assert (Hle2 : INR n * INR n <= INR (S n) * INR m)
              by (eapply Rle_trans; [exact Hsq | exact Hprod]).
            replace 0 with (INR n * INR n - INR n * INR n) by ring.
            apply Rplus_le_compat_r; exact Hle2.
          - apply pow_le; exact Hm0. }
        assert (Hident : (INR m ^ 2 + INR (S n) * INR m + INR (S n) ^ 2) * INR m ^ S n =
                        (INR m ^ 2 + INR n * INR m + INR n ^ 2) * INR m ^ n * (INR m + 1) +
                        (INR (S n) * INR m - INR n * INR n) * INR m ^ n).
        { rewrite S_INR; change (INR m ^ S n) with (INR m * INR m ^ n); ring. }
        rewrite Hident.
        rewrite <- (Rplus_0_r ((INR m ^ 2 + INR n * INR m + INR n ^ 2) * INR m ^ n * (INR m + 1))) at 1.
        apply Rplus_le_compat_l; exact Hdiff. }
    assert (Hfl0 : (0 <= Zfloor x)%Z) by (apply Zfloor_lub; apply Rlt_le; exact hx).
    destruct (IZN _ Hfl0) as [k Hk].
    destruct (Zfloor_bound x) as [Hfl_le Hfl_lt].
    rewrite Hk, <- INR_IZR_INZ in Hfl_le, Hfl_lt.
    destruct (Rle_lt_or_eq_dec _ _ Hfl_le) as [Hkx | Heqx].
    + assert (Hc : Zceil x = Z.of_nat (S k)).
      { apply Zceil_eq.
        rewrite <- INR_IZR_INZ, S_INR.
        split.
        - replace (INR k + 1 - 1) with (INR k) by ring; exact Hkx.
        - apply Rlt_le; exact Hfl_lt. }
      rewrite Hc, Hk in Heq.
      rewrite <- pow_powerRZ, <- INR_IZR_INZ, <- pow_powerRZ in Heq.
      destruct k as [| [| [| k']]].
      * exfalso.
        assert (Hx2 : x = 2).
        { rewrite <- (Rmult_1_r x); change (x * 1) with (x ^ 1).
          rewrite Heq; simpl; ring. }
        rewrite Hx2 in Hfl_lt.
        replace (INR 0 + 1) with 1 in Hfl_lt by (simpl; ring).
        exact (Rlt_irrefl 1 (Rlt_trans _ _ _ (IZR_lt 1 2 eq_refl) Hfl_lt)).
      * left; symmetry.
        apply sqrt_lem_1; [apply Rlt_le, IZR_lt; exact eq_refl | apply Rlt_le; exact hx |].
        replace (x * x) with (x ^ 2) by (simpl; ring).
        rewrite Heq; simpl; ring.
      * right.
        replace (INR 3 ^ 2 + 1) with 10 in Heq by (simpl; ring).
        assert (Hdiff : (x - Rpower 10 (/ 3)) *
                        (x * x + x * Rpower 10 (/ 3) + Rpower 10 (/ 3) * Rpower 10 (/ 3)) = 0).
        { replace ((x - Rpower 10 (/ 3)) *
                   (x * x + x * Rpower 10 (/ 3) + Rpower 10 (/ 3) * Rpower 10 (/ 3)))
            with (x ^ 3 - Rpower 10 (/ 3) ^ 3) by (simpl; ring).
          rewrite Heq, Hpow3; ring. }
        destruct (Rmult_integral _ _ Hdiff) as [Hz | Hpos].
        -- replace x with ((x - Rpower 10 (/ 3)) + Rpower 10 (/ 3)) by ring.
           rewrite Hz; ring.
        -- exfalso.
           assert (Hr0 : 0 < Rpower 10 (/ 3)) by (unfold Rpower; apply exp_pos).
           assert (Hsum : 0 < x * x + x * Rpower 10 (/ 3) + Rpower 10 (/ 3) * Rpower 10 (/ 3)).
           { apply Rplus_lt_0_compat; [apply Rplus_lt_0_compat |]; apply Rmult_lt_0_compat; assumption. }
           rewrite Hpos in Hsum.
           exact (Rlt_irrefl 0 Hsum).
      * exfalso.
        destruct k' as [| k''].
        -- replace (INR 4 ^ 3 + 1) with 65 in Heq by (simpl; ring).
           assert (Hlt_x : INR 3 ^ 4 < x ^ 4)
             by (apply Hpow_lt; [apply Nat.lt_0_succ | apply lt_0_INR, Nat.lt_0_succ | exact Hkx]).
           rewrite Heq in Hlt_x.
           replace (INR 3 ^ 4) with 81 in Hlt_x by (simpl; ring).
           exact (Rlt_irrefl 81 (Rlt_trans _ _ _ Hlt_x (IZR_lt 65 81 eq_refl))).
        -- set (m := S (S (S (S k'')))) in Hkx, Heq.
           assert (H4m : 4 <= INR m).
           { unfold m; repeat rewrite S_INR.
             replace (INR k'' + 1 + 1 + 1 + 1) with (INR k'' + 4) by ring.
             rewrite <- (Rplus_0_l 4) at 1.
             apply Rplus_le_compat_r, pos_INR. }
           assert (H1m : 1 <= INR m)
             by (eapply Rle_trans; [| exact H4m]; apply Rlt_le, IZR_lt; exact eq_refl).
           assert (H0m : 0 < INR m) by (unfold m; apply lt_0_INR, Nat.lt_0_succ).
           assert (Hbound_m : (INR m + 1) ^ m <= 3 * INR m ^ m).
           { apply (Rmult_le_reg_r (INR m ^ 2)); [apply pow_lt; exact H0m |].
             eapply Rle_trans; [apply Hbound_aux; apply Nat.le_refl |].
             replace ((INR m ^ 2 + INR m * INR m + INR m ^ 2) * INR m ^ m)
               with (3 * INR m ^ m * INR m ^ 2) by ring.
             apply Rle_refl. }
           assert (Hle_m : INR (S m) ^ m + 1 <= INR m ^ S m).
           { eapply Rle_trans.
             - rewrite S_INR; apply Rplus_le_compat_r; exact Hbound_m.
             - eapply Rle_trans.
               + apply Rplus_le_compat_l; apply pow_R1_Rle; exact H1m.
               + replace (3 * INR m ^ m + INR m ^ m) with (4 * INR m ^ m) by ring.
                 change (INR m ^ S m) with (INR m * INR m ^ m).
                 apply Rmult_le_compat_r; [apply pow_le, Rlt_le; exact H0m | exact H4m]. }
           assert (Hlt_x : INR m ^ S m < x ^ S m)
             by (apply Hpow_lt; [apply Nat.lt_0_succ | exact H0m | exact Hkx]).
           rewrite <- Heq in Hle_m.
           exact (Rlt_irrefl _ (Rle_lt_trans _ _ _ Hle_m Hlt_x)).
    + exfalso.
      assert (Hc : Zceil x = Z.of_nat k).
      { apply Zceil_eq.
        rewrite <- Heqx, INR_IZR_INZ.
        split; [| apply Rle_refl].
        replace (IZR (Z.of_nat k) - 1) with (IZR (Z.of_nat k) + (- 1)) by ring.
        rewrite <- (Rplus_0_r (IZR (Z.of_nat k))) at 2.
        apply Rplus_lt_compat_l, IZR_lt; exact eq_refl. }
      rewrite Hc, Hk in Heq.
      assert (Hxeq : IZR (Z.of_nat k) = x) by (rewrite <- INR_IZR_INZ; exact Heqx).
      rewrite Hxeq in Heq.
      assert (Hlt : powerRZ x (Z.of_nat k) < powerRZ x (Z.of_nat k) + 1).
      { rewrite <- (Rplus_0_r (powerRZ x (Z.of_nat k))) at 1.
        apply Rplus_lt_compat_l, Rlt_0_1. }
      rewrite <- Heq in Hlt.
      exact (Rlt_irrefl _ Hlt).
  - intros [Hx | Hx]; subst x.
    + assert (H1 : 1 < sqrt 3).
      { rewrite <- sqrt_1.
        apply sqrt_lt_1_alt.
        split; [apply Rle_0_1 | apply IZR_lt; exact eq_refl]. }
      assert (H2 : sqrt 3 < 2).
      { rewrite <- (sqrt_square 2); [| apply Rlt_le, Rlt_0_2].
        apply sqrt_lt_1_alt.
        split; [apply Rlt_le, IZR_lt; exact eq_refl |].
        replace (2 * 2) with 4 by ring.
        apply IZR_lt; exact eq_refl. }
      assert (Hf : Zfloor (sqrt 3) = 1%Z).
      { apply Zfloor_eq; split; [apply Rlt_le; exact H1 |].
        replace (IZR 1 + 1) with 2 by ring; exact H2. }
      assert (Hc : Zceil (sqrt 3) = 2%Z).
      { apply Zceil_eq; split; [| apply Rlt_le; exact H2].
        replace (IZR 2 - 1) with 1 by ring; exact H1. }
      rewrite Hc, Hf.
      replace (powerRZ (sqrt 3) 2) with (sqrt 3 ^ 2)
        by (rewrite pow_powerRZ; reflexivity).
      rewrite powerRZ_1, pow2_sqrt; [ring | apply Rlt_le, IZR_lt; exact eq_refl].
    + assert (H1 : 2 < Rpower 10 (/ 3)).
      { destruct (Rle_lt_dec (Rpower 10 (/ 3)) 2) as [Hle | Hlt]; [| exact Hlt].
        exfalso.
        assert (Hle3 : Rpower 10 (/ 3) ^ 3 <= 2 ^ 3)
          by (apply pow_incr; split; [unfold Rpower; apply Rlt_le, exp_pos | exact Hle]).
        rewrite Hpow3 in Hle3.
        replace (2 ^ 3) with 8 in Hle3 by (simpl; ring).
        exact (Rle_not_lt _ _ Hle3 (IZR_lt 8 10 eq_refl)). }
      assert (H2 : Rpower 10 (/ 3) < 3).
      { destruct (Rle_lt_dec 3 (Rpower 10 (/ 3))) as [Hle | Hlt]; [| exact Hlt].
        exfalso.
        assert (Hle3 : 3 ^ 3 <= Rpower 10 (/ 3) ^ 3)
          by (apply pow_incr; split; [apply Rlt_le, IZR_lt; exact eq_refl | exact Hle]).
        rewrite Hpow3 in Hle3.
        replace (3 ^ 3) with 27 in Hle3 by (simpl; ring).
        exact (Rle_not_lt _ _ Hle3 (IZR_lt 10 27 eq_refl)). }
      assert (Hf : Zfloor (Rpower 10 (/ 3)) = 2%Z).
      { apply Zfloor_eq; split; [apply Rlt_le; exact H1 |].
        replace (IZR 2 + 1) with 3 by ring; exact H2. }
      assert (Hc : Zceil (Rpower 10 (/ 3)) = 3%Z).
      { apply Zceil_eq; split; [| apply Rlt_le; exact H2].
        replace (IZR 3 - 1) with 2 by ring; exact H1. }
      rewrite Hc, Hf.
      replace (powerRZ (Rpower 10 (/ 3)) 3) with (Rpower 10 (/ 3) ^ 3)
        by (rewrite pow_powerRZ; reflexivity).
      replace (powerRZ (IZR 3) 2) with (IZR 3 ^ 2)
        by (rewrite pow_powerRZ; reflexivity).
      rewrite Hpow3; simpl; ring.
Qed.
```
