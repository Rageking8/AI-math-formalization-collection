# Gemini 4 Hydrogen High (AI Studio)

Model: `Gemini 4 Hydrogen High` (via AI Studio)\
Date: `4 December 2026`\
Line count: `146`\
Turn count: `3`

## Version

```txt
Rocq-Platform~9.1~2026.01
The Rocq Prover, version 9.1.0
compiled with OCaml 4.14.2
```

## Solution

```rocq
From Stdlib Require Import Arith.

Definition digit_sum n :=
  Nat.iter n (fun f m => m mod 10 + f (m / 10)) (fun _ => 0) n.

Theorem digit_sum_pow_le (n x : nat) (hn : 0 < n) (hx : 0 < x) :
    digit_sum (n ^ x) <= (digit_sum n) ^ x.
Proof.
  pose (ds := fun k m => Nat.iter k (fun f m0 => m0 mod 10 + f (m0 / 10)) (fun _ => 0) m).
  assert (Hds_eq : forall m, digit_sum m = ds m m) by (intro; reflexivity).
  assert (Hds_0 : forall m, ds 0 m = 0) by (intro; reflexivity).
  assert (Hds_S : forall k m, ds (S k) m = m mod 10 + ds k (m / 10)) by (intros; reflexivity).
  assert (Hds0 : forall k, ds k 0 = 0).
  { intro k. induction k as [|k IH].
    - apply Hds_0.
    - rewrite Hds_S. change (0 mod 10) with 0. change (0 / 10) with 0.
      rewrite IH. reflexivity. }
  assert (Hds1 : forall k, ds k 1 <= 1).
  { intro k. destruct k as [|k].
    - rewrite Hds_0. apply Nat.le_0_l.
    - rewrite Hds_S. change (1 mod 10) with 1. change (1 / 10) with 0.
      rewrite Hds0, Nat.add_0_r. apply Nat.le_refl. }
  assert (Hds_add : forall k a b, ds k (a + b) <= ds k a + ds k b).
  { intro k. induction k as [|k IH]; intros a b.
    - rewrite !Hds_0. apply Nat.le_0_l.
    - rewrite !Hds_S.
      assert (Hra : a mod 10 < 10) by (apply Nat.mod_upper_bound; discriminate).
      assert (Hrb : b mod 10 < 10) by (apply Nat.mod_upper_bound; discriminate).
      assert (Hab_eq : a + b = 10 * (a / 10 + b / 10) + (a mod 10 + b mod 10)).
      { rewrite Nat.mul_add_distr_l, <- Nat.add_assoc.
        rewrite (Nat.add_comm (10 * (b / 10)) (a mod 10 + b mod 10)).
        rewrite <- (Nat.add_assoc (a mod 10) (b mod 10) (10 * (b / 10))).
        rewrite (Nat.add_comm (b mod 10) (10 * (b / 10))).
        rewrite Nat.add_assoc.
        rewrite <- (Nat.div_mod_eq a 10), <- (Nat.div_mod_eq b 10).
        reflexivity. }
      destruct (Nat.lt_ge_cases (a mod 10 + b mod 10) 10) as [Hr | Hr].
      + assert (Hq : (a + b) / 10 = a / 10 + b / 10).
        { symmetry. apply Nat.div_unique with (r := a mod 10 + b mod 10); assumption. }
        assert (Hm : (a + b) mod 10 = a mod 10 + b mod 10).
        { symmetry. apply Nat.mod_unique with (q := a / 10 + b / 10); assumption. }
        rewrite Hq, Hm.
        apply Nat.le_trans with (m := a mod 10 + b mod 10 + (ds k (a / 10) + ds k (b / 10))).
        * apply Nat.add_le_mono_l. apply IH.
        * rewrite <- !Nat.add_assoc. apply Nat.add_le_mono_l.
          rewrite !Nat.add_assoc, (Nat.add_comm (b mod 10) (ds k (a / 10))).
          apply Nat.le_refl.
      + assert (Hrem_lt : a mod 10 + b mod 10 - 10 < 10).
        { apply (proj2 (Nat.add_lt_mono_r _ _ 10)).
          rewrite Nat.sub_add by exact Hr.
          rewrite Nat.lt_succ_r in Hra, Hrb.
          apply Nat.le_lt_trans with (m := 9 + 9).
          - apply Nat.add_le_mono; assumption.
          - repeat constructor. }
        assert (Hab_eq2 : a + b = 10 * (a / 10 + b / 10 + 1) + (a mod 10 + b mod 10 - 10)).
        { rewrite Hab_eq, (Nat.mul_add_distr_l 10 (a / 10 + b / 10) 1), Nat.mul_1_r, <- Nat.add_assoc.
          rewrite (Nat.add_comm 10 (a mod 10 + b mod 10 - 10)).
          rewrite Nat.sub_add by exact Hr. reflexivity. }
        assert (Hq : (a + b) / 10 = a / 10 + b / 10 + 1).
        { symmetry. apply Nat.div_unique with (r := a mod 10 + b mod 10 - 10); assumption. }
        assert (Hm : (a + b) mod 10 = a mod 10 + b mod 10 - 10).
        { symmetry. apply Nat.mod_unique with (q := a / 10 + b / 10 + 1); assumption. }
        rewrite Hq, Hm.
        apply Nat.le_trans with (m := (a mod 10 + b mod 10 - 10) + (ds k (a / 10) + ds k (b / 10) + 1)).
        * apply Nat.add_le_mono_l.
          apply Nat.le_trans with (m := ds k (a / 10 + b / 10) + ds k 1); [apply IH|].
          apply Nat.add_le_mono; [apply IH | apply Hds1].
        * rewrite (Nat.add_assoc (a mod 10 + b mod 10 - 10) (ds k (a / 10) + ds k (b / 10)) 1).
          rewrite (Nat.add_comm (a mod 10 + b mod 10 - 10) (ds k (a / 10) + ds k (b / 10))).
          rewrite <- (Nat.add_assoc (ds k (a / 10) + ds k (b / 10)) (a mod 10 + b mod 10 - 10) 1).
          apply Nat.le_trans with (m := ds k (a / 10) + ds k (b / 10) + (a mod 10 + b mod 10)).
          -- apply Nat.add_le_mono_l.
             apply Nat.le_trans with (m := (a mod 10 + b mod 10 - 10) + 10).
             ++ apply Nat.add_le_mono_l. repeat constructor.
             ++ rewrite Nat.sub_add by exact Hr. apply Nat.le_refl.
          -- rewrite (Nat.add_comm (ds k (a / 10) + ds k (b / 10)) (a mod 10 + b mod 10)).
             rewrite <- !Nat.add_assoc. apply Nat.add_le_mono_l.
             rewrite !Nat.add_assoc, (Nat.add_comm (b mod 10) (ds k (a / 10))).
             apply Nat.le_refl. }
  assert (Hds_stab : forall m k, m <= k -> ds k m = ds m m).
  { intro m. induction m as [m IHm] using lt_wf_ind.
    intros k Hmk. destruct m as [|m'].
    - rewrite Hds0, Hds_0. reflexivity.
    - destruct k as [|k'].
      + inversion Hmk.
      + rewrite <- Nat.succ_le_mono in Hmk.
        assert (Hdiv : S m' / 10 < S m').
        { apply Nat.div_lt; [apply Nat.lt_0_succ | repeat constructor]. }
        assert (Hdiv_le : S m' / 10 <= m') by (rewrite <- Nat.lt_succ_r; exact Hdiv).
        rewrite !Hds_S. f_equal.
        rewrite (IHm (S m' / 10) Hdiv k').
        * symmetry. apply IHm; assumption.
        * apply Nat.le_trans with (m := m'); assumption. }
  assert (Hsum_add : forall a b, digit_sum (a + b) <= digit_sum a + digit_sum b).
  { intros a b. rewrite !Hds_eq.
    rewrite <- (Hds_stab a (a + b)) by apply Nat.le_add_r.
    rewrite <- (Hds_stab b (a + b)) by apply Nat.le_add_l.
    apply Hds_add. }
  assert (Hsum_mul10 : forall m, digit_sum (10 * m) = digit_sum m).
  { intro m. rewrite !Hds_eq.
    rewrite <- (Hds_stab (10 * m) (S (10 * m))) by apply Nat.le_succ_diag_r.
    rewrite Hds_S.
    assert (Hq10 : (10 * m) / 10 = m).
    { symmetry. apply Nat.div_unique with (r := 0); [apply Nat.lt_0_succ | rewrite Nat.add_0_r; reflexivity]. }
    assert (Hm10 : (10 * m) mod 10 = 0).
    { symmetry. apply Nat.mod_unique with (q := m); [apply Nat.lt_0_succ | rewrite Nat.add_0_r; reflexivity]. }
    rewrite Hq10, Hm10, Nat.add_0_l.
    apply Hds_stab.
    rewrite <- (Nat.mul_1_l m) at 1. apply Nat.mul_le_mono_r. repeat constructor. }
  assert (Hsum_mul_r : forall a c, digit_sum (a * c) <= digit_sum a * c).
  { intros a c. induction c as [|c IH].
    - rewrite !Nat.mul_0_r, Hds_eq, Hds_0. apply Nat.le_refl.
    - rewrite !Nat.mul_succ_r.
      apply Nat.le_trans with (m := digit_sum (a * c) + digit_sum a).
      + apply Hsum_add.
      + apply Nat.add_le_mono_r. exact IH. }
  assert (Hsum_step : forall b, 0 < b -> digit_sum b = b mod 10 + digit_sum (b / 10)).
  { intros [|b'] Hb.
    - inversion Hb.
    - rewrite !Hds_eq, Hds_S. f_equal. apply Hds_stab.
      rewrite <- Nat.lt_succ_r. apply Nat.div_lt; [apply Nat.lt_0_succ | repeat constructor]. }
  assert (Hsum_mul : forall a b, digit_sum (a * b) <= digit_sum a * digit_sum b).
  { intros a b. induction b as [b IHb] using lt_wf_ind.
    destruct b as [|b'].
    - rewrite !Nat.mul_0_r, Hds_eq, Hds_0. apply Nat.le_refl.
    - rewrite (Nat.div_mod_eq (S b') 10) at 1.
      rewrite Nat.mul_add_distr_l.
      apply Nat.le_trans with (m := digit_sum (a * (10 * (S b' / 10))) + digit_sum (a * (S b' mod 10))).
      + apply Hsum_add.
      + rewrite (Nat.mul_comm a (10 * (S b' / 10))), <- Nat.mul_assoc, (Nat.mul_comm (S b' / 10) a).
        rewrite Hsum_mul10.
        apply Nat.le_trans with (m := digit_sum a * digit_sum (S b' / 10) + digit_sum a * (S b' mod 10)).
        * apply Nat.add_le_mono.
          -- apply IHb. apply Nat.div_lt; [apply Nat.lt_0_succ | repeat constructor].
          -- apply Hsum_mul_r.
        * rewrite <- Nat.mul_add_distr_l, (Nat.add_comm (digit_sum (S b' / 10)) (S b' mod 10)).
          rewrite <- Hsum_step by apply Nat.lt_0_succ.
          apply Nat.le_refl. }
  clear hn hx.
  induction x as [|x' IH].
  - rewrite !Nat.pow_0_r, Hds_eq. apply Hds1.
  - rewrite !Nat.pow_succ_r by apply Nat.le_0_l.
    apply Nat.le_trans with (m := digit_sum n * digit_sum (n ^ x')).
    + apply Hsum_mul.
    + apply Nat.mul_le_mono_l. exact IH.
Qed.
```
