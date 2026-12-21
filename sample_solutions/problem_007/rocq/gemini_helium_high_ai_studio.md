# Gemini Helium High (AI Studio)

Model: `Gemini Helium High` (via AI Studio)\
Date: `21 December 2026`\
Line count: `158`\
Turn count: `7`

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
  pose (ds := fun k m => Nat.iter k (fun f m => m mod 10 + f (m / 10)) (fun _ => 0) m).
  assert (Hds_0_l : forall m, ds 0 m = 0).
  { intros m. reflexivity. }
  assert (Hds_S : forall k m, ds (S k) m = m mod 10 + ds k (m / 10)).
  { intros k m. reflexivity. }
  assert (Hds_0_r : forall k, ds k 0 = 0).
  { induction k as [| k IH].
    - apply Hds_0_l.
    - rewrite Hds_S, Nat.Div0.mod_0_l.
      rewrite Nat.div_0_l by discriminate.
      exact IH. }
  assert (Hds_1_le : forall k, ds k 1 <= 1).
  { intros [| k].
    - rewrite Hds_0_l. apply Nat.le_0_l.
    - rewrite Hds_S.
      rewrite Nat.mod_small, Nat.div_small by (apply Nat.ltb_lt; reflexivity).
      rewrite Hds_0_r, Nat.add_0_r.
      apply le_n. }
  assert (Hds_succ_eq : forall k m, m <= k -> ds (S k) m = ds k m).
  { induction k as [| k IH]; intros m Hm.
    - apply Nat.le_0_r in Hm. subst m.
      rewrite !Hds_0_r. reflexivity.
    - destruct m as [| m'].
      + rewrite !Hds_0_r. reflexivity.
      + rewrite (Hds_S (S k) (S m')), (Hds_S k (S m')).
        f_equal.
        apply IH.
        apply Nat.lt_succ_r.
        apply Nat.lt_le_trans with (S m'); [| exact Hm].
        apply Nat.div_lt.
        * apply Nat.lt_0_succ.
        * apply Nat.ltb_lt; reflexivity. }
  assert (Hds_le_eq : forall k1 k2 m, m <= k1 -> k1 <= k2 -> ds k1 m = ds k2 m).
  { intros k1 k2 m Hm Hle.
    induction Hle as [| k2 Hle IH].
    - reflexivity.
    - rewrite Hds_succ_eq.
      + exact IH.
      + exact (Nat.le_trans _ _ _ Hm Hle). }
  assert (Hds_le_S : forall k m, ds k m <= ds (S k) m).
  { induction k as [| k IH]; intros m.
    - rewrite Hds_0_l. apply Nat.le_0_l.
    - rewrite (Hds_S (S k) m), (Hds_S k m).
      apply Nat.add_le_mono_l.
      apply IH. }
  assert (Hds_add_le : forall k a b, ds k (a + b) <= ds k a + ds k b).
  { induction k as [| k IH]; intros a b.
    - rewrite !Hds_0_l. apply le_n.
    - assert (Hswap : forall p q r s, (p + q) + (r + s) = (p + r) + (q + s)).
      { intros p q r s.
        rewrite Nat.add_assoc, <- (Nat.add_assoc p q r), (Nat.add_comm q r),
                (Nat.add_assoc p r q), <- Nat.add_assoc.
        reflexivity. }
      set (qa := a / 10). set (ra := a mod 10).
      set (qb := b / 10). set (rb := b mod 10).
      assert (Ha : a = 10 * qa + ra) by (apply Nat.div_mod; discriminate).
      assert (Hb : b = 10 * qb + rb) by (apply Nat.div_mod; discriminate).
      assert (Hra : ra < 10) by (apply Nat.mod_upper_bound; discriminate).
      assert (Hrb : rb < 10) by (apply Nat.mod_upper_bound; discriminate).
      assert (Hab : a + b = (ra + rb) + (qa + qb) * 10).
      { rewrite Ha, Hb, Nat.mul_add_distr_r, (Nat.mul_comm qa 10), (Nat.mul_comm qb 10).
        rewrite (Nat.add_comm (10 * qa) ra), (Nat.add_comm (10 * qb) rb).
        apply Hswap. }
      rewrite !Hds_S.
      fold qa ra qb rb.
      rewrite (Hswap ra (ds k qa) rb (ds k qb)).
      destruct (Nat.lt_ge_cases (ra + rb) 10) as [Hlt | Hge].
      + rewrite Hab.
        rewrite (Nat.Div0.mod_add (ra + rb) (qa + qb) 10).
        rewrite (Nat.div_add (ra + rb) (qa + qb) 10) by discriminate.
        rewrite Nat.mod_small, Nat.div_small by exact Hlt.
        rewrite Nat.add_0_l.
        apply Nat.add_le_mono_l.
        apply IH.
      + set (c := ra + rb - 10).
        assert (Hc_eq : c + 10 = ra + rb) by (apply Nat.sub_add; exact Hge).
        assert (Hc_lt : c < 10).
        { apply (proj2 (Nat.add_lt_mono_r c 10 10)).
          rewrite Hc_eq.
          apply Nat.add_lt_mono; [exact Hra | exact Hrb]. }
        assert (Hab2 : a + b = c + (qa + qb + 1) * 10).
        { rewrite Hab, <- Hc_eq, (Nat.mul_add_distr_r (qa + qb) 1 10), Nat.mul_1_l,
                  (Nat.add_comm ((qa + qb) * 10) 10), Nat.add_assoc.
          reflexivity. }
        rewrite Hab2.
        rewrite (Nat.Div0.mod_add c (qa + qb + 1) 10).
        rewrite (Nat.div_add c (qa + qb + 1) 10) by discriminate.
        rewrite Nat.mod_small, Nat.div_small by exact Hc_lt.
        rewrite Nat.add_0_l, <- Hc_eq, <- (Nat.add_assoc c 10 (ds k qa + ds k qb)).
        apply Nat.add_le_mono_l.
        apply Nat.le_trans with (ds k (qa + qb) + ds k 1); [apply IH |].
        rewrite (Nat.add_comm (ds k (qa + qb)) (ds k 1)).
        apply Nat.add_le_mono.
        * apply Nat.le_trans with 1; [apply Hds_1_le | apply Nat.leb_le; reflexivity].
        * apply IH. }
  assert (Hds_mul_l_le : forall k r m, ds k (r * m) <= r * ds k m).
  { intros k r m.
    induction r as [| r IH].
    - rewrite Nat.mul_0_l, Hds_0_r. apply le_n.
    - cbn [Nat.mul].
      apply Nat.le_trans with (ds k m + ds k (r * m)).
      + apply Hds_add_le.
      + apply Nat.add_le_mono_l. exact IH. }
  assert (Hds_mul_le : forall k a b, ds k (a * b) <= ds k a * ds k b).
  { induction k as [| k IH]; intros a b.
    - rewrite !Hds_0_l. apply le_n.
    - set (qa := a / 10). set (ra := a mod 10).
      assert (Ha : a = 10 * qa + ra) by (apply Nat.div_mod; discriminate).
      assert (Hab : a * b = (qa * b) * 10 + ra * b).
      { rewrite Ha, Nat.mul_add_distr_r, (Nat.mul_comm 10 qa),
                <- Nat.mul_assoc, (Nat.mul_comm 10 b), Nat.mul_assoc.
        reflexivity. }
      rewrite Hab.
      apply Nat.le_trans with (ds (S k) ((qa * b) * 10) + ds (S k) (ra * b)).
      + apply Hds_add_le.
      + rewrite (Hds_S k ((qa * b) * 10)).
        rewrite (Nat.Div0.mod_mul (qa * b) 10).
        rewrite (Nat.div_mul (qa * b) 10) by discriminate.
        rewrite Nat.add_0_l.
        rewrite (Hds_S k a).
        fold qa ra.
        rewrite Nat.mul_add_distr_r, (Nat.add_comm (ra * ds (S k) b)).
        apply Nat.add_le_mono.
        * apply Nat.le_trans with (ds k qa * ds k b).
          -- apply IH.
          -- apply Nat.mul_le_mono_l. apply Hds_le_S.
        * apply Hds_mul_l_le. }
  assert (Hds_pow_le : forall k a y, ds k (a ^ y) <= (ds k a) ^ y).
  { intros k a y.
    induction y as [| y IH].
    - cbn [Nat.pow]. apply Hds_1_le.
    - cbn [Nat.pow].
      apply Nat.le_trans with (ds k a * ds k (a ^ y)).
      + apply Hds_mul_le.
      + apply Nat.mul_le_mono_l. exact IH. }
  assert (Hn_le_pow : n <= n ^ x).
  { destruct x as [| x'].
    - exact (False_ind _ (Nat.lt_irrefl 0 hx)).
    - cbn [Nat.pow].
      rewrite <- (Nat.mul_1_r n) at 1.
      apply Nat.mul_le_mono_l.
      induction x' as [| x'' IH].
      + cbn [Nat.pow]. apply le_n.
      + cbn [Nat.pow].
        rewrite <- (Nat.mul_1_l 1).
        apply Nat.mul_le_mono; [exact hn | exact (IH (Nat.lt_0_succ x''))]. }
  change (ds (n ^ x) (n ^ x) <= (ds n n) ^ x).
  rewrite (Hds_le_eq n (n ^ x) n (le_n n) Hn_le_pow).
  apply Hds_pow_le.
Qed.
```
