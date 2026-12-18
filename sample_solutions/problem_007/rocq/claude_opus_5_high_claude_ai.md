# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `4 December 2026`\
Line count: `304`\
Turn count: `1`

## Version

```txt
Rocq-Platform~9.1~2026.01
The Rocq Prover, version 9.1.0
compiled with OCaml 4.14.2
```

## Solution

```rocq
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.

Definition digit_sum n :=
  Nat.iter n (fun f m => m mod 10 + f (m / 10)) (fun _ => 0) n.

(* ================================================================== *)
(* 1. Division by ten, straight from the definition of Nat.divmod.     *)
(*    Nat.div x 10 = fst (Nat.divmod x 9 0 9)                          *)
(*    Nat.modulo x 10 = 9 - snd (Nat.divmod x 9 0 9)                   *)
(* ================================================================== *)

Lemma divmod_spec_10 : forall x q u,
  u <= 9 ->
  x + 10 * q + (9 - u)
    = 10 * fst (Nat.divmod x 9 q u) + (9 - snd (Nat.divmod x 9 q u))
  /\ snd (Nat.divmod x 9 q u) <= 9.
Proof.
  intros x. induction x as [| x IH]; intros q u Hu.
  - assert (E1 : fst (Nat.divmod 0 9 q u) = q) by reflexivity.
    assert (E2 : snd (Nat.divmod 0 9 q u) = u) by reflexivity.
    rewrite E1. rewrite E2. split; lia.
  - destruct u as [| u].
    + assert (E1 : fst (Nat.divmod (S x) 9 q 0) = fst (Nat.divmod x 9 (S q) 9))
        by reflexivity.
      assert (E2 : snd (Nat.divmod (S x) 9 q 0) = snd (Nat.divmod x 9 (S q) 9))
        by reflexivity.
      rewrite E1. rewrite E2.
      assert (H9 : 9 <= 9) by lia.
      destruct (IH (S q) 9 H9) as [E B]. split; lia.
    + assert (E1 : fst (Nat.divmod (S x) 9 q (S u)) = fst (Nat.divmod x 9 q u))
        by reflexivity.
      assert (E2 : snd (Nat.divmod (S x) 9 q (S u)) = snd (Nat.divmod x 9 q u))
        by reflexivity.
      rewrite E1. rewrite E2.
      assert (Hu' : u <= 9) by lia.
      destruct (IH q u Hu') as [E B]. split; lia.
Qed.

Lemma split10 : forall n, n = 10 * (n / 10) + n mod 10 /\ n mod 10 < 10.
Proof.
  intros n.
  assert (Hd : n / 10 = fst (Nat.divmod n 9 0 9)) by reflexivity.
  assert (Hm : n mod 10 = 9 - snd (Nat.divmod n 9 0 9)) by reflexivity.
  assert (H9 : 9 <= 9) by lia.
  destruct (divmod_spec_10 n 0 9 H9) as [E B].
  rewrite Hd. rewrite Hm. split; lia.
Qed.

Lemma div10_add : forall q r, r < 10 ->
  (10 * q + r) / 10 = q /\ (10 * q + r) mod 10 = r.
Proof.
  intros q r Hr. destruct (split10 (10 * q + r)) as [E B]. split; lia.
Qed.

(* ================================================================== *)
(* 2. digit_sum, as a function satisfying the base-10 recurrence.      *)
(* ================================================================== *)

Definition ds (k n : nat) : nat :=
  Nat.iter k (fun f m => m mod 10 + f (m / 10)) (fun _ => 0) n.

Definition DS (n : nat) : nat := ds n n.

Lemma digit_sum_DS : forall n, digit_sum n = DS n.
Proof. intros n. reflexivity. Qed.

Lemma ds_0 : forall n, ds 0 n = 0.
Proof. intros n. reflexivity. Qed.

Lemma ds_S : forall k n, ds (S k) n = n mod 10 + ds k (n / 10).
Proof. intros k n. reflexivity. Qed.

Lemma DS_0 : DS 0 = 0.
Proof. reflexivity. Qed.

Lemma ds_zero : forall k, ds k 0 = 0.
Proof.
  intros k. induction k as [| k IH].
  - apply ds_0.
  - rewrite (ds_S k 0).
    assert (E1 : 0 mod 10 = 0) by reflexivity.
    assert (E2 : 0 / 10 = 0) by reflexivity.
    rewrite E1. rewrite E2. rewrite IH. reflexivity.
Qed.

(* enough iterations is as good as more iterations *)
Lemma ds_stab : forall k j n, k <= j -> n < 10 ^ k -> ds j n = ds k n.
Proof.
  intros k. induction k as [| k IH]; intros j n Hkj Hn.
  - assert (E : 10 ^ 0 = 1) by reflexivity.
    rewrite E in Hn.
    assert (En : n = 0) by lia. subst n.
    rewrite (ds_zero j). rewrite (ds_zero 0). reflexivity.
  - destruct j as [| j].
    + lia.
    + rewrite (ds_S j n). rewrite (ds_S k n).
      assert (H : ds j (n / 10) = ds k (n / 10)).
      { apply IH.
        - lia.
        - destruct (split10 n) as [E B].
          assert (Hp : 10 ^ S k = 10 * 10 ^ k) by reflexivity.
          lia. }
      rewrite H. reflexivity.
Qed.

Lemma lt_pow10 : forall n, n < 10 ^ n.
Proof.
  intros n. induction n as [| n IH].
  - assert (E : 10 ^ 0 = 1) by reflexivity. lia.
  - assert (E : 10 ^ S n = 10 * 10 ^ n) by reflexivity. lia.
Qed.

Lemma ds_DS : forall k n, n <= k -> ds k n = DS n.
Proof.
  intros k n H. unfold DS. apply ds_stab.
  - exact H.
  - apply lt_pow10.
Qed.

Lemma DS_rec : forall n, DS n = n mod 10 + DS (n / 10).
Proof.
  intros n. destruct n as [| m].
  - assert (E1 : 0 mod 10 = 0) by reflexivity.
    assert (E2 : 0 / 10 = 0) by reflexivity.
    rewrite E1. rewrite E2. rewrite DS_0. reflexivity.
  - assert (E : DS (S m) = ds (S m) (S m)) by reflexivity.
    rewrite E. rewrite (ds_S m (S m)).
    assert (H : ds m (S m / 10) = DS (S m / 10)).
    { apply ds_DS. destruct (split10 (S m)) as [E1 B1]. lia. }
    rewrite H. reflexivity.
Qed.

Lemma DS_split : forall q r, r < 10 -> DS (10 * q + r) = r + DS q.
Proof.
  intros q r Hr.
  destruct (div10_add q r Hr) as [Hd Hm].
  rewrite (DS_rec (10 * q + r)). rewrite Hd. rewrite Hm. reflexivity.
Qed.

(* ================================================================== *)
(* 3. A few arithmetic facts (kept self-contained).                    *)
(* ================================================================== *)

Lemma mul_0_r' : forall a : nat, a * 0 = 0.
Proof.
  intros a. induction a as [| a IH].
  - reflexivity.
  - assert (E : S a * 0 = 0 + a * 0) by reflexivity.
    rewrite E. rewrite IH. reflexivity.
Qed.

Lemma mul_succ_r' : forall a b : nat, a * S b = a + a * b.
Proof.
  intros a. induction a as [| a IH]; intros b.
  - reflexivity.
  - assert (E1 : S a * S b = S b + a * S b) by reflexivity.
    assert (E2 : S a * b = b + a * b) by reflexivity.
    rewrite E1. rewrite E2. rewrite (IH b). lia.
Qed.

Lemma mul_dist_l : forall a u v : nat, a * (u + v) = a * u + a * v.
Proof.
  intros a. induction a as [| a IH]; intros u v.
  - reflexivity.
  - assert (E1 : S a * (u + v) = (u + v) + a * (u + v)) by reflexivity.
    assert (E2 : S a * u = u + a * u) by reflexivity.
    assert (E3 : S a * v = v + a * v) by reflexivity.
    rewrite E1. rewrite E2. rewrite E3. rewrite (IH u v). lia.
Qed.

Lemma mul_split : forall a q r : nat, a * (10 * q + r) = 10 * (a * q) + a * r.
Proof.
  intros a. induction a as [| a IH]; intros q r.
  - reflexivity.
  - assert (E1 : S a * (10 * q + r) = (10 * q + r) + a * (10 * q + r))
      by reflexivity.
    assert (E2 : S a * q = q + a * q) by reflexivity.
    assert (E3 : S a * r = r + a * r) by reflexivity.
    rewrite E1. rewrite E2. rewrite E3. rewrite (IH q r). lia.
Qed.

Lemma mul_le_l : forall p u v : nat, u <= v -> p * u <= p * v.
Proof.
  intros p. induction p as [| p IH]; intros u v H.
  - assert (E1 : 0 * u = 0) by reflexivity.
    assert (E2 : 0 * v = 0) by reflexivity.
    rewrite E1. rewrite E2. lia.
  - assert (E1 : S p * u = u + p * u) by reflexivity.
    assert (E2 : S p * v = v + p * v) by reflexivity.
    rewrite E1. rewrite E2.
    assert (H1 := IH u v H). lia.
Qed.

(* ================================================================== *)
(* 4. Subadditivity (with carry) and submultiplicativity.             *)
(* ================================================================== *)

Lemma DS_add_carry : forall N a b c,
  a + b + c <= N -> c <= 1 -> DS (a + b + c) <= DS a + DS b + c.
Proof.
  intros N. induction N as [| N IH]; intros a b c HN Hc.
  - assert (Ea : a = 0) by lia.
    assert (Eb : b = 0) by lia.
    assert (Ec : c = 0) by lia.
    subst a. subst b. subst c.
    assert (E : DS (0 + 0 + 0) = 0) by reflexivity.
    rewrite E. lia.
  - destruct (split10 a) as [Ea Ba].
    destruct (split10 b) as [Eb Bb].
    destruct (split10 (a mod 10 + b mod 10 + c)) as [Et Bt].
    assert (Esum : a + b + c =
      10 * (a / 10 + b / 10 + (a mod 10 + b mod 10 + c) / 10)
      + (a mod 10 + b mod 10 + c) mod 10) by lia.
    assert (Hrec : DS (a / 10 + b / 10 + (a mod 10 + b mod 10 + c) / 10)
      <= DS (a / 10) + DS (b / 10) + (a mod 10 + b mod 10 + c) / 10).
    { apply IH; lia. }
    assert (HS : DS (10 * (a / 10 + b / 10 + (a mod 10 + b mod 10 + c) / 10)
                     + (a mod 10 + b mod 10 + c) mod 10)
                 = (a mod 10 + b mod 10 + c) mod 10
                   + DS (a / 10 + b / 10 + (a mod 10 + b mod 10 + c) / 10)).
    { apply DS_split. lia. }
    assert (HA := DS_rec a).
    assert (HB := DS_rec b).
    rewrite Esum. rewrite HS. lia.
Qed.

Lemma DS_add : forall a b, DS (a + b) <= DS a + DS b.
Proof.
  intros a b.
  assert (H : DS (a + b + 0) <= DS a + DS b + 0).
  { apply (DS_add_carry (a + b + 0)); lia. }
  assert (E : a + b + 0 = a + b) by lia.
  rewrite E in H. lia.
Qed.

Lemma DS_mul_small : forall d a, DS (a * d) <= d * DS a.
Proof.
  intros d. induction d as [| d IH]; intros a.
  - assert (E1 : a * 0 = 0) by (apply mul_0_r').
    rewrite E1. rewrite DS_0. lia.
  - assert (E1 : a * S d = a + a * d) by (apply mul_succ_r').
    assert (E2 : S d * DS a = DS a + d * DS a) by reflexivity.
    rewrite E1. rewrite E2.
    assert (H1 := DS_add a (a * d)).
    assert (H2 := IH a).
    lia.
Qed.

Lemma DS_mul : forall N a b, b <= N -> DS (a * b) <= DS a * DS b.
Proof.
  intros N. induction N as [| N IH]; intros a b HN.
  - assert (Eb : b = 0) by lia. subst b.
    assert (E1 : a * 0 = 0) by (apply mul_0_r').
    rewrite E1. rewrite DS_0. lia.
  - destruct (split10 b) as [Eb Bb].
    assert (Hab : a * b = 10 * (a * (b / 10)) + a * (b mod 10)).
    { assert (E := mul_split a (b / 10) (b mod 10)).
      rewrite <- Eb in E. exact E. }
    assert (H1 : DS (10 * (a * (b / 10)) + a * (b mod 10))
                 <= DS (10 * (a * (b / 10))) + DS (a * (b mod 10))).
    { apply DS_add. }
    assert (H2 : DS (10 * (a * (b / 10))) = 0 + DS (a * (b / 10))).
    { assert (T : DS (10 * (a * (b / 10)) + 0) = 0 + DS (a * (b / 10))).
      { apply DS_split. lia. }
      assert (T2 : 10 * (a * (b / 10)) + 0 = 10 * (a * (b / 10))) by lia.
      rewrite T2 in T. exact T. }
    assert (H3 : DS (a * (b mod 10)) <= b mod 10 * DS a).
    { apply DS_mul_small. }
    assert (H4 : DS (a * (b / 10)) <= DS a * DS (b / 10)).
    { apply (IH a (b / 10)). lia. }
    assert (H5 := DS_rec b).
    rewrite Hab. rewrite H5.
    rewrite (mul_dist_l (DS a) (b mod 10) (DS (b / 10))).
    lia.
Qed.

(* ================================================================== *)
(* 5. The theorem.                                                     *)
(* ================================================================== *)

Lemma DS_pow : forall n x, DS (n ^ x) <= DS n ^ x.
Proof.
  intros n x. induction x as [| x IH].
  - assert (E1 : n ^ 0 = 1) by reflexivity.
    assert (E2 : DS n ^ 0 = 1) by reflexivity.
    assert (E3 : DS 1 = 1) by reflexivity.
    rewrite E1. rewrite E2. rewrite E3. lia.
  - assert (E1 : n ^ S x = n * n ^ x) by reflexivity.
    assert (E2 : DS n ^ S x = DS n * DS n ^ x) by reflexivity.
    rewrite E1. rewrite E2.
    assert (H1 : DS (n * n ^ x) <= DS n * DS (n ^ x)).
    { apply (DS_mul (n ^ x)). lia. }
    assert (H2 : DS n * DS (n ^ x) <= DS n * DS n ^ x).
    { apply mul_le_l. exact IH. }
    lia.
Qed.

Theorem digit_sum_pow_le (n x : nat) (hn : 0 < n) (hx : 0 < x) :
    digit_sum (n ^ x) <= (digit_sum n) ^ x.
Proof.
  rewrite (digit_sum_DS (n ^ x)). rewrite (digit_sum_DS n).
  apply DS_pow.
Qed.
```
