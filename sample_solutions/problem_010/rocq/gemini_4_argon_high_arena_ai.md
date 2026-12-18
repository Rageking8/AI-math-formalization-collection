# Gemini 4 Argon High (Arena AI)

Model: `gemini-4-argon-high` (via Arena AI)\
Date: `29 November 2026`\
Line count: `41`\
Turn count: `1`

## Note

This solution uses `vm_compute`.

## Version

```txt
Rocq-Platform~9.1~2026.01
The Rocq Prover, version 9.1.0
compiled with OCaml 4.14.2
```

## Solution

```rocq
From Stdlib Require Import Arith.

Theorem no_nat_cube_sum_mod_eq (x y : nat) :
    (((x ^ 3 + y ^ 3) mod 18) mod 17) <> 15.
Proof.
  assert (Hmul : forall a b, (a * b) mod 18 = (a mod 18 * (b mod 18)) mod 18).
  { intros a b. apply Nat.mul_mod. discriminate. }
  assert (Hmod : forall a, (a mod 18) mod 18 = a mod 18).
  { intros a. apply Nat.mod_mod. discriminate. }
  assert (Hmul_l : forall a b, (a mod 18 * b) mod 18 = (a * b) mod 18).
  { intros a b. rewrite (Hmul (a mod 18) b), Hmod, <- Hmul. reflexivity. }
  assert (Hmul_r : forall a b, (a * (b mod 18)) mod 18 = (a * b) mod 18).
  { intros a b. rewrite (Hmul a (b mod 18)), Hmod, <- Hmul. reflexivity. }
  assert (Hcube : forall a, ((a mod 18) ^ 3) mod 18 = (a ^ 3) mod 18).
  { intros a. cbn [Nat.pow].
    assert (H1 : (a mod 18 * 1) mod 18 = (a * 1) mod 18) by apply Hmul_l.
    assert (H2 : (a mod 18 * (a mod 18 * 1)) mod 18 = (a * (a * 1)) mod 18).
    { transitivity ((a mod 18 * ((a mod 18 * 1) mod 18)) mod 18).
      - symmetry. apply Hmul_r.
      - rewrite H1, Hmul_r, Hmul_l. reflexivity. }
    transitivity ((a mod 18 * ((a mod 18 * (a mod 18 * 1)) mod 18)) mod 18).
    - symmetry. apply Hmul_r.
    - rewrite H2, Hmul_r, Hmul_l. reflexivity. }
  assert (Hsum : (x ^ 3 + y ^ 3) mod 18 = ((x mod 18) ^ 3 + (y mod 18) ^ 3) mod 18).
  { rewrite (Nat.add_mod (x ^ 3) (y ^ 3) 18) by discriminate.
    rewrite <- (Hcube x), <- (Hcube y).
    symmetry. apply Nat.add_mod. discriminate. }
  rewrite Hsum.
  assert (Hx : (x mod 18 <? 18) = true).
  { apply (proj2 (Nat.ltb_lt _ _)), Nat.mod_upper_bound. discriminate. }
  assert (Hy : (y mod 18 <? 18) = true).
  { apply (proj2 (Nat.ltb_lt _ _)), Nat.mod_upper_bound. discriminate. }
  generalize (x mod 18) Hx (y mod 18) Hy.
  clear.
  intros a Ha b Hb.
  do 18 (destruct a as [|a]; [
    do 18 (destruct b as [|b]; [
      intros H; vm_compute in H; discriminate H
    | ]); discriminate Hb
  | ]); discriminate Ha.
Qed.
```
