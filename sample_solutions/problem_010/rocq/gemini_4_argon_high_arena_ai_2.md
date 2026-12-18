# Gemini 4 Argon High (Arena AI)

Model: `gemini-4-argon-high` (via Arena AI)\
Date: `29 November 2026`\
Line count: `36`\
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
  assert (Hadd : forall a b, (a + b) mod 18 = (a mod 18 + b mod 18) mod 18).
  { intros a b. rewrite Nat.add_mod; try discriminate; reflexivity. }
  assert (Hmul : forall a b, (a * b) mod 18 = (a mod 18 * (b mod 18)) mod 18).
  { intros a b. rewrite Nat.mul_mod; try discriminate; reflexivity. }
  assert (Hmod : forall a, (a mod 18) mod 18 = a mod 18).
  { intro a. rewrite Nat.mod_mod; try discriminate; reflexivity. }
  assert (Hcube : forall z, (z ^ 3) mod 18 = ((z mod 18) ^ 3) mod 18).
  { intro z. cbn [Nat.pow].
    rewrite (Hmul z (z * (z * 1))).
    rewrite (Hmul z (z * 1)).
    rewrite (Hmul z 1).
    rewrite (Hmul (z mod 18) (z mod 18 * (z mod 18 * 1))).
    rewrite (Hmul (z mod 18) (z mod 18 * 1)).
    rewrite (Hmul (z mod 18) 1).
    rewrite (Hmod z).
    reflexivity. }
  rewrite (Hadd (x ^ 3) (y ^ 3)).
  rewrite (Hcube x), (Hcube y).
  assert (Ha : (x mod 18 <? 18) = true).
  { rewrite Nat.ltb_lt. apply Nat.mod_upper_bound. discriminate. }
  assert (Hb : (y mod 18 <? 18) = true).
  { rewrite Nat.ltb_lt. apply Nat.mod_upper_bound. discriminate. }
  set (a := x mod 18) in *.
  set (b := y mod 18) in *.
  clearbody a b.
  do 18 (destruct a as [|a]; [
    do 18 (destruct b as [|b]; [ vm_compute; discriminate | ]);
    vm_compute in Hb; discriminate
  | ]).
  vm_compute in Ha; discriminate.
Qed.
```
