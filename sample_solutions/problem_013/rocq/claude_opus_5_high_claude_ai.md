# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `10 December 2026`\
Line count: `143`\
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
From Stdlib Require Import Lia Lra ZArith.
Open Scope R_scope.

Theorem ceil_floor_eq_solutions (x : R) (hx : 0 < x) :
    powerRZ x (Zceil x) = powerRZ (IZR (Zceil x)) (Zfloor x) + 1 <->
      x = sqrt 3 \/ x = Rpower 10 (/ 3).
Proof.
(* Maths: write n = Zceil x.  If x is an integer the equation reads t = t+1.
   Otherwise Zceil x = Zfloor x + 1 =: m+1 and the equation is
      x^(m+1) = (m+1)^m + 1,   with  m < x < m+1,  m >= 0.
   m = 0 forces x = 2 (impossible, x < 1); m = 1 gives x^2 = 3, i.e. x = sqrt 3;
   m = 2 gives x^3 = 10, i.e. x = 10^(1/3);  for m >= 3 we have
      x^(m+1) > m^(m+1) > (m+1)^m + 1,  because (m+1)^m < m^(m+1) for m >= 3
   (proved by induction, using (N+1)^2 > N*(N+2)), so there is no solution.
*)
(* ---- small powerRZ computations ---- *)
assert (P0 : forall y:R, powerRZ y 0 = 1) by reflexivity.
assert (P1 : forall y:R, powerRZ y 1 = y) by (intro y; unfold powerRZ; simpl; ring).
assert (P2 : forall y:R, powerRZ y 2 = y * y) by (intro y; unfold powerRZ; simpl; ring).
assert (P3 : forall y:R, powerRZ y 3 = y * (y * y)) by (intro y; unfold powerRZ; simpl; ring).
(* ---- strict monotonicity of pow in the base ---- *)
assert (LPOW : forall (n:nat) (a b:R), 0 <= a -> a < b -> a ^ (S n) < b ^ (S n)).
{ induction n; intros a b Ha Hab.
  - simpl. lra.
  - change (a * a ^ S n < b * b ^ S n).
    apply Rmult_le_0_lt_compat; try assumption.
    + apply pow_le; assumption.
    + apply IHn; assumption. }
assert (CUBE : forall a b:R, 0 < a -> 0 < b -> a*(a*a) = b*(b*b) -> a = b).
{ intros a b Ha Hb Hab.
  destruct (Rtotal_order a b) as [H|[H|H]]; [|exact H|]; exfalso.
  - assert (H2 : a*a < b*b) by nra.
    nra.
  - assert (H2 : b*b < a*a) by nra.
    nra. }
(* ---- (N+1)^N < N^(N+1) for N >= 3 ---- *)
assert (LKEY : forall n : nat,
   ((3 + Z.of_nat n + 1)^(3 + Z.of_nat n) < (3 + Z.of_nat n)^(3 + Z.of_nat n + 1))%Z).
{ induction n.
  - simpl. reflexivity.
  - rewrite Nat2Z.inj_succ.
    set (N := (3 + Z.of_nat n)%Z) in *.
    assert (HN : (3 <= N)%Z) by (unfold N; lia).
    replace (3 + Z.succ (Z.of_nat n))%Z with (N + 1)%Z
      by (unfold N; lia).
    replace (N + 1 + 1)%Z with (N + 2)%Z by lia.
    assert (Hp : (0 < (N+1)^N)%Z) by (apply Z.pow_pos_nonneg; lia).
    assert (H0 : (0 <= N*(N+2))%Z) by (apply Z.mul_nonneg_nonneg; lia).
    assert (H2 : ((N*(N+2))^(N+1) < ((N+1)*(N+1))^(N+1))%Z).
    { apply Z.pow_lt_mono_l;
        [lia | split; [exact H0 | lia]]. }
    rewrite !Z.pow_mul_l in H2.
    assert (H3 : ((N+1)^(N+1) * (N+1)^(N+1) = (N+1)^(N+2) * (N+1)^N)%Z).
    { rewrite <- !Z.pow_add_r by lia. f_equal.
      lia. }
    rewrite H3 in H2.
    assert (H4 : ((N+1)^N * (N+2)^(N+1) < N^(N+1) * (N+2)^(N+1))%Z).
    { apply Z.mul_lt_mono_pos_r;
        [apply Z.pow_pos_nonneg; lia | exact IHn]. }
    assert (H5 : ((N+2)^(N+1) * (N+1)^N < (N+1)^(N+2) * (N+1)^N)%Z)
      by lia.
    exact (proj2 (Z.mul_lt_mono_pos_r _ _ _ Hp) H5). }
assert (LKEYZ : forall m:Z, (3 <= m)%Z -> ((m+1)^m < m^(m+1))%Z).
{ intros m Hm. assert (H := LKEY (Z.to_nat (m-3))).
  rewrite Z2Nat.id in H by lia.
  replace (3 + (m - 3))%Z with m in H by lia. exact H. }
(* ---- facts about sqrt 3 ---- *)
assert (HS1 : sqrt 3 * sqrt 3 = 3) by (apply sqrt_sqrt; lra).
assert (HS2 : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
assert (HS3 : 1 < sqrt 3 < 2) by (split; nra).
(* ---- facts about 10^(1/3) ---- *)
assert (HC0 : 0 < Rpower 10 (/3)) by (unfold Rpower; apply exp_pos).
assert (HC1 : Rpower 10 (/3) * (Rpower 10 (/3) * Rpower 10 (/3)) = 10).
{ assert (E3 : Rpower 10 (/3) ^ 3 = 10).
  { replace 3%nat with (Z.to_nat 3) by reflexivity.
    rewrite <- Rpower_pow by exact HC0.
    rewrite Rpower_mult.
    replace (INR (Z.to_nat 3)) with 3 by (simpl; lra).
    replace (/3 * 3) with 1 by field.
    apply Rpower_1; lra. }
  simpl in E3. lra. }
assert (HC2 : 2 < Rpower 10 (/3) < 3) by (split; nra).
split.
- (* ===== forward ===== *)
  intro E.
  assert (Hfb := Zfloor_bound x).
  assert (Hm0 : (0 <= Zfloor x)%Z) by (apply Zfloor_lub; lra).
  destruct (Rtotal_order (IZR (Zfloor x)) x) as [Hlt | [Heq | Hgt]].
  + set (m := Zfloor x) in *.
    assert (Hc : Zceil x = (m + 1)%Z).
    { apply Zceil_eq. rewrite plus_IZR. split; lra. }
    rewrite Hc in E.
    assert (Hcase : (m = 0 \/ m = 1 \/ m = 2 \/ 3 <= m)%Z) by lia.
    destruct Hcase as [Hm | [Hm | [Hm | Hm]]].
    * (* m = 0 : x < 1 but the equation forces x = 2 *)
      exfalso. rewrite Hm in E, Hfb.
      replace (0+1)%Z with 1%Z in E by reflexivity.
      rewrite P1, P0 in E. lra.
    * (* m = 1 : x*x = 3 *)
      left. rewrite Hm in E, Hfb.
      replace (1+1)%Z with 2%Z in E by reflexivity.
      rewrite P2, P1 in E.
      replace 3 with (Rsqr x) by (unfold Rsqr; lra).
      rewrite sqrt_Rsqr by lra. reflexivity.
    * (* m = 2 : x*x*x = 10 *)
      right. rewrite Hm in E, Hfb.
      replace (2+1)%Z with 3%Z in E by reflexivity.
      rewrite P3, P2 in E.
      apply CUBE;
        [ lra | exact HC0 | lra ].
    * (* m >= 3 : impossible *)
      exfalso.
      assert (Hk : Z.of_nat (Z.to_nat m) = m)
        by (apply Z2Nat.id; lia).
      assert (Hk1 : (m + 1)%Z = Z.of_nat (S (Z.to_nat m))).
      { rewrite Nat2Z.inj_succ, Hk. lia. }
      assert (EA : powerRZ x (m+1) = x ^ (S (Z.to_nat m)))
        by (rewrite Hk1; symmetry; apply pow_powerRZ).
      assert (EB : powerRZ (IZR (m+1)) m = IZR ((m+1)^m)).
      { rewrite <- Hk at 2 3. rewrite <- pow_powerRZ, pow_IZR, Hk. reflexivity. }
      assert (EC : (IZR m) ^ (S (Z.to_nat m)) = IZR (m^(m+1)))
        by (rewrite pow_IZR, <- Hk1; reflexivity).
      assert (HmR : 3 <= IZR m) by (apply IZR_le in Hm; exact Hm).
      assert (MONO : (IZR m) ^ (S (Z.to_nat m)) < x ^ (S (Z.to_nat m)))
        by (apply LPOW; lra).
      rewrite EA, EB in E. rewrite EC, E, <- plus_IZR in MONO.
      apply lt_IZR in MONO.
      assert (HK := LKEYZ m Hm). lia.
  + (* x is an integer : equation becomes t = t + 1 *)
    exfalso.
    assert (Hc : Zceil x = Zfloor x) by (apply Zceil_eq; lra).
    rewrite Hc, Heq in E. lra.
  + exfalso. lra.
- (* ===== backward ===== *)
  intros [Hx | Hx]; rewrite Hx.
  + rewrite (Zceil_eq 2) by (lra).
    rewrite (Zfloor_eq 1) by (lra).
    rewrite P2, P1. lra.
  + rewrite (Zceil_eq 3) by (lra).
    rewrite (Zfloor_eq 2) by (lra).
    rewrite P3, P2. lra.
Qed.
```
