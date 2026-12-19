# Claude Opus 5 High (Claude AI)

Model: `Claude Opus 5 High` (via Claude AI)\
Date: `19 December 2026`\
Line count: `255`\
Turn count: `1`

## Version

```txt
Rocq-Platform~9.1~2026.01
The Rocq Prover, version 9.1.0
compiled with OCaml 4.14.2
```

## Solution

```rocq
From Stdlib Require Import Reals Qreals.
From Stdlib Require Import QArith ZArith Lia.
Open Scope Q_scope.

(* ==================================================================== *)
(*  The hypothesis x^2+y^2+1 = 3xy is equivalent to                     *)
(*        (x+y)^2 - 5*(x-y)^2 = 4.                                      *)
(*  So if x+y were the square q^2 of a rational, we would get           *)
(*        q^4 = 5*u^2 + 4   with  u = x-y  rational.                    *)
(*  Writing q = a/b and u = c/e in lowest terms this becomes            *)
(*        5*c^2*b^4 + 4*e^2*b^4 = a^4*e^2,                              *)
(*  which is impossible: b^4 | e^2 and e^2 | 5*b^4 force e^2 = b^4      *)
(*  (e^2 = 5*b^4 is excluded by the irrationality of sqrt 5), and then  *)
(*  5*c^2 + 4*b^4 = a^4 is impossible modulo 5, because a fourth power  *)
(*  is 0 or 1 mod 5 and gcd(a,b) = 1.                                   *)
(* ==================================================================== *)

Open Scope Z_scope.

(* ----- squares and fourth powers modulo 5 ----- *)

Lemma five_div_sq : forall z:Z, (5 | z*z) -> (5 | z).
Proof.
  intros z [w Hw].
  pose proof (Z.div_mod z 5 ltac:(lia)) as Hz.
  pose proof (Z.mod_pos_bound z 5 ltac:(lia)) as Hr.
  remember (z / 5) as k eqn:Hk. remember (z mod 5) as r eqn:Hr2.
  clear Hk Hr2.
  assert (Hc : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4) by lia.
  assert (Hexp : z*z = 25*k*k + 10*k*r + r*r) by (rewrite Hz at 1 2; ring).
  destruct Hc as [E|[E|[E|[E|E]]]]; subst r.
  - exists k. lia.
  - nia.
  - nia.
  - nia.
  - nia.
Qed.

Lemma quart5 : forall z:Z, (5 | z) \/ (5 | z*z*z*z - 1).
Proof.
  intro z.
  pose proof (Z.div_mod z 5 ltac:(lia)) as Hz.
  pose proof (Z.mod_pos_bound z 5 ltac:(lia)) as Hr.
  remember (z / 5) as k eqn:Hk. remember (z mod 5) as r eqn:Hr2.
  clear Hk Hr2.
  assert (Hc : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4) by lia.
  destruct Hc as [E|[E|[E|[E|E]]]]; subst r.
  - left. exists k. lia.
  - right. exists (125*k*k*k*k + 100*k*k*k + 30*k*k + 4*k).
    rewrite Hz at 1 2 3 4; ring.
  - right. exists (125*k*k*k*k + 200*k*k*k + 120*k*k + 32*k + 3).
    rewrite Hz at 1 2 3 4; ring.
  - right. exists (125*k*k*k*k + 300*k*k*k + 270*k*k + 108*k + 16).
    rewrite Hz at 1 2 3 4; ring.
  - right. exists (125*k*k*k*k + 400*k*k*k + 480*k*k + 256*k + 51).
    rewrite Hz at 1 2 3 4; ring.
Qed.

(* ----- coprimality is preserved by products ----- *)

Lemma gcd_mul_r : forall a b c:Z,
  Z.gcd a b = 1 -> Z.gcd a c = 1 -> Z.gcd a (b*c) = 1.
Proof.
  intros a b c Hb Hc.
  assert (Hga : (Z.gcd a (b*c) | a)) by apply Z.gcd_divide_l.
  assert (Hgbc : (Z.gcd a (b*c) | b*c)) by apply Z.gcd_divide_r.
  assert (Hgb : Z.gcd (Z.gcd a (b*c)) b = 1).
  { assert (HD : (Z.gcd (Z.gcd a (b*c)) b | Z.gcd a b)).
    { apply Z.gcd_greatest.
      - apply Z.divide_trans with (Z.gcd a (b*c));
          [apply Z.gcd_divide_l | exact Hga].
      - apply Z.gcd_divide_r. }
    rewrite Hb in HD. apply Z.divide_1_r in HD.
    pose proof (Z.gcd_nonneg (Z.gcd a (b*c)) b). lia. }
  assert (Hgc : (Z.gcd a (b*c) | c)) by (apply (Z.gauss _ b); assumption).
  assert (HD2 : (Z.gcd a (b*c) | Z.gcd a c))
    by (apply Z.gcd_greatest; assumption).
  rewrite Hc in HD2. apply Z.divide_1_r in HD2.
  pose proof (Z.gcd_nonneg a (b*c)). lia.
Qed.

Lemma gcd_quart_r : forall a b:Z, Z.gcd a b = 1 -> Z.gcd a (b*b*b*b) = 1.
Proof. intros a b H. repeat apply gcd_mul_r; assumption. Qed.

Lemma gcd_sq_r : forall a b:Z, Z.gcd a b = 1 -> Z.gcd a (b*b) = 1.
Proof. intros a b H. repeat apply gcd_mul_r; assumption. Qed.

Lemma gcd_quart : forall a b:Z,
  Z.gcd a b = 1 -> Z.gcd (a*a*a*a) (b*b*b*b) = 1.
Proof.
  intros a b H. rewrite Z.gcd_comm. apply gcd_quart_r.
  rewrite Z.gcd_comm. apply gcd_quart_r. exact H.
Qed.

Lemma gcd_sq : forall a b:Z, Z.gcd a b = 1 -> Z.gcd (a*a) (b*b) = 1.
Proof.
  intros a b H. rewrite Z.gcd_comm. apply gcd_sq_r.
  rewrite Z.gcd_comm. apply gcd_sq_r. exact H.
Qed.

(* ----- sqrt 5 is irrational ----- *)

Lemma five_not_square : forall n m:Z, n <> 0 -> m*m <> 5*(n*n).
Proof.
  intros n m Hn Heq.
  set (g := Z.gcd m n).
  assert (Hg : 0 < g).
  { assert (g <> 0) by (intro H; apply Z.gcd_eq_0 in H; lia).
    pose proof (Z.gcd_nonneg m n). unfold g in *. lia. }
  destruct (Z.gcd_divide_l m n) as [m' Hm']. fold g in Hm'.
  destruct (Z.gcd_divide_r m n) as [n' Hn']. fold g in Hn'.
  assert (Hcop : Z.gcd m' n' = 1).
  { replace m' with (m / g) by (rewrite Hm'; apply Z.div_mul; lia).
    replace n' with (n / g) by (rewrite Hn'; apply Z.div_mul; lia).
    apply Z.gcd_div_gcd; [lia | reflexivity]. }
  assert (Heq2 : m' * m' = 5 * (n' * n')).
  { apply (Z.mul_cancel_r _ _ (g*g)); [nia|].
    replace ((m'*m')*(g*g)) with ((m'*g)*(m'*g)) by ring.
    replace ((5*(n'*n'))*(g*g)) with (5*((n'*g)*(n'*g))) by ring.
    rewrite <- Hm', <- Hn'. exact Heq. }
  assert (H5m : (5 | m')) by (apply five_div_sq; exists (n'*n'); lia).
  destruct H5m as [t Ht].
  assert (Heq4 : n'*n' = 5*(t*t)) by nia.
  assert (H5n : (5 | n')) by (apply five_div_sq; exists (t*t); lia).
  assert (H5g : (5 | Z.gcd m' n'))
    by (apply Z.gcd_greatest; [exists t; lia | assumption]).
  rewrite Hcop in H5g. apply Z.divide_1_r in H5g. lia.
Qed.

(* ----- the diophantine heart of the proof ----- *)

Lemma main_Z : forall a b c e : Z,
  0 < b -> 0 < e -> Z.gcd a b = 1 -> Z.gcd c e = 1 ->
  5*(c*c)*(b*b*b*b) + 4*(e*e)*(b*b*b*b) = (a*a*a*a)*(e*e) -> False.
Proof.
  intros a b c e Hb He Hab Hce H.
  (* b^4 divides e^2 *)
  assert (Hd1 : (b*b*b*b | e*e)).
  { apply (Z.gauss _ (a*a*a*a)).
    - exists (5*(c*c) + 4*(e*e)). rewrite <- H. ring.
    - apply gcd_quart. rewrite Z.gcd_comm. exact Hab. }
  (* e^2 divides 5*b^4 *)
  assert (Hd2 : (e*e | 5*(b*b*b*b))).
  { apply (Z.gauss _ (c*c)).
    - exists (a*a*a*a - 4*(b*b*b*b)).
      transitivity ((a*a*a*a)*(e*e) - 4*((b*b*b*b)*(e*e))).
      + rewrite <- H. ring.
      + ring.
    - apply gcd_sq. rewrite Z.gcd_comm. exact Hce. }
  destruct Hd1 as [k Hk].
  destruct Hd2 as [j Hj].
  assert (Hkpos : 0 < k) by nia.
  assert (Hjk : j * k = 5).
  { apply (Z.mul_cancel_r _ _ (b*b*b*b)); [nia|].
    rewrite Hj, Hk. ring. }
  assert (Hkd : (k | 5)) by (exists j; lia).
  assert (Hkle : k <= 5) by (apply Z.divide_pos_le; [lia|assumption]).
  assert (Hk15 : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5) by lia.
  assert (Hk5 : k = 1 \/ k = 5)
    by (destruct Hk15 as [E|[E|[E|[E|E]]]]; subst k; lia).
  destruct Hk5 as [E|E]; subst k.
  - (* e^2 = b^4 : reduce to 5*c^2 + 4*b^4 = a^4 and work modulo 5 *)
    assert (He2 : e*e = b*b*b*b) by lia.
    assert (Hfin : 5*(c*c) + 4*(b*b*b*b) = a*a*a*a).
    { apply (Z.mul_cancel_r _ _ (b*b*b*b)); [nia|].
      rewrite He2 in H. rewrite <- H. ring. }
    destruct (quart5 a) as [[s Hs]|[u Hu]];
    destruct (quart5 b) as [[t Ht]|[v Hv]].
    + assert (H5 : (5 | Z.gcd a b))
        by (apply Z.gcd_greatest; [exists s | exists t]; assumption).
      rewrite Hab in H5. apply Z.divide_1_r in H5. lia.
    + rewrite Hs in Hfin. lia.
    + rewrite Ht in Hfin. lia.
    + lia.
  - (* e^2 = 5*b^4 : contradicts the irrationality of sqrt 5 *)
    apply (five_not_square (b*b) e); [nia|].
    rewrite Hk. ring.
Qed.

Close Scope Z_scope.

(* ----- writing a rational in lowest terms ----- *)

Lemma Q_as_frac : forall q:Q, exists a b:Z,
  (0 < b)%Z /\ Z.gcd a b = 1%Z /\ inject_Z a == q * inject_Z b.
Proof.
  intros [n d].
  assert (HD : (0 < Zpos d)%Z) by lia.
  remember (Z.gcd n (Zpos d)) as g eqn:Hgdef.
  assert (Hg : (0 < g)%Z).
  { assert (g <> 0)%Z.
    { intro HH. rewrite Hgdef in HH. apply Z.gcd_eq_0 in HH. lia. }
    pose proof (Z.gcd_nonneg n (Zpos d)). lia. }
  destruct (Z.gcd_divide_l n (Zpos d)) as [m Hm]. rewrite <- Hgdef in Hm.
  destruct (Z.gcd_divide_r n (Zpos d)) as [k Hk]. rewrite <- Hgdef in Hk.
  exists m, k.
  assert (Hmg : (n / g = m)%Z) by (rewrite Hm; apply Z.div_mul; lia).
  assert (Hkg : (Zpos d / g = k)%Z) by (rewrite Hk; apply Z.div_mul; lia).
  split; [nia | split].
  - rewrite <- Hmg, <- Hkg. apply Z.gcd_div_gcd; [lia | exact Hgdef].
  - unfold Qeq, inject_Z, Qmult; simpl.
    rewrite ?Pos.mul_1_r, ?Z.mul_1_r.
    rewrite Hm, Hk. ring.
Qed.

Lemma Qsqr : forall a:Q, a^2 == a*a.
Proof. intro a. first [ reflexivity | simpl; ring ]. Qed.

Lemma Q2R_zero : Q2R 0 = 0%R.
Proof. unfold Q2R. simpl. ring. Qed.

Lemma Qplus_pos : forall x y : Q, 0 < x -> 0 < y -> 0 < x + y.
Proof.
  intros [xn xd] [yn yd] Hx Hy. unfold Qlt, Qplus in *; simpl in *.
  rewrite Z.mul_1_r in *. nia.
Qed.

(* ==================================================================== *)

Theorem sqrt_x_add_y_irrational (x y : Q) (hx : 0 < x)
    (hy : 0 < y) (h : x ^ 2 + y ^ 2 + 1 == 3 * x * y) :
      ~ exists q : Q, Q2R q = sqrt (Q2R (x + y)).
Proof.
  intros [q Hq].
  (* x + y is a nonnegative real *)
  assert (Hxy : 0 < x + y) by (apply Qplus_pos; assumption).
  assert (HR : (0 <= Q2R (x + y))%R).
  { apply Rlt_le. rewrite <- Q2R_zero. apply Qlt_Rlt. exact Hxy. }
  (* hence q*q == x+y *)
  assert (Hs : q * q == x + y).
  { apply eqR_Qeq. rewrite Q2R_mult, Hq. apply sqrt_sqrt. exact HR. }
  (* rewrite the hypothesis without powers *)
  assert (Hz : x*x + y*y + 1 - 3*x*y == 0).
  { rewrite <- (Qsqr x), <- (Qsqr y), h. ring. }
  (* (x+y)^2 - 4 == 5*(x-y)^2 *)
  assert (H2 : (x+y)*(x+y) - 4 == 5*((x-y)*(x-y))).
  { setoid_replace ((x+y)*(x+y) - 4)
      with (5*((x-y)*(x-y)) + (-4)*(x*x + y*y + 1 - 3*x*y)) by ring.
    rewrite Hz. ring. }
  (* so q^4 == 5*(x-y)^2 + 4 *)
  assert (Hq4 : (q*q)*(q*q) == 5*((x-y)*(x-y)) + 4).
  { rewrite Hs, <- H2. ring. }
  (* write q and x-y in lowest terms, and conclude *)
  destruct (Q_as_frac q) as [a [b [Hb [Hab Ha]]]].
  destruct (Q_as_frac (x-y)) as [c [e [He [Hce Hc]]]].
  apply (main_Z a b c e Hb He Hab Hce).
  apply (proj1 (inject_Z_injective _ _)).
  rewrite !inject_Z_plus, !inject_Z_mult.
  rewrite Ha, Hc.
  transitivity ((inject_Z e * inject_Z e *
                 (inject_Z b * inject_Z b * inject_Z b * inject_Z b))
                * ((q*q)*(q*q))).
  - rewrite Hq4. ring.
  - ring.
Qed.
```
