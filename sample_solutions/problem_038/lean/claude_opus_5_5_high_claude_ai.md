# Claude Opus 5.5 High (Claude AI)

Model: `Claude Opus 5.5 High` (via Claude AI)\
Date: `26 September 2026`\
Line count: `111`\
Turn count: `2`

## Solution

```lean4
import Mathlib

lemma mad_key (p q r s t : ℝ) (hp : 2 < p) (hq : 2 < q) (hr : 2 < -r) (hs : 2 < s)
    (ht : 2 < -t) (hsum : p + q + r + s + t = 0) :
    50 < p^2+q^2+r^2+s^2+t^2+(p+q)^2+(q+r)^2+(r+s)^2+(s+t)^2+(t+p)^2 := by
  have ht' : t = -(p+q+r+s) := by linarith
  subst ht'
  nlinarith [sq_nonneg (-(p+q+r+s) - r - (q-p)/3),
    mul_pos (sub_pos.2 hp) (sub_pos.2 hq),
    mul_pos (sub_pos.2 hp) (sub_pos.2 hp),
    mul_pos (sub_pos.2 hq) (sub_pos.2 hq),
    mul_pos (sub_pos.2 hs) (sub_pos.2 hs)]

lemma mad_keyN (p q r s t : ℝ) (hp : 2 < -p) (hq : 2 < -q) (hr : 2 < r) (hs : 2 < -s)
    (ht : 2 < t) (hsum : p + q + r + s + t = 0) :
    50 < p^2+q^2+r^2+s^2+t^2+(p+q)^2+(q+r)^2+(r+s)^2+(s+t)^2+(t+p)^2 := by
  have h := mad_key (-p) (-q) (-r) (-s) (-t) hp hq (by linarith) hs (by linarith)
    (by linarith)
  exact lt_of_lt_of_eq h (by ring)

lemma mad_k2a (p q r s t : ℝ) (hp : 2 < p) (hq : 2 < -q) (hr : 2 < -r) (hs : 2 < -s)
    (ht : 2 < -t) :
    50 < p^2+q^2+r^2+s^2+t^2+(p+q)^2+(q+r)^2+(r+s)^2+(s+t)^2+(t+p)^2 := by
  have h1 : 4 < p^2 := by nlinarith
  have h2 : 4 < q^2 := by nlinarith
  have h3 : 4 < r^2 := by nlinarith
  have h4 : 4 < s^2 := by nlinarith
  have h5 : 4 < t^2 := by nlinarith
  have h6 : 16 < (q+r)^2 := by nlinarith
  have h7 : 16 < (r+s)^2 := by nlinarith
  have h8 : 16 < (s+t)^2 := by nlinarith
  linarith [sq_nonneg (p+q), sq_nonneg (t+p)]

lemma mad_k2aN (p q r s t : ℝ) (hp : 2 < -p) (hq : 2 < q) (hr : 2 < r) (hs : 2 < s)
    (ht : 2 < t) :
    50 < p^2+q^2+r^2+s^2+t^2+(p+q)^2+(q+r)^2+(r+s)^2+(s+t)^2+(t+p)^2 := by
  have h := mad_k2a (-p) (-q) (-r) (-s) (-t) hp (by linarith) (by linarith)
    (by linarith) (by linarith)
  exact lt_of_lt_of_eq h (by ring)

lemma mad_k2b (p q r s t : ℝ) (hp : 2 < p) (hq : 2 < q) (hr : 2 < -r) (hs : 2 < -s)
    (ht : 2 < -t) :
    50 < p^2+q^2+r^2+s^2+t^2+(p+q)^2+(q+r)^2+(r+s)^2+(s+t)^2+(t+p)^2 := by
  have h1 : 4 < p^2 := by nlinarith
  have h2 : 4 < q^2 := by nlinarith
  have h3 : 4 < r^2 := by nlinarith
  have h4 : 4 < s^2 := by nlinarith
  have h5 : 4 < t^2 := by nlinarith
  have h6 : 16 < (p+q)^2 := by nlinarith
  have h7 : 16 < (r+s)^2 := by nlinarith
  have h8 : 16 < (s+t)^2 := by nlinarith
  linarith [sq_nonneg (q+r), sq_nonneg (t+p)]

lemma mad_k2bN (p q r s t : ℝ) (hp : 2 < -p) (hq : 2 < -q) (hr : 2 < r) (hs : 2 < s)
    (ht : 2 < t) :
    50 < p^2+q^2+r^2+s^2+t^2+(p+q)^2+(q+r)^2+(r+s)^2+(s+t)^2+(t+p)^2 := by
  have h := mad_k2b (-p) (-q) (-r) (-s) (-t) hp hq (by linarith) (by linarith)
    (by linarith)
  exact lt_of_lt_of_eq h (by ring)

lemma mad_main (p q r s t : ℝ) (hp : 2 < |p|) (hq : 2 < |q|) (hr : 2 < |r|)
    (hs : 2 < |s|) (ht : 2 < |t|) (hsum : p + q + r + s + t = 0) :
    50 < p^2+q^2+r^2+s^2+t^2+(p+q)^2+(q+r)^2+(r+s)^2+(s+t)^2+(t+p)^2 := by
  rw [lt_abs] at hp hq hr hs ht
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr <;>
    rcases hs with hs | hs <;> rcases ht with ht | ht
  all_goals first
    | exact lt_of_lt_of_eq (mad_key p q r s t hp hq hr hs ht (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_key q r s t p hq hr hs ht hp (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_key r s t p q hr hs ht hp hq (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_key s t p q r hs ht hp hq hr (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_key t p q r s ht hp hq hr hs (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_keyN p q r s t hp hq hr hs ht (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_keyN q r s t p hq hr hs ht hp (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_keyN r s t p q hr hs ht hp hq (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_keyN s t p q r hs ht hp hq hr (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_keyN t p q r s ht hp hq hr hs (by linarith)) (by ring)
    | exact lt_of_lt_of_eq (mad_k2a p q r s t hp hq hr hs ht) (by ring)
    | exact lt_of_lt_of_eq (mad_k2a q r s t p hq hr hs ht hp) (by ring)
    | exact lt_of_lt_of_eq (mad_k2a r s t p q hr hs ht hp hq) (by ring)
    | exact lt_of_lt_of_eq (mad_k2a s t p q r hs ht hp hq hr) (by ring)
    | exact lt_of_lt_of_eq (mad_k2a t p q r s ht hp hq hr hs) (by ring)
    | exact lt_of_lt_of_eq (mad_k2aN p q r s t hp hq hr hs ht) (by ring)
    | exact lt_of_lt_of_eq (mad_k2aN q r s t p hq hr hs ht hp) (by ring)
    | exact lt_of_lt_of_eq (mad_k2aN r s t p q hr hs ht hp hq) (by ring)
    | exact lt_of_lt_of_eq (mad_k2aN s t p q r hs ht hp hq hr) (by ring)
    | exact lt_of_lt_of_eq (mad_k2aN t p q r s ht hp hq hr hs) (by ring)
    | exact lt_of_lt_of_eq (mad_k2b p q r s t hp hq hr hs ht) (by ring)
    | exact lt_of_lt_of_eq (mad_k2b q r s t p hq hr hs ht hp) (by ring)
    | exact lt_of_lt_of_eq (mad_k2b r s t p q hr hs ht hp hq) (by ring)
    | exact lt_of_lt_of_eq (mad_k2b s t p q r hs ht hp hq hr) (by ring)
    | exact lt_of_lt_of_eq (mad_k2b t p q r s ht hp hq hr hs) (by ring)
    | exact lt_of_lt_of_eq (mad_k2bN p q r s t hp hq hr hs ht) (by ring)
    | exact lt_of_lt_of_eq (mad_k2bN q r s t p hq hr hs ht hp) (by ring)
    | exact lt_of_lt_of_eq (mad_k2bN r s t p q hr hs ht hp hq) (by ring)
    | exact lt_of_lt_of_eq (mad_k2bN s t p q r hs ht hp hq hr) (by ring)
    | exact lt_of_lt_of_eq (mad_k2bN t p q r s ht hp hq hr hs) (by ring)
    | (exfalso; linarith)

theorem min_abs_diff_le_two (a b c d e : ℝ)
    (h_sum : a + b + c + d + e = 0) (h_sq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = 10) :
      (min |a - b| (min |b - c| (min |c - d| (min |d - e| |e - a|)))) ≤ 2 := by
  by_contra h
  push_neg at h
  simp only [lt_min_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm := mad_main (a-b) (b-c) (c-d) (d-e) (e-a) h1 h2 h3 h4 h5 (by ring)
  have hF : (a-b)^2+(b-c)^2+(c-d)^2+(d-e)^2+(e-a)^2+((a-b)+(b-c))^2+((b-c)+(c-d))^2
      +((c-d)+(d-e))^2+((d-e)+(e-a))^2+((e-a)+(a-b))^2 = 50 := by
    linear_combination 5 * h_sq - (a+b+c+d+e) * h_sum
  linarith
```
