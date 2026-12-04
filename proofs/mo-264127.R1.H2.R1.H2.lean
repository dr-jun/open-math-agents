import OMAReductions.R_mo_264127_R1_H2_R1
import Mathlib

/-!
Proof of hypothesis H2 of reduction mo-264127.R1.H2.R1.

We decompose H2 into five algebraic regimes based on the active branch of the minimum
and the comparison between D0 = 1 - theta0 and Delta = (d - 2) / (b * b1):
1. Regime B2a (eta > xkW, lam = M / xk2, D0 <= Delta): monotonicity in D0 and gam <= 1 / (y0 - 1).
2. Regime B3a (eta > xkW, lam = (eta / xkW) * aLB, D0 <= Delta): monotonicity in D0 and gam <= 1 / (y0 - 1).
3. Regime B1 (eta <= xkW, lam = M / xk2): trivial at D0 = 0; simplex homogenization for d >= 12
   with gam <= 4 / d; kernel-verified integer polynomial bounds on a 3-piece split for 8 <= d <= 11.
4. Regime B3b (eta > xkW, lam = (eta / xkW) * aLB, Delta < D0 < u * Delta): simplex homogenization
   for d >= 11 with gam <= 4 / d and Zub <= (xkW / (xkW - 1))^2; midpoint integer check for 8 <= d <= 10.
5. Regime B2b (eta > xkW, lam = M / xk2, Delta < D0 < u * Delta): simplex homogenization for d >= 20
   with gam <= 4 / d; midpoint integer check for 8 <= d <= 19.
-/

open scoped BigOperators

namespace OMA.MO264127R1H2R1H2

private lemma basic_facts (d m r1 r0 e : ℕ) (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (_hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgap : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let x0 : ℝ := ((r1 : ℝ) + ↑(min r0 e)) / b
    let θ0 : ℝ := (x0 - ↑m) / b1
    let D0 : ℝ := 1 - θ0
    b = (d : ℝ) - (m : ℝ) ∧
    b1 = b - 1 ∧
    b2 = b - 2 ∧
    0 < b ∧ 0 < b1 ∧ 0 < b2 ∧
    D0 = ((d : ℝ) - 1 - x0) / b1 ∧
    (2 : ℝ) / 3 < x0 ∧
    x0 ≤ (d : ℝ) - 1 ∧
    0 ≤ D0 ∧
    ∀ j : ℕ, m + 1 ≤ j → 1 < (j : ℝ) + θ0 * ((d : ℝ) - 1 - (j : ℝ)) := by
  intro b b1 b2 x0 θ0 D0
  have hb_eq : b = (d : ℝ) - (m : ℝ) := by
    dsimp [b]; rw [Nat.cast_sub (by omega : m ≤ d)]
  have hb1_eq : b1 = b - 1 := by
    dsimp [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; simp
  have hb2_eq : b2 = b - 2 := by
    dsimp [b2, b]; rw [Nat.cast_sub (by omega : 2 ≤ d - m)]; simp
  have hb_ge3 : (3 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast (by omega : 3 ≤ d - m)
  have hb_pos : 0 < b := by linarith
  have hb1_pos : 0 < b1 := by linarith
  have hb2_pos : 0 < b2 := by linarith
  have hD0_eq : D0 = ((d : ℝ) - 1 - x0) / b1 := by
    dsimp [D0, θ0]
    have hb1_ne : b1 ≠ 0 := ne_of_gt hb1_pos
    field_simp
    linarith [hb_eq, hb1_eq]
  have hmin_ge1 : 1 ≤ min r0 e := le_min hr0 he
  have hmin_le_e : min r0 e ≤ e := min_le_right r0 e
  have hr1_min_le : r1 + min r0 e ≤ (d - 1) * (d - m) := by omega
  have hx0_le : x0 ≤ (d : ℝ) - 1 := by
    dsimp [x0]
    rw [div_le_iff₀ hb_pos]
    have hcast : ((r1 + min r0 e : ℕ) : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := by
      exact_mod_cast hr1_min_le
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    rw [hdm1] at hcast
    exact hcast
  have hD0_nn : 0 ≤ D0 := by
    rw [hD0_eq]
    exact div_nonneg (by linarith) (le_of_lt hb1_pos)
  have h3x : m + 2 * (d - m) < 3 * (r1 + min r0 e) := by omega
  have hx0_gt_23 : (2 : ℝ) / 3 < x0 := by
    dsimp [x0]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hb_pos]
    have hcast : ((m + 2 * (d - m) : ℕ) : ℝ) < ((3 * (r1 + min r0 e) : ℕ) : ℝ) := by
      exact_mod_cast h3x
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [b]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  have hxV_gt1 : ∀ j : ℕ, m + 1 ≤ j → 1 < (j : ℝ) + θ0 * ((d : ℝ) - 1 - (j : ℝ)) := by
    intro j hj
    have hxV_eq : ∀ n : ℕ, (n : ℝ) + θ0 * ((d : ℝ) - 1 - (n : ℝ)) =
        ((d : ℝ) - 1) - ((d : ℝ) - 1 - (n : ℝ)) * D0 := by
      intro n; dsimp only [D0]; ring
    have hm1_sub : ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) - 1 =
        (b2 * x0 + (m : ℝ)) / b1 := by
      rw [hxV_eq (m + 1), hD0_eq]
      push_cast
      field_simp [ne_of_gt hb1_pos]
      rw [hb1_eq, hb2_eq, hb_eq]; ring
    have hm1_gt1 : 1 < ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hx0_pos : 0 < x0 := by linarith
      have : 0 < (b2 * x0 + (m : ℝ)) / b1 := by positivity
      linarith
    have hjr : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hstep : ((d : ℝ) - 1 - (j : ℝ)) * D0 ≤ ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) * D0 :=
      mul_le_mul_of_nonneg_right (by linarith) hD0_nn
    rw [hxV_eq j]
    rw [hxV_eq (m + 1)] at hm1_gt1
    linarith
  exact ⟨hb_eq, hb1_eq, hb2_eq, hb_pos, hb1_pos, hb2_pos, hD0_eq, hx0_gt_23, hx0_le, hD0_nn, hxV_gt1⟩

private lemma sum_Ico_reindex {d m : ℕ} (hmd : m + 3 ≤ d) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico (m + 1) (d - 1), f (d - 1 - j)) =
      ∑ i ∈ Finset.range (d - m - 2), f (i + 1) := by
  refine Finset.sum_bij (fun j _ => d - 2 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  · intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_Ico] at hj1 hj2
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨d - 2 - i, ?_, by omega⟩
    rw [Finset.mem_Ico]
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    congr 1
    omega

private lemma sum_range_succ_cast (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma gam_le_four_div_d {d m r1 : ℕ} {gam : ℝ}
    (hd : 8 ≤ d) (hmd : m + 3 ≤ d) (hr1 : r1 ≤ d - m)
    (hgam : gam ≤ 2 * (1 + (r1 : ℝ) / ↑(d - m)) / (d : ℝ)) :
    gam ≤ 4 / (d : ℝ) := by
  have hb_pos : (0 : ℝ) < ↑(d - m) := by exact_mod_cast (by omega : 0 < d - m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr1_le : (r1 : ℝ) / ↑(d - m) ≤ 1 := by
    rw [div_le_one hb_pos]; exact_mod_cast hr1
  have h1 : 2 * (1 + (r1 : ℝ) / ↑(d - m)) / (d : ℝ) ≤ 4 / (d : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hd_pos)
    linarith
  linarith

private lemma gam_le_inv_y0_sub_one (d m r1 : ℕ) (θ0 : ℝ)
    (hmd : m + 3 ≤ d) (hr1 : r1 ≤ d - m)
    (hD0_nn : 0 ≤ 1 - θ0)
    (hy0_gt1 : 1 < ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ))) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - (k : ℝ))
    let B1 : ℝ := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
    let gam : ℝ := ((r1 : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1
    gam ≤ 1 / (xV (m + 1) θ0 - 1) := by
  intro b b1 b2 xV B1 gam
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < d - m)
  have hb1_pos : 0 < b1 := by dsimp [b1]; exact_mod_cast (by omega : 0 < d - m - 1)
  have hb2_pos : 0 < b2 := by dsimp [b2]; exact_mod_cast (by omega : 0 < d - m - 2)
  have hb1_eq : b1 = b2 + 1 := by
    dsimp [b1, b2]
    have : d - m - 1 = (d - m - 2) + 1 := by omega
    rw [this]; push_cast; ring
  set y0 : ℝ := xV (m + 1) θ0
  have hy0_pos : 0 < y0 := by linarith
  have hy0_m1_pos : 0 < y0 - 1 := by linarith
  have hterm : ∀ j ∈ Finset.Ico (m + 1) (d - 1),
      ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1)) ≤ ↑(d - 1 - j) / (y0 * (y0 - 1)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjr : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hxj_ge : y0 ≤ xV j θ0 := by
      have h1 : xV j θ0 - y0 = ((j : ℝ) - ((m + 1 : ℕ) : ℝ)) * (1 - θ0) := by
        dsimp only [y0, xV]; ring
      have : 0 ≤ ((j : ℝ) - ((m + 1 : ℕ) : ℝ)) * (1 - θ0) := mul_nonneg (by linarith) hD0_nn
      linarith
    have hden_le : y0 * (y0 - 1) ≤ xV j θ0 * (xV j θ0 - 1) := by nlinarith
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hy0_pos hy0_m1_pos) hden_le
  have hB1_le : B1 ≤ (∑ j ∈ Finset.Ico (m + 1) (d - 1), (↑(d - 1 - j) : ℝ)) / (y0 * (y0 - 1)) := by
    dsimp only [B1]
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hterm
  have hsum_eq : (∑ j ∈ Finset.Ico (m + 1) (d - 1), (↑(d - 1 - j) : ℝ)) = b1 * b2 / 2 := by
    rw [sum_Ico_reindex hmd (fun n => (n : ℝ)), sum_range_succ_cast]
    dsimp [b2] at *
    rw [hb1_eq]; ring
  rw [hsum_eq] at hB1_le
  have hr1_le : (r1 : ℝ) / b ≤ 1 := by
    rw [div_le_one hb_pos]; dsimp [b]; exact_mod_cast hr1
  have hB1_nn : 0 ≤ B1 := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hjr : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hxj_ge : y0 ≤ xV j θ0 := by
      have h1 : xV j θ0 - y0 = ((j : ℝ) - ((m + 1 : ℕ) : ℝ)) * (1 - θ0) := by
        dsimp only [y0, xV]; ring
      have : 0 ≤ ((j : ℝ) - ((m + 1 : ℕ) : ℝ)) * (1 - θ0) := mul_nonneg (by linarith) hD0_nn
      linarith
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hfac_nn : 0 ≤ (2 / (b1 * b2)) * y0 := by positivity
  calc gam = ((r1 : ℝ) / b) * ((2 / (b1 * b2)) * y0 * B1) := by dsimp only [gam]; ring
    _ ≤ 1 * ((2 / (b1 * b2)) * y0 * B1) :=
        mul_le_mul_of_nonneg_right hr1_le (mul_nonneg hfac_nn hB1_nn)
    _ ≤ (2 / (b1 * b2)) * y0 * ((b1 * b2 / 2) / (y0 * (y0 - 1))) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hB1_le hfac_nn
    _ = 1 / (y0 - 1) := by
        field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hy0_pos, ne_of_gt hy0_m1_pos]

private def allBelow (n : ℕ) (P : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | n + 1 => P n && allBelow n P

private lemma allBelow_spec {n : ℕ} {P : ℕ → Bool} (h : allBelow n P = true) :
    ∀ i < n, P i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

private def termCeil (d m nL dL nH dH i : ℕ) : ℕ :=
  let b2 := d - m - 2
  let YL := (d - 1) * dL - b2 * nL
  let XL := (d - 1) * dL - i * nL
  let XH := (d - 2) * dH - i * nH
  let num := i * YL * dH * 10000
  let den := XL * XH
  (num + den - 1) / den

private def sumTermCeil (d m nL dL nH dH : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => termCeil d m nL dL nH dH (n + 1) + sumTermCeil d m nL dL nH dH n

private lemma sumTermCeil_eq_sum (d m nL dL nH dH : ℕ) (n : ℕ) :
    (sumTermCeil d m nL dL nH dH n : ℝ) =
      ∑ i ∈ Finset.range n, (termCeil d m nL dL nH dH (i + 1) : ℝ) := by
  induction n with
  | zero => simp [sumTermCeil]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, sumTermCeil]
    push_cast
    ring

private def gamCeilInt (d m nL dL nH dH : ℕ) : ℕ :=
  let b1 := d - m - 1
  let b2 := d - m - 2
  let s := sumTermCeil d m nL dL nH dH b2
  (2 * s + b1 * b2 - 1) / (b1 * b2)

private def gamCeilIntR1 (d m r1 nL dL nH dH : ℕ) : ℕ :=
  let b := d - m
  let b1 := b - 1
  let b2 := b - 2
  let s := sumTermCeil d m nL dL nH dH b2
  (2 * r1 * s + b * b1 * b2 - 1) / (b * b1 * b2)

private lemma nat_div_ceil_le_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb_pos]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod' (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast hnat

private lemma gam_le_gamCeilIntR1 (d m r1 nL dL nH dH : ℕ) (θ0 : ℝ)
    (hd : 8 ≤ d) (hmd : m + 3 ≤ d)
    (hdL : 0 < dL) (hdH : 0 < dH)
    (hYL : (d - m - 2) * nL < (d - 1) * dL)
    (hXH : (d - m - 2) * nH < (d - 2) * dH)
    (hD0_lo : (nL : ℝ) / (dL : ℝ) ≤ 1 - θ0)
    (hD0_hi : 1 - θ0 ≤ (nH : ℝ) / (dH : ℝ)) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - (k : ℝ))
    let B1 : ℝ := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
    let gam : ℝ := ((r1 : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1
    gam ≤ (gamCeilIntR1 d m r1 nL dL nH dH : ℝ) / 10000 := by
  intro b b1 b2 xV B1 gam
  set D0 : ℝ := 1 - θ0
  set DL : ℝ := (nL : ℝ) / (dL : ℝ)
  set DH : ℝ := (nH : ℝ) / (dH : ℝ)
  have hdL_pos : (0 : ℝ) < (dL : ℝ) := by exact_mod_cast hdL
  have hdH_pos : (0 : ℝ) < (dH : ℝ) := by exact_mod_cast hdH
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < d - m)
  have hb1_pos : 0 < b1 := by dsimp [b1]; exact_mod_cast (by omega : 0 < d - m - 1)
  have hb2_pos : 0 < b2 := by dsimp [b2]; exact_mod_cast (by omega : 0 < d - m - 2)
  have hxV_eq : ∀ j : ℕ, xV j θ0 = ((d : ℝ) - 1) - ((d : ℝ) - 1 - (j : ℝ)) * D0 := by
    intro j; dsimp only [xV, D0]; ring
  set y0 : ℝ := xV (m + 1) θ0
  have hy0_eq : y0 = ((d : ℝ) - 1) - b2 * D0 := by
    rw [show y0 = xV (m + 1) θ0 from rfl, hxV_eq (m + 1)]
    dsimp [b2]
    have h1 : d - m - 2 = d - 1 - (m + 1) := by omega
    rw [h1, Nat.cast_sub (by omega : m + 1 ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast; ring
  have hy0_gt1 : 1 < y0 := by
    have h1 : (b2 : ℝ) * DH < (d : ℝ) - 2 := by
      dsimp [b2, DH]
      rw [mul_div_assoc', div_lt_iff₀ hdH_pos]
      have hcast : (((d - m - 2) * nH : ℕ) : ℝ) < (((d - 2) * dH : ℕ) : ℝ) := by exact_mod_cast hXH
      push_cast at hcast
      rw [Nat.cast_sub (by omega : 2 ≤ d)] at hcast
      push_cast at hcast; linarith
    have h2 : b2 * D0 ≤ b2 * DH := mul_le_mul_of_nonneg_left hD0_hi (le_of_lt hb2_pos)
    linarith
  have hsum_bound : y0 * B1 ≤ (sumTermCeil d m nL dL nH dH (d - m - 2) : ℝ) / 10000 := by
    rw [Finset.mul_sum]
    have hre :
        (∑ j ∈ Finset.Ico (m + 1) (d - 1), y0 * (↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1)))) =
        ∑ i ∈ Finset.range (d - m - 2),
          y0 * (((i + 1 : ℕ) : ℝ) / ((((d : ℝ) - 1) - ((i + 1 : ℕ) : ℝ) * D0) *
            ((((d : ℝ) - 1) - ((i + 1 : ℕ) : ℝ) * D0) - 1))) := by
      have hsub : ∀ j ∈ Finset.Ico (m + 1) (d - 1),
          y0 * (↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))) =
          y0 * ((↑(d - 1 - j) : ℝ) / ((((d : ℝ) - 1) - (↑(d - 1 - j) : ℝ) * D0) *
            ((((d : ℝ) - 1) - (↑(d - 1 - j) : ℝ) * D0) - 1))) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [hxV_eq j]
        have hcast : (↑(d - 1 - j) : ℝ) = (d : ℝ) - 1 - (j : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]; simp
        rw [hcast]
      rw [Finset.sum_congr rfl hsub]
      exact sum_Ico_reindex hmd (fun n => y0 * ((n : ℝ) / ((((d : ℝ) - 1) - (n : ℝ) * D0) *
        ((((d : ℝ) - 1) - (n : ℝ) * D0) - 1))))
    rw [hre, sumTermCeil_eq_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    set k : ℕ := i + 1
    have hk_le : k ≤ d - m - 2 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hYL_nat : 0 < (d - 1) * dL - (d - m - 2) * nL := by omega
    have hXL_nat : 0 < (d - 1) * dL - k * nL := by
      have : k * nL ≤ (d - m - 2) * nL := Nat.mul_le_mul_right nL hk_le
      omega
    have hXH_nat : 0 < (d - 2) * dH - k * nH := by
      have : k * nH ≤ (d - m - 2) * nH := Nat.mul_le_mul_right nH hk_le
      omega
    set YLr : ℝ := (((d - 1) * dL - (d - m - 2) * nL : ℕ) : ℝ)
    set XLr : ℝ := (((d - 1) * dL - k * nL : ℕ) : ℝ)
    set XHr : ℝ := (((d - 2) * dH - k * nH : ℕ) : ℝ)
    have hYLr_pos : 0 < YLr := by dsimp [YLr]; exact_mod_cast hYL_nat
    have hXLr_pos : 0 < XLr := by dsimp [XLr]; exact_mod_cast hXL_nat
    have hXHr_pos : 0 < XHr := by dsimp [XHr]; exact_mod_cast hXH_nat
    have hYL_eq : YLr = ((d : ℝ) - 1) * (dL : ℝ) - b2 * (nL : ℝ) := by
      dsimp [YLr, b2]
      rw [Nat.cast_sub (by omega : (d - m - 2) * nL ≤ (d - 1) * dL)]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    have hXL_eq : XLr = ((d : ℝ) - 1) * (dL : ℝ) - (k : ℝ) * (nL : ℝ) := by
      dsimp [XLr]
      have hle : k * nL ≤ (d - 1) * dL := by
        have := Nat.mul_le_mul_right nL hk_le; omega
      rw [Nat.cast_sub hle]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    have hXH_eq : XHr = ((d : ℝ) - 2) * (dH : ℝ) - (k : ℝ) * (nH : ℝ) := by
      dsimp [XHr]
      have hle : k * nH ≤ (d - 2) * dH := by
        have := Nat.mul_le_mul_right nH hk_le; omega
      rw [Nat.cast_sub hle]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
    set xk : ℝ := ((d : ℝ) - 1) - (k : ℝ) * D0
    have hxk_sub1_ge : XHr / (dH : ℝ) ≤ xk - 1 := by
      have : (k : ℝ) * D0 ≤ (k : ℝ) * DH := mul_le_mul_of_nonneg_left hD0_hi (le_of_lt hk_pos)
      dsimp only [xk, DH] at *
      rw [hXH_eq, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hdH_pos), mul_div_assoc]
      linarith
    have hxk_m1_pos : 0 < xk - 1 := lt_of_lt_of_le (div_pos hXHr_pos hdH_pos) hxk_sub1_ge
    have hxk_pos : 0 < xk := by linarith
    have hrat_le : y0 / xk ≤ YLr / XLr := by
      rw [div_le_div_iff₀ hxk_pos hXLr_pos]
      rw [hy0_eq, hYL_eq, hXL_eq]
      dsimp only [xk]
      have hDL_mul : (nL : ℝ) ≤ (dL : ℝ) * D0 := by
        dsimp only [DL] at hD0_lo; rw [div_le_iff₀ hdL_pos] at hD0_lo; linarith
      have hkb2 : (k : ℝ) ≤ b2 := by dsimp [b2]; exact_mod_cast hk_le
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hident :
          (((d : ℝ) - 1) * (dL : ℝ) - b2 * (nL : ℝ)) * (((d : ℝ) - 1) - (k : ℝ) * D0) -
          (((d : ℝ) - 1) - b2 * D0) * (((d : ℝ) - 1) * (dL : ℝ) - (k : ℝ) * (nL : ℝ)) =
          ((d : ℝ) - 1) * (b2 - (k : ℝ)) * ((dL : ℝ) * D0 - (nL : ℝ)) := by ring
      have hnn : 0 ≤ ((d : ℝ) - 1) * (b2 - (k : ℝ)) * ((dL : ℝ) * D0 - (nL : ℝ)) :=
        mul_nonneg (mul_nonneg (le_of_lt hd1_pos) (by linarith)) (by linarith)
      linarith
    have hinv_le : 1 / (xk - 1) ≤ (dH : ℝ) / XHr := by
      rw [div_le_div_iff₀ hxk_m1_pos hXHr_pos]
      rw [div_le_iff₀ hdH_pos] at hxk_sub1_ge
      linarith
    have hterm_le : y0 * ((k : ℝ) / (xk * (xk - 1))) ≤ ((k : ℝ) * YLr * (dH : ℝ)) / (XLr * XHr) := by
      have heq1 : y0 * ((k : ℝ) / (xk * (xk - 1))) = (k : ℝ) * (y0 / xk) * (1 / (xk - 1)) := by
        field_simp [ne_of_gt hxk_pos, ne_of_gt hxk_m1_pos]
      have heq2 : ((k : ℝ) * YLr * (dH : ℝ)) / (XLr * XHr) = (k : ℝ) * (YLr / XLr) * ((dH : ℝ) / XHr) := by
        field_simp [ne_of_gt hXLr_pos, ne_of_gt hXHr_pos]
      rw [heq1, heq2]
      have h1 : (k : ℝ) * (y0 / xk) ≤ (k : ℝ) * (YLr / XLr) :=
        mul_le_mul_of_nonneg_left hrat_le (le_of_lt hk_pos)
      exact mul_le_mul h1 hinv_le (by positivity) (by positivity)
    have hceil := nat_div_ceil_le_real
      (k * ((d - 1) * dL - (d - m - 2) * nL) * dH * 10000)
      (((d - 1) * dL - k * nL) * ((d - 2) * dH - k * nH))
      (Nat.mul_pos hXL_nat hXH_nat)
    have hceil_r : ((k : ℝ) * YLr * (dH : ℝ)) / (XLr * XHr) ≤ (termCeil d m nL dL nH dH k : ℝ) / 10000 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
      have hlhs : ((k : ℝ) * YLr * (dH : ℝ)) / (XLr * XHr) * 10000 =
          ((k * ((d - 1) * dL - (d - m - 2) * nL) * dH * 10000 : ℕ) : ℝ) /
          ((((d - 1) * dL - k * nL) * ((d - 2) * dH - k * nH) : ℕ) : ℝ) := by
        dsimp only [YLr, XLr, XHr]; push_cast; ring
      rw [hlhs]
      exact hceil
    exact le_trans hterm_le hceil_r
  have hfac_nn : 0 ≤ ((r1 : ℝ) / b) * (2 / (b1 * b2)) := by positivity
  have hmul : gam ≤ ((r1 : ℝ) / b) * (2 / (b1 * b2)) * ((sumTermCeil d m nL dL nH dH (d - m - 2) : ℝ) / 10000) := by
    have hg : gam = ((r1 : ℝ) / b) * (2 / (b1 * b2)) * (y0 * B1) := by dsimp only [gam, y0]; ring
    rw [hg]
    exact mul_le_mul_of_nonneg_left hsum_bound hfac_nn
  have hceil2 := nat_div_ceil_le_real
    (2 * r1 * sumTermCeil d m nL dL nH dH (d - m - 2))
    ((d - m) * (d - m - 1) * (d - m - 2))
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hstep2 :
      ((r1 : ℝ) / b) * (2 / (b1 * b2)) * ((sumTermCeil d m nL dL nH dH (d - m - 2) : ℝ) / 10000) ≤
      (gamCeilIntR1 d m r1 nL dL nH dH : ℝ) / 10000 := by
    have hlhs :
        ((r1 : ℝ) / b) * (2 / (b1 * b2)) * ((sumTermCeil d m nL dL nH dH (d - m - 2) : ℝ) / 10000) =
        (((2 * r1 * sumTermCeil d m nL dL nH dH (d - m - 2) : ℕ) : ℝ) /
          ((((d - m) * (d - m - 1) * (d - m - 2) : ℕ) : ℝ))) / 10000 := by
      dsimp only [b, b1, b2]; push_cast; ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right hceil2 (by norm_num)
  exact le_trans hmul hstep2

private lemma gam_le_gamCeilInt (d m r1 nL dL nH dH : ℕ) (θ0 : ℝ)
    (hd : 8 ≤ d) (hmd : m + 3 ≤ d) (hr1 : r1 ≤ d - m)
    (hdL : 0 < dL) (hdH : 0 < dH)
    (hYL : (d - m - 2) * nL < (d - 1) * dL)
    (hXH : (d - m - 2) * nH < (d - 2) * dH)
    (hD0_lo : (nL : ℝ) / (dL : ℝ) ≤ 1 - θ0)
    (hD0_hi : 1 - θ0 ≤ (nH : ℝ) / (dH : ℝ)) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - (k : ℝ))
    let B1 : ℝ := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
    let gam : ℝ := ((r1 : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1
    gam ≤ (gamCeilInt d m nL dL nH dH : ℝ) / 10000 := by
  intro b b1 b2 xV B1 gam
  have h1 := gam_le_gamCeilIntR1 d m (d - m) nL dL nH dH θ0 hd hmd hdL hdH hYL hXH hD0_lo hD0_hi
  dsimp only at h1
  have hB1_nn : 0 ≤ B1 := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hdH_pos : (0 : ℝ) < (dH : ℝ) := by exact_mod_cast hdH
    have hb2_pos : (0 : ℝ) < b2 := by dsimp [b2]; exact_mod_cast (by omega : 0 < d - m - 2)
    have h1j : (d - 1 - j) ≤ d - m - 2 := by omega
    have hxj : 1 < xV j θ0 := by
      have heq : xV j θ0 = ((d : ℝ) - 1) - (↑(d - 1 - j) : ℝ) * (1 - θ0) := by
        dsimp only [xV]
        rw [Nat.cast_sub (by omega : j ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]; ring
      rw [heq]
      have hkj : (↑(d - 1 - j) : ℝ) * (1 - θ0) ≤ (↑(d - m - 2) : ℝ) * ((nH : ℝ) / (dH : ℝ)) := by
        have h1' : (↑(d - 1 - j) : ℝ) * (1 - θ0) ≤ (↑(d - 1 - j) : ℝ) * ((nH : ℝ) / (dH : ℝ)) :=
          mul_le_mul_of_nonneg_left hD0_hi (Nat.cast_nonneg _)
        have h2' : (↑(d - 1 - j) : ℝ) * ((nH : ℝ) / (dH : ℝ)) ≤ (↑(d - m - 2) : ℝ) * ((nH : ℝ) / (dH : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1j) (by positivity)
        linarith
      have h3' : (↑(d - m - 2) : ℝ) * ((nH : ℝ) / (dH : ℝ)) < (d : ℝ) - 2 := by
        rw [mul_div_assoc', div_lt_iff₀ hdH_pos]
        have hcast : (((d - m - 2) * nH : ℕ) : ℝ) < (((d - 2) * dH : ℕ) : ℝ) := by exact_mod_cast hXH
        push_cast at hcast; rw [Nat.cast_sub (by omega : 2 ≤ d)] at hcast; push_cast at hcast; linarith
      linarith
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hy0_nn : 0 ≤ xV (m + 1) θ0 := by
    have hdH_pos : (0 : ℝ) < (dH : ℝ) := by exact_mod_cast hdH
    have heq : xV (m + 1) θ0 = ((d : ℝ) - 1) - (↑(d - m - 2) : ℝ) * (1 - θ0) := by
      dsimp only [xV]
      have : d - m - 2 = d - 1 - (m + 1) := by omega
      rw [this, Nat.cast_sub (by omega : m + 1 ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast; ring
    rw [heq]
    have h1' : (↑(d - m - 2) : ℝ) * (1 - θ0) ≤ (↑(d - m - 2) : ℝ) * ((nH : ℝ) / (dH : ℝ)) :=
      mul_le_mul_of_nonneg_left hD0_hi (Nat.cast_nonneg _)
    have h3' : (↑(d - m - 2) : ℝ) * ((nH : ℝ) / (dH : ℝ)) < (d : ℝ) - 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hdH_pos]
      have hcast : (((d - m - 2) * nH : ℕ) : ℝ) < (((d - 2) * dH : ℕ) : ℝ) := by exact_mod_cast hXH
      push_cast at hcast; rw [Nat.cast_sub (by omega : 2 ≤ d)] at hcast; push_cast at hcast; linarith
    linarith
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < d - m)
  have hle_r1 : gam ≤ ((↑(d - m) : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1 := by
    have h1' : (r1 : ℝ) / b ≤ (↑(d - m) : ℝ) / b :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr1) (le_of_lt hb_pos)
    have hrest : 0 ≤ (2 / (b1 * b2)) * xV (m + 1) θ0 * B1 := by
      have hb1_pos : 0 < b1 := by dsimp [b1]; exact_mod_cast (by omega : 0 < d - m - 1)
      have hb2_pos : 0 < b2 := by dsimp [b2]; exact_mod_cast (by omega : 0 < d - m - 2)
      positivity
    calc gam = ((r1 : ℝ) / b) * ((2 / (b1 * b2)) * xV (m + 1) θ0 * B1) := by dsimp only [gam]; ring
      _ ≤ ((↑(d - m) : ℝ) / b) * ((2 / (b1 * b2)) * xV (m + 1) θ0 * B1) := mul_le_mul_of_nonneg_right h1' hrest
      _ = ((↑(d - m) : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1 := by ring
  have hceil_le : gamCeilIntR1 d m (d - m) nL dL nH dH ≤ gamCeilInt d m nL dL nH dH := by
    dsimp only [gamCeilIntR1, gamCeilInt]
    set B := d - m
    set B1n := B - 1
    set B2n := B - 2
    set S := sumTermCeil d m nL dL nH dH B2n
    have hB : 0 < B := by omega
    have hB12 : 0 < B1n * B2n := Nat.mul_pos (by omega) (by omega)
    have hnum : 2 * B * S + B * (B1n * B2n) - 1 ≤ B * (2 * S + B1n * B2n - 1) + (B - 1) := by
      have h1 : B * (2 * S + B1n * B2n - 1) = B * (2 * S + B1n * B2n) - B := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have h2 : B * (2 * S + B1n * B2n) = 2 * B * S + B * (B1n * B2n) := by ring
      omega
    have hdiv1 : (2 * B * S + B * B1n * B2n - 1) / (B * B1n * B2n) ≤
        (B * (2 * S + B1n * B2n - 1) + (B - 1)) / (B * (B1n * B2n)) := by
      rw [Nat.mul_assoc B B1n B2n]
      exact Nat.div_le_div_right hnum
    have hdiv2 : (B * (2 * S + B1n * B2n - 1) + (B - 1)) / (B * (B1n * B2n)) =
        (2 * S + B1n * B2n - 1) / (B1n * B2n) := by
      rw [← Nat.div_div_eq_div_mul]
      have hinner : (B * (2 * S + B1n * B2n - 1) + (B - 1)) / B = 2 * S + B1n * B2n - 1 := by
        rw [Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : B - 1 < B), add_zero]
      rw [hinner]
    exact hdiv2 ▸ hdiv1
  have hcast : (gamCeilIntR1 d m (d - m) nL dL nH dH : ℝ) / 10000 ≤ (gamCeilInt d m nL dL nH dH : ℝ) / 10000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hceil_le) (by norm_num)
  exact le_trans hle_r1 (le_trans h1 hcast)

private noncomputable def cF_of (b1 u g : ℝ) : ℝ :=
  g + (9 / 10 - g) * (1 - 3 / 10 * (u / b1) - 7 / 10 * (u / b1) ^ 3)

private noncomputable def dcF_of (b1 u g : ℝ) : ℝ :=
  (9 / 10 - g) * (3 / 10 / b1 + 7 / 10 * (3 * u ^ 2 - 3 * u + 1) / b1 ^ 3)

private lemma cF_sub_eq_dcF (b1 u g : ℝ) (hb1 : b1 ≠ 0) :
    cF_of b1 (u - 1) g - cF_of b1 u g = dcF_of b1 u g := by
  dsimp only [cF_of, dcF_of]
  field_simp [hb1]
  ring

private lemma cF_of_mono_g {b1 u g1 g2 : ℝ} (hb1 : 0 < b1) (hu : 0 ≤ u) (hg : g1 ≤ g2) :
    cF_of b1 u g1 ≤ cF_of b1 u g2 := by
  dsimp only [cF_of]
  have hcoef : 0 ≤ 3 / 10 * (u / b1) + 7 / 10 * (u / b1) ^ 3 := by positivity
  have hdiff :
      (g2 + (9 / 10 - g2) * (1 - 3 / 10 * (u / b1) - 7 / 10 * (u / b1) ^ 3)) -
      (g1 + (9 / 10 - g1) * (1 - 3 / 10 * (u / b1) - 7 / 10 * (u / b1) ^ 3)) =
      (g2 - g1) * (3 / 10 * (u / b1) + 7 / 10 * (u / b1) ^ 3) := by ring
  have : 0 ≤ (g2 - g1) * (3 / 10 * (u / b1) + 7 / 10 * (u / b1) ^ 3) :=
    mul_nonneg (by linarith) hcoef
  linarith

private lemma dcF_of_anti_g {b1 u g1 g2 : ℝ} (hb1 : 0 < b1) (hg : g1 ≤ g2) :
    dcF_of b1 u g2 ≤ dcF_of b1 u g1 := by
  dsimp only [dcF_of]
  have hq : 0 ≤ 3 * u ^ 2 - 3 * u + 1 := by
    have : 3 * u ^ 2 - 3 * u + 1 = 3 * (u - 1 / 2) ^ 2 + 1 / 4 := by ring
    rw [this]; positivity
  have hcoef : 0 ≤ 3 / 10 / b1 + 7 / 10 * (3 * u ^ 2 - 3 * u + 1) / b1 ^ 3 := by positivity
  have hdiff :
      (9 / 10 - g1) * (3 / 10 / b1 + 7 / 10 * (3 * u ^ 2 - 3 * u + 1) / b1 ^ 3) -
      (9 / 10 - g2) * (3 / 10 / b1 + 7 / 10 * (3 * u ^ 2 - 3 * u + 1) / b1 ^ 3) =
      (g2 - g1) * (3 / 10 / b1 + 7 / 10 * (3 * u ^ 2 - 3 * u + 1) / b1 ^ 3) := by ring
  have : 0 ≤ (g2 - g1) * (3 / 10 / b1 + 7 / 10 * (3 * u ^ 2 - 3 * u + 1) / b1 ^ 3) :=
    mul_nonneg (by linarith) hcoef
  linarith

-- ============================================================================
-- Exact 3-variable integer polynomial engine (P3) + certified nonnegativity
-- ============================================================================

private abbrev P1 := List ℤ
private abbrev P2 := List P1
private abbrev P3 := List P2

private def P1.add : P1 → P1 → P1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: P1.add as bs

private def P1.neg : P1 → P1
  | [] => []
  | a :: as => (-a) :: P1.neg as

private def P1.sub (p q : P1) : P1 := P1.add p (P1.neg q)

private def P1.scale (c : ℤ) (p : P1) : P1 :=
  if c == 0 then [] else p.map (c * ·)

private def P1.mul : P1 → P1 → P1
  | [], _ => []
  | a :: as, q => P1.add (P1.scale a q) (0 :: P1.mul as q)

private def P1.allNN : P1 → Bool
  | [] => true
  | a :: as => decide (0 ≤ a) && P1.allNN as

private noncomputable def P1.eval (x : ℝ) : P1 → ℝ
  | [] => 0
  | a :: as => (a : ℝ) + x * P1.eval x as

private lemma P1.eval_add (x : ℝ) (p q : P1) :
    P1.eval x (P1.add p q) = P1.eval x p + P1.eval x q := by
  induction p generalizing q with
  | nil => simp [P1.add, P1.eval]
  | cons a as ih =>
    cases q with
    | nil => simp [P1.add, P1.eval]
    | cons b bs => simp only [P1.add, P1.eval, Int.cast_add, ih]; ring

private lemma P1.eval_neg (x : ℝ) (p : P1) :
    P1.eval x (P1.neg p) = -P1.eval x p := by
  induction p with
  | nil => simp [P1.neg, P1.eval]
  | cons a as ih => simp only [P1.neg, P1.eval, Int.cast_neg, ih]; ring

private lemma P1.eval_sub (x : ℝ) (p q : P1) :
    P1.eval x (P1.sub p q) = P1.eval x p - P1.eval x q := by
  simp only [P1.sub, P1.eval_add, P1.eval_neg, sub_eq_add_neg]

private lemma P1.eval_scale (x : ℝ) (c : ℤ) (p : P1) :
    P1.eval x (P1.scale c p) = (c : ℝ) * P1.eval x p := by
  by_cases hc : c = 0
  · subst hc; simp [P1.scale, P1.eval]
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    simp only [P1.scale, hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [P1.eval]
    | cons a as ih => simp only [List.map_cons, P1.eval, Int.cast_mul, ih]; ring

private lemma P1.eval_mul (x : ℝ) (p q : P1) :
    P1.eval x (P1.mul p q) = P1.eval x p * P1.eval x q := by
  induction p with
  | nil => simp [P1.mul, P1.eval]
  | cons a as ih => simp only [P1.mul, P1.eval, P1.eval_add, P1.eval_scale, Int.cast_zero, ih]; ring

private lemma P1.eval_nonneg {x : ℝ} {p : P1} (hx : 0 ≤ x) (hp : P1.allNN p = true) :
    0 ≤ P1.eval x p := by
  induction p with
  | nil => simp [P1.eval]
  | cons a as ih =>
    simp only [P1.allNN, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [P1.eval]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.1
    have has : 0 ≤ P1.eval x as := ih hp.2
    positivity

private def P2.add : P2 → P2 → P2
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => P1.add a b :: P2.add as bs

private def P2.neg : P2 → P2
  | [] => []
  | a :: as => P1.neg a :: P2.neg as

private def P2.sub (p q : P2) : P2 := P2.add p (P2.neg q)

private def P2.scale (c : P1) (p : P2) : P2 :=
  match c with | [] => [] | _ => p.map (P1.mul c)

private def P2.mul : P2 → P2 → P2
  | [], _ => []
  | a :: as, q => P2.add (P2.scale a q) ([] :: P2.mul as q)

private def P2.allNN : P2 → Bool
  | [] => true
  | a :: as => P1.allNN a && P2.allNN as

private noncomputable def P2.eval (x y : ℝ) : P2 → ℝ
  | [] => 0
  | a :: as => P1.eval x a + y * P2.eval x y as

private lemma P2.eval_add (x y : ℝ) (p q : P2) :
    P2.eval x y (P2.add p q) = P2.eval x y p + P2.eval x y q := by
  induction p generalizing q with
  | nil => simp [P2.add, P2.eval]
  | cons a as ih =>
    cases q with
    | nil => simp [P2.add, P2.eval]
    | cons b bs => simp only [P2.add, P2.eval, P1.eval_add, ih]; ring

private lemma P2.eval_neg (x y : ℝ) (p : P2) :
    P2.eval x y (P2.neg p) = -P2.eval x y p := by
  induction p with
  | nil => simp [P2.neg, P2.eval]
  | cons a as ih => simp only [P2.neg, P2.eval, P1.eval_neg, ih]; ring

private lemma P2.eval_sub (x y : ℝ) (p q : P2) :
    P2.eval x y (P2.sub p q) = P2.eval x y p - P2.eval x y q := by
  simp only [P2.sub, P2.eval_add, P2.eval_neg, sub_eq_add_neg]

private lemma P2.eval_scale (x y : ℝ) (c : P1) (p : P2) :
    P2.eval x y (P2.scale c p) = P1.eval x c * P2.eval x y p := by
  cases c with
  | nil => simp [P2.scale, P1.eval, P2.eval]
  | cons c0 cs =>
    simp only [P2.scale]
    induction p with
    | nil => simp [P2.eval]
    | cons a as ih => simp only [List.map_cons, P2.eval, P1.eval_mul, ih]; ring

private lemma P2.eval_mul (x y : ℝ) (p q : P2) :
    P2.eval x y (P2.mul p q) = P2.eval x y p * P2.eval x y q := by
  induction p with
  | nil => simp [P2.mul, P2.eval]
  | cons a as ih => simp only [P2.mul, P2.eval, P2.eval_add, P2.eval_scale, P1.eval, ih]; ring

private lemma P2.eval_nonneg {x y : ℝ} {p : P2} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : P2.allNN p = true) :
    0 ≤ P2.eval x y p := by
  induction p with
  | nil => simp [P2.eval]
  | cons a as ih =>
    simp only [P2.allNN, Bool.and_eq_true] at hp
    simp only [P2.eval]
    have ha : 0 ≤ P1.eval x a := P1.eval_nonneg hx hp.1
    have has : 0 ≤ P2.eval x y as := ih hp.2
    positivity

private def P3.add : P3 → P3 → P3
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => P2.add a b :: P3.add as bs

private def P3.neg : P3 → P3
  | [] => []
  | a :: as => P2.neg a :: P3.neg as

private def P3.sub (p q : P3) : P3 := P3.add p (P3.neg q)

private def P3.scale (c : P2) (p : P3) : P3 :=
  match c with | [] => [] | _ => p.map (P2.mul c)

private def P3.mul : P3 → P3 → P3
  | [], _ => []
  | a :: as, q => P3.add (P3.scale a q) ([] :: P3.mul as q)

private def P3.const (c : ℤ) : P3 := [[[c]]]
private def P3.v : P3 := [[[0, 1]]]
private def P3.w : P3 := [[[], [1]]]
private def P3.q : P3 := [[], [[1]]]
private def P3.sq (p : P3) : P3 := P3.mul p p
private def P3.cube (p : P3) : P3 := P3.mul p (P3.mul p p)

private def P3.allNN : P3 → Bool
  | [] => true
  | a :: as => P2.allNN a && P3.allNN as

private noncomputable def P3.eval (x y z : ℝ) : P3 → ℝ
  | [] => 0
  | a :: as => P2.eval x y a + z * P3.eval x y z as

private lemma P3.eval_add (x y z : ℝ) (p q : P3) :
    P3.eval x y z (P3.add p q) = P3.eval x y z p + P3.eval x y z q := by
  induction p generalizing q with
  | nil => simp [P3.add, P3.eval]
  | cons a as ih =>
    cases q with
    | nil => simp [P3.add, P3.eval]
    | cons b bs => simp only [P3.add, P3.eval, P2.eval_add, ih]; ring

private lemma P3.eval_neg (x y z : ℝ) (p : P3) :
    P3.eval x y z (P3.neg p) = -P3.eval x y z p := by
  induction p with
  | nil => simp [P3.neg, P3.eval]
  | cons a as ih => simp only [P3.neg, P3.eval, P2.eval_neg, ih]; ring

private lemma P3.eval_sub (x y z : ℝ) (p q : P3) :
    P3.eval x y z (P3.sub p q) = P3.eval x y z p - P3.eval x y z q := by
  simp only [P3.sub, P3.eval_add, P3.eval_neg, sub_eq_add_neg]

private lemma P3.eval_scale (x y z : ℝ) (c : P2) (p : P3) :
    P3.eval x y z (P3.scale c p) = P2.eval x y c * P3.eval x y z p := by
  cases c with
  | nil => simp [P3.scale, P2.eval, P3.eval]
  | cons c0 cs =>
    simp only [P3.scale]
    induction p with
    | nil => simp [P3.eval]
    | cons a as ih => simp only [List.map_cons, P3.eval, P2.eval_mul, ih]; ring

private lemma P3.eval_mul (x y z : ℝ) (p q : P3) :
    P3.eval x y z (P3.mul p q) = P3.eval x y z p * P3.eval x y z q := by
  induction p with
  | nil => simp [P3.mul, P3.eval]
  | cons a as ih => simp only [P3.mul, P3.eval, P3.eval_add, P3.eval_scale, P2.eval, ih]; ring

private lemma P3.eval_sq (x y z : ℝ) (p : P3) :
    P3.eval x y z (P3.sq p) = (P3.eval x y z p) ^ 2 := by
  simp only [P3.sq, P3.eval_mul]; ring

private lemma P3.eval_cube (x y z : ℝ) (p : P3) :
    P3.eval x y z (P3.cube p) = (P3.eval x y z p) ^ 3 := by
  simp only [P3.cube, P3.eval_mul]; ring

private lemma P3.eval_const (x y z : ℝ) (c : ℤ) : P3.eval x y z (P3.const c) = (c : ℝ) := by
  simp [P3.const, P3.eval, P2.eval, P1.eval]

private lemma P3.eval_v (x y z : ℝ) : P3.eval x y z P3.v = x := by
  simp [P3.v, P3.eval, P2.eval, P1.eval]

private lemma P3.eval_w (x y z : ℝ) : P3.eval x y z P3.w = y := by
  simp [P3.w, P3.eval, P2.eval, P1.eval]

private lemma P3.eval_q (x y z : ℝ) : P3.eval x y z P3.q = z := by
  simp [P3.q, P3.eval, P2.eval, P1.eval]

private lemma P3.eval_nonneg {x y z : ℝ} {p : P3}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : P3.allNN p = true) :
    0 ≤ P3.eval x y z p := by
  induction p with
  | nil => simp [P3.eval]
  | cons a as ih =>
    simp only [P3.allNN, Bool.and_eq_true] at hp
    simp only [P3.eval]
    have ha : 0 ≤ P2.eval x y a := P2.eval_nonneg hx hy hp.1
    have has : 0 ≤ P3.eval x y z as := ih hp.2
    positivity

local instance : Add P3 := ⟨P3.add⟩
local instance : Sub P3 := ⟨P3.sub⟩
local instance : Mul P3 := ⟨P3.mul⟩
local instance : OfNat P3 n := ⟨P3.const n⟩

private lemma P3.eval_hadd (x y z : ℝ) (p q : P3) :
    P3.eval x y z (p + q) = P3.eval x y z p + P3.eval x y z q := P3.eval_add x y z p q

private lemma P3.eval_hsub (x y z : ℝ) (p q : P3) :
    P3.eval x y z (p - q) = P3.eval x y z p - P3.eval x y z q := P3.eval_sub x y z p q

private lemma P3.eval_hmul (x y z : ℝ) (p q : P3) :
    P3.eval x y z (p * q) = P3.eval x y z p * P3.eval x y z q := P3.eval_mul x y z p q

private lemma P3.eval_ofNat (x y z : ℝ) (n : ℕ) :
    P3.eval x y z (no_index (OfNat.ofNat n)) = (n : ℝ) := by
  change P3.eval x y z (P3.const (n : ℤ)) = (n : ℝ)
  rw [P3.eval_const]; norm_cast

-- --- B2a ---
private def B2a_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b2 := 1 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let y0m1N := b * b1 - b2
  let xk2N := b * b1 * (d - 1) - (u - 2) * (d - 2)
  let dcFN := (9 * (d - 2) * y0m1N - 10 * b * b1) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let cFk1N := 100 * b * b1 * P3.cube b1 + (9 * (d - 2) * y0m1N - 10 * b * b1) *
    (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  dcFN * b * xk2N - 100 * P3.sq b1 * (u - 1) * (d - 1) * y0m1N * xk2N - cFk1N * b * (d - 2)

private noncomputable def B2a_num (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b2 := 1 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let y0m1N := b * b1 - b2
  let xk2N := b * b1 * (d - 1) - (u - 2) * (d - 2)
  let dcFN := (9 * (d - 2) * y0m1N - 10 * b * b1) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let cFk1N := 100 * b * b1 * b1 ^ 3 + (9 * (d - 2) * y0m1N - 10 * b * b1) *
    (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  dcFN * b * xk2N - 100 * b1 ^ 2 * (u - 1) * (d - 1) * y0m1N * xk2N - cFk1N * b * (d - 2)

private lemma B2a_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B2a_p pv pw pq) = B2a_num (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B2a_p, B2a_num]
  simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private theorem B2a_q1_dec : P3.allNN (B2a_p P3.v P3.w (P3.q + 1)) = true := by decide
private theorem B2a_v3_dec : P3.allNN (B2a_p (P3.v + 3) P3.w 0) = true := by decide
private theorem B2a_w4_dec : P3.allNN (B2a_p P3.v (P3.w + 4) 0) = true := by decide

private def B2a_int (vn wn qn : ℕ) : ℤ :=
  let v : ℤ := vn; let w : ℤ := wn; let q : ℤ := qn
  let u := 2 + v; let b1 := 2 + v + w; let b2 := 1 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let y0m1N := b * b1 - b2
  let xk2N := b * b1 * (d - 1) - (u - 2) * (d - 2)
  let dcFN := (9 * (d - 2) * y0m1N - 10 * b * b1) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let cFk1N := 100 * b * b1 * b1 ^ 3 + (9 * (d - 2) * y0m1N - 10 * b * b1) *
    (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  dcFN * b * xk2N - 100 * b1 ^ 2 * (u - 1) * (d - 1) * y0m1N * xk2N - cFk1N * b * (d - 2)

private lemma B2a_int_cast (vn wn qn : ℕ) :
    (B2a_int vn wn qn : ℝ) = B2a_num (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  dsimp only [B2a_int, B2a_num]; push_cast; rfl

private theorem B2a_box_dec :
    allBelow 3 (fun vn => allBelow 4 fun wn => if vn + wn < 4 then true else decide (0 ≤ B2a_int vn wn 0)) = true := by
  decide

private lemma B2a_num_nonneg (vn wn qn : ℕ) (hd8 : 4 ≤ vn + wn + qn) :
    0 ≤ B2a_num (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  by_cases hq : 1 ≤ qn
  · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 1)) B2a_q1_dec
    rw [B2a_eval] at h
    simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_one] at h
    have hc : ((qn - 1 : ℕ) : ℝ) + 1 = (qn : ℝ) := by rw [Nat.cast_sub hq]; push_cast; ring
    rwa [hc] at h
  · have hq0 : qn = 0 := by omega
    subst hq0
    by_cases hv : 3 ≤ vn
    · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 3)) (Nat.cast_nonneg wn) le_rfl B2a_v3_dec
      rw [B2a_eval] at h
      simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_ofNat, Nat.cast_zero, Nat.cast_ofNat] at h
      have hc : ((vn - 3 : ℕ) : ℝ) + 3 = (vn : ℝ) := by rw [Nat.cast_sub hv]; push_cast; ring
      rw [hc] at h; rwa [Nat.cast_zero]
    · by_cases hw : 4 ≤ wn
      · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 4)) le_rfl B2a_w4_dec
        rw [B2a_eval] at h
        simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_ofNat, Nat.cast_zero, Nat.cast_ofNat] at h
        have hc : ((wn - 4 : ℕ) : ℝ) + 4 = (wn : ℝ) := by rw [Nat.cast_sub hw]; push_cast; ring
        rw [hc] at h; rwa [Nat.cast_zero]
      · have h1 := allBelow_spec B2a_box_dec vn (by omega)
        have h2 := allBelow_spec h1 wn (by omega)
        have hnot : ¬ (vn + wn < 4) := by omega
        simp only [hnot, ite_false, decide_eq_true_eq] at h2
        rw [← B2a_int_cast]
        exact_mod_cast h2

-- --- B3a ---
private def B3a_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b2 := 1 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let y0m1N := b * b1 - b2
  let ALB := P3.sq b - 3 * (u - 2)
  let cFkN := 100 * b * b1 * P3.cube b1 + (9 * (d - 2) * y0m1N - 10 * b * b1) *
    (10 * P3.cube b1 - 3 * u * P3.sq b1 - 7 * P3.cube u)
  (100 * P3.cube b1 * (d - 2) * y0m1N * ALB - P3.sq b * cFkN) * b * (d - 1) -
    100 * P3.sq b1 * u * (u - 1) * y0m1N * (P3.sq (d - 1) * P3.sq b - P3.sq (d - 2) * ALB)

private noncomputable def B3a_num (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b2 := 1 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let y0m1N := b * b1 - b2
  let ALB := b ^ 2 - 3 * (u - 2)
  let cFkN := 100 * b * b1 * b1 ^ 3 + (9 * (d - 2) * y0m1N - 10 * b * b1) *
    (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
  (100 * b1 ^ 3 * (d - 2) * y0m1N * ALB - b ^ 2 * cFkN) * b * (d - 1) -
    100 * b1 ^ 2 * u * (u - 1) * y0m1N * ((d - 1) ^ 2 * b ^ 2 - (d - 2) ^ 2 * ALB)

private lemma B3a_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B3a_p pv pw pq) = B3a_num (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B3a_p, B3a_num]
  simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private theorem B3a_dec : P3.allNN (B3a_p P3.v P3.w P3.q) = true := by decide

private lemma B3a_num_nonneg (v w q : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hq : 0 ≤ q) :
    0 ≤ B3a_num v w q := by
  have h := P3.eval_nonneg hv hw hq B3a_dec
  rw [B3a_eval, P3.eval_v, P3.eval_w, P3.eval_q] at h
  exact h

-- --- B1 (d >= 11, min_sum = 7, shifts (6, 6, 9)) ---
private def B1_c2_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let DC := (9 * d - 40) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let CF1 := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  let DEN := 2 * u * b * b1; let Dlo := 2 * P3.sq u * (d - 2)
  let p2 := (d - 1) * DEN - (u - 2) * Dlo
  2 * u * DC * p2 - 2 * u * CF1 * Dlo

private def B1_c1_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let DC := (9 * d - 40) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let CF1 := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  let DEN := 2 * u * b * b1; let Dlo := 2 * P3.sq u * (d - 2)
  let Zmax := (d - 1) * b * b1 - u * (u - 1) * (d - 2); let Dhi := Dlo + Zmax
  let p2 := (d - 1) * DEN - (u - 2) * Dlo; let q2 := (d - 1) * DEN - (u - 2) * Dhi
  SC * p2 + u * DC * (2 * q2 + p2) - u * CF1 * (2 * Dhi + Dlo)

private def B1_c0_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let DC := (9 * d - 40) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let CF1 := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  let DEN := 2 * u * b * b1; let Dlo := 2 * P3.sq u * (d - 2)
  let Zmax := (d - 1) * b * b1 - u * (u - 1) * (d - 2); let Dhi := Dlo + Zmax
  let q2 := (d - 1) * DEN - (u - 2) * Dhi
  SC * q2 + u * DC * q2 - u * CF1 * Dhi

private noncomputable def B1_c2 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let DEN := 2 * u * b * b1; let Dlo := 2 * u ^ 2 * (d - 2)
  let p2 := (d - 1) * DEN - (u - 2) * Dlo
  2 * u * DC * p2 - 2 * u * CF1 * Dlo

private noncomputable def B1_c1 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let DEN := 2 * u * b * b1; let Dlo := 2 * u ^ 2 * (d - 2)
  let Zmax := (d - 1) * b * b1 - u * (u - 1) * (d - 2); let Dhi := Dlo + Zmax
  let p2 := (d - 1) * DEN - (u - 2) * Dlo; let q2 := (d - 1) * DEN - (u - 2) * Dhi
  SC * p2 + u * DC * (2 * q2 + p2) - u * CF1 * (2 * Dhi + Dlo)

private noncomputable def B1_c0 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let DEN := 2 * u * b * b1; let Dlo := 2 * u ^ 2 * (d - 2)
  let Zmax := (d - 1) * b * b1 - u * (u - 1) * (d - 2); let Dhi := Dlo + Zmax
  let q2 := (d - 1) * DEN - (u - 2) * Dhi
  SC * q2 + u * DC * q2 - u * CF1 * Dhi

private def B1_pt_ok (vn wn qn : ℕ) : Bool :=
  let v : ℤ := vn; let w : ℤ := wn; let q : ℤ := qn
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let DEN := 2 * u * b * b1; let Dlo := 2 * u ^ 2 * (d - 2)
  let Zmax := (d - 1) * b * b1 - u * (u - 1) * (d - 2); let Dhi := Dlo + Zmax
  let p2 := (d - 1) * DEN - (u - 2) * Dlo; let q2 := (d - 1) * DEN - (u - 2) * Dhi
  decide (0 ≤ 2 * u * DC * p2 - 2 * u * CF1 * Dlo) &&
  decide (0 ≤ SC * p2 + u * DC * (2 * q2 + p2) - u * CF1 * (2 * Dhi + Dlo)) &&
  decide (0 ≤ SC * q2 + u * DC * q2 - u * CF1 * Dhi)

private lemma B1_c2_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B1_c2_p pv pw pq) = B1_c2 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B1_c2_p, B1_c2]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B1_c1_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B1_c1_p pv pw pq) = B1_c1 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B1_c1_p, B1_c1]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B1_c0_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B1_c0_p pv pw pq) = B1_c0 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B1_c0_p, B1_c0]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private theorem B1_c2_q_dec : P3.allNN (B1_c2_p P3.v P3.w (P3.q + 9)) = true := by decide
private theorem B1_c2_v_dec : P3.allNN (B1_c2_p (P3.v + 6) P3.w P3.q) = true := by decide
private theorem B1_c2_w_dec : P3.allNN (B1_c2_p P3.v (P3.w + 6) P3.q) = true := by decide
private theorem B1_c1_q_dec : P3.allNN (B1_c1_p P3.v P3.w (P3.q + 9)) = true := by decide
private theorem B1_c1_v_dec : P3.allNN (B1_c1_p (P3.v + 6) P3.w P3.q) = true := by decide
private theorem B1_c1_w_dec : P3.allNN (B1_c1_p P3.v (P3.w + 6) P3.q) = true := by decide
private theorem B1_c0_q_dec : P3.allNN (B1_c0_p P3.v P3.w (P3.q + 9)) = true := by decide
private theorem B1_c0_v_dec : P3.allNN (B1_c0_p (P3.v + 6) P3.w P3.q) = true := by decide
private theorem B1_c0_w_dec : P3.allNN (B1_c0_p P3.v (P3.w + 6) P3.q) = true := by decide

private theorem B1_box_dec :
    allBelow 6 (fun vn => allBelow 6 fun wn => allBelow 9 fun qn =>
      if vn + wn + qn < 7 then true else B1_pt_ok vn wn qn) = true := by decide

private lemma B1_pt_of_ok {vn wn qn : ℕ} (h : B1_pt_ok vn wn qn = true) :
    0 ≤ B1_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B1_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B1_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  unfold B1_pt_ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [B1_c2]; exact_mod_cast h.1.1
  · dsimp only [B1_c1]; exact_mod_cast h.1.2
  · dsimp only [B1_c0]; exact_mod_cast h.2

private lemma B1_coeffs_nonneg (vn wn qn : ℕ) (hsum : 7 ≤ vn + wn + qn) :
    0 ≤ B1_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B1_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B1_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  by_cases hq : 9 ≤ qn
  · have hc : ((qn - 9 : ℕ) : ℝ) + 9 = (qn : ℝ) := by rw [Nat.cast_sub hq]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 9)) B1_c2_q_dec
      rw [B1_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 9)) B1_c1_q_dec
      rw [B1_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 9)) B1_c0_q_dec
      rw [B1_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
  · by_cases hv : 6 ≤ vn
    · have hc : ((vn - 6 : ℕ) : ℝ) + 6 = (vn : ℝ) := by rw [Nat.cast_sub hv]; push_cast; ring
      refine ⟨?_, ?_, ?_⟩
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 6)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B1_c2_v_dec
        rw [B1_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 6)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B1_c1_v_dec
        rw [B1_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 6)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B1_c0_v_dec
        rw [B1_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · by_cases hw : 6 ≤ wn
      · have hc : ((wn - 6 : ℕ) : ℝ) + 6 = (wn : ℝ) := by rw [Nat.cast_sub hw]; push_cast; ring
        refine ⟨?_, ?_, ?_⟩
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 6)) (Nat.cast_nonneg qn) B1_c2_w_dec
          rw [B1_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 6)) (Nat.cast_nonneg qn) B1_c1_w_dec
          rw [B1_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 6)) (Nat.cast_nonneg qn) B1_c0_w_dec
          rw [B1_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h1 := allBelow_spec B1_box_dec vn (by omega)
        have h2 := allBelow_spec h1 wn (by omega)
        have h3 := allBelow_spec h2 qn (by omega)
        have hnot : ¬ (vn + wn + qn < 7) := by omega
        simp only [hnot, ite_false] at h3
        exact B1_pt_of_ok h3

-- --- B3b (d >= 11, min_sum = 7, shifts (7, 5, 5)) ---
private def B3b_c3_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let CFK := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * u * P3.sq b1 - 7 * P3.cube u)
  let ALB := P3.sq b - 3 * (u - 2); let A := ALB * SC - CFK * P3.sq b
  let p1 := b * b1; let r1 := (d - 1) * b * b1
  A * (d - 2) * P3.sq p1 * r1 + u * (u - 1) * P3.sq (d - 2) * ALB * SC * P3.sq p1 - u * (u - 1) * SC * P3.sq b * P3.sq r1

private def B3b_c2_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let CFK := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * u * P3.sq b1 - 7 * P3.cube u)
  let ALB := P3.sq b - 3 * (u - 2); let A := ALB * SC - CFK * P3.sq b
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let r1 := (d - 1) * b * b1; let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
  A * (d - 2) * (2 * p1 * q1 * r1 + P3.sq p1 * s1) + u * (u - 1) * P3.sq (d - 2) * ALB * SC * (2 * p1 * q1) - u * (u - 1) * SC * P3.sq b * (2 * r1 * s1)

private def B3b_c1_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let CFK := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * u * P3.sq b1 - 7 * P3.cube u)
  let ALB := P3.sq b - 3 * (u - 2); let A := ALB * SC - CFK * P3.sq b
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let r1 := (d - 1) * b * b1; let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
  A * (d - 2) * (P3.sq q1 * r1 + 2 * p1 * q1 * s1) + u * (u - 1) * P3.sq (d - 2) * ALB * SC * P3.sq q1 - u * (u - 1) * SC * P3.sq b * P3.sq s1

private def B3b_c0_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let CFK := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * u * P3.sq b1 - 7 * P3.cube u)
  let ALB := P3.sq b - 3 * (u - 2); let A := ALB * SC - CFK * P3.sq b
  let q1 := b * b1 - u * (u - 1); let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
  A * (d - 2) * P3.sq q1 * s1

private noncomputable def B3b_c3 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let CFK := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
  let ALB := b ^ 2 - 3 * (u - 2); let A := ALB * SC - CFK * b ^ 2
  let p1 := b * b1; let r1 := (d - 1) * b * b1
  A * (d - 2) * p1 ^ 2 * r1 + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * p1 ^ 2 - u * (u - 1) * SC * b ^ 2 * r1 ^ 2

private noncomputable def B3b_c2 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let CFK := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
  let ALB := b ^ 2 - 3 * (u - 2); let A := ALB * SC - CFK * b ^ 2
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let r1 := (d - 1) * b * b1; let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
  A * (d - 2) * (2 * p1 * q1 * r1 + p1 ^ 2 * s1) + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * (2 * p1 * q1) - u * (u - 1) * SC * b ^ 2 * (2 * r1 * s1)

private noncomputable def B3b_c1 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let CFK := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
  let ALB := b ^ 2 - 3 * (u - 2); let A := ALB * SC - CFK * b ^ 2
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let r1 := (d - 1) * b * b1; let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
  A * (d - 2) * (q1 ^ 2 * r1 + 2 * p1 * q1 * s1) + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * q1 ^ 2 - u * (u - 1) * SC * b ^ 2 * s1 ^ 2

private noncomputable def B3b_c0 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let CFK := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
  let ALB := b ^ 2 - 3 * (u - 2); let A := ALB * SC - CFK * b ^ 2
  let q1 := b * b1 - u * (u - 1); let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
  A * (d - 2) * q1 ^ 2 * s1

private def B3b_pt_ok (vn wn qn : ℕ) : Bool :=
  let v : ℤ := vn; let w : ℤ := wn; let q : ℤ := qn
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let CFK := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
  let ALB := b ^ 2 - 3 * (u - 2); let A := ALB * SC - CFK * b ^ 2
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let r1 := (d - 1) * b * b1; let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
  decide (0 ≤ A * (d - 2) * p1 ^ 2 * r1 + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * p1 ^ 2 - u * (u - 1) * SC * b ^ 2 * r1 ^ 2) &&
  decide (0 ≤ A * (d - 2) * (2 * p1 * q1 * r1 + p1 ^ 2 * s1) + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * (2 * p1 * q1) - u * (u - 1) * SC * b ^ 2 * (2 * r1 * s1)) &&
  decide (0 ≤ A * (d - 2) * (q1 ^ 2 * r1 + 2 * p1 * q1 * s1) + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * q1 ^ 2 - u * (u - 1) * SC * b ^ 2 * s1 ^ 2) &&
  decide (0 ≤ A * (d - 2) * q1 ^ 2 * s1)

private lemma B3b_c3_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B3b_c3_p pv pw pq) = B3b_c3 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B3b_c3_p, B3b_c3]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B3b_c2_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B3b_c2_p pv pw pq) = B3b_c2 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B3b_c2_p, B3b_c2]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B3b_c1_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B3b_c1_p pv pw pq) = B3b_c1 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B3b_c1_p, B3b_c1]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B3b_c0_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B3b_c0_p pv pw pq) = B3b_c0 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B3b_c0_p, B3b_c0]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private theorem B3b_c3_q_dec : P3.allNN (B3b_c3_p P3.v P3.w (P3.q + 5)) = true := by decide
private theorem B3b_c3_v_dec : P3.allNN (B3b_c3_p (P3.v + 7) P3.w P3.q) = true := by decide
private theorem B3b_c3_w_dec : P3.allNN (B3b_c3_p P3.v (P3.w + 5) P3.q) = true := by decide
private theorem B3b_c2_q_dec : P3.allNN (B3b_c2_p P3.v P3.w (P3.q + 5)) = true := by decide
private theorem B3b_c2_v_dec : P3.allNN (B3b_c2_p (P3.v + 7) P3.w P3.q) = true := by decide
private theorem B3b_c2_w_dec : P3.allNN (B3b_c2_p P3.v (P3.w + 5) P3.q) = true := by decide
private theorem B3b_c1_q_dec : P3.allNN (B3b_c1_p P3.v P3.w (P3.q + 5)) = true := by decide
private theorem B3b_c1_v_dec : P3.allNN (B3b_c1_p (P3.v + 7) P3.w P3.q) = true := by decide
private theorem B3b_c1_w_dec : P3.allNN (B3b_c1_p P3.v (P3.w + 5) P3.q) = true := by decide
private theorem B3b_c0_q_dec : P3.allNN (B3b_c0_p P3.v P3.w (P3.q + 5)) = true := by decide
private theorem B3b_c0_v_dec : P3.allNN (B3b_c0_p (P3.v + 7) P3.w P3.q) = true := by decide
private theorem B3b_c0_w_dec : P3.allNN (B3b_c0_p P3.v (P3.w + 5) P3.q) = true := by decide

private theorem B3b_box_dec :
    allBelow 7 (fun vn => allBelow 5 fun wn => allBelow 5 fun qn =>
      if vn + wn + qn < 7 then true else B3b_pt_ok vn wn qn) = true := by decide

private lemma B3b_pt_of_ok {vn wn qn : ℕ} (h : B3b_pt_ok vn wn qn = true) :
    0 ≤ B3b_c3 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B3b_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B3b_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B3b_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  unfold B3b_pt_ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [B3b_c3]; exact_mod_cast h.1.1.1
  · dsimp only [B3b_c2]; exact_mod_cast h.1.1.2
  · dsimp only [B3b_c1]; exact_mod_cast h.1.2
  · dsimp only [B3b_c0]; exact_mod_cast h.2

private lemma B3b_coeffs_nonneg (vn wn qn : ℕ) (hsum : 7 ≤ vn + wn + qn) :
    0 ≤ B3b_c3 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B3b_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B3b_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B3b_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  by_cases hq : 5 ≤ qn
  · have hc : ((qn - 5 : ℕ) : ℝ) + 5 = (qn : ℝ) := by rw [Nat.cast_sub hq]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 5)) B3b_c3_q_dec
      rw [B3b_c3_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 5)) B3b_c2_q_dec
      rw [B3b_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 5)) B3b_c1_q_dec
      rw [B3b_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 5)) B3b_c0_q_dec
      rw [B3b_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
  · by_cases hv : 7 ≤ vn
    · have hc : ((vn - 7 : ℕ) : ℝ) + 7 = (vn : ℝ) := by rw [Nat.cast_sub hv]; push_cast; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 7)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B3b_c3_v_dec
        rw [B3b_c3_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 7)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B3b_c2_v_dec
        rw [B3b_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 7)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B3b_c1_v_dec
        rw [B3b_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 7)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B3b_c0_v_dec
        rw [B3b_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · by_cases hw : 5 ≤ wn
      · have hc : ((wn - 5 : ℕ) : ℝ) + 5 = (wn : ℝ) := by rw [Nat.cast_sub hw]; push_cast; ring
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 5)) (Nat.cast_nonneg qn) B3b_c3_w_dec
          rw [B3b_c3_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 5)) (Nat.cast_nonneg qn) B3b_c2_w_dec
          rw [B3b_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 5)) (Nat.cast_nonneg qn) B3b_c1_w_dec
          rw [B3b_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 5)) (Nat.cast_nonneg qn) B3b_c0_w_dec
          rw [B3b_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h1 := allBelow_spec B3b_box_dec vn (by omega)
        have h2 := allBelow_spec h1 wn (by omega)
        have h3 := allBelow_spec h2 qn (by omega)
        have hnot : ¬ (vn + wn + qn < 7) := by omega
        simp only [hnot, ite_false] at h3
        exact B3b_pt_of_ok h3

-- --- B2b (d >= 18, min_sum = 14, shifts (14, 12, 12)) ---
private def B2b_c3_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let DC := (9 * d - 40) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let CF1 := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  let p1 := b * b1; let p2 := b * b1; let r2 := (d - 1) * b * b1
  let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2)
  DC * (d - 2) * p1 * p2 * p3 - SC * (u - 1) * r2 * p3 - CF1 * P3.sq (d - 2) * p1 * p2

private def B2b_c2_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let DC := (9 * d - 40) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let CF1 := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let p2 := b * b1; let q2 := b * b1 - P3.sq (u - 1)
  let r2 := (d - 1) * b * b1; let s2 := (d - 1) * b * b1 - P3.sq (u - 1) * (d - 2)
  let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2); let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
  DC * (d - 2) * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) - SC * (u - 1) * (r2 * q3 + s2 * p3) - CF1 * P3.sq (d - 2) * (u * p1 * p2 + p1 * q2 + q1 * p2)

private def B2b_c1_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * P3.cube b1
  let DC := (9 * d - 40) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let CF1 := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let p2 := b * b1; let q2 := b * b1 - P3.sq (u - 1)
  let s2 := (d - 1) * b * b1 - P3.sq (u - 1) * (d - 2)
  let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2); let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
  DC * (d - 2) * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) - SC * (u - 1) * s2 * q3 - CF1 * P3.sq (d - 2) * (u * (p1 * q2 + q1 * p2) + q1 * q2)

private def B2b_c0_p (v w q : P3) : P3 :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let DC := (9 * d - 40) * (3 * P3.sq b1 + 7 * (3 * P3.sq u - 3 * u + 1))
  let CF1 := 400 * P3.cube b1 + (9 * d - 40) * (10 * P3.cube b1 - 3 * (u - 1) * P3.sq b1 - 7 * P3.cube (u - 1))
  let q1 := b * b1 - u * (u - 1); let q2 := b * b1 - P3.sq (u - 1)
  let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
  DC * (d - 2) * q1 * q2 * q3 - CF1 * P3.sq (d - 2) * u * q1 * q2

private noncomputable def B2b_c3 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let p1 := b * b1; let p2 := b * b1; let r2 := (d - 1) * b * b1
  let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2)
  DC * (d - 2) * p1 * p2 * p3 - SC * (u - 1) * r2 * p3 - CF1 * (d - 2) ^ 2 * p1 * p2

private noncomputable def B2b_c2 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let p2 := b * b1; let q2 := b * b1 - (u - 1) ^ 2
  let r2 := (d - 1) * b * b1; let s2 := (d - 1) * b * b1 - (u - 1) ^ 2 * (d - 2)
  let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2); let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
  DC * (d - 2) * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) - SC * (u - 1) * (r2 * q3 + s2 * p3) - CF1 * (d - 2) ^ 2 * (u * p1 * p2 + p1 * q2 + q1 * p2)

private noncomputable def B2b_c1 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let p2 := b * b1; let q2 := b * b1 - (u - 1) ^ 2
  let s2 := (d - 1) * b * b1 - (u - 1) ^ 2 * (d - 2)
  let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2); let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
  DC * (d - 2) * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) - SC * (u - 1) * s2 * q3 - CF1 * (d - 2) ^ 2 * (u * (p1 * q2 + q1 * p2) + q1 * q2)

private noncomputable def B2b_c0 (v w q : ℝ) : ℝ :=
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let q1 := b * b1 - u * (u - 1); let q2 := b * b1 - (u - 1) ^ 2
  let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
  DC * (d - 2) * q1 * q2 * q3 - CF1 * (d - 2) ^ 2 * u * q1 * q2

private def B2b_pt_ok (vn wn qn : ℕ) : Bool :=
  let v : ℤ := vn; let w : ℤ := wn; let q : ℤ := qn
  let u := 2 + v; let b1 := 2 + v + w; let b := 3 + v + w; let d := 4 + v + w + q
  let SC := 100 * d * b1 ^ 3
  let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
  let p2 := b * b1; let q2 := b * b1 - (u - 1) ^ 2
  let r2 := (d - 1) * b * b1; let s2 := (d - 1) * b * b1 - (u - 1) ^ 2 * (d - 2)
  let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2); let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
  decide (0 ≤ DC * (d - 2) * p1 * p2 * p3 - SC * (u - 1) * r2 * p3 - CF1 * (d - 2) ^ 2 * p1 * p2) &&
  decide (0 ≤ DC * (d - 2) * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) - SC * (u - 1) * (r2 * q3 + s2 * p3) - CF1 * (d - 2) ^ 2 * (u * p1 * p2 + p1 * q2 + q1 * p2)) &&
  decide (0 ≤ DC * (d - 2) * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) - SC * (u - 1) * s2 * q3 - CF1 * (d - 2) ^ 2 * (u * (p1 * q2 + q1 * p2) + q1 * q2)) &&
  decide (0 ≤ DC * (d - 2) * q1 * q2 * q3 - CF1 * (d - 2) ^ 2 * u * q1 * q2)

private lemma B2b_c3_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B2b_c3_p pv pw pq) = B2b_c3 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B2b_c3_p, B2b_c3]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B2b_c2_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B2b_c2_p pv pw pq) = B2b_c2 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B2b_c2_p, B2b_c2]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B2b_c1_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B2b_c1_p pv pw pq) = B2b_c1 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B2b_c1_p, B2b_c1]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private lemma B2b_c0_eval (x y z : ℝ) (pv pw pq : P3) :
    P3.eval x y z (B2b_c0_p pv pw pq) = B2b_c0 (P3.eval x y z pv) (P3.eval x y z pw) (P3.eval x y z pq) := by
  dsimp only [B2b_c0_p, B2b_c0]; simp only [P3.eval_hadd, P3.eval_hsub, P3.eval_hmul, P3.eval_sq, P3.eval_cube, P3.eval_ofNat, Nat.cast_ofNat, Nat.cast_one]

private theorem B2b_c3_q_dec : P3.allNN (B2b_c3_p P3.v P3.w (P3.q + 12)) = true := by decide
private theorem B2b_c3_v_dec : P3.allNN (B2b_c3_p (P3.v + 14) P3.w P3.q) = true := by decide
private theorem B2b_c3_w_dec : P3.allNN (B2b_c3_p P3.v (P3.w + 12) P3.q) = true := by decide
private theorem B2b_c2_q_dec : P3.allNN (B2b_c2_p P3.v P3.w (P3.q + 12)) = true := by decide
private theorem B2b_c2_v_dec : P3.allNN (B2b_c2_p (P3.v + 14) P3.w P3.q) = true := by decide
private theorem B2b_c2_w_dec : P3.allNN (B2b_c2_p P3.v (P3.w + 12) P3.q) = true := by decide
private theorem B2b_c1_q_dec : P3.allNN (B2b_c1_p P3.v P3.w (P3.q + 12)) = true := by decide
private theorem B2b_c1_v_dec : P3.allNN (B2b_c1_p (P3.v + 14) P3.w P3.q) = true := by decide
private theorem B2b_c1_w_dec : P3.allNN (B2b_c1_p P3.v (P3.w + 12) P3.q) = true := by decide
private theorem B2b_c0_q_dec : P3.allNN (B2b_c0_p P3.v P3.w (P3.q + 12)) = true := by decide
private theorem B2b_c0_v_dec : P3.allNN (B2b_c0_p (P3.v + 14) P3.w P3.q) = true := by decide
private theorem B2b_c0_w_dec : P3.allNN (B2b_c0_p P3.v (P3.w + 12) P3.q) = true := by decide

private theorem B2b_box_dec :
    allBelow 14 (fun vn => allBelow 12 fun wn => allBelow 12 fun qn =>
      if vn + wn + qn < 14 then true else B2b_pt_ok vn wn qn) = true := by decide

private lemma B2b_pt_of_ok {vn wn qn : ℕ} (h : B2b_pt_ok vn wn qn = true) :
    0 ≤ B2b_c3 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B2b_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B2b_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B2b_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  unfold B2b_pt_ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [B2b_c3]; exact_mod_cast h.1.1.1
  · dsimp only [B2b_c2]; exact_mod_cast h.1.1.2
  · dsimp only [B2b_c1]; exact_mod_cast h.1.2
  · dsimp only [B2b_c0]; exact_mod_cast h.2

private lemma B2b_coeffs_nonneg (vn wn qn : ℕ) (hsum : 14 ≤ vn + wn + qn) :
    0 ≤ B2b_c3 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B2b_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B2b_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) ∧
    0 ≤ B2b_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
  by_cases hq : 12 ≤ qn
  · have hc : ((qn - 12 : ℕ) : ℝ) + 12 = (qn : ℝ) := by rw [Nat.cast_sub hq]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 12)) B2b_c3_q_dec
      rw [B2b_c3_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 12)) B2b_c2_q_dec
      rw [B2b_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 12)) B2b_c1_q_dec
      rw [B2b_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg wn) (Nat.cast_nonneg (qn - 12)) B2b_c0_q_dec
      rw [B2b_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
  · by_cases hv : 14 ≤ vn
    · have hc : ((vn - 14 : ℕ) : ℝ) + 14 = (vn : ℝ) := by rw [Nat.cast_sub hv]; push_cast; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 14)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B2b_c3_v_dec
        rw [B2b_c3_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 14)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B2b_c2_v_dec
        rw [B2b_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 14)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B2b_c1_v_dec
        rw [B2b_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h := P3.eval_nonneg (Nat.cast_nonneg (vn - 14)) (Nat.cast_nonneg wn) (Nat.cast_nonneg qn) B2b_c0_v_dec
        rw [B2b_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
    · by_cases hw : 12 ≤ wn
      · have hc : ((wn - 12 : ℕ) : ℝ) + 12 = (wn : ℝ) := by rw [Nat.cast_sub hw]; push_cast; ring
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 12)) (Nat.cast_nonneg qn) B2b_c3_w_dec
          rw [B2b_c3_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 12)) (Nat.cast_nonneg qn) B2b_c2_w_dec
          rw [B2b_c2_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 12)) (Nat.cast_nonneg qn) B2b_c1_w_dec
          rw [B2b_c1_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
        · have h := P3.eval_nonneg (Nat.cast_nonneg vn) (Nat.cast_nonneg (wn - 12)) (Nat.cast_nonneg qn) B2b_c0_w_dec
          rw [B2b_c0_eval] at h; simp only [P3.eval_hadd, P3.eval_v, P3.eval_w, P3.eval_q, P3.eval_ofNat, Nat.cast_ofNat] at h; rwa [hc] at h
      · have h1 := allBelow_spec B2b_box_dec vn (by omega)
        have h2 := allBelow_spec h1 wn (by omega)
        have h3 := allBelow_spec h2 qn (by omega)
        have hnot : ¬ (vn + wn + qn < 14) := by omega
        simp only [hnot, ite_false] at h3
        exact B2b_pt_of_ok h3

-- ============================================================================
-- Small-d kernel-decidable integer checks (B2b: 8<=d<=17, B3b: 8<=d<=10, B1: 8<=d<=10)
-- ============================================================================

private def checkB2bInterval (d m k DaN DbN : ℕ) : Bool :=
  let b := d - m
  let b1 := b - 1
  let b2 := b - 2
  let u := d - k - 1
  let DEN := 2 * b * b1
  let DelN := 2 * (d - 2)
  let DtopN := 2 * u * (d - 2)
  let gn := min (gamCeilInt d m DaN DEN DbN DEN) ((40000 + d - 1) / d)
  let dz : ℤ := d; let b1z : ℤ := b1; let uz : ℤ := u
  let DENz : ℤ := DEN; let DelNz : ℤ := DelN; let DtopNz : ℤ := DtopN
  let DaNz : ℤ := DaN; let DbNz : ℤ := DbN; let gnz : ℤ := gn
  let SC : ℤ := 100000 * b1z ^ 3
  let DC : ℤ := (9000 - gnz) * (3 * b1z ^ 2 + 7 * (3 * uz ^ 2 - 3 * uz + 1))
  let CF1 : ℤ := 10 * b1z ^ 3 * gnz + (9000 - gnz) * (10 * b1z ^ 3 - 3 * (uz - 1) * b1z ^ 2 - 7 * (uz - 1) ^ 3)
  let p1 : ℤ := (dz - 2) * DENz - uz * (DaNz - DelNz)
  let q1 : ℤ := (dz - 2) * DENz - uz * (DbNz - DelNz)
  let p2 : ℤ := (dz - 2) * DENz - (uz - 1) * (DaNz - DelNz)
  let q2 : ℤ := (dz - 2) * DENz - (uz - 1) * (DbNz - DelNz)
  let r2 : ℤ := (dz - 1) * DENz - (uz - 1) * (DaNz - DelNz)
  let s2 : ℤ := (dz - 1) * DENz - (uz - 1) * (DbNz - DelNz)
  let p3 : ℤ := (dz - 1) * DENz - (uz - 2) * DaNz
  let q3 : ℤ := (dz - 1) * DENz - (uz - 2) * DbNz
  let ea : ℤ := DtopNz - DaNz
  let eb : ℤ := DtopNz - DbNz
  let c3 : ℤ := DC * p1 * p2 * p3 - SC * ea * r2 * p3 - DaNz * CF1 * p1 * p2
  let c2 : ℤ := DC * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) -
    SC * (ea * (r2 * q3 + s2 * p3) + eb * r2 * p3) - CF1 * (DaNz * (p1 * q2 + q1 * p2) + DbNz * p1 * p2)
  let c1 : ℤ := DC * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) -
    SC * (ea * s2 * q3 + eb * (r2 * q3 + s2 * p3)) - CF1 * (DaNz * q1 * q2 + DbNz * (p1 * q2 + q1 * p2))
  let c0 : ℤ := DC * q1 * q2 * q3 - SC * eb * s2 * q3 - DbNz * CF1 * q1 * q2
  decide (b2 * DaN < (d - 1) * DEN) &&
  decide (b2 * DbN < (d - 2) * DEN) &&
  decide (gn ≤ 9000) &&
  decide (0 ≤ c3) && decide (0 ≤ c2) && decide (0 ≤ c1) && decide (0 ≤ c0)

private def checkB2bSmallAll : Bool :=
  allBelow 10 fun d0 =>
    let d := d0 + 8
    allBelow (d - 3) fun m0 =>
      let m := m0 + 1
      allBelow (d - 2 - m) fun k0 =>
        let k := k0 + m
        let u := d - k - 1
        let DelN := 2 * (d - 2)
        let DmidN := (1 + u) * (d - 2)
        let DtopN := 2 * u * (d - 2)
        checkB2bInterval d m k DelN DmidN && checkB2bInterval d m k DmidN DtopN

private theorem checkB2bSmall_decide : checkB2bSmallAll = true := by decide

private def checkB3bInterval (d m k DaN DbN : ℕ) : Bool :=
  let b := d - m
  let b1 := b - 1
  let b2 := b - 2
  let u := d - k - 1
  let DEN := 2 * b * b1
  let DelN := 2 * (d - 2)
  let DtopN := 2 * u * (d - 2)
  let gn := min (gamCeilInt d m DaN DEN DbN DEN) ((40000 + d - 1) / d)
  let dz : ℤ := d; let bz : ℤ := b; let b1z : ℤ := b1; let uz : ℤ := u
  let DENz : ℤ := DEN; let DelNz : ℤ := DelN; let DtopNz : ℤ := DtopN
  let DaNz : ℤ := DaN; let DbNz : ℤ := DbN; let gnz : ℤ := gn
  let SC : ℤ := 100000 * b1z ^ 3
  let CFK : ℤ := 10 * b1z ^ 3 * gnz + (9000 - gnz) * (10 * b1z ^ 3 - 3 * uz * b1z ^ 2 - 7 * uz ^ 3)
  let ALB : ℤ := bz ^ 2 - 3 * (uz - 2)
  let A : ℤ := ALB * SC - CFK * bz ^ 2
  let r1 : ℤ := (dz - 1) * DENz - uz * (DaNz - DelNz)
  let s1 : ℤ := (dz - 1) * DENz - uz * (DbNz - DelNz)
  let p1 : ℤ := r1 - DENz; let q1 : ℤ := s1 - DENz
  let r2 : ℤ := (dz - 1) * DENz - (uz - 1) * (DaNz - DelNz)
  let s2 : ℤ := (dz - 1) * DENz - (uz - 1) * (DbNz - DelNz)
  let p2 : ℤ := r2 - DENz; let q2 : ℤ := s2 - DENz
  let ea : ℤ := uz * (DtopNz - DaNz); let eb : ℤ := uz * (DtopNz - DbNz)
  let P1_3 := r1 * p1 * p2
  let P1_2 := r1 * p1 * q2 + r1 * q1 * p2 + s1 * p1 * p2
  let P1_1 := r1 * q1 * q2 + s1 * p1 * q2 + s1 * q1 * p2
  let P1_0 := s1 * q1 * q2
  let P2_3 := ea * p1 * p2
  let P2_2 := ea * p1 * q2 + ea * q1 * p2 + eb * p1 * p2
  let P2_1 := ea * q1 * q2 + eb * p1 * q2 + eb * q1 * p2
  let P2_0 := eb * q1 * q2
  let P3_3 := ea * r1 * r2
  let P3_2 := ea * r1 * s2 + ea * s1 * r2 + eb * r1 * r2
  let P3_1 := ea * s1 * s2 + eb * r1 * s2 + eb * s1 * r2
  let P3_0 := eb * s1 * s2
  let c3 : ℤ := A * P1_3 + ALB * SC * P2_3 - SC * bz ^ 2 * P3_3
  let c2 : ℤ := A * P1_2 + ALB * SC * P2_2 - SC * bz ^ 2 * P3_2
  let c1 : ℤ := A * P1_1 + ALB * SC * P2_1 - SC * bz ^ 2 * P3_1
  let c0 : ℤ := A * P1_0 + ALB * SC * P2_0 - SC * bz ^ 2 * P3_0
  decide (b2 * DaN < (d - 1) * DEN) &&
  decide (b2 * DbN < (d - 2) * DEN) &&
  decide (gn ≤ 9000) &&
  decide (0 ≤ c3) && decide (0 ≤ c2) && decide (0 ≤ c1) && decide (0 ≤ c0)

private def checkB3bSmallAll : Bool :=
  allBelow 3 fun d0 =>
    let d := d0 + 8
    allBelow (d - 3) fun m0 =>
      let m := m0 + 1
      allBelow (d - 2 - m) fun k0 =>
        let k := k0 + m
        let u := d - k - 1
        let DelN := 2 * (d - 2)
        let DmidN := (1 + u) * (d - 2)
        let DtopN := 2 * u * (d - 2)
        checkB3bInterval d m k DelN DmidN && checkB3bInterval d m k DmidN DtopN

private theorem checkB3bSmall_decide : checkB3bSmallAll = true := by decide

private def b1SmallCap (d m k : ℕ) : ℕ :=
  if d = 8 && m = 1 && k = 1 then 4580
  else if d = 8 && m = 1 && k = 2 then 4770
  else if d = 8 && m = 1 && k = 3 then 4930
  else if d = 8 && m = 2 && k = 2 then 4340
  else if d = 9 && m = 1 && k = 1 then 4120
  else (40000 + d - 1) / d

private def checkB1SmallR1Cap (d m k gCap : ℕ) : Bool :=
  let b := d - m
  let b1 := b - 1
  let b2 := b - 2
  let u := d - k - 1
  let nL := u * (d - 2)
  let dL := b * b1
  allBelow (b + 1) fun r1 =>
    let hMin := max 1 (m + 2 * b - 1 - 3 * r1)
    let nH := (d - 1) * b - (r1 + hMin)
    let dH := b * b1
    if nH * dL < nL * dH then true
    else
      decide (b2 * nL < (d - 1) * dL) &&
      decide (b2 * nH < (d - 2) * dH) &&
      decide (r1 + hMin ≤ (d - 1) * b) &&
      decide (gamCeilIntR1 d m r1 nL dL nH dH ≤ gCap)

private theorem checkB1SpecialCaps_decide :
    (checkB1SmallR1Cap 8 1 1 4580 &&
     checkB1SmallR1Cap 8 1 2 4770 &&
     checkB1SmallR1Cap 8 1 3 4930 &&
     checkB1SmallR1Cap 8 2 2 4340 &&
     checkB1SmallR1Cap 9 1 1 4120) = true := by decide

private def b1Gn (d m k DaN DbN : ℕ) : ℕ :=
  let b := d - m
  let b1 := b - 1
  let b2 := b - 2
  let u := d - k - 1
  let DEN := 8 * u * b * b1
  let gCap := b1SmallCap d m k
  if b2 * DaN < (d - 1) * DEN && b2 * DbN < (d - 2) * DEN then
    min gCap (gamCeilInt d m DaN DEN DbN DEN)
  else gCap

private def checkB1Interval (d m k DaN DbN : ℕ) : Bool :=
  let b := d - m
  let b1 := b - 1
  let u := d - k - 1
  let DEN := 8 * u * b * b1
  let DelN := 8 * u * (d - 2)
  let DloN := u * DelN
  let gn := b1Gn d m k DaN DbN
  let dz : ℤ := d; let b1z : ℤ := b1; let uz : ℤ := u
  let DENz : ℤ := DEN; let DelNz : ℤ := DelN; let DloNz : ℤ := DloN
  let DaNz : ℤ := DaN; let DbNz : ℤ := DbN; let gnz : ℤ := gn
  let SC : ℤ := 100000 * b1z ^ 3
  let DC : ℤ := (9000 - gnz) * (3 * b1z ^ 2 + 7 * (3 * uz ^ 2 - 3 * uz + 1))
  let CF1 : ℤ := 10 * b1z ^ 3 * gnz + (9000 - gnz) * (10 * b1z ^ 3 - 3 * (uz - 1) * b1z ^ 2 - 7 * (uz - 1) ^ 3)
  let p1 : ℤ := (dz - 1) * DENz - uz * (DaNz - DelNz)
  let q1 : ℤ := (dz - 1) * DENz - uz * (DbNz - DelNz)
  let p2 : ℤ := (dz - 1) * DENz - (uz - 2) * DaNz
  let q2 : ℤ := (dz - 1) * DENz - (uz - 2) * DbNz
  let za : ℤ := DaNz - DloNz
  let zb : ℤ := DbNz - DloNz
  let c2 : ℤ := SC * za * p2 + DC * p1 * p2 - DaNz * CF1 * p1
  let c1 : ℤ := SC * (za * q2 + zb * p2) + DC * (p1 * q2 + q1 * p2) - CF1 * (DaNz * q1 + DbNz * p1)
  let c0 : ℤ := SC * zb * q2 + DC * q1 * q2 - DbNz * CF1 * q1
  decide (gn ≤ 9000) && decide (0 ≤ c2) && decide (0 ≤ c1) && decide (0 ≤ c0)

private def checkB1SmallAll : Bool :=
  allBelow 3 fun d0 =>
    let d := d0 + 8
    allBelow (d - 3) fun m0 =>
      let m := m0 + 1
      let b := d - m
      let b1 := b - 1
      allBelow (d - 2 - m) fun k0 =>
        let k := k0 + m
        let u := d - k - 1
        let DelN := 8 * u * (d - 2)
        let DloN := u * DelN
        let ZqN := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
        let D1N := DloN + ZqN
        let D2N := DloN + 2 * ZqN
        let DhiN := DloN + 4 * ZqN
        checkB1Interval d m k DloN D1N &&
        checkB1Interval d m k D1N D2N &&
        checkB1Interval d m k D2N DhiN

private theorem checkB1Small_decide : checkB1SmallAll = true := by decide

-- ============================================================================
-- Small-d interval bridge lemmas
-- ============================================================================

private lemma b2b_alg_step (DC SC CF1 M x1 x2 y2 x3 eD D0 : ℝ)
    (hSC : SC ≠ 0) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hx3 : x3 ≠ 0) :
    (DC / SC - eD * y2 / (x1 * x2) - (D0 / x3) * (CF1 / SC)) * (SC * M ^ 3 * (x1 * x2) * x3) =
      DC * (M * x1) * (M * x2) * (M * x3) -
      SC * (M * eD) * (M * y2) * (M * x3) -
      CF1 * (M * D0) * (M * x1) * (M * x2) := by
  field_simp [hSC, hx1, hx2, hx3]

private lemma b2b_poly_expand (DC SC CF1 p1 q1 p2 q2 r2 s2 p3 q3 ea eb Da Db aa tt : ℝ) :
    DC * (p1 * aa + q1 * tt) * (p2 * aa + q2 * tt) * (p3 * aa + q3 * tt) -
      SC * (ea * aa + eb * tt) * (r2 * aa + s2 * tt) * (p3 * aa + q3 * tt) -
      CF1 * (Da * aa + Db * tt) * (p1 * aa + q1 * tt) * (p2 * aa + q2 * tt) =
    (DC * p1 * p2 * p3 - SC * ea * r2 * p3 - Da * CF1 * p1 * p2) * aa ^ 3 +
    (DC * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) -
      SC * (ea * (r2 * q3 + s2 * p3) + eb * r2 * p3) - CF1 * (Da * (p1 * q2 + q1 * p2) + Db * p1 * p2)) * aa ^ 2 * tt +
    (DC * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) -
      SC * (ea * s2 * q3 + eb * (r2 * q3 + s2 * p3)) - CF1 * (Da * q1 * q2 + Db * (p1 * q2 + q1 * p2))) * aa * tt ^ 2 +
    (DC * q1 * q2 * q3 - SC * eb * s2 * q3 - Db * CF1 * q1 * q2) * tt ^ 3 := by ring

private lemma b3b_alg_step' (A ALB SC CFK b2 M xW x1 x2 y2 eD : ℝ)
    (hA : A = ALB * SC - CFK * b2)
    (hSC : SC ≠ 0) (hb2 : b2 ≠ 0) (hxW : xW ≠ 0) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) :
    (-eD * y2 / (x1 * x2) + (1 + eD / xW) * (ALB / b2) - CFK / SC) * (SC * b2 * M ^ 3 * xW * x1 * x2) =
      A * (M * xW) * (M * x1) * (M * x2) +
      ALB * SC * (M * eD) * (M * x1) * (M * x2) -
      SC * b2 * (M * eD) * (M * xW) * (M * y2) := by
  rw [hA]; field_simp [hSC, hb2, hxW, hx1, hx2]; ring

private lemma b3b_poly_expand (A ALB SC b2 r1 s1 p1 q1 r2 s2 p2 q2 ea eb aa tt : ℝ) :
    A * (r1 * aa + s1 * tt) * (p1 * aa + q1 * tt) * (p2 * aa + q2 * tt) +
      ALB * SC * (ea * aa + eb * tt) * (p1 * aa + q1 * tt) * (p2 * aa + q2 * tt) -
      SC * b2 * (ea * aa + eb * tt) * (r1 * aa + s1 * tt) * (r2 * aa + s2 * tt) =
    (A * (r1 * p1 * p2) + ALB * SC * (ea * p1 * p2) - SC * b2 * (ea * r1 * r2)) * aa ^ 3 +
    (A * (r1 * p1 * q2 + r1 * q1 * p2 + s1 * p1 * p2) +
      ALB * SC * (ea * p1 * q2 + ea * q1 * p2 + eb * p1 * p2) -
      SC * b2 * (ea * r1 * s2 + ea * s1 * r2 + eb * r1 * r2)) * aa ^ 2 * tt +
    (A * (r1 * q1 * q2 + s1 * p1 * q2 + s1 * q1 * p2) +
      ALB * SC * (ea * q1 * q2 + eb * p1 * q2 + eb * q1 * p2) -
      SC * b2 * (ea * s1 * s2 + eb * r1 * s2 + eb * s1 * r2)) * aa * tt ^ 2 +
    (A * (s1 * q1 * q2) + ALB * SC * (eb * q1 * q2) - SC * b2 * (eb * s1 * s2)) * tt ^ 3 := by ring

private lemma b1_alg_step (SC DC CF1 M xW x2 z D0 : ℝ)
    (hSC : SC ≠ 0) (hxW : xW ≠ 0) (hx2 : x2 ≠ 0) :
    (z / xW + DC / SC - (D0 / x2) * (CF1 / SC)) * (SC * M ^ 2 * xW * x2) =
      SC * (M * z) * (M * x2) +
      DC * (M * xW) * (M * x2) -
      CF1 * (M * D0) * (M * xW) := by
  field_simp [hSC, hxW, hx2]

private lemma b1_poly_expand (SC DC CF1 p1 q1 p2 q2 za zb Da Db aa tt : ℝ) :
    SC * (za * aa + zb * tt) * (p2 * aa + q2 * tt) +
      DC * (p1 * aa + q1 * tt) * (p2 * aa + q2 * tt) -
      CF1 * (Da * aa + Db * tt) * (p1 * aa + q1 * tt) =
    (SC * za * p2 + DC * p1 * p2 - Da * CF1 * p1) * aa ^ 2 +
    (SC * (za * q2 + zb * p2) + DC * (p1 * q2 + q1 * p2) - CF1 * (Da * q1 + Db * p1)) * aa * tt +
    (SC * zb * q2 + DC * q1 * q2 - Db * CF1 * q1) * tt ^ 2 := by ring

private lemma b2b_of_interval (d m k DaN DbN : ℕ) (D0 g : ℝ)
    (hd : 8 ≤ d) (_hm : 1 ≤ m) (hmd : m + 3 ≤ d) (_hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hDaDb : DaN < DbN) (hchk : checkB2bInterval d m k DaN DbN = true)
    (hD0_lo : (DaN : ℝ) / ((2 * (d - m) * (d - m - 1) : ℕ) : ℝ) ≤ D0)
    (hD0_hi : D0 ≤ (DbN : ℝ) / ((2 * (d - m) * (d - m - 1) : ℕ) : ℝ))
    (hg : g ≤ ((min (gamCeilInt d m DaN (2 * (d - m) * (d - m - 1)) DbN (2 * (d - m) * (d - m - 1)))
      ((40000 + d - 1) / d) : ℕ) : ℝ) / 10000)
    (hxkW_gt1 : 1 < ((d : ℝ) - 1) - (↑(d - k - 1) : ℝ) * (D0 - ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))))
    (hxk1W_gt1 : 1 < ((d : ℝ) - 1) - ((↑(d - k - 1) : ℝ) - 1) * (D0 - ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))))
    (hxk2_pos : 0 < ((d : ℝ) - 1) - ((↑(d - k - 1) : ℝ) - 2) * D0) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let Del : ℝ := ((d : ℝ) - 2) / (b * b1)
    let DW : ℝ := D0 - Del
    let xkW : ℝ := ((d : ℝ) - 1) - u * DW
    let xk1W : ℝ := ((d : ℝ) - 1) - (u - 1) * DW
    let xk2 : ℝ := ((d : ℝ) - 1) - (u - 2) * D0
    0 ≤ dcF_of b1 u g - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) g := by
  intro b b1 u Del DW xkW xk1W xk2
  set DEN : ℕ := 2 * (d - m) * (d - m - 1)
  set gn : ℕ := min (gamCeilInt d m DaN DEN DbN DEN) ((40000 + d - 1) / d)
  set gr : ℝ := (gn : ℝ) / 10000
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < d - m)
  have hb1_pos : 0 < b1 := by dsimp [b1]; exact_mod_cast (by omega : 0 < d - m - 1)
  have hu_ge2 : (2 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (by omega : 2 ≤ d - k - 1)
  have hD0_nn : 0 ≤ D0 := le_trans (by positivity) hD0_lo
  have hmono_dcF : dcF_of b1 u gr ≤ dcF_of b1 u g := dcF_of_anti_g hb1_pos hg
  have hmono_cFk1 : cF_of b1 (u - 1) g ≤ cF_of b1 (u - 1) gr := cF_of_mono_g hb1_pos (by linarith) hg
  have hred : dcF_of b1 u gr - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) gr ≤
      dcF_of b1 u g - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) g := by
    have hmul : (D0 / xk2) * cF_of b1 (u - 1) g ≤ (D0 / xk2) * cF_of b1 (u - 1) gr :=
      mul_le_mul_of_nonneg_left hmono_cFk1 (div_nonneg hD0_nn (le_of_lt hxk2_pos))
    linarith
  suffices hgr : 0 ≤ dcF_of b1 u gr - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) gr by
    linarith
  unfold checkB2bInterval at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hc3⟩, hc2⟩, hc1⟩, hc0⟩ := hchk
  have hDEN_pos : (0 : ℝ) < (DEN : ℝ) := by
    dsimp [DEN]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega) : 0 < 2 * (d - m) * (d - m - 1))
  set aa : ℝ := (DbN : ℝ) / (DEN : ℝ) - D0
  set tt : ℝ := D0 - (DaN : ℝ) / (DEN : ℝ)
  have haa : 0 ≤ aa := by dsimp [aa]; linarith
  have htt : 0 ≤ tt := by dsimp [tt]; linarith
  have hat_pos : 0 < aa + tt := by
    have h1' : (DaN : ℝ) < (DbN : ℝ) := by exact_mod_cast hDaDb
    have h2' : aa + tt = ((DbN : ℝ) - (DaN : ℝ)) / (DEN : ℝ) := by dsimp [aa, tt]; ring
    rw [h2']; exact div_pos (by linarith) hDEN_pos
  have hD0_param : D0 = ((DaN : ℝ) * aa + (DbN : ℝ) * tt) / ((aa + tt) * (DEN : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero (ne_of_gt hat_pos) (ne_of_gt hDEN_pos))]
    dsimp [aa, tt]; field_simp [ne_of_gt hDEN_pos]; ring
  have hDEN_r : (DEN : ℝ) = 2 * b * b1 := by dsimp [DEN, b, b1]; push_cast; ring
  have hDel_eq : Del = (2 * ((d : ℝ) - 2)) / (DEN : ℝ) := by
    dsimp [Del]; rw [hDEN_r]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
  have hDelN_cast : ((2 * (d - 2) : ℕ) : ℝ) = 2 * ((d : ℝ) - 2) := by
    push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  have hDtopN_cast : ((2 * (d - k - 1) * (d - 2) : ℕ) : ℝ) = 2 * u * ((d : ℝ) - 2) := by
    dsimp [u]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  set SC : ℝ := 100000 * b1 ^ 3
  set DC : ℝ := (9000 - (gn : ℝ)) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  set CF1 : ℝ := 10 * b1 ^ 3 * (gn : ℝ) + (9000 - (gn : ℝ)) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  set p1 : ℝ := ((d : ℝ) - 2) * (DEN : ℝ) - u * ((DaN : ℝ) - 2 * ((d : ℝ) - 2))
  set q1 : ℝ := ((d : ℝ) - 2) * (DEN : ℝ) - u * ((DbN : ℝ) - 2 * ((d : ℝ) - 2))
  set p2 : ℝ := ((d : ℝ) - 2) * (DEN : ℝ) - (u - 1) * ((DaN : ℝ) - 2 * ((d : ℝ) - 2))
  set q2 : ℝ := ((d : ℝ) - 2) * (DEN : ℝ) - (u - 1) * ((DbN : ℝ) - 2 * ((d : ℝ) - 2))
  set r2 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 1) * ((DaN : ℝ) - 2 * ((d : ℝ) - 2))
  set s2 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 1) * ((DbN : ℝ) - 2 * ((d : ℝ) - 2))
  set p3 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 2) * (DaN : ℝ)
  set q3 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 2) * (DbN : ℝ)
  set ea : ℝ := 2 * u * ((d : ℝ) - 2) - (DaN : ℝ)
  set eb : ℝ := 2 * u * ((d : ℝ) - 2) - (DbN : ℝ)
  have hc3r : 0 ≤ DC * p1 * p2 * p3 - SC * ea * r2 * p3 - (DaN : ℝ) * CF1 * p1 * p2 := by
    have h := (Int.cast_le (R := ℝ)).mpr hc3
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hc2r : 0 ≤ DC * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) -
      SC * (ea * (r2 * q3 + s2 * p3) + eb * r2 * p3) - CF1 * ((DaN : ℝ) * (p1 * q2 + q1 * p2) + (DbN : ℝ) * p1 * p2) := by
    have h := (Int.cast_le (R := ℝ)).mpr hc2
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hc1r : 0 ≤ DC * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) -
      SC * (ea * s2 * q3 + eb * (r2 * q3 + s2 * p3)) - CF1 * ((DaN : ℝ) * q1 * q2 + (DbN : ℝ) * (p1 * q2 + q1 * p2)) := by
    have h := (Int.cast_le (R := ℝ)).mpr hc1
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hc0r : 0 ≤ DC * q1 * q2 * q3 - SC * eb * s2 * q3 - (DbN : ℝ) * CF1 * q1 * q2 := by
    have h := (Int.cast_le (R := ℝ)).mpr hc0
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hmul_pos : 0 < SC * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * ((xkW - 1) * (xk1W - 1)) * xk2 := by
    have : 0 < xkW - 1 := by linarith
    have : 0 < xk1W - 1 := by linarith
    have : 0 < SC := by dsimp [SC]; positivity
    positivity
  have hxkW_eq : xkW - 1 = (p1 * aa + q1 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xkW, DW, p1, q1]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hxk1W_eq : xk1W - 1 = (p2 * aa + q2 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xk1W, DW, p2, q2]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hxk1W_num : xk1W = (r2 * aa + s2 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xk1W, DW, r2, s2]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hxk2_eq : xk2 = (p3 * aa + q3 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xk2, p3, q3]; rw [hD0_param]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hea_eq : u * Del - D0 = (ea * aa + eb * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [ea, eb]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hdcF_eq : dcF_of b1 u gr = DC / SC := by
    dsimp only [dcF_of, gr, DC, SC]; field_simp [ne_of_gt hb1_pos]; ring
  have hcFk1_eq : cF_of b1 (u - 1) gr = CF1 / SC := by
    dsimp only [cF_of, gr, CF1, SC]; field_simp [ne_of_gt hb1_pos]; ring
  have hprod_eq :
      (dcF_of b1 u gr - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) gr) *
        (SC * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * ((xkW - 1) * (xk1W - 1)) * xk2) =
      (DC * p1 * p2 * p3 - SC * ea * r2 * p3 - (DaN : ℝ) * CF1 * p1 * p2) * aa ^ 3 +
      (DC * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) -
        SC * (ea * (r2 * q3 + s2 * p3) + eb * r2 * p3) - CF1 * ((DaN : ℝ) * (p1 * q2 + q1 * p2) + (DbN : ℝ) * p1 * p2)) * aa ^ 2 * tt +
      (DC * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) -
        SC * (ea * s2 * q3 + eb * (r2 * q3 + s2 * p3)) - CF1 * ((DaN : ℝ) * q1 * q2 + (DbN : ℝ) * (p1 * q2 + q1 * p2))) * aa * tt ^ 2 +
      (DC * q1 * q2 * q3 - SC * eb * s2 * q3 - (DbN : ℝ) * CF1 * q1 * q2) * tt ^ 3 := by
    have hSC_ne : SC ≠ 0 := by dsimp [SC]; positivity
    have h1_ne : xkW - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hxkW_gt1)
    have h2_ne : xk1W - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hxk1W_gt1)
    have h3_ne : xk2 ≠ 0 := ne_of_gt hxk2_pos
    have hstep :
        (dcF_of b1 u gr - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) gr) *
          (SC * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * ((xkW - 1) * (xk1W - 1)) * xk2) =
        DC * ((aa + tt) * (DEN : ℝ) * (xkW - 1)) * ((aa + tt) * (DEN : ℝ) * (xk1W - 1)) * ((aa + tt) * (DEN : ℝ) * xk2) -
        SC * ((aa + tt) * (DEN : ℝ) * (u * Del - D0)) * ((aa + tt) * (DEN : ℝ) * xk1W) * ((aa + tt) * (DEN : ℝ) * xk2) -
        CF1 * ((aa + tt) * (DEN : ℝ) * D0) * ((aa + tt) * (DEN : ℝ) * (xkW - 1)) * ((aa + tt) * (DEN : ℝ) * (xk1W - 1)) := by
      rw [hdcF_eq, hcFk1_eq]
      have hM : SC * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * ((xkW - 1) * (xk1W - 1)) * xk2 =
          SC * ((aa + tt) * (DEN : ℝ)) ^ 3 * ((xkW - 1) * (xk1W - 1)) * xk2 := by ring
      rw [hM]
      exact b2b_alg_step DC SC CF1 ((aa + tt) * (DEN : ℝ)) (xkW - 1) (xk1W - 1) xk1W xk2 (u * Del - D0) D0 hSC_ne h1_ne h2_ne h3_ne
    rw [hstep, hxkW_eq, hxk1W_eq, hxk1W_num, hxk2_eq, hea_eq, hD0_param]
    have hd_ne : (aa + tt) * (DEN : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hat_pos) (ne_of_gt hDEN_pos)
    simp only [mul_div_cancel₀ _ hd_ne]
    exact b2b_poly_expand DC SC CF1 p1 q1 p2 q2 r2 s2 p3 q3 ea eb (DaN : ℝ) (DbN : ℝ) aa tt
  have hprod_nn : 0 ≤ (dcF_of b1 u gr - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) gr) *
      (SC * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * ((xkW - 1) * (xk1W - 1)) * xk2) := by
    rw [hprod_eq]; positivity
  exact nonneg_of_mul_nonneg_left hprod_nn hmul_pos

private lemma b3b_of_interval (d m k DaN DbN : ℕ) (D0 g : ℝ)
    (hd : 8 ≤ d) (_hm : 1 ≤ m) (hmd : m + 3 ≤ d) (_hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hDaDb : DaN < DbN) (hchk : checkB3bInterval d m k DaN DbN = true)
    (hD0_lo : (DaN : ℝ) / ((2 * (d - m) * (d - m - 1) : ℕ) : ℝ) ≤ D0)
    (hD0_hi : D0 ≤ (DbN : ℝ) / ((2 * (d - m) * (d - m - 1) : ℕ) : ℝ))
    (hg : g ≤ ((min (gamCeilInt d m DaN (2 * (d - m) * (d - m - 1)) DbN (2 * (d - m) * (d - m - 1)))
      ((40000 + d - 1) / d) : ℕ) : ℝ) / 10000)
    (hxkW_gt1 : 1 < ((d : ℝ) - 1) - (↑(d - k - 1) : ℝ) * (D0 - ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))))
    (hxk1W_gt1 : 1 < ((d : ℝ) - 1) - ((↑(d - k - 1) : ℝ) - 1) * (D0 - ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1)))) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let Del : ℝ := ((d : ℝ) - 2) / (b * b1)
    let DW : ℝ := D0 - Del
    let xkW : ℝ := ((d : ℝ) - 1) - u * DW
    let xk1W : ℝ := ((d : ℝ) - 1) - (u - 1) * DW
    let αLB : ℝ := 1 - 3 * (u - 2) / b ^ 2
    0 ≤ -u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) +
        (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u g := by
  intro b b1 u Del DW xkW xk1W αLB
  set DEN : ℕ := 2 * (d - m) * (d - m - 1)
  set gn : ℕ := min (gamCeilInt d m DaN DEN DbN DEN) ((40000 + d - 1) / d)
  set gr : ℝ := (gn : ℝ) / 10000
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < d - m)
  have hb1_pos : 0 < b1 := by dsimp [b1]; exact_mod_cast (by omega : 0 < d - m - 1)
  have hu_ge2 : (2 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (by omega : 2 ≤ d - k - 1)
  have hmono_cFk : cF_of b1 u g ≤ cF_of b1 u gr := cF_of_mono_g hb1_pos (by linarith) hg
  suffices hgr : 0 ≤ -u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) +
      (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u gr by linarith
  unfold checkB3bInterval at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hc3⟩, hc2⟩, hc1⟩, hc0⟩ := hchk
  have hDEN_pos : (0 : ℝ) < (DEN : ℝ) := by
    dsimp [DEN]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega) : 0 < 2 * (d - m) * (d - m - 1))
  set aa : ℝ := (DbN : ℝ) / (DEN : ℝ) - D0
  set tt : ℝ := D0 - (DaN : ℝ) / (DEN : ℝ)
  have haa : 0 ≤ aa := by dsimp [aa]; linarith
  have htt : 0 ≤ tt := by dsimp [tt]; linarith
  have hat_pos : 0 < aa + tt := by
    have h1' : (DaN : ℝ) < (DbN : ℝ) := by exact_mod_cast hDaDb
    have h2' : aa + tt = ((DbN : ℝ) - (DaN : ℝ)) / (DEN : ℝ) := by dsimp [aa, tt]; ring
    rw [h2']; exact div_pos (by linarith) hDEN_pos
  have hD0_param : D0 = ((DaN : ℝ) * aa + (DbN : ℝ) * tt) / ((aa + tt) * (DEN : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero (ne_of_gt hat_pos) (ne_of_gt hDEN_pos))]
    dsimp [aa, tt]; field_simp [ne_of_gt hDEN_pos]; ring
  have hDEN_r : (DEN : ℝ) = 2 * b * b1 := by dsimp [DEN, b, b1]; push_cast; ring
  have hDel_eq : Del = (2 * ((d : ℝ) - 2)) / (DEN : ℝ) := by
    dsimp [Del]; rw [hDEN_r]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
  have hDelN_cast : ((2 * (d - 2) : ℕ) : ℝ) = 2 * ((d : ℝ) - 2) := by
    push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  have hDtopN_cast : ((2 * (d - k - 1) * (d - 2) : ℕ) : ℝ) = 2 * u * ((d : ℝ) - 2) := by
    dsimp [u]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  set SC : ℝ := 100000 * b1 ^ 3
  set CFK : ℝ := 10 * b1 ^ 3 * (gn : ℝ) + (9000 - (gn : ℝ)) * (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
  set ALB : ℝ := b ^ 2 - 3 * (u - 2)
  set A : ℝ := ALB * SC - CFK * b ^ 2
  set r1 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - u * ((DaN : ℝ) - 2 * ((d : ℝ) - 2))
  set s1 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - u * ((DbN : ℝ) - 2 * ((d : ℝ) - 2))
  set p1 : ℝ := r1 - (DEN : ℝ); set q1 : ℝ := s1 - (DEN : ℝ)
  set r2 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 1) * ((DaN : ℝ) - 2 * ((d : ℝ) - 2))
  set s2 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 1) * ((DbN : ℝ) - 2 * ((d : ℝ) - 2))
  set p2 : ℝ := r2 - (DEN : ℝ); set q2 : ℝ := s2 - (DEN : ℝ)
  set ea : ℝ := u * (2 * u * ((d : ℝ) - 2) - (DaN : ℝ))
  set eb : ℝ := u * (2 * u * ((d : ℝ) - 2) - (DbN : ℝ))
  have hc3r : 0 ≤ A * (r1 * p1 * p2) + ALB * SC * (ea * p1 * p2) - SC * b ^ 2 * (ea * r1 * r2) := by
    have h := (Int.cast_le (R := ℝ)).mpr hc3
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hc2r : 0 ≤ A * (r1 * p1 * q2 + r1 * q1 * p2 + s1 * p1 * p2) +
      ALB * SC * (ea * p1 * q2 + ea * q1 * p2 + eb * p1 * p2) -
      SC * b ^ 2 * (ea * r1 * s2 + ea * s1 * r2 + eb * r1 * r2) := by
    have h := (Int.cast_le (R := ℝ)).mpr hc2
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hc1r : 0 ≤ A * (r1 * q1 * q2 + s1 * p1 * q2 + s1 * q1 * p2) +
      ALB * SC * (ea * q1 * q2 + eb * p1 * q2 + eb * q1 * p2) -
      SC * b ^ 2 * (ea * s1 * s2 + eb * r1 * s2 + eb * s1 * r2) := by
    have h := (Int.cast_le (R := ℝ)).mpr hc1
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hc0r : 0 ≤ A * (s1 * q1 * q2) + ALB * SC * (eb * q1 * q2) - SC * b ^ 2 * (eb * s1 * s2) := by
    have h := (Int.cast_le (R := ℝ)).mpr hc0
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDtopN_cast] at h; exact h
  have hmul_pos : 0 < SC * b ^ 2 * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * xkW * (xkW - 1) * (xk1W - 1) := by
    have : 0 < xkW := by linarith
    have : 0 < xkW - 1 := by linarith
    have : 0 < xk1W - 1 := by linarith
    have : 0 < SC := by dsimp [SC]; positivity
    positivity
  have hxkW_num : xkW = (r1 * aa + s1 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xkW, DW, r1, s1]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hxkW_m1 : xkW - 1 = (p1 * aa + q1 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [p1, q1]; rw [hxkW_num]; field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hxk1W_num : xk1W = (r2 * aa + s2 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xk1W, DW, r2, s2]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hxk1W_m1 : xk1W - 1 = (p2 * aa + q2 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [p2, q2]; rw [hxk1W_num]; field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hea_eq : u * (u * Del - D0) = (ea * aa + eb * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [ea, eb]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hcFk_eq : cF_of b1 u gr = CFK / SC := by
    dsimp only [cF_of, gr, CFK, SC]; field_simp [ne_of_gt hb1_pos]; ring
  have haLB_eq : αLB = ALB / b ^ 2 := by
    dsimp only [αLB, ALB]; field_simp [ne_of_gt hb_pos]
  have hprod_eq :
      (-u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) +
        (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u gr) *
        (SC * b ^ 2 * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * xkW * (xkW - 1) * (xk1W - 1)) =
      (A * (r1 * p1 * p2) + ALB * SC * (ea * p1 * p2) - SC * b ^ 2 * (ea * r1 * r2)) * aa ^ 3 +
      (A * (r1 * p1 * q2 + r1 * q1 * p2 + s1 * p1 * p2) +
        ALB * SC * (ea * p1 * q2 + ea * q1 * p2 + eb * p1 * p2) -
        SC * b ^ 2 * (ea * r1 * s2 + ea * s1 * r2 + eb * r1 * r2)) * aa ^ 2 * tt +
      (A * (r1 * q1 * q2 + s1 * p1 * q2 + s1 * q1 * p2) +
        ALB * SC * (ea * q1 * q2 + eb * p1 * q2 + eb * q1 * p2) -
        SC * b ^ 2 * (ea * s1 * s2 + eb * r1 * s2 + eb * s1 * r2)) * aa * tt ^ 2 +
      (A * (s1 * q1 * q2) + ALB * SC * (eb * q1 * q2) - SC * b ^ 2 * (eb * s1 * s2)) * tt ^ 3 := by
    have hSC_ne : SC ≠ 0 := by dsimp [SC]; positivity
    have hb2_ne : b ^ 2 ≠ 0 := by positivity
    have hx_ne : xkW ≠ 0 := ne_of_gt (lt_trans zero_lt_one hxkW_gt1)
    have hx1_ne : xkW - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hxkW_gt1)
    have hx2_ne : xk1W - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hxk1W_gt1)
    have hstep :
        (-u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) +
          (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u gr) *
          (SC * b ^ 2 * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * xkW * (xkW - 1) * (xk1W - 1)) =
        A * ((aa + tt) * (DEN : ℝ) * xkW) * ((aa + tt) * (DEN : ℝ) * (xkW - 1)) * ((aa + tt) * (DEN : ℝ) * (xk1W - 1)) +
        ALB * SC * ((aa + tt) * (DEN : ℝ) * (u * (u * Del - D0))) * ((aa + tt) * (DEN : ℝ) * (xkW - 1)) * ((aa + tt) * (DEN : ℝ) * (xk1W - 1)) -
        SC * b ^ 2 * ((aa + tt) * (DEN : ℝ) * (u * (u * Del - D0))) * ((aa + tt) * (DEN : ℝ) * xkW) * ((aa + tt) * (DEN : ℝ) * xk1W) := by
      rw [hcFk_eq, haLB_eq]
      have hM : SC * b ^ 2 * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * xkW * (xkW - 1) * (xk1W - 1) =
          SC * b ^ 2 * ((aa + tt) * (DEN : ℝ)) ^ 3 * xkW * (xkW - 1) * (xk1W - 1) := by ring
      have hL : -u * (u * Del - D0) * xk1W = -(u * (u * Del - D0)) * xk1W := by ring
      rw [hM, hL]
      exact b3b_alg_step' A ALB SC CFK (b ^ 2) ((aa + tt) * (DEN : ℝ)) xkW (xkW - 1) (xk1W - 1) xk1W (u * (u * Del - D0))
        rfl hSC_ne hb2_ne hx_ne hx1_ne hx2_ne
    rw [hstep, hxkW_m1, hxkW_num, hxk1W_m1, hxk1W_num, hea_eq]
    have hd_ne : (aa + tt) * (DEN : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hat_pos) (ne_of_gt hDEN_pos)
    simp only [mul_div_cancel₀ _ hd_ne]
    exact b3b_poly_expand A ALB SC (b ^ 2) r1 s1 p1 q1 r2 s2 p2 q2 ea eb aa tt
  have hprod_nn : 0 ≤ (-u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) +
      (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u gr) *
      (SC * b ^ 2 * (DEN : ℝ) ^ 3 * (aa + tt) ^ 3 * xkW * (xkW - 1) * (xk1W - 1)) := by
    rw [hprod_eq]; positivity
  exact nonneg_of_mul_nonneg_left hprod_nn hmul_pos

private lemma b1_of_interval (d m k DaN DbN : ℕ) (D0 g : ℝ)
    (hd : 8 ≤ d) (_hm : 1 ≤ m) (hmd : m + 3 ≤ d) (_hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hDaDb : DaN < DbN) (hchk : checkB1Interval d m k DaN DbN = true)
    (hD0_lo : (DaN : ℝ) / ((8 * (d - k - 1) * (d - m) * (d - m - 1) : ℕ) : ℝ) ≤ D0)
    (hD0_hi : D0 ≤ (DbN : ℝ) / ((8 * (d - k - 1) * (d - m) * (d - m - 1) : ℕ) : ℝ))
    (hg : g ≤ (b1Gn d m k DaN DbN : ℝ) / 10000)
    (hxkW_pos : 0 < ((d : ℝ) - 1) - (↑(d - k - 1) : ℝ) * (D0 - ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))))
    (hxk2_pos : 0 < ((d : ℝ) - 1) - ((↑(d - k - 1) : ℝ) - 2) * D0) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let Del : ℝ := ((d : ℝ) - 2) / (b * b1)
    let DW : ℝ := D0 - Del
    let xkW : ℝ := ((d : ℝ) - 1) - u * DW
    let xk2 : ℝ := ((d : ℝ) - 1) - (u - 2) * D0
    0 ≤ (D0 - u * Del) / xkW + dcF_of b1 u g - (D0 / xk2) * cF_of b1 (u - 1) g := by
  intro b b1 u Del DW xkW xk2
  set DEN : ℕ := 8 * (d - k - 1) * (d - m) * (d - m - 1)
  set gn : ℕ := b1Gn d m k DaN DbN
  set gr : ℝ := (gn : ℝ) / 10000
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < d - m)
  have hb1_pos : 0 < b1 := by dsimp [b1]; exact_mod_cast (by omega : 0 < d - m - 1)
  have hu_ge2 : (2 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (by omega : 2 ≤ d - k - 1)
  have hD0_nn : 0 ≤ D0 := le_trans (by positivity) hD0_lo
  have hmono_dcF : dcF_of b1 u gr ≤ dcF_of b1 u g := dcF_of_anti_g hb1_pos hg
  have hmono_cFk1 : cF_of b1 (u - 1) g ≤ cF_of b1 (u - 1) gr := cF_of_mono_g hb1_pos (by linarith) hg
  have hred : (D0 - u * Del) / xkW + dcF_of b1 u gr - (D0 / xk2) * cF_of b1 (u - 1) gr ≤
      (D0 - u * Del) / xkW + dcF_of b1 u g - (D0 / xk2) * cF_of b1 (u - 1) g := by
    have hmul : (D0 / xk2) * cF_of b1 (u - 1) g ≤ (D0 / xk2) * cF_of b1 (u - 1) gr :=
      mul_le_mul_of_nonneg_left hmono_cFk1 (div_nonneg hD0_nn (le_of_lt hxk2_pos))
    linarith
  suffices hgr : 0 ≤ (D0 - u * Del) / xkW + dcF_of b1 u gr - (D0 / xk2) * cF_of b1 (u - 1) gr by linarith
  unfold checkB1Interval at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨_, hc2⟩, hc1⟩, hc0⟩ := hchk
  have hDEN_pos : (0 : ℝ) < (DEN : ℝ) := by
    dsimp [DEN]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega) :
      0 < 8 * (d - k - 1) * (d - m) * (d - m - 1))
  set aa : ℝ := (DbN : ℝ) / (DEN : ℝ) - D0
  set tt : ℝ := D0 - (DaN : ℝ) / (DEN : ℝ)
  have haa : 0 ≤ aa := by dsimp [aa]; linarith
  have htt : 0 ≤ tt := by dsimp [tt]; linarith
  have hat_pos : 0 < aa + tt := by
    have h1' : (DaN : ℝ) < (DbN : ℝ) := by exact_mod_cast hDaDb
    have h2' : aa + tt = ((DbN : ℝ) - (DaN : ℝ)) / (DEN : ℝ) := by dsimp [aa, tt]; ring
    rw [h2']; exact div_pos (by linarith) hDEN_pos
  have hD0_param : D0 = ((DaN : ℝ) * aa + (DbN : ℝ) * tt) / ((aa + tt) * (DEN : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero (ne_of_gt hat_pos) (ne_of_gt hDEN_pos))]
    dsimp [aa, tt]; field_simp [ne_of_gt hDEN_pos]; ring
  have hDEN_r : (DEN : ℝ) = 8 * u * b * b1 := by dsimp [DEN, u, b, b1]; push_cast; ring
  have hDel_eq : Del = (8 * u * ((d : ℝ) - 2)) / (DEN : ℝ) := by
    dsimp [Del]; rw [hDEN_r]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, show u ≠ 0 by linarith]
  have hDelN_cast : ((8 * (d - k - 1) * (d - 2) : ℕ) : ℝ) = 8 * u * ((d : ℝ) - 2) := by
    dsimp [u]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  have hDloN_cast : (((d - k - 1) * (8 * (d - k - 1) * (d - 2)) : ℕ) : ℝ) = u * (8 * u * ((d : ℝ) - 2)) := by
    dsimp [u]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  set SC : ℝ := 100000 * b1 ^ 3
  set DC : ℝ := (9000 - (gn : ℝ)) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
  set CF1 : ℝ := 10 * b1 ^ 3 * (gn : ℝ) + (9000 - (gn : ℝ)) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
  set p1 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - u * ((DaN : ℝ) - 8 * u * ((d : ℝ) - 2))
  set q1 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - u * ((DbN : ℝ) - 8 * u * ((d : ℝ) - 2))
  set p2 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 2) * (DaN : ℝ)
  set q2 : ℝ := ((d : ℝ) - 1) * (DEN : ℝ) - (u - 2) * (DbN : ℝ)
  set za : ℝ := (DaN : ℝ) - u * (8 * u * ((d : ℝ) - 2))
  set zb : ℝ := (DbN : ℝ) - u * (8 * u * ((d : ℝ) - 2))
  have hc2r : 0 ≤ SC * za * p2 + DC * p1 * p2 - (DaN : ℝ) * CF1 * p1 := by
    have h := (Int.cast_le (R := ℝ)).mpr hc2
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDloN_cast] at h; exact h
  have hc1r : 0 ≤ SC * (za * q2 + zb * p2) + DC * (p1 * q2 + q1 * p2) - CF1 * ((DaN : ℝ) * q1 + (DbN : ℝ) * p1) := by
    have h := (Int.cast_le (R := ℝ)).mpr hc1
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDloN_cast] at h; exact h
  have hc0r : 0 ≤ SC * zb * q2 + DC * q1 * q2 - (DbN : ℝ) * CF1 * q1 := by
    have h := (Int.cast_le (R := ℝ)).mpr hc0
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h
    rw [hDelN_cast, hDloN_cast] at h; exact h
  have hmul_pos : 0 < SC * (DEN : ℝ) ^ 2 * (aa + tt) ^ 2 * xkW * xk2 := by
    have : 0 < SC := by dsimp [SC]; positivity
    positivity
  have hxkW_eq : xkW = (p1 * aa + q1 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xkW, DW, p1, q1]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hxk2_eq : xk2 = (p2 * aa + q2 * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [xk2, p2, q2]; rw [hD0_param]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hz_eq : D0 - u * Del = (za * aa + zb * tt) / ((aa + tt) * (DEN : ℝ)) := by
    dsimp only [za, zb]; rw [hD0_param, hDel_eq]
    field_simp [ne_of_gt hat_pos, ne_of_gt hDEN_pos]; ring
  have hdcF_eq : dcF_of b1 u gr = DC / SC := by
    dsimp only [dcF_of, gr, DC, SC]; field_simp [ne_of_gt hb1_pos]; ring
  have hcFk1_eq : cF_of b1 (u - 1) gr = CF1 / SC := by
    dsimp only [cF_of, gr, CF1, SC]; field_simp [ne_of_gt hb1_pos]; ring
  have hprod_eq :
      ((D0 - u * Del) / xkW + dcF_of b1 u gr - (D0 / xk2) * cF_of b1 (u - 1) gr) *
        (SC * (DEN : ℝ) ^ 2 * (aa + tt) ^ 2 * xkW * xk2) =
      (SC * za * p2 + DC * p1 * p2 - (DaN : ℝ) * CF1 * p1) * aa ^ 2 +
      (SC * (za * q2 + zb * p2) + DC * (p1 * q2 + q1 * p2) - CF1 * ((DaN : ℝ) * q1 + (DbN : ℝ) * p1)) * aa * tt +
      (SC * zb * q2 + DC * q1 * q2 - (DbN : ℝ) * CF1 * q1) * tt ^ 2 := by
    have hSC_ne : SC ≠ 0 := by dsimp [SC]; positivity
    have hstep :
        ((D0 - u * Del) / xkW + dcF_of b1 u gr - (D0 / xk2) * cF_of b1 (u - 1) gr) *
          (SC * (DEN : ℝ) ^ 2 * (aa + tt) ^ 2 * xkW * xk2) =
        SC * ((aa + tt) * (DEN : ℝ) * (D0 - u * Del)) * ((aa + tt) * (DEN : ℝ) * xk2) +
        DC * ((aa + tt) * (DEN : ℝ) * xkW) * ((aa + tt) * (DEN : ℝ) * xk2) -
        CF1 * ((aa + tt) * (DEN : ℝ) * D0) * ((aa + tt) * (DEN : ℝ) * xkW) := by
      rw [hdcF_eq, hcFk1_eq]
      have hM : SC * (DEN : ℝ) ^ 2 * (aa + tt) ^ 2 * xkW * xk2 =
          SC * ((aa + tt) * (DEN : ℝ)) ^ 2 * xkW * xk2 := by ring
      rw [hM]
      exact b1_alg_step SC DC CF1 ((aa + tt) * (DEN : ℝ)) xkW xk2 (D0 - u * Del) D0 hSC_ne (ne_of_gt hxkW_pos) (ne_of_gt hxk2_pos)
    rw [hstep, hxkW_eq, hxk2_eq, hz_eq, hD0_param]
    have hd_ne : (aa + tt) * (DEN : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hat_pos) (ne_of_gt hDEN_pos)
    simp only [mul_div_cancel₀ _ hd_ne]
    exact b1_poly_expand SC DC CF1 p1 q1 p2 q2 za zb (DaN : ℝ) (DbN : ℝ) aa tt
  have hprod_nn : 0 ≤ ((D0 - u * Del) / xkW + dcF_of b1 u gr - (D0 / xk2) * cF_of b1 (u - 1) gr) *
      (SC * (DEN : ℝ) ^ 2 * (aa + tt) ^ 2 * xkW * xk2) := by
    rw [hprod_eq]; positivity
  exact nonneg_of_mul_nonneg_left hprod_nn hmul_pos

private lemma gam_le_b1SmallCap (d m r1 r0 e k : ℕ)
    (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m)) (hgap : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hgam4 : ((r1 : ℝ) / ↑(d - m)) * (2 / (↑(d - m - 1) * ↑(d - m - 2))) *
      (((m + 1 : ℕ) : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - ↑(m + 1))) *
      (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) /
        ((((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) *
          (((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) - 1)))) ≤ 4 / (d : ℝ))
    (hD0_lo : (↑(d - k - 1) : ℝ) * (((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))) ≤
      1 - (((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) :
    ((r1 : ℝ) / ↑(d - m)) * (2 / (↑(d - m - 1) * ↑(d - m - 2))) *
      (((m + 1 : ℕ) : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - ↑(m + 1))) *
      (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) /
        ((((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) *
          (((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) - 1)))) ≤
      (b1SmallCap d m k : ℝ) / 10000 := by
  have hspec : ∀ gCap, checkB1SmallR1Cap d m k gCap = true →
      ((r1 : ℝ) / ↑(d - m)) * (2 / (↑(d - m - 1) * ↑(d - m - 2))) *
        (((m + 1 : ℕ) : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - ↑(m + 1))) *
        (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) /
          ((((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) *
            (((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) - 1)))) ≤
        (gCap : ℝ) / 10000 := by
    intro gCap hchk
    unfold checkB1SmallR1Cap at hchk
    have hr1_ok := allBelow_spec hchk r1 (by omega)
    set bN : ℕ := d - m
    set b1N : ℕ := bN - 1
    set b2N : ℕ := bN - 2
    set uN : ℕ := d - k - 1
    set nL : ℕ := uN * (d - 2)
    set dL : ℕ := bN * b1N
    set hMin : ℕ := max 1 (m + 2 * bN - 1 - 3 * r1)
    set nH : ℕ := (d - 1) * bN - (r1 + hMin)
    set dH : ℕ := bN * b1N
    have hhMin_le : hMin ≤ min r0 e := by
      dsimp only [hMin]; apply max_le
      · exact le_min hr0 he
      · omega
    have hr1_hMin_le : r1 + hMin ≤ (d - 1) * bN := by
      have : min r0 e ≤ e := min_le_right r0 e
      omega
    have hdL_pos : (0 : ℝ) < (dL : ℝ) := by dsimp [dL, bN, b1N]; exact_mod_cast (Nat.mul_pos (by omega) (by omega))
    have hD0_lo' : (nL : ℝ) / (dL : ℝ) ≤ 1 - (((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1) := by
      have hcast : (nL : ℝ) / (dL : ℝ) = (↑(d - k - 1) : ℝ) * (((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))) := by
        dsimp [nL, dL, uN, bN, b1N]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
      rw [hcast]; exact hD0_lo
    have hD0_hi' : 1 - (((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1) ≤ (nH : ℝ) / (dH : ℝ) := by
      obtain ⟨hb_eq, hb1_eq, _, hb_pos, hb1_pos, _, hD0_eq, _, _, _, _⟩ :=
        basic_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap
      rw [hD0_eq]
      have hnum_le : ((d : ℝ) - 1) * ↑(d - m) - ((r1 : ℝ) + ↑(min r0 e)) ≤ (nH : ℝ) := by
        dsimp [nH, bN]
        rw [Nat.cast_sub hr1_hMin_le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_add]
        push_cast
        have h1' : (hMin : ℝ) ≤ (min r0 e : ℝ) := by exact_mod_cast hhMin_le
        linarith
      have h1 : (((d : ℝ) - 1) - ((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m)) / ↑(d - m - 1) =
          (((d : ℝ) - 1) * ↑(d - m) - ((r1 : ℝ) + ↑(min r0 e))) / (dH : ℝ) := by
        dsimp [dH, bN, b1N]; push_cast
        field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      rw [h1]
      exact div_le_div_of_nonneg_right hnum_le (le_of_lt hdL_pos)
    have hnot_lt : ¬ (nH * dL < nL * dH) := by
      intro hlt
      have hr : (nH : ℝ) * (dL : ℝ) < (nL : ℝ) * (dH : ℝ) := by exact_mod_cast hlt
      have hle : (nL : ℝ) / (dL : ℝ) ≤ (nH : ℝ) / (dH : ℝ) := le_trans hD0_lo' hD0_hi'
      rw [div_le_div_iff₀ hdL_pos hdL_pos] at hle
      linarith
    have hnot_lt' : ¬ (((d - 1) * (d - m) - (r1 + max 1 (m + 2 * (d - m) - 1 - 3 * r1))) *
        ((d - m) * (d - m - 1)) < (d - k - 1) * (d - 2) * ((d - m) * (d - m - 1))) := hnot_lt
    dsimp only at hr1_ok
    rw [if_neg hnot_lt'] at hr1_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr1_ok
    obtain ⟨⟨⟨hYL, hXH⟩, _⟩, hgc⟩ := hr1_ok
    have hbound := gam_le_gamCeilIntR1 d m r1 nL dL nH dH
      ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1))
      hd hmd (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
      hYL hXH hD0_lo' hD0_hi'
    dsimp only at hbound
    have hcast : (gamCeilIntR1 d m r1 nL dL nH dH : ℝ) / 10000 ≤ (gCap : ℝ) / 10000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgc) (by norm_num)
    exact le_trans hbound hcast
  have hdec := checkB1SpecialCaps_decide
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩ := hdec
  unfold b1SmallCap
  by_cases h1 : d = 8 ∧ m = 1 ∧ k = 1
  · rcases h1 with ⟨rfl, rfl, rfl⟩; simp only [decide_true, Bool.and_self, ite_true]; exact hspec 4580 hc1
  · by_cases h2 : d = 8 ∧ m = 1 ∧ k = 2
    · rcases h2 with ⟨rfl, rfl, rfl⟩; simp only [decide_true, Bool.and_self, ite_true]; exact hspec 4770 hc2
    · by_cases h3 : d = 8 ∧ m = 1 ∧ k = 3
      · rcases h3 with ⟨rfl, rfl, rfl⟩; simp only [decide_true, Bool.and_self, ite_true]; exact hspec 4930 hc3
      · by_cases h4 : d = 8 ∧ m = 2 ∧ k = 2
        · rcases h4 with ⟨rfl, rfl, rfl⟩; simp only [decide_true, Bool.and_self, ite_true]; exact hspec 4340 hc4
        · by_cases h5 : d = 9 ∧ m = 1 ∧ k = 1
          · rcases h5 with ⟨rfl, rfl, rfl⟩; simp only [decide_true, Bool.and_self, ite_true]; exact hspec 4120 hc5
          · have hb1 : (decide (d = 8) && decide (m = 1) && decide (k = 1)) = false := by
              cases h : (decide (d = 8) && decide (m = 1) && decide (k = 1))
              · rfl
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd ⟨h.1.1, h.1.2, h.2⟩ h1
            have hb2 : (decide (d = 8) && decide (m = 1) && decide (k = 2)) = false := by
              cases h : (decide (d = 8) && decide (m = 1) && decide (k = 2))
              · rfl
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd ⟨h.1.1, h.1.2, h.2⟩ h2
            have hb3 : (decide (d = 8) && decide (m = 1) && decide (k = 3)) = false := by
              cases h : (decide (d = 8) && decide (m = 1) && decide (k = 3))
              · rfl
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd ⟨h.1.1, h.1.2, h.2⟩ h3
            have hb4 : (decide (d = 8) && decide (m = 2) && decide (k = 2)) = false := by
              cases h : (decide (d = 8) && decide (m = 2) && decide (k = 2))
              · rfl
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd ⟨h.1.1, h.1.2, h.2⟩ h4
            have hb5 : (decide (d = 9) && decide (m = 1) && decide (k = 1)) = false := by
              cases h : (decide (d = 9) && decide (m = 1) && decide (k = 1))
              · rfl
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd ⟨h.1.1, h.1.2, h.2⟩ h5
            rw [if_neg (by simp [hb1]), if_neg (by simp [hb2]), if_neg (by simp [hb3]),
                if_neg (by simp [hb4]), if_neg (by simp [hb5])]
            have hceil := nat_div_ceil_le_real 40000 d (by omega)
            have h4d : 4 / (d : ℝ) ≤ (((40000 + d - 1) / d : ℕ) : ℝ) / 10000 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
              have : 4 / (d : ℝ) * 10000 = (40000 : ℝ) / (d : ℝ) := by ring
              rw [this]; exact hceil
            exact le_trans hgam4 h4d

-- ============================================================================
-- Five main regime theorems
-- ============================================================================

private lemma regime_B2a_alg (d b b1 b2 u : ℝ)
    (hb : b ≠ 0) (hb1 : b1 ≠ 0) (hd2 : d - 2 ≠ 0)
    (hy0 : b * b1 - b2 ≠ 0) (hxk2 : b * b1 * (d - 1) - (u - 2) * (d - 2) ≠ 0) :
    let y0m1N := b * b1 - b2
    let xk2N := b * b1 * (d - 1) - (u - 2) * (d - 2)
    let Del := (d - 2) / (b * b1)
    let gD := (b * b1) / ((d - 2) * y0m1N)
    let dcFN := (9 * (d - 2) * y0m1N - 10 * b * b1) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
    let cFk1N := 100 * b * b1 * b1 ^ 3 + (9 * (d - 2) * y0m1N - 10 * b * b1) *
      (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
    (dcF_of b1 u gD - (u - 1) * Del * (d - 1) / (d - 2) ^ 2 - (Del / (xk2N / (b * b1))) * cF_of b1 (u - 1) gD) *
      (100 * b1 ^ 3 * b * (d - 2) * y0m1N * xk2N) =
    dcFN * b * xk2N - 100 * b1 ^ 2 * (u - 1) * (d - 1) * y0m1N * xk2N - cFk1N * b * (d - 2) := by
  intro y0m1N xk2N Del gD dcFN cFk1N
  have hy0' : y0m1N ≠ 0 := hy0
  have hxk2' : xk2N ≠ 0 := hxk2
  have h1 : dcF_of b1 u gD = dcFN / (100 * b1 ^ 3 * (d - 2) * y0m1N) := by
    dsimp only [dcF_of, gD, dcFN]; field_simp [hb1, hd2, hy0']; ring
  have h2 : cF_of b1 (u - 1) gD = cFk1N / (100 * b1 ^ 3 * (d - 2) * y0m1N) := by
    dsimp only [cF_of, gD, cFk1N]; field_simp [hb1, hd2, hy0']; ring
  rw [h1, h2]
  have hcore : ∀ (D C Y X B B1 D2 D1 U : ℝ), B ≠ 0 → B1 ≠ 0 → D2 ≠ 0 → Y ≠ 0 → X ≠ 0 →
      (D / (100 * B1 ^ 3 * D2 * Y) - (U - 1) * (D2 / (B * B1)) * D1 / D2 ^ 2 -
        ((D2 / (B * B1)) / (X / (B * B1))) * (C / (100 * B1 ^ 3 * D2 * Y))) *
        (100 * B1 ^ 3 * B * D2 * Y * X) =
      D * B * X - 100 * B1 ^ 2 * (U - 1) * D1 * Y * X - C * B * D2 := by
    intro D C Y X B B1 D2 D1 U hB hB1 hD2 hY hX
    field_simp [hB, hB1, hD2, hY, hX]
  exact hcore dcFN cFk1N y0m1N xk2N b b1 (d - 2) (d - 1) u hb hb1 hd2 hy0' hxk2'

private lemma regime_B1_alg (d b b1 u aa tt : ℝ)
    (hb : b ≠ 0) (hb1 : b1 ≠ 0) (hu : u ≠ 0) (hd : d ≠ 0) (hat : aa + tt ≠ 0)
    (h2at : 2 * aa + tt ≠ 0)
    (hxk2 : (d - 1) - (u - 2) * ((u * ((d - 2) / (b * b1)) * aa +
      (u * ((d - 2) / (b * b1)) + ((d - 1) - u * (u - 1) * ((d - 2) / (b * b1))) / (2 * u)) * tt) / (aa + tt)) ≠ 0) :
    let Del := (d - 2) / (b * b1)
    let Zmax := ((d - 1) - u * (u - 1) * Del) / (2 * u)
    let D0 := (u * Del * aa + (u * Del + Zmax) * tt) / (aa + tt)
    let xk2 := (d - 1) - (u - 2) * D0
    let SC := 100 * d * b1 ^ 3
    let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
    let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
    let DEN := 2 * u * b * b1
    let Dlo := 2 * u ^ 2 * (d - 2)
    let ZmaxN := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
    let Dhi := Dlo + ZmaxN
    let p2 := (d - 1) * DEN - (u - 2) * Dlo
    let q2 := (d - 1) * DEN - (u - 2) * Dhi
    (tt / (u * (2 * aa + tt)) + dcF_of b1 u (4 / d) - (D0 / xk2) * cF_of b1 (u - 1) (4 / d)) *
      (SC * u * (2 * aa + tt) * (DEN * (aa + tt) * xk2)) =
    (2 * u * DC * p2 - 2 * u * CF1 * Dlo) * aa ^ 2 +
    (SC * p2 + u * DC * (2 * q2 + p2) - u * CF1 * (2 * Dhi + Dlo)) * aa * tt +
    (SC * q2 + u * DC * q2 - u * CF1 * Dhi) * tt ^ 2 := by
  intro Del Zmax D0 xk2 SC DC CF1 DEN Dlo ZmaxN Dhi p2 q2
  have h1 : dcF_of b1 u (4 / d) = DC / SC := by dsimp only [dcF_of, DC, SC]; field_simp [hd, hb1]; ring
  have h2 : cF_of b1 (u - 1) (4 / d) = CF1 / SC := by dsimp only [cF_of, CF1, SC]; field_simp [hd, hb1]; ring
  have hD0 : DEN * (aa + tt) * D0 = Dlo * aa + Dhi * tt := by
    dsimp only [D0, Del, Zmax, DEN, Dlo, Dhi, ZmaxN]; field_simp [hb, hb1, hu, hat]
  have hxk2' : DEN * (aa + tt) * xk2 = p2 * aa + q2 * tt := by
    have hre : DEN * (aa + tt) * ((u - 2) * D0) = (u - 2) * (DEN * (aa + tt) * D0) := by ring
    dsimp only [xk2, p2, q2]; rw [mul_sub, hre, hD0]; ring
  have hSC : SC ≠ 0 := by dsimp only [SC]; exact mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero 3 hb1)
  have hxk2_ne : xk2 ≠ 0 := hxk2
  have hcore : ∀ (S D C U A T E X Z : ℝ), S ≠ 0 → U ≠ 0 → 2 * A + T ≠ 0 → X ≠ 0 →
      (T / (U * (2 * A + T)) + D / S - (Z / X) * (C / S)) * (S * U * (2 * A + T) * (E * X)) =
      S * T * (E * X) + U * D * (2 * A + T) * (E * X) - U * C * (2 * A + T) * (E * Z) := by
    intro S D C U A T E X Z hS hU h2AT hX
    field_simp [hS, hU, h2AT, hX]
  have hstep := hcore SC DC CF1 u aa tt (DEN * (aa + tt)) xk2 D0 hSC hu h2at hxk2_ne
  rw [h1, h2, hstep, hxk2', hD0]; ring

private lemma regime_B3b_alg (d b b1 u aa tt : ℝ)
    (hb : b ≠ 0) (hb1 : b1 ≠ 0) (hd : d ≠ 0) (hd2 : d - 2 ≠ 0) (hat : aa + tt ≠ 0)
    (hxW : (d - 1) - u * ((u - 1) * tt / (aa + tt) * ((d - 2) / (b * b1))) ≠ 0)
    (hxW1 : (d - 1) - u * ((u - 1) * tt / (aa + tt) * ((d - 2) / (b * b1))) - 1 ≠ 0) :
    let Del := (d - 2) / (b * b1)
    let xkW := (d - 1) - u * ((u - 1) * tt / (aa + tt) * Del)
    let αLB := 1 - 3 * (u - 2) / b ^ 2
    let SC := 100 * d * b1 ^ 3
    let CFK := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * u * b1 ^ 2 - 7 * u ^ 3)
    let ALB := b ^ 2 - 3 * (u - 2)
    let A := ALB * SC - CFK * b ^ 2
    let p1 := b * b1
    let q1 := b * b1 - u * (u - 1)
    let r1 := (d - 1) * b * b1
    let s1 := (d - 1) * b * b1 - u * (u - 1) * (d - 2)
    (-u * ((u - 1) * aa / (aa + tt) * Del) * xkW / (xkW - 1) ^ 2 +
      (1 + u * ((u - 1) * aa / (aa + tt) * Del) / xkW) * αLB - cF_of b1 u (4 / d)) *
      (SC * b ^ 2 * (d - 2) * ((aa + tt) * b * b1 * (xkW - 1) / (d - 2)) ^ 2 * ((aa + tt) * b * b1 * xkW)) =
    (A * (d - 2) * p1 ^ 2 * r1 + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * p1 ^ 2 - u * (u - 1) * SC * b ^ 2 * r1 ^ 2) * aa ^ 3 +
    (A * (d - 2) * (2 * p1 * q1 * r1 + p1 ^ 2 * s1) + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * (2 * p1 * q1) - u * (u - 1) * SC * b ^ 2 * (2 * r1 * s1)) * aa ^ 2 * tt +
    (A * (d - 2) * (q1 ^ 2 * r1 + 2 * p1 * q1 * s1) + u * (u - 1) * (d - 2) ^ 2 * ALB * SC * q1 ^ 2 - u * (u - 1) * SC * b ^ 2 * s1 ^ 2) * aa * tt ^ 2 +
    (A * (d - 2) * q1 ^ 2 * s1) * tt ^ 3 := by
  intro Del xkW αLB SC CFK ALB A p1 q1 r1 s1
  have h1 : cF_of b1 u (4 / d) = CFK / SC := by dsimp only [cF_of, CFK, SC]; field_simp [hd, hb1]; ring
  have h2 : αLB = ALB / b ^ 2 := by dsimp only [αLB, ALB]; field_simp [hb]
  have hP : (aa + tt) * b * b1 * (xkW - 1) / (d - 2) = p1 * aa + q1 * tt := by
    dsimp only [xkW, Del, p1, q1]; field_simp [hb, hb1, hd2, hat]; ring
  have hR : (aa + tt) * b * b1 * xkW = r1 * aa + s1 * tt := by
    dsimp only [xkW, Del, r1, s1]; field_simp [hb, hb1, hat]; ring
  have hSC : SC ≠ 0 := by dsimp only [SC]; exact mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero 3 hb1)
  have hxW' : xkW ≠ 0 := hxW
  have hxW1' : xkW - 1 ≠ 0 := hxW1
  have hcore : ∀ (S C L B B1 D2 U AA AT XW : ℝ),
      S ≠ 0 → B ≠ 0 → B1 ≠ 0 → D2 ≠ 0 → AT ≠ 0 → XW ≠ 0 → XW - 1 ≠ 0 →
      (-U * ((U - 1) * AA / AT * (D2 / (B * B1))) * XW / (XW - 1) ^ 2 +
        (1 + U * ((U - 1) * AA / AT * (D2 / (B * B1))) / XW) * (L / B ^ 2) - C / S) *
        (S * B ^ 2 * D2 * (AT * B * B1 * (XW - 1) / D2) ^ 2 * (AT * B * B1 * XW)) =
      (L * S - C * B ^ 2) * D2 * (AT * B * B1 * (XW - 1) / D2) ^ 2 * (AT * B * B1 * XW) +
      U * (U - 1) * D2 ^ 2 * L * S * AA * (AT * B * B1 * (XW - 1) / D2) ^ 2 -
      U * (U - 1) * S * B ^ 2 * AA * (AT * B * B1 * XW) ^ 2 := by
    intro S C L B B1 D2 U AA AT XW hS hB hB1 hD2 hAT hX hX1
    field_simp [hS, hB, hB1, hD2, hAT, hX, hX1]; ring
  have hstep := hcore SC CFK ALB b b1 (d - 2) u aa (aa + tt) xkW hSC hb hb1 hd2 hat hxW' hxW1'
  rw [h1, h2]
  change _ = _
  rw [hstep, hP, hR]; ring

private lemma regime_B2b_alg (d b b1 u aa tt : ℝ)
    (hb : b ≠ 0) (hb1 : b1 ≠ 0) (hd : d ≠ 0) (hd2 : d - 2 ≠ 0) (hat : aa + tt ≠ 0)
    (hxW1 : (d - 1) - u * ((u - 1) * tt / (aa + tt) * ((d - 2) / (b * b1))) - 1 ≠ 0)
    (hx1W1 : (d - 1) - (u - 1) * ((u - 1) * tt / (aa + tt) * ((d - 2) / (b * b1))) - 1 ≠ 0)
    (hxk2 : (d - 1) - (u - 2) * ((aa + u * tt) / (aa + tt) * ((d - 2) / (b * b1))) ≠ 0) :
    let Del := (d - 2) / (b * b1)
    let xkW := (d - 1) - u * ((u - 1) * tt / (aa + tt) * Del)
    let xk1W := (d - 1) - (u - 1) * ((u - 1) * tt / (aa + tt) * Del)
    let xk2 := (d - 1) - (u - 2) * ((aa + u * tt) / (aa + tt) * Del)
    let SC := 100 * d * b1 ^ 3
    let DC := (9 * d - 40) * (3 * b1 ^ 2 + 7 * (3 * u ^ 2 - 3 * u + 1))
    let CF1 := 400 * b1 ^ 3 + (9 * d - 40) * (10 * b1 ^ 3 - 3 * (u - 1) * b1 ^ 2 - 7 * (u - 1) ^ 3)
    let p1 := b * b1; let q1 := b * b1 - u * (u - 1)
    let p2 := b * b1; let q2 := b * b1 - (u - 1) ^ 2
    let r2 := (d - 1) * b * b1; let s2 := (d - 1) * b * b1 - (u - 1) ^ 2 * (d - 2)
    let p3 := (d - 1) * b * b1 - (u - 2) * (d - 2); let q3 := (d - 1) * b * b1 - u * (u - 2) * (d - 2)
    (dcF_of b1 u (4 / d) - ((u - 1) * aa / (aa + tt) * Del) * xk1W / ((xkW - 1) * (xk1W - 1)) -
      (((aa + u * tt) / (aa + tt) * Del) / xk2) * cF_of b1 (u - 1) (4 / d)) *
      (SC * (d - 2) * ((aa + tt) * b * b1 * (xkW - 1) / (d - 2)) *
        ((aa + tt) * b * b1 * (xk1W - 1) / (d - 2)) * ((aa + tt) * b * b1 * xk2)) =
    (DC * (d - 2) * p1 * p2 * p3 - SC * (u - 1) * r2 * p3 - CF1 * (d - 2) ^ 2 * p1 * p2) * aa ^ 3 +
    (DC * (d - 2) * (p1 * p2 * q3 + p1 * q2 * p3 + q1 * p2 * p3) - SC * (u - 1) * (r2 * q3 + s2 * p3) -
      CF1 * (d - 2) ^ 2 * (u * p1 * p2 + p1 * q2 + q1 * p2)) * aa ^ 2 * tt +
    (DC * (d - 2) * (p1 * q2 * q3 + q1 * p2 * q3 + q1 * q2 * p3) - SC * (u - 1) * s2 * q3 -
      CF1 * (d - 2) ^ 2 * (u * (p1 * q2 + q1 * p2) + q1 * q2)) * aa * tt ^ 2 +
    (DC * (d - 2) * q1 * q2 * q3 - CF1 * (d - 2) ^ 2 * u * q1 * q2) * tt ^ 3 := by
  intro Del xkW xk1W xk2 SC DC CF1 p1 q1 p2 q2 r2 s2 p3 q3
  have h1 : dcF_of b1 u (4 / d) = DC / SC := by dsimp only [dcF_of, DC, SC]; field_simp [hd, hb1]; ring
  have h2 : cF_of b1 (u - 1) (4 / d) = CF1 / SC := by dsimp only [cF_of, CF1, SC]; field_simp [hd, hb1]; ring
  have hP1 : (aa + tt) * b * b1 * (xkW - 1) / (d - 2) = p1 * aa + q1 * tt := by
    dsimp only [xkW, Del, p1, q1]; field_simp [hb, hb1, hd2, hat]; ring
  have hP2 : (aa + tt) * b * b1 * (xk1W - 1) / (d - 2) = p2 * aa + q2 * tt := by
    dsimp only [xk1W, Del, p2, q2]; field_simp [hb, hb1, hd2, hat]; ring
  have hR2 : (aa + tt) * b * b1 * xk1W = r2 * aa + s2 * tt := by
    dsimp only [xk1W, Del, r2, s2]; field_simp [hb, hb1, hat]; ring
  have hP3 : (aa + tt) * b * b1 * xk2 = p3 * aa + q3 * tt := by
    dsimp only [xk2, Del, p3, q3]; field_simp [hb, hb1, hat]; ring
  have hSC : SC ≠ 0 := by dsimp only [SC]; exact mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero 3 hb1)
  have hxW1' : xkW - 1 ≠ 0 := hxW1
  have hx1W1' : xk1W - 1 ≠ 0 := hx1W1
  have hxk2' : xk2 ≠ 0 := hxk2
  have hcore : ∀ (S D C B B1 D2 U AA TT AT XW X1W X2 : ℝ),
      S ≠ 0 → B ≠ 0 → B1 ≠ 0 → D2 ≠ 0 → AT ≠ 0 → XW - 1 ≠ 0 → X1W - 1 ≠ 0 → X2 ≠ 0 →
      (D / S - ((U - 1) * AA / AT * (D2 / (B * B1))) * X1W / ((XW - 1) * (X1W - 1)) -
        (((AA + U * TT) / AT * (D2 / (B * B1))) / X2) * (C / S)) *
        (S * D2 * (AT * B * B1 * (XW - 1) / D2) * (AT * B * B1 * (X1W - 1) / D2) * (AT * B * B1 * X2)) =
      D * D2 * (AT * B * B1 * (XW - 1) / D2) * (AT * B * B1 * (X1W - 1) / D2) * (AT * B * B1 * X2) -
      S * (U - 1) * AA * (AT * B * B1 * X1W) * (AT * B * B1 * X2) -
      C * D2 ^ 2 * (AA + U * TT) * (AT * B * B1 * (XW - 1) / D2) * (AT * B * B1 * (X1W - 1) / D2) := by
    intro S D C B B1 D2 U AA TT AT XW X1W X2 hS hB hB1 hD2 hAT hX1 hX11 hX2
    field_simp [hS, hB, hB1, hD2, hAT, hX1, hX11, hX2]
  have hstep := hcore SC DC CF1 b b1 (d - 2) u aa tt (aa + tt) xkW xk1W xk2 hSC hb hb1 hd2 hat hxW1' hx1W1' hxk2'
  rw [h1, h2, hstep, hP1, hP2, hR2, hP3]; ring

private lemma regime_B2a (d m k : ℕ) (D0 g : ℝ)
    (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d) (hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hD0_nn : 0 ≤ D0) (hD0_le : D0 ≤ ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1)))
    (hg_le : g ≤ 1 / (((d : ℝ) - 2) - ↑(d - m - 2) * D0)) :
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let xk2 : ℝ := ((d : ℝ) - 1) - (u - 2) * D0
    0 ≤ dcF_of b1 u g - (u - 1) * D0 * ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2 - (D0 / xk2) * cF_of b1 (u - 1) g := by
  intro b1 u xk2
  set b : ℝ := ↑(d - m)
  set vn : ℕ := d - k - 3
  set wn : ℕ := k - m
  set qn : ℕ := m - 1
  have hv_eq : u = 2 + (vn : ℝ) := by
    dsimp [u, vn]; have : d - k - 1 = 2 + (d - k - 3) := by omega
    rw [this]; push_cast; ring
  have hb1_eq : b1 = 2 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b1, vn, wn]; have : d - m - 1 = 2 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hb2_eq : (↑(d - m - 2) : ℝ) = 1 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [vn, wn]; have : d - m - 2 = 1 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hb_eq : b = 3 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b, vn, wn]; have : d - m = 3 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hd_eq : (d : ℝ) = 4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) := by
    have hdn : d = 4 + vn + wn + qn := by dsimp [vn, wn, qn]; omega
    exact_mod_cast hdn
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hb1_pos : 0 < b1 := by rw [hb1_eq]; positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by rw [hd_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn, Nat.cast_nonneg (α := ℝ) qn]
  set Del : ℝ := ((d : ℝ) - 2) / (b * b1)
  have hDel_pos : 0 < Del := div_pos hd2_pos (mul_pos hb_pos hb1_pos)
  set y0m1N : ℝ := b * b1 - (↑(d - m - 2) : ℝ)
  have hy0m1N_pos : 0 < y0m1N := by
    dsimp [y0m1N]; rw [hb_eq, hb1_eq, hb2_eq]
    have : (3 + (vn : ℝ) + (wn : ℝ)) * (2 + (vn : ℝ) + (wn : ℝ)) - (1 + (vn : ℝ) + (wn : ℝ)) =
      5 + 4 * (vn : ℝ) + 4 * (wn : ℝ) + ((vn : ℝ) + (wn : ℝ)) ^ 2 := by ring
    rw [this]; positivity
  have hy0Del_pos : 0 < ((d : ℝ) - 2) - (↑(d - m - 2) : ℝ) * Del := by
    have heq : ((d : ℝ) - 2) - (↑(d - m - 2) : ℝ) * Del = ((d : ℝ) - 2) * y0m1N / (b * b1) := by
      dsimp [Del, y0m1N]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
    rw [heq]; positivity
  set gD : ℝ := 1 / (((d : ℝ) - 2) - (↑(d - m - 2) : ℝ) * Del)
  have hg_le_gD : g ≤ gD := by
    refine le_trans hg_le (one_div_le_one_div_of_le hy0Del_pos ?_)
    have : (↑(d - m - 2) : ℝ) * D0 ≤ (↑(d - m - 2) : ℝ) * Del :=
      mul_le_mul_of_nonneg_left hD0_le (Nat.cast_nonneg _)
    linarith
  set xk2D : ℝ := ((d : ℝ) - 1) - (u - 2) * Del
  set xk2N : ℝ := b * b1 * ((d : ℝ) - 1) - (u - 2) * ((d : ℝ) - 2)
  have hxk2N_pos : 0 < xk2N := by
    dsimp [xk2N]; rw [hb_eq, hb1_eq, hv_eq, hd_eq]
    have h1 : (3 + (vn : ℝ) + (wn : ℝ)) * (2 + (vn : ℝ) + (wn : ℝ)) * (4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) - 1) -
        (2 + (vn : ℝ) - 2) * (4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) - 2) =
        18 + 19 * (vn : ℝ) + 21 * (wn : ℝ) + 6 * (qn : ℝ) + 7 * (vn : ℝ) ^ 2 + 15 * (vn : ℝ) * (wn : ℝ) +
        8 * (wn : ℝ) ^ 2 + 4 * (vn : ℝ) * (qn : ℝ) + 5 * (wn : ℝ) * (qn : ℝ) +
        (vn : ℝ) ^ 3 + 3 * (vn : ℝ) ^ 2 * (wn : ℝ) + 3 * (vn : ℝ) * (wn : ℝ) ^ 2 + (wn : ℝ) ^ 3 +
        (vn : ℝ) ^ 2 * (qn : ℝ) + 2 * (vn : ℝ) * (wn : ℝ) * (qn : ℝ) + (wn : ℝ) ^ 2 * (qn : ℝ) := by ring
    rw [h1]; positivity
  have hxk2D_eq : xk2D = xk2N / (b * b1) := by
    dsimp [xk2D, xk2N, Del]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
  have hxk2D_pos : 0 < xk2D := by rw [hxk2D_eq]; exact div_pos hxk2N_pos (mul_pos hb_pos hb1_pos)
  have hxk2_ge : xk2D ≤ xk2 := by
    dsimp [xk2D, xk2]
    have hu2_nn : 0 ≤ u - 2 := by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]
    have : (u - 2) * D0 ≤ (u - 2) * Del := mul_le_mul_of_nonneg_left hD0_le hu2_nn
    linarith
  have hxk2_pos : 0 < xk2 := lt_of_lt_of_le hxk2D_pos hxk2_ge
  have hrat_le : D0 / xk2 ≤ Del / xk2D :=
    div_le_div₀ (le_of_lt hDel_pos) hD0_le hxk2D_pos hxk2_ge
  have hcFk1_gD_nn : 0 ≤ cF_of b1 (u - 1) gD := by
    dsimp [cF_of]
    have hs_le1 : (u - 1) / b1 ≤ 1 := by
      rw [div_le_one hb1_pos, hv_eq, hb1_eq]; linarith [Nat.cast_nonneg (α := ℝ) wn]
    have hu1_nn : 0 ≤ u - 1 := by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]
    have hs_nn : 0 ≤ (u - 1) / b1 := div_nonneg hu1_nn (le_of_lt hb1_pos)
    have hF_nn : 0 ≤ 1 - 3 / 10 * ((u - 1) / b1) - 7 / 10 * ((u - 1) / b1) ^ 3 := by
      have hcub : ((u - 1) / b1) ^ 3 ≤ 1 := pow_le_one₀ hs_nn hs_le1
      linarith
    have hgD_le : gD ≤ 9 / 10 := by
      dsimp [gD]
      rw [div_le_iff₀ hy0Del_pos]
      have h1 : ((d : ℝ) - 2) * y0m1N / (b * b1) = ((d : ℝ) - 2) - (↑(d - m - 2) : ℝ) * Del := by
        dsimp [Del, y0m1N]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      rw [← h1, mul_div_assoc', le_div_iff₀ (mul_pos hb_pos hb1_pos)]
      rw [hd_eq, hb_eq, hb1_eq]; dsimp [y0m1N]; rw [hb_eq, hb1_eq, hb2_eq]
      have hge4 : (4 : ℝ) ≤ (vn : ℝ) + (wn : ℝ) + (qn : ℝ) := by
        dsimp [vn, wn, qn]; exact_mod_cast (by omega : 4 ≤ (d - k - 3) + (k - m) + (m - 1))
      have hge6 : (6 : ℝ) ≤ 4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) - 2 := by linarith
      have hy5 : (5 : ℝ) ≤ (3 + (vn : ℝ) + (wn : ℝ)) * (2 + (vn : ℝ) + (wn : ℝ)) - (1 + (vn : ℝ) + (wn : ℝ)) := by
        have : (3 + (vn : ℝ) + (wn : ℝ)) * (2 + (vn : ℝ) + (wn : ℝ)) - (1 + (vn : ℝ) + (wn : ℝ)) =
          5 + 4 * (vn : ℝ) + 4 * (wn : ℝ) + ((vn : ℝ) + (wn : ℝ)) ^ 2 := by ring
        linarith [sq_nonneg ((vn : ℝ) + (wn : ℝ)), Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn]
      have hcmp : (3 + (vn : ℝ) + (wn : ℝ)) * (2 + (vn : ℝ) + (wn : ℝ)) ≤
          2 * ((3 + (vn : ℝ) + (wn : ℝ)) * (2 + (vn : ℝ) + (wn : ℝ)) - (1 + (vn : ℝ) + (wn : ℝ))) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn]
      nlinarith
    have hgD_nn : 0 ≤ gD := by dsimp [gD]; positivity
    exact add_nonneg hgD_nn (mul_nonneg (by linarith) hF_nn)
  have hmono1 : dcF_of b1 u gD ≤ dcF_of b1 u g := dcF_of_anti_g hb1_pos hg_le_gD
  have hmono2 : cF_of b1 (u - 1) g ≤ cF_of b1 (u - 1) gD :=
    cF_of_mono_g hb1_pos (by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]) hg_le_gD
  have hmono3 : (D0 / xk2) * cF_of b1 (u - 1) g ≤ (Del / xk2D) * cF_of b1 (u - 1) gD := by
    have h1 : (D0 / xk2) * cF_of b1 (u - 1) g ≤ (D0 / xk2) * cF_of b1 (u - 1) gD :=
      mul_le_mul_of_nonneg_left hmono2 (div_nonneg hD0_nn (le_of_lt hxk2_pos))
    have h2 : (D0 / xk2) * cF_of b1 (u - 1) gD ≤ (Del / xk2D) * cF_of b1 (u - 1) gD :=
      mul_le_mul_of_nonneg_right hrat_le hcFk1_gD_nn
    linarith
  have hmono4 : (u - 1) * D0 * ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2 ≤ (u - 1) * Del * ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hu1_nn : 0 ≤ u - 1 := by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]
    have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD0_le hu1_nn) hd1_nn
  suffices hAtD : 0 ≤ dcF_of b1 u gD - (u - 1) * Del * ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2 - (Del / xk2D) * cF_of b1 (u - 1) gD by
    linarith
  have hden_pos : 0 < 100 * b1 ^ 3 * b * ((d : ℝ) - 2) * y0m1N * xk2N := by positivity
  have hid :
      (dcF_of b1 u gD - (u - 1) * Del * ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2 - (Del / xk2D) * cF_of b1 (u - 1) gD) *
        (100 * b1 ^ 3 * b * ((d : ℝ) - 2) * y0m1N * xk2N) =
      B2a_num (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
    have hgD_eq : gD = (b * b1) / (((d : ℝ) - 2) * y0m1N) := by
      dsimp [gD, Del, y0m1N]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hd2_pos, ne_of_gt hy0m1N_pos]
    rw [hgD_eq, hxk2D_eq]
    dsimp only [B2a_num]
    rw [← hd_eq, ← hb_eq, ← hb1_eq, ← hb2_eq, ← hv_eq]
    exact regime_B2a_alg (d : ℝ) b b1 (↑(d - m - 2) : ℝ) u
      (ne_of_gt hb_pos) (ne_of_gt hb1_pos) (ne_of_gt hd2_pos) (ne_of_gt hy0m1N_pos) (ne_of_gt hxk2N_pos)
  have hnn : 0 ≤ B2a_num (vn : ℝ) (wn : ℝ) (qn : ℝ) :=
    B2a_num_nonneg vn wn qn (by dsimp [vn, wn, qn]; omega)
  exact nonneg_of_mul_nonneg_left (hid.symm ▸ hnn) hden_pos

private lemma regime_B3a (d m k : ℕ) (D0 g : ℝ)
    (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d) (hmk : m ≤ k) (hkd : k ≤ d - 3)
    (_hD0_nn : 0 ≤ D0) (hD0_le : D0 ≤ ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1)))
    (hg_le : g ≤ 1 / (((d : ℝ) - 2) - ↑(d - m - 2) * D0)) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let αLB : ℝ := 1 - 3 * (u - 2) / b ^ 2
    0 ≤ (αLB - cF_of b1 u g) - (u * (u - 1) * D0 / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - αLB) := by
  intro b b1 u αLB
  set vn : ℕ := d - k - 3
  set wn : ℕ := k - m
  set qn : ℕ := m - 1
  have hv_eq : u = 2 + (vn : ℝ) := by
    dsimp [u, vn]; have : d - k - 1 = 2 + (d - k - 3) := by omega
    rw [this]; push_cast; ring
  have hb1_eq : b1 = 2 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b1, vn, wn]; have : d - m - 1 = 2 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hb2_eq : (↑(d - m - 2) : ℝ) = 1 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [vn, wn]; have : d - m - 2 = 1 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hb_eq : b = 3 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b, vn, wn]; have : d - m = 3 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hd_eq : (d : ℝ) = 4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) := by
    have hdn : d = 4 + vn + wn + qn := by dsimp [vn, wn, qn]; omega
    exact_mod_cast hdn
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hb1_pos : 0 < b1 := by rw [hb1_eq]; positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by rw [hd_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn, Nat.cast_nonneg (α := ℝ) qn]
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set Del : ℝ := ((d : ℝ) - 2) / (b * b1)
  set y0m1N : ℝ := b * b1 - (↑(d - m - 2) : ℝ)
  have hy0m1N_pos : 0 < y0m1N := by
    dsimp [y0m1N]; rw [hb_eq, hb1_eq, hb2_eq]
    have : (3 + (vn : ℝ) + (wn : ℝ)) * (2 + (vn : ℝ) + (wn : ℝ)) - (1 + (vn : ℝ) + (wn : ℝ)) =
      5 + 4 * (vn : ℝ) + 4 * (wn : ℝ) + ((vn : ℝ) + (wn : ℝ)) ^ 2 := by ring
    rw [this]; positivity
  have hy0Del_pos : 0 < ((d : ℝ) - 2) - (↑(d - m - 2) : ℝ) * Del := by
    have heq : ((d : ℝ) - 2) - (↑(d - m - 2) : ℝ) * Del = ((d : ℝ) - 2) * y0m1N / (b * b1) := by
      dsimp [Del, y0m1N]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
    rw [heq]; positivity
  set gD : ℝ := 1 / (((d : ℝ) - 2) - (↑(d - m - 2) : ℝ) * Del)
  have hg_le_gD : g ≤ gD := by
    refine le_trans hg_le (one_div_le_one_div_of_le hy0Del_pos ?_)
    have : (↑(d - m - 2) : ℝ) * D0 ≤ (↑(d - m - 2) : ℝ) * Del :=
      mul_le_mul_of_nonneg_left hD0_le (Nat.cast_nonneg _)
    linarith
  have hmono_cFk : cF_of b1 u g ≤ cF_of b1 u gD := cF_of_mono_g hb1_pos (by rw [hv_eq]; positivity) hg_le_gD
  have hZsub_nn : 0 ≤ ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - αLB := by
    have h1 : (1 : ℝ) ≤ ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 := by
      rw [one_le_div (by positivity)]; nlinarith
    have h2 : αLB ≤ 1 := by
      dsimp [αLB]
      have hu2_nn : 0 ≤ u - 2 := by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]
      have : 0 ≤ 3 * (u - 2) / b ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    linarith
  have hmono_tr : (u * (u - 1) * D0 / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - αLB) ≤
      (u * (u - 1) * Del / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - αLB) := by
    apply mul_le_mul_of_nonneg_right _ hZsub_nn
    apply div_le_div_of_nonneg_right _ (le_of_lt hd1_pos)
    have hu_nn : 0 ≤ u := by rw [hv_eq]; positivity
    have hu1_nn : 0 ≤ u - 1 := by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]
    have : 0 ≤ u * (u - 1) := mul_nonneg hu_nn hu1_nn
    nlinarith
  suffices hAtD : 0 ≤ (αLB - cF_of b1 u gD) - (u * (u - 1) * Del / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - αLB) by
    linarith
  have hden_pos : 0 < 100 * b1 ^ 3 * b ^ 3 * ((d : ℝ) - 2) * ((d : ℝ) - 1) * y0m1N := by positivity
  have hid :
      ((αLB - cF_of b1 u gD) - (u * (u - 1) * Del / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - αLB)) *
        (100 * b1 ^ 3 * b ^ 3 * ((d : ℝ) - 2) * ((d : ℝ) - 1) * y0m1N) =
      B3a_num (vn : ℝ) (wn : ℝ) (qn : ℝ) := by
    have hgD_eq : gD = (b * b1) / (((d : ℝ) - 2) * y0m1N) := by
      dsimp [gD, Del, y0m1N]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hd2_pos, ne_of_gt hy0m1N_pos]
    rw [hgD_eq]
    dsimp only [αLB, cF_of, Del, B3a_num]
    rw [← hd_eq, ← hb_eq, ← hb1_eq, ← hb2_eq, ← hv_eq]
    field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hd2_pos, ne_of_gt hd1_pos, ne_of_gt hy0m1N_pos]
    dsimp only [y0m1N]
    ring
  have hnn : 0 ≤ B3a_num (vn : ℝ) (wn : ℝ) (qn : ℝ) :=
    B3a_num_nonneg vn wn qn (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact nonneg_of_mul_nonneg_left (hid.symm ▸ hnn) hden_pos

private lemma regime_B1_large (d m k : ℕ) (D0 g : ℝ)
    (hd11 : 11 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d) (hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hg4 : g ≤ 4 / (d : ℝ))
    (hD0_lo : (↑(d - k - 1) : ℝ) * (((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))) ≤ D0)
    (hη_pos : 0 < ((d : ℝ) - 1) - (↑(d - k - 1) : ℝ) * ((↑(d - k - 1) : ℝ) - 1) * (((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))) -
      2 * (↑(d - k - 1) : ℝ) * (D0 - (↑(d - k - 1) : ℝ) * (((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1)))))
    (hxk2_pos : 0 < ((d : ℝ) - 1) - ((↑(d - k - 1) : ℝ) - 2) * D0) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let Del : ℝ := ((d : ℝ) - 2) / (b * b1)
    let xkW : ℝ := ((d : ℝ) - 1) - u * (D0 - Del)
    let xk2 : ℝ := ((d : ℝ) - 1) - (u - 2) * D0
    0 ≤ (D0 - u * Del) / xkW + dcF_of b1 u g - (D0 / xk2) * cF_of b1 (u - 1) g := by
  intro b b1 u Del xkW xk2
  set vn : ℕ := d - k - 3; set wn : ℕ := k - m; set qn : ℕ := m - 1
  have hv_eq : u = 2 + (vn : ℝ) := by
    dsimp [u, vn]; have : d - k - 1 = 2 + (d - k - 3) := by omega
    rw [this]; push_cast; ring
  have hb1_eq : b1 = 2 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b1, vn, wn]; have : d - m - 1 = 2 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hb_eq : b = 3 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b, vn, wn]; have : d - m = 3 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hd_eq : (d : ℝ) = 4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) := by
    have hdn : d = 4 + vn + wn + qn := by dsimp [vn, wn, qn]; omega
    exact_mod_cast hdn
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hb1_pos : 0 < b1 := by rw [hb1_eq]; positivity
  have hu_pos : 0 < u := by rw [hv_eq]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by rw [hd_eq]; positivity
  have hD0_nn : 0 ≤ D0 := by
    have : (0 : ℝ) ≤ (d : ℝ) - 2 := by rw [hd_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn, Nat.cast_nonneg (α := ℝ) qn]
    have : 0 ≤ u * Del := mul_nonneg (le_of_lt hu_pos) (div_nonneg this (le_of_lt (mul_pos hb_pos hb1_pos)))
    linarith
  have hmono1 : dcF_of b1 u (4 / (d : ℝ)) ≤ dcF_of b1 u g := dcF_of_anti_g hb1_pos hg4
  have hmono2 : cF_of b1 (u - 1) g ≤ cF_of b1 (u - 1) (4 / (d : ℝ)) :=
    cF_of_mono_g hb1_pos (by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]) hg4
  suffices h4 : 0 ≤ (D0 - u * Del) / xkW + dcF_of b1 u (4 / (d : ℝ)) - (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ)) by
    have hmul : (D0 / xk2) * cF_of b1 (u - 1) g ≤ (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hmono2 (div_nonneg hD0_nn (le_of_lt hxk2_pos))
    linarith
  set Zmax : ℝ := (((d : ℝ) - 1) - u * (u - 1) * Del) / (2 * u)
  set aa : ℝ := (u * Del + Zmax) - D0
  set tt : ℝ := D0 - u * Del
  have htt : 0 ≤ tt := by dsimp [tt]; linarith
  have haa_pos : 0 < aa := by
    dsimp [aa, Zmax]
    have h1 : 2 * u * (u * Del + (((d : ℝ) - 1) - u * (u - 1) * Del) / (2 * u) - D0) =
        ((d : ℝ) - 1) - u * (u - 1) * Del - 2 * u * (D0 - u * Del) := by
      field_simp [ne_of_gt hu_pos]; ring
    nlinarith
  have hat_pos : 0 < aa + tt := by linarith
  have hZmax_pos : 0 < Zmax := by
    have : Zmax = aa + tt := by dsimp [aa, tt]; ring
    linarith
  have hxkW_pos : 0 < xkW := by
    have h1 : xkW = 2 * u * aa + u * tt := by
      dsimp [xkW, aa, tt, Zmax]; field_simp [ne_of_gt hu_pos]; ring
    rw [h1]; positivity
  have hD0_param : D0 = (u * Del * aa + (u * Del + Zmax) * tt) / (aa + tt) := by
    rw [eq_div_iff (ne_of_gt hat_pos)]; dsimp [aa, tt]; ring
  have hxkW_eq : xkW = u * Zmax * (2 * aa + tt) / (aa + tt) := by
    have h1 : xkW = 2 * u * aa + u * tt := by
      dsimp [xkW, aa, tt, Zmax]; field_simp [ne_of_gt hu_pos]; ring
    have h2 : Zmax = aa + tt := by dsimp [aa, tt]; ring
    rw [h1, h2, eq_div_iff (ne_of_gt hat_pos)]; ring
  have hmul_pos : 0 < 100 * (d : ℝ) * b1 ^ 3 * u * (2 * aa + tt) * (2 * u * b * b1 * (aa + tt) * xk2) := by
    positivity
  obtain ⟨hc2, hc1, hc0⟩ := B1_coeffs_nonneg vn wn qn (by dsimp [vn, wn, qn]; omega)
  have hid :
      ((D0 - u * Del) / xkW + dcF_of b1 u (4 / (d : ℝ)) - (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ))) *
        (100 * (d : ℝ) * b1 ^ 3 * u * (2 * aa + tt) * (2 * u * b * b1 * (aa + tt) * xk2)) =
      B1_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa ^ 2 +
      B1_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa * tt +
      B1_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) * tt ^ 2 := by
    have hzt : (D0 - u * Del) / xkW = tt / (u * (2 * aa + tt)) := by
      have h1 : D0 - u * Del = tt := rfl
      rw [h1, hxkW_eq]
      have h2 : Zmax = aa + tt := by dsimp [aa, tt]; ring
      rw [h2]
      field_simp [ne_of_gt hu_pos, ne_of_gt hat_pos, show 2 * aa + tt ≠ 0 by linarith]
    rw [hzt]
    dsimp only [xk2]
    rw [hD0_param]
    dsimp only [Del, Zmax, B1_c2, B1_c1, B1_c0]
    rw [← hd_eq, ← hb_eq, ← hb1_eq, ← hv_eq]
    exact regime_B1_alg (d : ℝ) b b1 u aa tt
      (ne_of_gt hb_pos) (ne_of_gt hb1_pos) (ne_of_gt hu_pos) (ne_of_gt hd_pos)
      (ne_of_gt hat_pos) (by linarith)
      (by rw [← hD0_param]; exact ne_of_gt hxk2_pos)
  have hprod_nn : 0 ≤ ((D0 - u * Del) / xkW + dcF_of b1 u (4 / (d : ℝ)) - (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ))) *
      (100 * (d : ℝ) * b1 ^ 3 * u * (2 * aa + tt) * (2 * u * b * b1 * (aa + tt) * xk2)) := by
    rw [hid]; positivity
  exact nonneg_of_mul_nonneg_left hprod_nn hmul_pos

private lemma regime_B3b_large (d m k : ℕ) (D0 g : ℝ)
    (hd11 : 11 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d) (hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hg4 : g ≤ 4 / (d : ℝ))
    (hD0_lo : ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1)) < D0)
    (hD0_hi : D0 < (↑(d - k - 1) : ℝ) * (((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1)))) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let Del : ℝ := ((d : ℝ) - 2) / (b * b1)
    let DW : ℝ := D0 - Del
    let xkW : ℝ := ((d : ℝ) - 1) - u * DW
    let xk1W : ℝ := ((d : ℝ) - 1) - (u - 1) * DW
    let αLB : ℝ := 1 - 3 * (u - 2) / b ^ 2
    0 ≤ -u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) +
        (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u g := by
  intro b b1 u Del DW xkW xk1W αLB
  set vn : ℕ := d - k - 3; set wn : ℕ := k - m; set qn : ℕ := m - 1
  have hv_eq : u = 2 + (vn : ℝ) := by
    dsimp [u, vn]; have : d - k - 1 = 2 + (d - k - 3) := by omega
    rw [this]; push_cast; ring
  have hb1_eq : b1 = 2 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b1, vn, wn]; have : d - m - 1 = 2 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hb_eq : b = 3 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b, vn, wn]; have : d - m = 3 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hd_eq : (d : ℝ) = 4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) := by
    have hdn : d = 4 + vn + wn + qn := by dsimp [vn, wn, qn]; omega
    exact_mod_cast hdn
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hb1_pos : 0 < b1 := by rw [hb1_eq]; positivity
  have hu_pos : 0 < u := by rw [hv_eq]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by rw [hd_eq]; positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by rw [hd_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn, Nat.cast_nonneg (α := ℝ) qn]
  have hDW_pos : 0 < DW := by dsimp [DW]; linarith
  have hxkW_gt1 : 1 < xkW := by
    have h1 : DW < (u - 1) * Del := by dsimp [DW]; linarith
    have h2 : u * DW < u * (u - 1) * Del := by nlinarith
    have h3 : u * (u - 1) ≤ b1 * (b - 2) := by rw [hv_eq, hb1_eq, hb_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn]
    have h4 : u * (u - 1) * Del < (d : ℝ) - 2 := by
      dsimp [Del]; rw [mul_div_assoc', div_lt_iff₀ (mul_pos hb_pos hb1_pos)]
      have h5 : b1 * (b - 2) < b * b1 := by nlinarith
      nlinarith
    dsimp [xkW]; linarith
  have hxk1W_ge : xkW ≤ xk1W := by dsimp [xkW, xk1W]; linarith
  have hxk1W_gt1 : 1 < xk1W := lt_of_lt_of_le hxkW_gt1 hxk1W_ge
  have hratio_le : xk1W / (xk1W - 1) ≤ xkW / (xkW - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hmono_cFk : cF_of b1 u g ≤ cF_of b1 u (4 / (d : ℝ)) := cF_of_mono_g hb1_pos (by linarith) hg4
  have hsub_le : -u * (u * Del - D0) * xkW / (xkW - 1) ^ 2 ≤ -u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) := by
    have h1 : (u * (u * Del - D0) / (xkW - 1)) * (xk1W / (xk1W - 1)) ≤ (u * (u * Del - D0) / (xkW - 1)) * (xkW / (xkW - 1)) :=
      mul_le_mul_of_nonneg_left hratio_le (div_nonneg (mul_nonneg (le_of_lt hu_pos) (by linarith)) (by linarith))
    have e1 : -u * (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) = -((u * (u * Del - D0) / (xkW - 1)) * (xk1W / (xk1W - 1))) := by
      field_simp [show xkW - 1 ≠ 0 by linarith, show xk1W - 1 ≠ 0 by linarith]
    have e2 : -u * (u * Del - D0) * xkW / (xkW - 1) ^ 2 = -((u * (u * Del - D0) / (xkW - 1)) * (xkW / (xkW - 1))) := by
      field_simp [show xkW - 1 ≠ 0 by linarith]
    linarith
  suffices h4 : 0 ≤ -u * (u * Del - D0) * xkW / (xkW - 1) ^ 2 +
      (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u (4 / (d : ℝ)) by linarith
  set aa : ℝ := u * Del - D0
  set tt : ℝ := D0 - Del
  have haa_pos : 0 < aa := by dsimp [aa]; linarith
  have htt_pos : 0 < tt := by dsimp [tt]; linarith
  have hat_pos : 0 < aa + tt := by linarith
  have hat_eq : aa + tt = (u - 1) * Del := by dsimp [aa, tt]; ring
  have hD0_param : D0 = (aa + u * tt) / (aa + tt) * Del := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hat_pos)]; dsimp [aa, tt]; ring
  have hmul_pos : 0 < 100 * (d : ℝ) * b1 ^ 3 * b ^ 2 * ((d : ℝ) - 2) *
      ((aa + tt) * b * b1 * (xkW - 1) / ((d : ℝ) - 2)) ^ 2 * ((aa + tt) * b * b1 * xkW) := by
    have : 0 < xkW - 1 := by linarith
    have : 0 < xkW := by linarith
    positivity
  obtain ⟨hc3, hc2, hc1, hc0⟩ := B3b_coeffs_nonneg vn wn qn (by dsimp [vn, wn, qn]; omega)
  have hid :
      (-u * (u * Del - D0) * xkW / (xkW - 1) ^ 2 + (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u (4 / (d : ℝ))) *
        (100 * (d : ℝ) * b1 ^ 3 * b ^ 2 * ((d : ℝ) - 2) *
          ((aa + tt) * b * b1 * (xkW - 1) / ((d : ℝ) - 2)) ^ 2 * ((aa + tt) * b * b1 * xkW)) =
      B3b_c3 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa ^ 3 +
      B3b_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa ^ 2 * tt +
      B3b_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa * tt ^ 2 +
      B3b_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) * tt ^ 3 := by
    have hu1_pos : 0 < u - 1 := by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]
    have hDel_pos : 0 < Del := div_pos hd2_pos (mul_pos hb_pos hb1_pos)
    have hea : u * Del - D0 = (u - 1) * aa / (aa + tt) * Del := by
      rw [hat_eq]; dsimp [aa]; field_simp [ne_of_gt hat_pos, ne_of_gt (mul_pos hu1_pos hDel_pos)]
    have hDW_p : DW = (u - 1) * tt / (aa + tt) * Del := by
      dsimp [DW]; rw [hat_eq]; dsimp [tt]; field_simp [ne_of_gt hat_pos, ne_of_gt (mul_pos hu1_pos hDel_pos)]
    dsimp only [αLB, xkW]
    rw [hea, hDW_p]
    dsimp only [Del, B3b_c3, B3b_c2, B3b_c1, B3b_c0]
    rw [← hd_eq, ← hb_eq, ← hb1_eq, ← hv_eq]
    exact regime_B3b_alg (d : ℝ) b b1 u aa tt
      (ne_of_gt hb_pos) (ne_of_gt hb1_pos) (ne_of_gt hd_pos) (ne_of_gt hd2_pos) (ne_of_gt hat_pos)
      (by rw [← hDW_p]; linarith)
      (by rw [← hDW_p]; linarith)
  have hprod_nn : 0 ≤ (-u * (u * Del - D0) * xkW / (xkW - 1) ^ 2 + (1 + u * (u * Del - D0) / xkW) * αLB - cF_of b1 u (4 / (d : ℝ))) *
      (100 * (d : ℝ) * b1 ^ 3 * b ^ 2 * ((d : ℝ) - 2) *
        ((aa + tt) * b * b1 * (xkW - 1) / ((d : ℝ) - 2)) ^ 2 * ((aa + tt) * b * b1 * xkW)) := by
    rw [hid]; positivity
  exact nonneg_of_mul_nonneg_left hprod_nn hmul_pos

private lemma regime_B2b_large (d m k : ℕ) (D0 g : ℝ)
    (hd18 : 18 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d) (hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hg4 : g ≤ 4 / (d : ℝ))
    (hD0_lo : ((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1)) < D0)
    (hD0_hi : D0 < (↑(d - k - 1) : ℝ) * (((d : ℝ) - 2) / (↑(d - m) * ↑(d - m - 1))))
    (hxk2_pos : 0 < ((d : ℝ) - 1) - ((↑(d - k - 1) : ℝ) - 2) * D0) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let u : ℝ := ↑(d - k - 1)
    let Del : ℝ := ((d : ℝ) - 2) / (b * b1)
    let DW : ℝ := D0 - Del
    let xkW : ℝ := ((d : ℝ) - 1) - u * DW
    let xk1W : ℝ := ((d : ℝ) - 1) - (u - 1) * DW
    let xk2 : ℝ := ((d : ℝ) - 1) - (u - 2) * D0
    0 ≤ dcF_of b1 u g - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) g := by
  intro b b1 u Del DW xkW xk1W xk2
  set vn : ℕ := d - k - 3; set wn : ℕ := k - m; set qn : ℕ := m - 1
  have hv_eq : u = 2 + (vn : ℝ) := by
    dsimp [u, vn]; have : d - k - 1 = 2 + (d - k - 3) := by omega
    rw [this]; push_cast; ring
  have hb1_eq : b1 = 2 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b1, vn, wn]; have : d - m - 1 = 2 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hb_eq : b = 3 + (vn : ℝ) + (wn : ℝ) := by
    dsimp [b, vn, wn]; have : d - m = 3 + (d - k - 3) + (k - m) := by omega
    rw [this]; push_cast; ring
  have hd_eq : (d : ℝ) = 4 + (vn : ℝ) + (wn : ℝ) + (qn : ℝ) := by
    have hdn : d = 4 + vn + wn + qn := by dsimp [vn, wn, qn]; omega
    exact_mod_cast hdn
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hb1_pos : 0 < b1 := by rw [hb1_eq]; positivity
  have hu_pos : 0 < u := by rw [hv_eq]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by rw [hd_eq]; positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by rw [hd_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn, Nat.cast_nonneg (α := ℝ) qn]
  have hD0_pos : 0 < D0 := lt_trans (div_pos hd2_pos (mul_pos hb_pos hb1_pos)) hD0_lo
  have hDW_pos : 0 < DW := by dsimp [DW]; linarith
  have hxkW_gt1 : 1 < xkW := by
    have h1 : DW < (u - 1) * Del := by dsimp [DW]; linarith
    have h2 : u * DW < u * (u - 1) * Del := by nlinarith
    have h3 : u * (u - 1) ≤ b1 * (b - 2) := by rw [hv_eq, hb1_eq, hb_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) vn, Nat.cast_nonneg (α := ℝ) wn]
    have h4 : u * (u - 1) * Del < (d : ℝ) - 2 := by
      dsimp [Del]; rw [mul_div_assoc', div_lt_iff₀ (mul_pos hb_pos hb1_pos)]
      have h5 : b1 * (b - 2) < b * b1 := by nlinarith
      nlinarith
    dsimp [xkW]; linarith
  have hxk1W_gt1 : 1 < xk1W := by dsimp [xkW, xk1W] at *; linarith
  have hmono1 : dcF_of b1 u (4 / (d : ℝ)) ≤ dcF_of b1 u g := dcF_of_anti_g hb1_pos hg4
  have hmono2 : cF_of b1 (u - 1) g ≤ cF_of b1 (u - 1) (4 / (d : ℝ)) :=
    cF_of_mono_g hb1_pos (by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]) hg4
  suffices h4 : 0 ≤ dcF_of b1 u (4 / (d : ℝ)) - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ)) by
    have hmul : (D0 / xk2) * cF_of b1 (u - 1) g ≤ (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hmono2 (div_nonneg (le_of_lt hD0_pos) (le_of_lt hxk2_pos))
    linarith
  set aa : ℝ := u * Del - D0
  set tt : ℝ := D0 - Del
  have haa_pos : 0 < aa := by dsimp [aa]; linarith
  have htt_pos : 0 < tt := by dsimp [tt]; linarith
  have hat_pos : 0 < aa + tt := by linarith
  have hat_eq : aa + tt = (u - 1) * Del := by dsimp [aa, tt]; ring
  have hD0_param : D0 = (aa + u * tt) / (aa + tt) * Del := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hat_pos)]; dsimp [aa, tt]; ring
  have hmul_pos : 0 < 100 * (d : ℝ) * b1 ^ 3 * ((d : ℝ) - 2) *
      ((aa + tt) * b * b1 * (xkW - 1) / ((d : ℝ) - 2)) *
      ((aa + tt) * b * b1 * (xk1W - 1) / ((d : ℝ) - 2)) *
      ((aa + tt) * b * b1 * xk2) := by
    have : 0 < xkW - 1 := by linarith
    have : 0 < xk1W - 1 := by linarith
    positivity
  obtain ⟨hc3, hc2, hc1, hc0⟩ := B2b_coeffs_nonneg vn wn qn (by dsimp [vn, wn, qn]; omega)
  have hid :
      (dcF_of b1 u (4 / (d : ℝ)) - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ))) *
        (100 * (d : ℝ) * b1 ^ 3 * ((d : ℝ) - 2) *
          ((aa + tt) * b * b1 * (xkW - 1) / ((d : ℝ) - 2)) *
          ((aa + tt) * b * b1 * (xk1W - 1) / ((d : ℝ) - 2)) *
          ((aa + tt) * b * b1 * xk2)) =
      B2b_c3 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa ^ 3 +
      B2b_c2 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa ^ 2 * tt +
      B2b_c1 (vn : ℝ) (wn : ℝ) (qn : ℝ) * aa * tt ^ 2 +
      B2b_c0 (vn : ℝ) (wn : ℝ) (qn : ℝ) * tt ^ 3 := by
    have hu1_pos : 0 < u - 1 := by rw [hv_eq]; linarith [Nat.cast_nonneg (α := ℝ) vn]
    have hDel_pos : 0 < Del := div_pos hd2_pos (mul_pos hb_pos hb1_pos)
    have hea : u * Del - D0 = (u - 1) * aa / (aa + tt) * Del := by
      rw [hat_eq]; dsimp [aa]; field_simp [ne_of_gt hat_pos, ne_of_gt (mul_pos hu1_pos hDel_pos)]
    have hDW_p : DW = (u - 1) * tt / (aa + tt) * Del := by
      dsimp [DW]; rw [hat_eq]; dsimp [tt]; field_simp [ne_of_gt hat_pos, ne_of_gt (mul_pos hu1_pos hDel_pos)]
    dsimp only [xkW, xk1W, xk2]
    rw [hea, hDW_p, hD0_param]
    dsimp only [Del, B2b_c3, B2b_c2, B2b_c1, B2b_c0]
    rw [← hd_eq, ← hb_eq, ← hb1_eq, ← hv_eq]
    exact regime_B2b_alg (d : ℝ) b b1 u aa tt
      (ne_of_gt hb_pos) (ne_of_gt hb1_pos) (ne_of_gt hd_pos) (ne_of_gt hd2_pos) (ne_of_gt hat_pos)
      (by rw [← hDW_p]; linarith)
      (by rw [← hDW_p]; linarith)
      (by rw [← hD0_param]; exact ne_of_gt hxk2_pos)
  have hprod_nn : 0 ≤ (dcF_of b1 u (4 / (d : ℝ)) - (u * Del - D0) * xk1W / ((xkW - 1) * (xk1W - 1)) - (D0 / xk2) * cF_of b1 (u - 1) (4 / (d : ℝ))) *
      (100 * (d : ℝ) * b1 ^ 3 * ((d : ℝ) - 2) *
        ((aa + tt) * b * b1 * (xkW - 1) / ((d : ℝ) - 2)) *
        ((aa + tt) * b * b1 * (xk1W - 1) / ((d : ℝ) - 2)) *
        ((aa + tt) * b * b1 * xk2)) := by
    rw [hid]; positivity
  exact nonneg_of_mul_nonneg_left hprod_nn hmul_pos

end OMA.MO264127R1H2R1H2

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1.H2 := by
  intro d m r1 r0 e k hd hm hmd hr1 hr0 he hr1e hgap hmk hkd
  intro b b1 b2 θ0 θW xV μR B1 gam cF M η αLB xkW xk1W xk2 lam Zub hgam_ub hM_pos hη_pos hnot_skip
  obtain ⟨hb_eq, hb1_eq, hb2_eq, hb_pos, hb1_pos, hb2_pos, hD0_eq, _, _, hD0_nn, hxV_gt1⟩ :=
    OMA.MO264127R1H2R1H2.basic_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap
  set D0 : ℝ := 1 - θ0 with hD0_def
  set u : ℝ := ↑(d - k - 1) with hu_def
  set Del : ℝ := ((d : ℝ) - 2) / (b * b1) with hDel_def
  have hu_ge2 : (2 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (by omega : 2 ≤ d - k - 1)
  have hu_pos : 0 < u := by linarith
  have hdk_eq : (↑(d - k) : ℝ) = u + 1 := by
    dsimp [u]; have : d - k = (d - k - 1) + 1 := by omega
    rw [this]; push_cast; ring
  have hdk1_eq : (↑(d - (k + 1)) : ℝ) = u := by
    dsimp [u]; rfl
  have hdk2_eq : (↑(d - (k + 2)) : ℝ) = u - 1 := by
    dsimp [u]; have : d - (k + 2) = (d - k - 1) - 1 := by omega
    rw [this, Nat.cast_sub (by omega : 1 ≤ d - k - 1)]; simp
  have hdk3_eq : (↑(d - k - 3) : ℝ) = u - 2 := by
    dsimp [u]; have : d - k - 3 = (d - k - 1) - 2 := by omega
    rw [this, Nat.cast_sub (by omega : 2 ≤ d - k - 1)]; simp
  have hdk1m1_eq : (↑(d - (k + 1) - 1) : ℝ) = u - 1 := by
    dsimp [u]; have : d - (k + 1) - 1 = (d - k - 1) - 1 := by omega
    rw [this, Nat.cast_sub (by omega : 1 ≤ d - k - 1)]; simp
  have hxV_lin : ∀ j θ, xV j θ = ((d : ℝ) - 1) - ((d : ℝ) - 1 - (j : ℝ)) * (1 - θ) := by
    intro j θ; dsimp only [xV]; ring
  have hdkj0 : (d : ℝ) - 1 - (k : ℝ) = u := by
    dsimp [u]; rw [Nat.cast_sub (by omega : 1 ≤ d - k), Nat.cast_sub (by omega : k ≤ d)]; push_cast; ring
  have hdkj1 : (d : ℝ) - 1 - ((k + 1 : ℕ) : ℝ) = u - 1 := by push_cast; linarith
  have hdkj2 : (d : ℝ) - 1 - ((k + 2 : ℕ) : ℝ) = u - 2 := by push_cast; linarith
  have hxk1_eq : xV (k + 1) θ0 = ((d : ℝ) - 1) - (u - 1) * D0 := by
    rw [hxV_lin, hdkj1, ← hD0_def]
  have hxk2_eq : xk2 = ((d : ℝ) - 1) - (u - 2) * D0 := by
    dsimp only [xk2]; rw [hxV_lin, hdkj2, ← hD0_def]
  have hxk2_gt1 : 1 < xk2 := hxV_gt1 (k + 2) (by omega)
  have hxk2_pos : 0 < xk2 := by linarith
  have hgam4 : gam ≤ 4 / (d : ℝ) := OMA.MO264127R1H2R1H2.gam_le_four_div_d hd hmd hr1 hgam_ub
  have hgam_y0 : gam ≤ 1 / (((d : ℝ) - 2) - b2 * D0) := by
    have hy0_gt1 := hxV_gt1 (m + 1) le_rfl
    have h1 := OMA.MO264127R1H2R1H2.gam_le_inv_y0_sub_one d m r1 θ0 hmd hr1 hD0_nn hy0_gt1
    dsimp only at h1
    have hy0_eq : ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) - 1 = ((d : ℝ) - 2) - b2 * D0 := by
      have hsub : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = b2 := by
        push_cast; linarith [hb_eq, hb2_eq]
      rw [hsub]; dsimp only [D0]; linarith [hb_eq, hb2_eq]
    rw [hy0_eq] at h1; exact h1
  have hcFk_eq : cF k = OMA.MO264127R1H2R1H2.cF_of b1 u gam := by
    dsimp only [cF, OMA.MO264127R1H2R1H2.cF_of, u]
  have hcFk1_eq : cF (k + 1) = OMA.MO264127R1H2R1H2.cF_of b1 (u - 1) gam := by
    dsimp only [cF, OMA.MO264127R1H2R1H2.cF_of]; rw [hdk1m1_eq]
  have hM_div_sub : M / xk2 - cF k = u * (OMA.MO264127R1H2R1H2.dcF_of b1 u gam - (D0 / xk2) * OMA.MO264127R1H2R1H2.cF_of b1 (u - 1) gam) := by
    have hM_eq : M = u * xV (k + 1) θ0 * OMA.MO264127R1H2R1H2.cF_of b1 (u - 1) gam -
        OMA.MO264127R1H2R1H2.cF_of b1 u gam * ((u - 1) * xk2) := by
      dsimp only [M, μR, xk2]; rw [hdk1_eq, hdk2_eq, hcFk_eq, hcFk1_eq]
    rw [hM_eq, hcFk_eq, ← OMA.MO264127R1H2R1H2.cF_sub_eq_dcF b1 u gam (ne_of_gt hb1_pos)]
    have hx1_sub : xV (k + 1) θ0 = xk2 - D0 := by rw [hxk1_eq, hxk2_eq]; ring
    rw [hx1_sub]
    field_simp [ne_of_gt hxk2_pos]
    ring
  have hη_eq : η = (u + 1) * xkW - u * xV (k + 1) θ0 := by
    dsimp only [η, μR, xkW]; rw [hdk_eq, hdk1_eq]
  have haLB_eq : αLB = 1 - 3 * (u - 2) / b ^ 2 := by
    dsimp only [αLB]; rw [hdk3_eq]
  have hθW_eq : θW = min 1 (θ0 + Del) := by
    dsimp only [θW, Del]
    rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  have h1mθW : 1 - θW = max 0 (D0 - Del) := by
    rw [hθW_eq, hD0_def]
    by_cases h : D0 ≤ Del
    · rw [min_eq_left (by dsimp [D0] at h; linarith), max_eq_left (by dsimp [D0] at *; linarith)]; ring
    · rw [min_eq_right (by dsimp [D0] at h; linarith), max_eq_right (by dsimp [D0] at *; linarith)]; ring
  have hxkW_eq : xkW = ((d : ℝ) - 1) - u * max 0 (D0 - Del) := by
    dsimp only [xkW]; rw [hxV_lin, hdkj0, h1mθW]
  have hxk1W_eq : xk1W = ((d : ℝ) - 1) - (u - 1) * max 0 (D0 - Del) := by
    dsimp only [xk1W]; rw [hxV_lin, hdkj1, h1mθW]
  -- Split into η ≤ xkW (Regime B1) vs xkW < η (Regimes B2 & B3)
  by_cases hη_le : η ≤ xkW
  · -- Regime B1: η ≤ xkW
    have hlam_lt : M / xk2 < (η / xkW) * αLB := by
      by_contra hge
      push Not at hge
      exact hnot_skip ⟨hη_le, Or.inl hge⟩
    have hlam_eq : lam = M / xk2 := min_eq_right (le_of_lt hlam_lt)
    have hZub_eq : Zub = 1 := if_pos hη_le
    rw [hlam_eq, hZub_eq, mul_one]
    have hxkW_pos : 0 < xkW := by linarith
    have h1mη : 1 - η / xkW = u * (xV (k + 1) θ0 - xkW) / xkW := by
      rw [hη_eq]; field_simp [ne_of_gt hxkW_pos]; ring
    have hgoal_eq : 1 - η / xkW + M / xk2 - cF k =
        u * ((xV (k + 1) θ0 - xkW) / xkW + OMA.MO264127R1H2R1H2.dcF_of b1 u gam -
          (D0 / xk2) * OMA.MO264127R1H2R1H2.cF_of b1 (u - 1) gam) := by
      have : 1 - η / xkW + M / xk2 - cF k = (1 - η / xkW) + (M / xk2 - cF k) := by ring
      rw [this, h1mη, hM_div_sub]; ring
    rw [hgoal_eq]
    apply mul_nonneg (le_of_lt hu_pos)
    by_cases hD0_zero : D0 = 0
    · have hmax0 : max 0 (D0 - Del) = 0 := by
        rw [hD0_zero]; apply max_eq_left
        have hd8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
        have hDel_nn : 0 ≤ Del := div_nonneg this (le_of_lt (mul_pos hb_pos hb1_pos))
        linarith
      rw [hxk1_eq, hxkW_eq, hmax0, hD0_zero]
      simp only [mul_zero, sub_zero, sub_self, zero_div, zero_add, zero_mul]
      have hd8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hgam_lt9 : gam ≤ 9 / 10 := by
        have h42 : 4 / (d : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (lt_of_lt_of_le (by norm_num) hd8) (by norm_num)]; linarith
        exact le_trans hgam4 (le_trans h42 (by norm_num))
      have h9g : 0 ≤ 9 / 10 - gam := sub_nonneg.mpr hgam_lt9
      have hq : 0 ≤ 3 * u ^ 2 - 3 * u + 1 := by
        have : 3 * u ^ 2 - 3 * u + 1 = 3 * (u - 1 / 2) ^ 2 + 1 / 4 := by ring
        rw [this]; positivity
      dsimp only [OMA.MO264127R1H2R1H2.dcF_of]
      exact mul_nonneg h9g (add_nonneg (div_nonneg (by norm_num) (le_of_lt hb1_pos))
        (div_nonneg (mul_nonneg (by norm_num) hq) (pow_nonneg (le_of_lt hb1_pos) 3)))
    · have hD0_pos : 0 < D0 := lt_of_le_of_ne hD0_nn (Ne.symm hD0_zero)
      have hD0_gt_Del : Del < D0 := by
        by_contra hle; push Not at hle
        have hmax0 : max 0 (D0 - Del) = 0 := max_eq_left (sub_nonpos.mpr hle)
        have h1 : xkW = (d : ℝ) - 1 := by rw [hxkW_eq, hmax0, mul_zero, sub_zero]
        have h2 : η - xkW = u * (u - 1) * D0 := by rw [hη_eq, h1, hxk1_eq]; ring
        have h3 : 0 < u * (u - 1) * D0 :=
          mul_pos (mul_pos hu_pos (sub_pos.mpr (lt_of_lt_of_le one_lt_two hu_ge2))) hD0_pos
        exact not_lt_of_ge hη_le (sub_pos.mp (h2 ▸ h3))
      have hmax_pos : max 0 (D0 - Del) = D0 - Del := max_eq_right (sub_nonneg.mpr (le_of_lt hD0_gt_Del))
      have hxkW_lin : xkW = ((d : ℝ) - 1) - u * (D0 - Del) := by rw [hxkW_eq, hmax_pos]
      have hdiff_eq : xV (k + 1) θ0 - xkW = D0 - u * Del := by rw [hxk1_eq, hxkW_lin]; ring
      rw [hdiff_eq]
      have hD0_ge_uDel : u * Del ≤ D0 := by
        have h1 : η - xkW = -u * (D0 - u * Del) := by rw [hη_eq, hxkW_lin, hxk1_eq]; ring
        have h2 : 0 ≤ u * (D0 - u * Del) := by linarith only [hη_le, h1]
        have h3 : 0 ≤ D0 - u * Del := nonneg_of_mul_nonneg_right h2 hu_pos
        linarith only [h3]
      have hη_form : ((d : ℝ) - 1) - u * (u - 1) * Del - 2 * u * (D0 - u * Del) = η := by
        rw [hη_eq, hxkW_lin, hxk1_eq]; ring
      have hη_pos' : 0 < ((d : ℝ) - 1) - u * (u - 1) * Del - 2 * u * (D0 - u * Del) := by
        rw [hη_form]; exact hη_pos
      rw [hxkW_lin, hxk2_eq]
      by_cases hd11 : 11 ≤ d
      · exact OMA.MO264127R1H2R1H2.regime_B1_large d m k D0 gam hd11 hm hmd hmk hkd hgam4 hD0_ge_uDel hη_pos' (hxk2_eq ▸ hxk2_pos)
      · -- Small d in {8, 9, 10}: 3-piece integer interval check!
        have hd_lt11 : d < 11 := by omega
        have hchk_all := OMA.MO264127R1H2R1H2.allBelow_spec OMA.MO264127R1H2R1H2.checkB1Small_decide (d - 8) (by omega)
        dsimp only at hchk_all
        rw [show d - 8 + 8 = d by omega] at hchk_all
        have hchk_m := OMA.MO264127R1H2R1H2.allBelow_spec hchk_all (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at hchk_m
        have hchk_k := OMA.MO264127R1H2R1H2.allBelow_spec hchk_m (k - m) (by omega)
        rw [show k - m + m = k by omega] at hchk_k
        simp only [Bool.and_eq_true] at hchk_k
        obtain ⟨⟨hchk1, hchk2⟩, hchk3⟩ := hchk_k
        set uN : ℕ := d - k - 1
        set bN : ℕ := d - m
        set b1N : ℕ := bN - 1
        set DEN : ℕ := 8 * uN * bN * b1N
        set DelN : ℕ := 8 * uN * (d - 2)
        set DloN : ℕ := uN * DelN
        set ZqN : ℕ := (d - 1) * bN * b1N - uN * (uN - 1) * (d - 2)
        set D1N : ℕ := DloN + ZqN
        set D2N : ℕ := DloN + 2 * ZqN
        set DhiN : ℕ := DloN + 4 * ZqN
        have hZq_lt : (d - k - 1) * (d - k - 1 - 1) * (d - 2) < (d - 1) * (d - m) * (d - m - 1) := by
          have h1 : (d - k - 1) * (d - k - 1 - 1) ≤ (d - m - 1) * (d - m - 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (d - m - 1) * (d - m - 2) < (d - m) * (d - m - 1) := by
            rw [Nat.mul_comm (d - m) (d - m - 1)]
            exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h3 : (d - k - 1) * (d - k - 1 - 1) < (d - m) * (d - m - 1) := lt_of_le_of_lt h1 h2
          calc (d - k - 1) * (d - k - 1 - 1) * (d - 2)
              < (d - m) * (d - m - 1) * (d - 2) := Nat.mul_lt_mul_of_pos_right h3 (by omega)
            _ ≤ (d - m) * (d - m - 1) * (d - 1) := Nat.mul_le_mul_left _ (by omega)
            _ = (d - 1) * (d - m) * (d - m - 1) := by ring
        have hZq_pos : 0 < ZqN := Nat.sub_pos_of_lt hZq_lt
        have hDEN_pos_nat : 0 < DEN :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
        have hDEN_pos : (0 : ℝ) < (DEN : ℝ) := by exact_mod_cast hDEN_pos_nat
        have hb_ne : b ≠ 0 := ne_of_gt hb_pos
        have hb1_ne : b1 ≠ 0 := ne_of_gt hb1_pos
        have hDEN_r : (DEN : ℝ) = 8 * u * b * b1 := by dsimp [DEN, uN, bN, b1N, u, b, b1]; push_cast; ring
        have hDlo_eq : (DloN : ℝ) / (DEN : ℝ) = u * Del := by
          have hnum : (DloN : ℝ) = u * (8 * u * ((d : ℝ) - 2)) := by
            dsimp [DloN, DelN, uN, u]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
          rw [hnum, hDEN_r]; dsimp only [Del]
          field_simp [hb_ne, hb1_ne, ne_of_gt hu_pos]
          all_goals ring
        have hDhi_gt : D0 < (DhiN : ℝ) / (DEN : ℝ) := by
          have hZq_cast : (ZqN : ℝ) = ((d : ℝ) - 1) * b * b1 - u * (u - 1) * ((d : ℝ) - 2) := by
            dsimp [ZqN, uN, bN, b1N, u, b, b1]
            rw [Nat.cast_sub (le_of_lt hZq_lt)]; push_cast
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 1 ≤ d - k - 1), Nat.cast_sub (by omega : 2 ≤ d)]
            push_cast; ring
          have hDhi_eq : (DhiN : ℝ) / (DEN : ℝ) = u * Del + (((d : ℝ) - 1) - u * (u - 1) * Del) / (2 * u) := by
            dsimp [DhiN]; push_cast; rw [hZq_cast, add_div, hDlo_eq, hDEN_r]
            dsimp only [Del]
            field_simp [hb_ne, hb1_ne, ne_of_gt hu_pos]
            all_goals ring
          rw [hDhi_eq]
          have hsub : 2 * u * (D0 - u * Del) < ((d : ℝ) - 1) - u * (u - 1) * Del := by linarith only [hη_pos']
          have hdiv : D0 - u * Del < (((d : ℝ) - 1) - u * (u - 1) * Del) / (2 * u) := by
            rw [lt_div_iff₀ (by linarith only [hu_pos])]; linarith only [hsub]
          linarith only [hdiv]
        have hgam_cap : gam ≤ (OMA.MO264127R1H2R1H2.b1SmallCap d m k : ℝ) / 10000 :=
          OMA.MO264127R1H2R1H2.gam_le_b1SmallCap d m r1 r0 e k hd hm hmd hr1 hr0 he hr1e hgap hmk hkd hgam4 hD0_ge_uDel
        have hmk_g : ∀ (DaN DbN : ℕ), (DaN : ℝ) / (DEN : ℝ) ≤ D0 → D0 ≤ (DbN : ℝ) / (DEN : ℝ) →
            gam ≤ (OMA.MO264127R1H2R1H2.b1Gn d m k DaN DbN : ℝ) / 10000 := by
          intro DaN DbN hlo hhi
          unfold OMA.MO264127R1H2R1H2.b1Gn
          dsimp only
          split_ifs with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hceil := OMA.MO264127R1H2R1H2.gam_le_gamCeilInt d m r1 DaN DEN DbN DEN θ0 hd hmd hr1
              hDEN_pos_nat hDEN_pos_nat hcond.1 hcond.2 hlo hhi
            dsimp only at hceil
            rw [Nat.cast_min, le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
            exact le_min ((le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hgam_cap)
              ((le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hceil)
          · exact hgam_cap
        by_cases h1 : D0 ≤ (D1N : ℝ) / (DEN : ℝ)
        · exact OMA.MO264127R1H2R1H2.b1_of_interval d m k DloN D1N D0 gam hd hm hmd hmk hkd
            (by dsimp [D1N]; omega) hchk1 (hDlo_eq.symm ▸ hD0_ge_uDel) h1
            (hmk_g DloN D1N (hDlo_eq.symm ▸ hD0_ge_uDel) h1) (hxkW_lin ▸ hxkW_pos) (hxk2_eq ▸ hxk2_pos)
        · by_cases h2 : D0 ≤ (D2N : ℝ) / (DEN : ℝ)
          · exact OMA.MO264127R1H2R1H2.b1_of_interval d m k D1N D2N D0 gam hd hm hmd hmk hkd
              (by dsimp [D1N, D2N]; omega) hchk2 (le_of_not_ge h1) h2
              (hmk_g D1N D2N (le_of_not_ge h1) h2) (hxkW_lin ▸ hxkW_pos) (hxk2_eq ▸ hxk2_pos)
          · exact OMA.MO264127R1H2R1H2.b1_of_interval d m k D2N DhiN D0 gam hd hm hmd hmk hkd
              (by dsimp [D2N, DhiN]; omega) hchk3 (le_of_not_ge h2) (le_of_lt hDhi_gt)
              (hmk_g D2N DhiN (le_of_not_ge h2) (le_of_lt hDhi_gt)) (hxkW_lin ▸ hxkW_pos) (hxk2_eq ▸ hxk2_pos)
  · -- Regimes B2 and B3: xkW < η
    have hη_gt : xkW < η := lt_of_not_ge hη_le
    have hZub_eq : Zub = (xkW / (xkW - 1)) * (xk1W / (xk1W - 1)) := if_neg hη_le
    rw [hZub_eq]
    have hxkW_gt1 : 1 < xkW := by
      by_cases hle : D0 ≤ Del
      · have hmax0 : max 0 (D0 - Del) = 0 := max_eq_left (sub_nonpos.mpr hle)
        rw [hxkW_eq, hmax0, mul_zero, sub_zero]
        have hd8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith only [hd8]
      · push Not at hle
        have hmax_pos : max 0 (D0 - Del) = D0 - Del := max_eq_right (sub_nonneg.mpr (le_of_lt hle))
        have hxkW_lin : xkW = ((d : ℝ) - 1) - u * (D0 - Del) := by rw [hxkW_eq, hmax_pos]
        have hD0_lt_uDel : D0 < u * Del := by
          have h1 : η - xkW = u * (u * Del - D0) := by rw [hη_eq, hxkW_lin, hxk1_eq]; ring
          have h2 : 0 < u * (u * Del - D0) := by linarith only [hη_gt, h1]
          have h3 : 0 < u * Del - D0 := pos_of_mul_pos_right h2 (le_of_lt hu_pos)
          linarith only [h3]
        have h1 : u * (D0 - Del) < u * (u - 1) * Del := by nlinarith only [hu_pos, hD0_lt_uDel]
        have h2 : u * (u - 1) ≤ b1 * (b - 2) := by
          have hu_le : u ≤ b1 := by dsimp [u, b1]; exact_mod_cast (by omega : d - k - 1 ≤ d - m - 1)
          have hb1b : b1 = b - 1 := hb1_eq
          rw [show b - 2 = b1 - 1 by linarith only [hb1b]]
          exact mul_le_mul hu_le (by linarith only [hu_le]) (by linarith only [hu_ge2]) (le_of_lt hb1_pos)
        have h3 : u * (u - 1) * Del < (d : ℝ) - 2 := by
          dsimp [Del]; rw [mul_div_assoc', div_lt_iff₀ (mul_pos hb_pos hb1_pos)]
          have hd8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith only [hd8]
          nlinarith only [h2, hd2_pos, hb1_pos]
        linarith only [hxkW_lin, h1, h3]
    have hxk1W_gt1 : 1 < xk1W := by
      have hleW : xkW ≤ xk1W := by
        rw [hxkW_eq, hxk1W_eq]
        have hmn : 0 ≤ max 0 (D0 - Del) := le_max_left _ _
        linarith only [hmn]
      exact lt_of_lt_of_le hxkW_gt1 hleW
    have hxkW_pos : 0 < xkW := lt_trans zero_lt_one hxkW_gt1
    have h1mη_Zub : (1 - η / xkW) * ((xkW / (xkW - 1)) * (xk1W / (xk1W - 1))) =
        -u * (xkW - xV (k + 1) θ0) * xk1W / ((xkW - 1) * (xk1W - 1)) := by
      rw [hη_eq]
      field_simp [ne_of_gt hxkW_pos, ne_of_gt (sub_pos.mpr hxkW_gt1), ne_of_gt (sub_pos.mpr hxk1W_gt1)]
      ring
    by_cases hlam_case : M / xk2 ≤ (η / xkW) * αLB
    · -- Regime B2: lam = M / xk2
      have hlam_eq : lam = M / xk2 := min_eq_right hlam_case
      rw [hlam_eq]
      have hgoal_eq :
          (1 - η / xkW) * ((xkW / (xkW - 1)) * (xk1W / (xk1W - 1))) + M / xk2 - cF k =
          u * (OMA.MO264127R1H2R1H2.dcF_of b1 u gam -
            (xkW - xV (k + 1) θ0) * xk1W / ((xkW - 1) * (xk1W - 1)) -
            (D0 / xk2) * OMA.MO264127R1H2R1H2.cF_of b1 (u - 1) gam) := by
        have h1 : (1 - η / xkW) * ((xkW / (xkW - 1)) * (xk1W / (xk1W - 1))) + M / xk2 - cF k =
            (1 - η / xkW) * ((xkW / (xkW - 1)) * (xk1W / (xk1W - 1))) + (M / xk2 - cF k) := by ring
        rw [h1, h1mη_Zub, hM_div_sub]; ring
      rw [hgoal_eq]
      apply mul_nonneg (le_of_lt hu_pos)
      by_cases hD0_le : D0 ≤ Del
      · -- Regime B2a: D0 ≤ Del
        have hmax0 : max 0 (D0 - Del) = 0 := max_eq_left (sub_nonpos.mpr hD0_le)
        have hxkW_d1 : xkW = (d : ℝ) - 1 := by rw [hxkW_eq, hmax0, mul_zero, sub_zero]
        have hxk1W_d1 : xk1W = (d : ℝ) - 1 := by rw [hxk1W_eq, hmax0, mul_zero, sub_zero]
        have hterm_eq : (xkW - xV (k + 1) θ0) * xk1W / ((xkW - 1) * (xk1W - 1)) =
            (u - 1) * D0 * ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2 := by
          rw [hxkW_d1, hxk1W_d1, hxk1_eq]; ring
        rw [hterm_eq, hxk2_eq]
        exact OMA.MO264127R1H2R1H2.regime_B2a d m k D0 gam hd hm hmd hmk hkd hD0_nn hD0_le hgam_y0
      · -- Regime B2b: Del < D0 < u * Del
        push Not at hD0_le
        have hmax_pos : max 0 (D0 - Del) = D0 - Del := max_eq_right (sub_nonneg.mpr (le_of_lt hD0_le))
        have hxkW_lin : xkW = ((d : ℝ) - 1) - u * (D0 - Del) := by rw [hxkW_eq, hmax_pos]
        have hxk1W_lin : xk1W = ((d : ℝ) - 1) - (u - 1) * (D0 - Del) := by rw [hxk1W_eq, hmax_pos]
        have hdiff_eq : xkW - xV (k + 1) θ0 = u * Del - D0 := by rw [hxkW_lin, hxk1_eq]; ring
        have hD0_lt_uDel : D0 < u * Del := by
          have h1 : η - xkW = u * (u * Del - D0) := by rw [hη_eq, hxkW_lin, hxk1_eq]; ring
          have h2 : 0 < u * (u * Del - D0) := by linarith only [hη_gt, h1]
          have h3 : 0 < u * Del - D0 := pos_of_mul_pos_right h2 (le_of_lt hu_pos)
          linarith only [h3]
        rw [hdiff_eq, hxkW_lin, hxk1W_lin, hxk2_eq]
        by_cases hd18 : 18 ≤ d
        · exact OMA.MO264127R1H2R1H2.regime_B2b_large d m k D0 gam hd18 hm hmd hmk hkd hgam4 hD0_le hD0_lt_uDel (hxk2_eq ▸ hxk2_pos)
        · -- Small d in 8..17: midpoint split + decide!
          have hchk_all := OMA.MO264127R1H2R1H2.allBelow_spec OMA.MO264127R1H2R1H2.checkB2bSmall_decide (d - 8) (by omega)
          dsimp only at hchk_all; rw [show d - 8 + 8 = d by omega] at hchk_all
          have hchk_m := OMA.MO264127R1H2R1H2.allBelow_spec hchk_all (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at hchk_m
          have hchk_k := OMA.MO264127R1H2R1H2.allBelow_spec hchk_m (k - m) (by omega)
          rw [show k - m + m = k by omega] at hchk_k
          simp only [Bool.and_eq_true] at hchk_k
          obtain ⟨hchkL, hchkR⟩ := hchk_k
          set DEN : ℕ := 2 * (d - m) * (d - m - 1)
          set DelN : ℕ := 2 * (d - 2)
          set DmidN : ℕ := (1 + (d - k - 1)) * (d - 2)
          set DtopN : ℕ := 2 * (d - k - 1) * (d - 2)
          have hDEN_pos_nat : 0 < DEN := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
          have hDEN_pos : (0 : ℝ) < (DEN : ℝ) := by exact_mod_cast hDEN_pos_nat
          have hDel_eq : (DelN : ℝ) / (DEN : ℝ) = Del := by
            dsimp [DelN, DEN, Del, b, b1]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast
            field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
          have hDtop_eq : (DtopN : ℝ) / (DEN : ℝ) = u * Del := by
            dsimp [DtopN, DEN, u, Del, b, b1]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast
            field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
          have h4d_ceil : gam ≤ (((40000 + d - 1) / d : ℕ) : ℝ) / 10000 := by
            have hceil := OMA.MO264127R1H2R1H2.nat_div_ceil_le_real 40000 d (by omega)
            have h4d : 4 / (d : ℝ) ≤ (((40000 + d - 1) / d : ℕ) : ℝ) / 10000 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
              have : 4 / (d : ℝ) * 10000 = (40000 : ℝ) / (d : ℝ) := by ring
              rw [this]; exact hceil
            exact le_trans hgam4 h4d
          have hmk_g : ∀ DaN DbN, OMA.MO264127R1H2R1H2.checkB2bInterval d m k DaN DbN = true →
              (DaN : ℝ) / (DEN : ℝ) ≤ D0 → D0 ≤ (DbN : ℝ) / (DEN : ℝ) →
              gam ≤ ((min (OMA.MO264127R1H2R1H2.gamCeilInt d m DaN DEN DbN DEN) ((40000 + d - 1) / d) : ℕ) : ℝ) / 10000 := by
            intro DaN DbN hchk hlo hhi
            have hcond : (d - m - 2) * DaN < (d - 1) * DEN ∧ (d - m - 2) * DbN < (d - 2) * DEN := by
              unfold OMA.MO264127R1H2R1H2.checkB2bInterval at hchk; dsimp only at hchk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
              exact hchk.1.1.1.1.1
            have hceil := OMA.MO264127R1H2R1H2.gam_le_gamCeilInt d m r1 DaN DEN DbN DEN θ0 hd hmd hr1
              hDEN_pos_nat hDEN_pos_nat hcond.1 hcond.2 hlo hhi
            dsimp only at hceil
            rw [Nat.cast_min, le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
            exact le_min ((le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hceil)
              ((le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp h4d_ceil)
          by_cases hmid : D0 ≤ (DmidN : ℝ) / (DEN : ℝ)
          · exact OMA.MO264127R1H2R1H2.b2b_of_interval d m k DelN DmidN D0 gam hd hm hmd hmk hkd
              (by dsimp [DelN, DmidN]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
              hchkL (hDel_eq.symm ▸ le_of_lt hD0_le) hmid
              (hmk_g DelN DmidN hchkL (hDel_eq.symm ▸ le_of_lt hD0_le) hmid)
              (hxkW_lin ▸ hxkW_gt1) (hxk1W_lin ▸ hxk1W_gt1) (hxk2_eq ▸ hxk2_pos)
          · exact OMA.MO264127R1H2R1H2.b2b_of_interval d m k DmidN DtopN D0 gam hd hm hmd hmk hkd
              (by dsimp [DmidN, DtopN]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
              hchkR (le_of_not_ge hmid) (hDtop_eq.symm ▸ le_of_lt hD0_lt_uDel)
              (hmk_g DmidN DtopN hchkR (le_of_not_ge hmid) (hDtop_eq.symm ▸ le_of_lt hD0_lt_uDel))
              (hxkW_lin ▸ hxkW_gt1) (hxk1W_lin ▸ hxk1W_gt1) (hxk2_eq ▸ hxk2_pos)
    · -- Regime B3: lam = (η / xkW) * αLB
      have hlam_eq : lam = (η / xkW) * αLB := min_eq_left (le_of_not_ge hlam_case)
      rw [hlam_eq, hcFk_eq, haLB_eq]
      by_cases hD0_le : D0 ≤ Del
      · -- Regime B3a: D0 ≤ Del
        have hmax0 : max 0 (D0 - Del) = 0 := max_eq_left (sub_nonpos.mpr hD0_le)
        have hxkW_d1 : xkW = (d : ℝ) - 1 := by rw [hxkW_eq, hmax0, mul_zero, sub_zero]
        have hxk1W_d1 : xk1W = (d : ℝ) - 1 := by rw [hxk1W_eq, hmax0, mul_zero, sub_zero]
        have hgoal_eq :
            (1 - η / xkW) * ((xkW / (xkW - 1)) * (xk1W / (xk1W - 1))) + (η / xkW) * (1 - 3 * (u - 2) / b ^ 2) -
              OMA.MO264127R1H2R1H2.cF_of b1 u gam =
            ((1 - 3 * (u - 2) / b ^ 2) - OMA.MO264127R1H2R1H2.cF_of b1 u gam) -
              (u * (u - 1) * D0 / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - (1 - 3 * (u - 2) / b ^ 2)) := by
          have hη_div : η / xkW = 1 + u * (u - 1) * D0 / ((d : ℝ) - 1) := by
            rw [hη_eq, hxkW_d1, hxk1_eq]
            have hd8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith only [hd8]
            field_simp [hd1_ne]; ring
          rw [hη_div, hxkW_d1, hxk1W_d1]
          have hd8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith only [hd8]
          have hd11 : ((d : ℝ) - 1) - 1 = (d : ℝ) - 2 := by ring
          rw [hd11]
          field_simp [hd2_ne]; ring
        rw [hgoal_eq]
        exact OMA.MO264127R1H2R1H2.regime_B3a d m k D0 gam hd hm hmd hmk hkd hD0_nn hD0_le hgam_y0
      · -- Regime B3b: Del < D0 < u * Del
        push Not at hD0_le
        have hmax_pos : max 0 (D0 - Del) = D0 - Del := max_eq_right (sub_nonneg.mpr (le_of_lt hD0_le))
        have hxkW_lin : xkW = ((d : ℝ) - 1) - u * (D0 - Del) := by rw [hxkW_eq, hmax_pos]
        have hxk1W_lin : xk1W = ((d : ℝ) - 1) - (u - 1) * (D0 - Del) := by rw [hxk1W_eq, hmax_pos]
        have hdiff_eq : xkW - xV (k + 1) θ0 = u * Del - D0 := by rw [hxkW_lin, hxk1_eq]; ring
        have hD0_lt_uDel : D0 < u * Del := by
          have h1 : η - xkW = u * (u * Del - D0) := by rw [hη_eq, hxkW_lin, hxk1_eq]; ring
          have h2 : 0 < u * (u * Del - D0) := by linarith only [hη_gt, h1]
          have h3 : 0 < u * Del - D0 := pos_of_mul_pos_right h2 (le_of_lt hu_pos)
          linarith only [h3]
        have hη_div : η / xkW = 1 + u * (u * Del - D0) / xkW := by
          rw [hη_eq, hxkW_lin, hxk1_eq]
          field_simp [show ((d : ℝ) - 1) - u * (D0 - Del) ≠ 0 by rw [← hxkW_lin]; exact ne_of_gt hxkW_pos]; ring
        rw [h1mη_Zub, hdiff_eq, hη_div, hxkW_lin, hxk1W_lin]
        by_cases hd11 : 11 ≤ d
        · exact OMA.MO264127R1H2R1H2.regime_B3b_large d m k D0 gam hd11 hm hmd hmk hkd hgam4 hD0_le hD0_lt_uDel
        · -- Small d in {8, 9, 10}: midpoint split + decide!
          have hchk_all := OMA.MO264127R1H2R1H2.allBelow_spec OMA.MO264127R1H2R1H2.checkB3bSmall_decide (d - 8) (by omega)
          dsimp only at hchk_all; rw [show d - 8 + 8 = d by omega] at hchk_all
          have hchk_m := OMA.MO264127R1H2R1H2.allBelow_spec hchk_all (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at hchk_m
          have hchk_k := OMA.MO264127R1H2R1H2.allBelow_spec hchk_m (k - m) (by omega)
          rw [show k - m + m = k by omega] at hchk_k
          simp only [Bool.and_eq_true] at hchk_k
          obtain ⟨hchkL, hchkR⟩ := hchk_k
          set DEN : ℕ := 2 * (d - m) * (d - m - 1)
          set DelN : ℕ := 2 * (d - 2)
          set DmidN : ℕ := (1 + (d - k - 1)) * (d - 2)
          set DtopN : ℕ := 2 * (d - k - 1) * (d - 2)
          have hDel_eq : (DelN : ℝ) / (DEN : ℝ) = Del := by
            dsimp [DelN, DEN, Del, b, b1]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast
            field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
          have hDtop_eq : (DtopN : ℝ) / (DEN : ℝ) = u * Del := by
            dsimp [DtopN, DEN, u, Del, b, b1]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast
            field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
          have h4d_ceil : gam ≤ (((40000 + d - 1) / d : ℕ) : ℝ) / 10000 := by
            have hceil := OMA.MO264127R1H2R1H2.nat_div_ceil_le_real 40000 d (by omega)
            have h4d : 4 / (d : ℝ) ≤ (((40000 + d - 1) / d : ℕ) : ℝ) / 10000 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
              have : 4 / (d : ℝ) * 10000 = (40000 : ℝ) / (d : ℝ) := by ring
              rw [this]; exact hceil
            exact le_trans hgam4 h4d
          have hDEN_pos_nat : 0 < DEN := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
          have hmk_g : ∀ DaN DbN, OMA.MO264127R1H2R1H2.checkB3bInterval d m k DaN DbN = true →
              (DaN : ℝ) / (DEN : ℝ) ≤ D0 → D0 ≤ (DbN : ℝ) / (DEN : ℝ) →
              gam ≤ ((min (OMA.MO264127R1H2R1H2.gamCeilInt d m DaN DEN DbN DEN) ((40000 + d - 1) / d) : ℕ) : ℝ) / 10000 := by
            intro DaN DbN hchk hlo hhi
            have hcond : (d - m - 2) * DaN < (d - 1) * DEN ∧ (d - m - 2) * DbN < (d - 2) * DEN := by
              unfold OMA.MO264127R1H2R1H2.checkB3bInterval at hchk; dsimp only at hchk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
              exact hchk.1.1.1.1.1
            have hceil := OMA.MO264127R1H2R1H2.gam_le_gamCeilInt d m r1 DaN DEN DbN DEN θ0 hd hmd hr1
              hDEN_pos_nat hDEN_pos_nat hcond.1 hcond.2 hlo hhi
            dsimp only at hceil
            rw [Nat.cast_min, le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
            exact le_min ((le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hceil)
              ((le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp h4d_ceil)
          by_cases hmid : D0 ≤ (DmidN : ℝ) / (DEN : ℝ)
          · exact OMA.MO264127R1H2R1H2.b3b_of_interval d m k DelN DmidN D0 gam hd hm hmd hmk hkd
              (by dsimp [DelN, DmidN]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
              hchkL (hDel_eq.symm ▸ le_of_lt hD0_le) hmid
              (hmk_g DelN DmidN hchkL (hDel_eq.symm ▸ le_of_lt hD0_le) hmid)
              (hxkW_lin ▸ hxkW_gt1) (hxk1W_lin ▸ hxk1W_gt1)
          · exact OMA.MO264127R1H2R1H2.b3b_of_interval d m k DmidN DtopN D0 gam hd hm hmd hmk hkd
              (by dsimp [DmidN, DtopN]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
              hchkR (le_of_not_ge hmid) (hDtop_eq.symm ▸ le_of_lt hD0_lt_uDel)
              (hmk_g DmidN DtopN hchkR (le_of_not_ge hmid) (hDtop_eq.symm ▸ le_of_lt hD0_lt_uDel))
              (hxkW_lin ▸ hxkW_gt1) (hxk1W_lin ▸ hxk1W_gt1)
