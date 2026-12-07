import OMAReductions.R_mo_264127_R1_H2_R1
import Mathlib

/-!
Proof of hypothesis H1 of reduction `mo-264127.R1.H2.R1`.

We establish the three algebraic inequalities in `OMA.R_mo_264127_R1_H2_R1.H1`:
1. The upper bound on `gam` via isolating the leading term of `B1` and telescoping
   the remaining sum in the regimes `D0 >= 1` and `0 < D0 < 1`.
2. Positivity of `μR (k + 1) θ0 * cF (k + 1) - cF k * μR (k + 2) θ0` by
   monotonicity in `gam` and `D0 = 1 - θ0`, followed by positive-monomial identities.
3. The ratio bound `(qR j θW / rR j θW) / (qR (j + 2) θ0 / rR (j + 2) θ0) >= 1 - 3 / b^2`
   by cancelling the common factor `d - 1 - k` and completing the square in `1 - θW`.
-/

open scoped BigOperators

namespace OMA.MO264127R1H2R1H1

private lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, (f j - f (j + 1))) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma sum_Ico_shift (f : ℕ → ℝ) (a b : ℕ) :
    (∑ j ∈ Finset.Ico (a + 1) (b + 1), f j) = ∑ j ∈ Finset.Ico a b, f (j + 1) := by
  refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Ico] at hj1 hj2; omega
  · intro j hj; rw [Finset.mem_Ico] at hj
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Ico] at hj
    have : j - 1 + 1 = j := by omega
    rw [this]

private lemma poly_c1_ge1 (p q a c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : 0 < a + c) :
    let b := 4 + p
    let m := 1 + q
    let d := b + m
    let b1 := b - 1
    let b2 := b - 2
    let rho := a / (a + c)
    let x0 := rho + 1 / b
    rho * (1 / (b2 * x0 + m) + (b1 - 2) / (b1 * (d - 1))) ≤ (1 + rho) / d := by
  intro b m d b1 b2 rho x0
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : 0 < b1 := by dsimp [b1, b]; linarith
  have hb2 : 0 < b2 := by dsimp [b2, b]; linarith
  have hm : 0 < m := by dsimp [m]; linarith
  have hd : 0 < d := by dsimp [d, b, m]; linarith
  have hd1 : 0 < d - 1 := by dsimp [d, b, m]; linarith
  have hx0 : 0 < x0 := by dsimp [x0]; positivity
  have hden0 : 0 < b2 * x0 + m := by positivity
  let denA : ℝ := q * (a + c) * (p + 4) + (a + c) * (p + 4) + (p + 2) * (a * (p + 4) + a + c)
  let N : ℝ := (2 * a + c) * (p + 3) * (p + q + 4) * denA -
    a * (p + q + 5) * ((a + c) * (p + 4) * (p + 3) * (p + q + 4) + (p + 1) * denA)
  have hdenA : 0 < denA := by dsimp [denA]; positivity
  have hclear :
      (1 + rho) / d - rho * (1 / (b2 * x0 + m) + (b1 - 2) / (b1 * (d - 1))) =
      N / ((a + c) * (p + 3) * (p + q + 4) * (p + q + 5) * denA) := by
    have h1 : b ≠ 0 := ne_of_gt hb
    have h2 : b1 ≠ 0 := ne_of_gt hb1
    have h3 : d ≠ 0 := ne_of_gt hd
    have h4 : d - 1 ≠ 0 := ne_of_gt hd1
    have h5 : a + c ≠ 0 := ne_of_gt hac
    have h6 : b2 * x0 + m ≠ 0 := ne_of_gt hden0
    have h7 : denA ≠ 0 := ne_of_gt hdenA
    dsimp only [b, m, d, b1, b2, rho, x0, N, denA] at *
    field_simp
    ring
  have hN_nn : 0 ≤ N := by
    have hN_eq : N = (((((2 * p ^ 2 * q + 2 * p ^ 2) + (2 * p * q ^ 2 + 18 * p * q)) + ((16 * p + 8 * q ^ 2) + (38 * q + 26))) * a ^ 2) + (((((p ^ 3 * q + p ^ 3) + (p ^ 2 * q ^ 2 + (13 * p ^ 2 * q + 9 * p ^ 2))) + ((9 * p * q ^ 2 + (58 * p * q + 32 * p)) + (20 * q ^ 2 + (88 * q + 42)))) * a * c) + ((((p ^ 3 * q + 2 * p ^ 3) + (p ^ 2 * q ^ 2 + (13 * p ^ 2 * q + 20 * p ^ 2))) + ((7 * p * q ^ 2 + (52 * p * q + 66 * p)) + (12 * q ^ 2 + (66 * q + 72)))) * c ^ 2))) := by dsimp only [N, denA]; ring
    rw [hN_eq]
    positivity
  rw [← sub_nonneg, hclear]
  exact div_nonneg hN_nn (by positivity)

set_option maxHeartbeats 800000 in
private lemma poly_c1_lt1 (p q a c z : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hz : 0 ≤ z) (hac : 0 < a + c) :
    let b := 4 + p
    let m := 1 + q
    let d := b + m
    let b1 := b - 1
    let b2 := b - 2
    let rho := a / (a + c)
    let x0 := m + 1 / b + z
    let y0 := (b2 * x0 + d - 1) / b1
    let y1m1 := ((b2 - 1) * x0 + d + m - 1) / b1
    rho * (1 / (b2 * x0 + m) + y0 * (b2 - 1) ^ 2 / (b1 * b2 * y1m1 * (d - 2))) ≤ (1 + rho) / d := by
  intro b m d b1 b2 rho x0 y0 y1m1
  let denA : ℝ := p ^ 2 * q + p ^ 2 * z + p ^ 2 + 7 * p * q + 6 * p * z + 8 * p + 12 * q + 8 * z + 14
  let denB : ℝ := p ^ 2 * q + p ^ 2 * z + 2 * p ^ 2 + 7 * p * q + 5 * p * z + 15 * p + 12 * q + 4 * z + 25
  let numY0 : ℝ := (p + 2) * ((p + 4) * (q + 1) + 1 + (p + 4) * z) + (p + 4) * (p + q + 4)
  let N : ℝ := (2 * a + c) * (p + 2) * (p + 3) * (p + q + 3) * denA * denB -
    a * (p + q + 5) * ((p + 4) * (p + 2) * (p + 3) * (p + q + 3) * denB + numY0 * (p + 1) ^ 2 * denA)
  have hdenA : 0 < denA := by dsimp [denA]; positivity
  have hdenB : 0 < denB := by dsimp [denB]; positivity
  have hp4 : (4 + p : ℝ) ≠ 0 := by linarith
  have hp3 : (3 + p : ℝ) ≠ 0 := by linarith
  have hp2 : (p + 2 : ℝ) ≠ 0 := by linarith
  have hp3' : (p + 3 : ℝ) ≠ 0 := by linarith
  have hp4' : (p + 4 : ℝ) ≠ 0 := by linarith
  have hpq3 : (p + q + 3 : ℝ) ≠ 0 := by linarith
  have hpq5 : (p + q + 5 : ℝ) ≠ 0 := by linarith
  have hb1_eq' : b1 = 3 + p := by dsimp [b1, b]; ring
  have hb2_eq' : b2 = 2 + p := by dsimp [b2, b]; ring
  have hd_eq' : d = p + q + 5 := by dsimp [d, b, m]; ring
  have hd2_eq' : d - 2 = p + q + 3 := by dsimp [d, b, m]; ring
  have h1_id : b2 * x0 + m = denA / (p + 4) := by
    rw [hb2_eq']; dsimp only [x0, m, b, denA]
    have h44 : (4 + p : ℝ) = p + 4 := by ring
    rw [h44]; field_simp [hp4']; ring
  have h2_id : y0 = numY0 / ((p + 3) * (p + 4)) := by
    dsimp only [y0]; rw [hb2_eq', hb1_eq', hd_eq']; dsimp only [x0, m, b, numY0]
    have h33 : (3 + p : ℝ) = p + 3 := by ring
    have h44 : (4 + p : ℝ) = p + 4 := by ring
    rw [h33, h44]; field_simp [hp3', hp4']; ring
  have h3_id : y1m1 = denB / ((p + 3) * (p + 4)) := by
    dsimp only [y1m1]; rw [hb2_eq', hb1_eq', hd_eq']; dsimp only [x0, m, b, denB]
    have h33 : (3 + p : ℝ) = p + 3 := by ring
    have h44 : (4 + p : ℝ) = p + 4 := by ring
    rw [h33, h44]; field_simp [hp3', hp4']; ring
  have hclear :
      (1 + rho) / d - rho * (1 / (b2 * x0 + m) + y0 * (b2 - 1) ^ 2 / (b1 * b2 * y1m1 * (d - 2))) =
      N / ((a + c) * (p + 2) * (p + 3) * (p + q + 3) * (p + q + 5) * denA * denB) := by
    rw [h1_id, h2_id, h3_id, hd2_eq', hd_eq', hb1_eq', hb2_eq']
    have h33 : (3 + p : ℝ) = p + 3 := by ring
    have h22 : (2 + p : ℝ) = p + 2 := by ring
    rw [h33, h22]
    have h4 : a + c ≠ 0 := ne_of_gt hac
    have h5 : denA ≠ 0 := ne_of_gt hdenA
    have h6 : denB ≠ 0 := ne_of_gt hdenB
    dsimp only [rho, N]
    field_simp
    ring
  have hN_nn : 0 ≤ N := by
    have hN_eq : N = ((((((p ^ 7 + (p ^ 6 * q + 19 * p ^ 6)) + ((18 * p ^ 5 * q + 155 * p ^ 5) + (129 * p ^ 4 * q + 701 * p ^ 4))) + (((468 * p ^ 3 * q + 1880 * p ^ 3) + (900 * p ^ 2 * q + 2948 * p ^ 2)) + ((864 * p * q + 2464 * p) + (320 * q + 832)))) * a * z ^ 2) + ((((((2 * p ^ 7 * q + 2 * p ^ 7) + (2 * p ^ 6 * q ^ 2 + (43 * p ^ 6 * q + 44 * p ^ 6))) + ((39 * p ^ 5 * q ^ 2 + (409 * p ^ 5 * q + 420 * p ^ 5)) + (308 * p ^ 4 * q ^ 2 + (2207 * p ^ 4 * q + 2252 * p ^ 4)))) + (((1257 * p ^ 3 * q ^ 2 + (7177 * p ^ 3 * q + 7258 * p ^ 3)) + (2786 * p ^ 2 * q ^ 2 + (13826 * p ^ 2 * q + 13872 * p ^ 2))) + ((3168 * p * q ^ 2 + (14408 * p * q + 14376 * p)) + (1440 * q ^ 2 + (6208 * q + 6176))))) * a * z) + (((((p ^ 7 * q ^ 2 + (2 * p ^ 7 * q + p ^ 6 * q ^ 3)) + ((24 * p ^ 6 * q ^ 2 + 45 * p ^ 6 * q) + (21 * p ^ 5 * q ^ 3 + 256 * p ^ 5 * q ^ 2))) + ((445 * p ^ 5 * q + (7 * p ^ 5 + 180 * p ^ 4 * q ^ 3)) + ((1547 * p ^ 4 * q ^ 2 + 2508 * p ^ 4 * q) + (121 * p ^ 4 + 805 * p ^ 3 * q ^ 3)))) + (((5617 * p ^ 3 * q ^ 2 + (8613 * p ^ 3 * q + 789 * p ^ 3)) + ((1977 * p ^ 2 * q ^ 3 + 12061 * p ^ 2 * q ^ 2) + (17721 * p ^ 2 * q + 2407 * p ^ 2))) + (((2520 * p * q ^ 3 + 13998 * p * q ^ 2) + (19850 * p * q + 3416 * p)) + ((1296 * q ^ 3 + 6696 * q ^ 2) + (9164 * q + 1780))))) * a))) + (((((p ^ 7 + (p ^ 6 * q + 19 * p ^ 6)) + ((16 * p ^ 5 * q + 151 * p ^ 5) + (103 * p ^ 4 * q + 649 * p ^ 4))) + (((340 * p ^ 3 * q + 1624 * p ^ 3) + (604 * p ^ 2 * q + 2356 * p ^ 2)) + ((544 * p * q + 1824 * p) + (192 * q + 576)))) * c * z ^ 2) + ((((((2 * p ^ 7 * q + 3 * p ^ 7) + (2 * p ^ 6 * q ^ 2 + (44 * p ^ 6 * q + 64 * p ^ 6))) + ((35 * p ^ 5 * q ^ 2 + (410 * p ^ 5 * q + 572 * p ^ 5)) + (250 * p ^ 4 * q ^ 2 + (2088 * p ^ 4 * q + 2778 * p ^ 4)))) + (((931 * p ^ 3 * q ^ 2 + (6252 * p ^ 3 * q + 7921 * p ^ 3)) + (1902 * p ^ 2 * q ^ 2 + (10972 * p ^ 2 * q + 13262 * p ^ 2))) + ((2016 * p * q ^ 2 + (10424 * p * q + 12072 * p)) + (864 * q ^ 2 + (4128 * q + 4608))))) * c * z) + (((((p ^ 7 * q ^ 2 + (3 * p ^ 7 * q + 2 * p ^ 7)) + ((p ^ 6 * q ^ 3 + 25 * p ^ 6 * q ^ 2) + (70 * p ^ 6 * q + 47 * p ^ 6))) + (((19 * p ^ 5 * q ^ 3 + 265 * p ^ 5 * q ^ 2) + (692 * p ^ 5 * q + 463 * p ^ 5)) + ((149 * p ^ 4 * q ^ 3 + 1538 * p ^ 4 * q ^ 2) + (3755 * p ^ 4 * q + 2481 * p ^ 4)))) + ((((617 * p ^ 3 * q ^ 3 + 5266 * p ^ 3 * q ^ 2) + (12069 * p ^ 3 * q + 7821 * p ^ 3)) + ((1422 * p ^ 2 * q ^ 3 + 10623 * p ^ 2 * q ^ 2) + (22959 * p ^ 2 * q + 14524 * p ^ 2))) + (((1728 * p * q ^ 3 + 11682 * p * q ^ 2) + (23920 * p * q + 14730 * p)) + ((864 * q ^ 3 + 5400 * q ^ 2) + (10524 * q + 6300))))) * c)))) := by dsimp only [N, denA, denB, numY0]; ring
    rw [hN_eq]
    positivity
  rw [← sub_nonneg, hclear]
  exact div_nonneg hN_nn (by positivity)

private lemma poly_c2_2a (w1 w2 q : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hq : 0 ≤ q) :
    let t := w1 + w2 + 3
    let b1 := 2 * w1 + w2 + 3
    let d := b1 + 2 + q
    let gam := (10 : ℝ) / (3 * d)
    let D := (d - 1 - (2 : ℝ) / 3) / b1
    let s0 := t / b1
    let s1 := (t - 1) / b1
    let c0 := gam + (9 / 10 - gam) * (1 - 3 / 10 * s0 - 7 / 10 * s0 ^ 3)
    let c1 := gam + (9 / 10 - gam) * (1 - 3 / 10 * s1 - 7 / 10 * s1 ^ 3)
    let mu1 := t * ((d - 1) - (t - 1) * D)
    let mu2 := (t - 1) * ((d - 1) - (t - 2) * D)
    0 < mu1 * c1 - c0 * mu2 := by
  intro t b1 d gam D s0 s1 c0 c1 mu1 mu2
  have hb1 : 0 < b1 := by dsimp [b1]; linarith
  have hd : 0 < d := by dsimp [d, b1]; linarith
  let N : ℝ :=
    t * (3 * b1 * (d - 1) - (t - 1) * (3 * d - 5)) *
      (1000 * b1 ^ 3 + (27 * d - 100) * (10 * b1 ^ 3 - 3 * b1 ^ 2 * (t - 1) - 7 * (t - 1) ^ 3)) -
    (t - 1) * (3 * b1 * (d - 1) - (t - 2) * (3 * d - 5)) *
      (1000 * b1 ^ 3 + (27 * d - 100) * (10 * b1 ^ 3 - 3 * b1 ^ 2 * t - 7 * t ^ 3))
  have hclear :
      mu1 * c1 - c0 * mu2 = N / (900 * b1 ^ 4 * d) := by
    have h1 : b1 ≠ 0 := ne_of_gt hb1
    have h2 : d ≠ 0 := ne_of_gt hd
    dsimp only [gam, D, s0, s1, c0, c1, mu1, mu2, N]
    field_simp
    ring
  have hN_pos : 0 < N := by
    have hN_eq : N = (((((2673 * w1 ^ 4 + (2106 * w1 ^ 3 * w2 + 17172 * w1 ^ 3)) + (243 * w1 ^ 2 * w2 ^ 2 + (17253 * w1 ^ 2 * w2 + 48438 * w1 ^ 2))) + ((8505 * w1 * w2 ^ 2 + (48195 * w1 * w2 + 68607 * w1)) + ((1944 * w2 ^ 3 + 15795 * w2 ^ 2) + (42849 * w2 + 38880)))) * q ^ 2) + ((((((10692 * w1 ^ 5 + 13770 * w1 ^ 4 * w2) + (91215 * w1 ^ 4 + 5184 * w1 ^ 3 * w2 ^ 2)) + ((111678 * w1 ^ 3 * w2 + 314700 * w1 ^ 3) + (486 * w1 ^ 2 * w2 ^ 3 + (53415 * w1 ^ 2 * w2 ^ 2 + 338445 * w1 ^ 2 * w2)))) + (((552300 * w1 ^ 2 + 14886 * w1 * w2 ^ 3) + (141309 * w1 * w2 ^ 2 + (454353 * w1 * w2 + 492423 * w1))) + ((2184 * w2 ^ 4 + 25008 * w2 ^ 3) + (110979 * w2 ^ 2 + (225753 * w2 + 176760))))) * q) + ((((10692 * w1 ^ 6 + (19116 * w1 ^ 5 * w2 + 113742 * w1 ^ 5)) + (12069 * w1 ^ 4 * w2 ^ 2 + (176871 * w1 ^ 4 * w2 + 492358 * w1 ^ 4))) + ((3078 * w1 ^ 3 * w2 ^ 3 + (98304 * w1 ^ 3 * w2 ^ 2 + 627418 * w1 ^ 3 * w2)) + ((1101212 * w1 ^ 3 + 243 * w1 ^ 2 * w2 ^ 4) + (24138 * w1 ^ 2 * w2 ^ 3 + 271335 * w1 ^ 2 * w2 ^ 2)))) + (((1044102 * w1 ^ 2 * w2 + (1320136 * w1 ^ 2 + 2973 * w1 * w2 ^ 4)) + (46450 * w1 * w2 ^ 3 + (285678 * w1 * w2 ^ 2 + 778349 * w1 * w2))) + ((776960 * w1 + (240 * w2 ^ 5 + 2893 * w2 ^ 4)) + ((19220 * w2 ^ 3 + 81103 * w2 ^ 2) + (182600 * w2 + 160800))))))) := by dsimp only [N, t, b1, d]; ring
    rw [hN_eq]
    positivity
  rw [hclear]
  exact div_pos hN_pos (by positivity)

set_option maxHeartbeats 800000 in
private lemma poly_c2_2b (w1 w2 q u1 u2 : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hq : 0 ≤ q)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu : 0 < u1 + u2) :
    let t := w1 + w2 + 3
    let b1 := 2 * w1 + w2 + 3
    let d := b1 + 2 + q
    let rho := ((2 : ℝ) / 3 * u1 + u2) / (u1 + u2)
    let gam := 2 * (1 + rho) / d
    let D := (d - 1 - rho) / b1
    let s0 := t / b1
    let s1 := (t - 1) / b1
    let c0 := gam + (9 / 10 - gam) * (1 - 3 / 10 * s0 - 7 / 10 * s0 ^ 3)
    let c1 := gam + (9 / 10 - gam) * (1 - 3 / 10 * s1 - 7 / 10 * s1 ^ 3)
    let mu1 := t * ((d - 1) - (t - 1) * D)
    let mu2 := (t - 1) * ((d - 1) - (t - 2) * D)
    0 < mu1 * c1 - c0 * mu2 := by
  intro t b1 d rho gam D s0 s1 c0 c1 mu1 mu2
  have hb1 : 0 < b1 := by dsimp [b1]; linarith
  have hd : 0 < d := by dsimp [d, b1]; linarith
  let numR : ℝ := 2 * u1 + 3 * u2
  let denR : ℝ := 3 * (u1 + u2)
  let N : ℝ :=
    t * (denR * b1 * (d - 1) - (t - 1) * (denR * (d - 1) - numR)) *
      (200 * (denR + numR) * b1 ^ 3 + (9 * d * denR - 20 * (denR + numR)) *
        (10 * b1 ^ 3 - 3 * b1 ^ 2 * (t - 1) - 7 * (t - 1) ^ 3)) -
    (t - 1) * (denR * b1 * (d - 1) - (t - 2) * (denR * (d - 1) - numR)) *
      (200 * (denR + numR) * b1 ^ 3 + (9 * d * denR - 20 * (denR + numR)) *
        (10 * b1 ^ 3 - 3 * b1 ^ 2 * t - 7 * t ^ 3))
  have hclear :
      mu1 * c1 - c0 * mu2 = N / (900 * (u1 + u2) ^ 2 * b1 ^ 4 * d) := by
    have h1 : b1 ≠ 0 := ne_of_gt hb1
    have h2 : d ≠ 0 := ne_of_gt hd
    have h3 : u1 + u2 ≠ 0 := ne_of_gt hu
    dsimp only [rho, gam, D, s0, s1, c0, c1, mu1, mu2, N, numR, denR]
    field_simp
    ring
  have hN_pos : 0 < N := by
    have hN_eq : N = 129600 * (u1 + u2) ^ 2 + (((((((10692 * w1 ^ 6 + (19116 * w1 ^ 5 * w2 + 10692 * w1 ^ 5 * q)) + ((113742 * w1 ^ 5 + 12069 * w1 ^ 4 * w2 ^ 2) + (13770 * w1 ^ 4 * w2 * q + 176871 * w1 ^ 4 * w2))) + ((2673 * w1 ^ 4 * q ^ 2 + (91215 * w1 ^ 4 * q + 492358 * w1 ^ 4)) + ((3078 * w1 ^ 3 * w2 ^ 3 + 5184 * w1 ^ 3 * w2 ^ 2 * q) + (98304 * w1 ^ 3 * w2 ^ 2 + 2106 * w1 ^ 3 * w2 * q ^ 2)))) + (((111678 * w1 ^ 3 * w2 * q + (627418 * w1 ^ 3 * w2 + 17172 * w1 ^ 3 * q ^ 2)) + ((314700 * w1 ^ 3 * q + 1101212 * w1 ^ 3) + (243 * w1 ^ 2 * w2 ^ 4 + 486 * w1 ^ 2 * w2 ^ 3 * q))) + (((24138 * w1 ^ 2 * w2 ^ 3 + 243 * w1 ^ 2 * w2 ^ 2 * q ^ 2) + (53415 * w1 ^ 2 * w2 ^ 2 * q + 271335 * w1 ^ 2 * w2 ^ 2)) + ((17253 * w1 ^ 2 * w2 * q ^ 2 + 338445 * w1 ^ 2 * w2 * q) + (1044102 * w1 ^ 2 * w2 + 48438 * w1 ^ 2 * q ^ 2))))) + ((((552300 * w1 ^ 2 * q + (1320136 * w1 ^ 2 + 2973 * w1 * w2 ^ 4)) + ((14886 * w1 * w2 ^ 3 * q + 46450 * w1 * w2 ^ 3) + (8505 * w1 * w2 ^ 2 * q ^ 2 + 141309 * w1 * w2 ^ 2 * q))) + ((285678 * w1 * w2 ^ 2 + (48195 * w1 * w2 * q ^ 2 + 454353 * w1 * w2 * q)) + ((778349 * w1 * w2 + 68607 * w1 * q ^ 2) + (492423 * w1 * q + 776960 * w1)))) + (((240 * w2 ^ 5 + (2184 * w2 ^ 4 * q + 2893 * w2 ^ 4)) + ((1944 * w2 ^ 3 * q ^ 2 + 25008 * w2 ^ 3 * q) + (19220 * w2 ^ 3 + 15795 * w2 ^ 2 * q ^ 2))) + (((110979 * w2 ^ 2 * q + 81103 * w2 ^ 2) + (42849 * w2 * q ^ 2 + 225753 * w2 * q)) + ((182600 * w2 + 38880 * q ^ 2) + (176760 * q + 31200)))))) * u1 ^ 2) + (((((((21384 * w1 ^ 6 + (38232 * w1 ^ 5 * w2 + 21384 * w1 ^ 5 * q)) + ((231894 * w1 ^ 5 + 24138 * w1 ^ 4 * w2 ^ 2) + (27540 * w1 ^ 4 * w2 * q + 364395 * w1 ^ 4 * w2))) + ((5346 * w1 ^ 4 * q ^ 2 + (184635 * w1 ^ 4 * q + 1017381 * w1 ^ 4)) + ((6156 * w1 ^ 3 * w2 ^ 3 + 10368 * w1 ^ 3 * w2 ^ 2 * q) + (205674 * w1 ^ 3 * w2 ^ 2 + 4212 * w1 ^ 3 * w2 * q ^ 2)))) + (((227580 * w1 ^ 3 * w2 * q + (1311168 * w1 ^ 3 * w2 + 34344 * w1 ^ 3 * q ^ 2)) + ((638880 * w1 ^ 3 * q + 2287314 * w1 ^ 3) + (486 * w1 ^ 2 * w2 ^ 4 + 972 * w1 ^ 2 * w2 ^ 3 * q))) + (((51597 * w1 ^ 2 * w2 ^ 3 + 486 * w1 ^ 2 * w2 ^ 2 * q ^ 2) + (109251 * w1 ^ 2 * w2 ^ 2 * q + 570555 * w1 ^ 2 * w2 ^ 2)) + ((34506 * w1 ^ 2 * w2 * q ^ 2 + 686016 * w1 ^ 2 * w2 * q) + (2169567 * w1 ^ 2 * w2 + 96876 * w1 ^ 2 * q ^ 2))))) + ((((1111785 * w1 ^ 2 * q + (2720277 * w1 ^ 2 + 6492 * w1 * w2 ^ 4)) + ((30222 * w1 * w2 ^ 3 * q + 95439 * w1 * w2 ^ 3) + (17010 * w1 * w2 ^ 2 * q ^ 2 + 282465 * w1 * w2 ^ 2 * q))) + ((572721 * w1 * w2 ^ 2 + (96390 * w1 * w2 * q ^ 2 + 899250 * w1 * w2 * q)) + ((1550760 * w1 * w2 + 137214 * w1 * q ^ 2) + (969396 * w1 * q + 1548330 * w1)))) + (((528 * w2 ^ 5 + (4416 * w2 ^ 4 * q + 5187 * w2 ^ 4)) + ((3888 * w2 ^ 3 * q ^ 2 + 49137 * w2 ^ 3 * q) + (29778 * w2 ^ 3 + 31590 * w2 ^ 2 * q ^ 2))) + (((213471 * w2 ^ 2 * q + 127797 * w2 ^ 2) + (85698 * w2 * q ^ 2 + 428892 * w2 * q)) + ((308670 * w2 + 77760 * q ^ 2) + (334440 * q + 28800)))))) * u1 * u2) + ((((((10692 * w1 ^ 6 + (19116 * w1 ^ 5 * w2 + 10692 * w1 ^ 5 * q)) + ((118152 * w1 ^ 5 + 12069 * w1 ^ 4 * w2 ^ 2) + (13770 * w1 ^ 4 * w2 * q + 187524 * w1 ^ 4 * w2))) + ((2673 * w1 ^ 4 * q ^ 2 + (93420 * w1 ^ 4 * q + 525123 * w1 ^ 4)) + ((3078 * w1 ^ 3 * w2 ^ 3 + 5184 * w1 ^ 3 * w2 ^ 2 * q) + (107370 * w1 ^ 3 * w2 ^ 2 + 2106 * w1 ^ 3 * w2 * q ^ 2)))) + (((115902 * w1 ^ 3 * w2 * q + (683910 * w1 ^ 3 * w2 + 17172 * w1 ^ 3 * q ^ 2)) + ((324180 * w1 ^ 3 * q + 1186902 * w1 ^ 3) + (243 * w1 ^ 2 * w2 ^ 4 + 486 * w1 ^ 2 * w2 ^ 3 * q))) + ((27459 * w1 ^ 2 * w2 ^ 3 + (243 * w1 ^ 2 * w2 ^ 2 * q ^ 2 + 55836 * w1 ^ 2 * w2 ^ 2 * q)) + ((299160 * w1 ^ 2 * w2 ^ 2 + 17253 * w1 ^ 2 * w2 * q ^ 2) + (347571 * w1 ^ 2 * w2 * q + 1126305 * w1 ^ 2 * w2))))) + ((((48438 * w1 ^ 2 * q ^ 2 + (559485 * w1 ^ 2 * q + 1402641 * w1 ^ 2)) + ((3519 * w1 * w2 ^ 4 + 15336 * w1 * w2 ^ 3 * q) + (48789 * w1 * w2 ^ 3 + 8505 * w1 * w2 ^ 2 * q ^ 2))) + ((141156 * w1 * w2 ^ 2 * q + (286623 * w1 * w2 ^ 2 + 48195 * w1 * w2 * q ^ 2)) + ((444897 * w1 * w2 * q + 774171 * w1 * w2) + (68607 * w1 * q ^ 2 + 476973 * w1 * q)))) + (((775170 * w1 + (288 * w2 ^ 5 + 2232 * w2 ^ 4 * q)) + ((2214 * w2 ^ 4 + 1944 * w2 ^ 3 * q ^ 2) + (24129 * w2 ^ 3 * q + 10098 * w2 ^ 3))) + (((15795 * w2 ^ 2 * q ^ 2 + 102492 * w2 ^ 2 * q) + (46314 * w2 ^ 2 + 42849 * w2 * q ^ 2)) + ((203139 * w2 * q + 127710 * w2) + (38880 * q ^ 2 + 157680 * q)))))) * u2 ^ 2))) := by
      dsimp only [N, numR, denR, t, b1, d]; ring
    rw [hN_eq]
    positivity
  rw [hclear]
  exact div_pos hN_pos (by positivity)

set_option maxHeartbeats 800000 in
private lemma poly_c3_quad (u v w DW : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    let t := v + 3
    let b := v + w + 4
    let d := b + u + 1
    let b1 := b - 1
    let eps := (d - 2) / (b * b1)
    let D0 := DW + eps
    let denW := (d - 2) - (t + 1) * DW
    let den0 := (d - 2) - (t - 1) * D0
    0 ≤ 3 * denW * (den0 + 1 + D0) + 2 * b ^ 2 * DW * (1 + D0) - b ^ 2 * (d + t - 3) * eps := by
  intro t b d b1 eps D0 denW den0
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : 0 < b1 := by dsimp [b1, b]; linarith
  let A : ℝ := (v + w + 3) * (v + w + 4) * (5 * v ^ 2 + 4 * v * w + 31 * v + 2 * w ^ 2 + 16 * w + 44)
  let B : ℝ := -6 * u * v ^ 3 - 12 * u * v ^ 2 * w - 52 * u * v ^ 2 - 6 * u * v * w ^ 2 - 68 * u * v * w - 146 * u * v - 13 * u * w ^ 2 - 89 * u * w - 136 * u - 4 * v ^ 4 - 10 * v ^ 3 * w - 43 * v ^ 3 - 6 * v ^ 2 * w ^ 2 - 72 * v ^ 2 * w - 167 * v ^ 2 + 2 * v * w ^ 3 - 12 * v * w ^ 2 - 148 * v * w - 278 * v + 2 * w ^ 4 + 17 * w ^ 3 + 28 * w ^ 2 - 71 * w - 168
  let C : ℝ := ((((2 * v ^ 2 + (4 * v * w + 10 * v)) + (2 * w ^ 2 + (13 * w + 17))) * u ^ 2) + (((((3 * v ^ 3 + 10 * v ^ 2 * w) + (25 * v ^ 2 + (11 * v * w ^ 2 + 64 * v * w))) + ((83 * v + 4 * w ^ 3) + (39 * w ^ 2 + (117 * w + 106)))) * u) + (((v ^ 4 + (5 * v ^ 3 * w + 12 * v ^ 3)) + ((9 * v ^ 2 * w ^ 2 + 50 * v ^ 2 * w) + (63 * v ^ 2 + 7 * v * w ^ 3))) + (((64 * v * w ^ 2 + 184 * v * w) + (163 * v + 2 * w ^ 4)) + ((26 * w ^ 3 + 121 * w ^ 2) + (238 * w + 165))))))
  have hA : 0 < A := by dsimp [A]; positivity
  let L : ℝ := 3 * ((d - 2) - (t + 1) * DW) * ((b * b1) * ((d - 2) - (t - 2) * DW + 1) - (t - 2) * (d - 2)) +
    2 * b ^ 2 * DW * ((b * b1) * (1 + DW) + (d - 2)) - b ^ 2 * (d + t - 3) * (d - 2)
  have hclear :
      (b * b1) * (3 * denW * (den0 + 1 + D0) + 2 * b ^ 2 * DW * (1 + D0) - b ^ 2 * (d + t - 3) * eps) = L := by
    have h1 : b ≠ 0 := ne_of_gt hb
    have h2 : b1 ≠ 0 := ne_of_gt hb1
    dsimp only [eps, D0, denW, den0, L]
    field_simp
    ring
  have hquad : L = A * DW ^ 2 + B * DW + C := by
    dsimp only [L, t, b, d, b1, A, B, C]
    ring
  have hdisc : 4 * A * C - B ^ 2 = ((((((4 * v ^ 6 + (48 * v ^ 5 * w + 104 * v ^ 5)) + ((168 * v ^ 4 * w ^ 2 + 940 * v ^ 4 * w) + (1092 * v ^ 4 + 272 * v ^ 3 * w ^ 3))) + ((2540 * v ^ 3 * w ^ 2 + (7236 * v ^ 3 * w + 5952 * v ^ 3)) + ((228 * v ^ 2 * w ^ 4 + 3020 * v ^ 2 * w ^ 3) + (14136 * v ^ 2 * w ^ 2 + 27384 * v ^ 2 * w)))) + (((17792 * v ^ 2 + (96 * v * w ^ 5 + 1660 * v * w ^ 4)) + ((10968 * v * w ^ 3 + 34428 * v * w ^ 2) + (50944 * v * w + 27648 * v))) + ((16 * w ^ 6 + (344 * w ^ 5 + 2967 * w ^ 4)) + ((13086 * w ^ 3 + 31007 * w ^ 2) + (37248 * w + 17408))))) * u ^ 2) + (((((((12 * v ^ 7 + 152 * v ^ 6 * w) + (360 * v ^ 6 + 600 * v ^ 5 * w ^ 2)) + ((3532 * v ^ 5 * w + 4468 * v ^ 5) + (1152 * v ^ 4 * w ^ 3 + (11192 * v ^ 4 * w ^ 2 + 33652 * v ^ 4 * w)))) + (((29944 * v ^ 4 + 1228 * v ^ 3 * w ^ 4) + (16828 * v ^ 3 * w ^ 3 + 82398 * v ^ 3 * w ^ 2)) + ((168486 * v ^ 3 * w + 117504 * v ^ 3) + (744 * v ^ 2 * w ^ 5 + (13252 * v ^ 2 * w ^ 4 + 91024 * v ^ 2 * w ^ 3))))) + ((((299694 * v ^ 2 * w ^ 2 + 467842 * v ^ 2 * w) + (270592 * v ^ 2 + 240 * v * w ^ 6)) + ((5288 * v * w ^ 5 + 47104 * v * w ^ 4) + (216472 * v * w ^ 3 + (538880 * v * w ^ 2 + 683248 * v * w)))) + (((338944 * v + 32 * w ^ 7) + (844 * w ^ 6 + 9294 * w ^ 5)) + ((55266 * w ^ 4 + 191170 * w ^ 3) + (383298 * w ^ 2 + (409888 * w + 178176)))))) * u) + (((((4 * v ^ 8 + 76 * v ^ 7 * w) + (160 * v ^ 7 + (372 * v ^ 6 * w ^ 2 + 2120 * v ^ 6 * w))) + ((2527 * v ^ 6 + (872 * v ^ 5 * w ^ 3 + 8364 * v ^ 5 * w ^ 2)) + (24740 * v ^ 5 * w + (21434 * v ^ 5 + 1160 * v ^ 4 * w ^ 4)))) + (((15836 * v ^ 4 * w ^ 3 + 77260 * v ^ 4 * w ^ 2) + (157212 * v ^ 4 * w + (108835 * v ^ 4 + 924 * v ^ 3 * w ^ 5))) + ((16504 * v ^ 3 * w ^ 4 + (113746 * v ^ 3 * w ^ 3 + 375916 * v ^ 3 * w ^ 2)) + (589070 * v ^ 3 * w + (342256 * v ^ 3 + 436 * v ^ 2 * w ^ 6))))) + ((((9696 * v ^ 2 * w ^ 5 + 87164 * v ^ 2 * w ^ 4) + (404462 * v ^ 2 * w ^ 3 + (1017180 * v ^ 2 * w ^ 2 + 1303718 * v ^ 2 * w))) + ((654880 * v ^ 2 + (112 * v * w ^ 7 + 3004 * v * w ^ 6)) + (33592 * v * w ^ 5 + (202800 * v * w ^ 4 + 712552 * v * w ^ 3)))) + (((1452148 * v * w ^ 2 + (1579664 * v * w + 699648 * v)) + (12 * w ^ 8 + (380 * w ^ 7 + 5127 * w ^ 6))) + ((38476 * w ^ 5 + (175526 * w ^ 4 + 497760 * w ^ 3)) + (854719 * w ^ 2 + (808800 * w + 320256)))))))) := by
    dsimp only [A, B, C]
    ring
  have hdisc_nn : 0 ≤ 4 * A * C - B ^ 2 := by rw [hdisc]; positivity
  have h4A : 0 ≤ (4 * A) * (A * DW ^ 2 + B * DW + C) := by
    have hsq : (4 * A) * (A * DW ^ 2 + B * DW + C) = (2 * A * DW + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
    rw [hsq]
    exact add_nonneg (sq_nonneg _) hdisc_nn
  have hpoly_nn : 0 ≤ A * DW ^ 2 + B * DW + C :=
    nonneg_of_mul_nonneg_right h4A (by linarith)
  have hL_nn : 0 ≤ (b * b1) * (3 * denW * (den0 + 1 + D0) + 2 * b ^ 2 * DW * (1 + D0) - b ^ 2 * (d + t - 3) * eps) := by
    rw [hclear, hquad]; exact hpoly_nn
  exact nonneg_of_mul_nonneg_right hL_nn (mul_pos hb hb1)

private lemma poly_c3_dw0 (u v w D0 : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hD0_nn : 0 ≤ D0) (hD0_le : D0 ≤ (v + w + u + 3) / ((v + w + 4) * (v + w + 3))) :
    let t := v + 3
    let b := v + w + 4
    let d := b + u + 1
    let den0 := (d - 2) - (t - 1) * D0
    0 ≤ 3 * (d - 2) * (den0 + 1 + D0) - b ^ 2 * (d + t - 3) * D0 := by
  intro t b d den0
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : 0 < b - 1 := by dsimp [b]; linarith
  have hd2 : 0 < d - 2 := by dsimp [d, b]; linarith
  let eps := (d - 2) / (b * (b - 1))
  have heps_eq : eps = (v + w + u + 3) / ((v + w + 4) * (v + w + 3)) := by
    dsimp [eps, d, b]; ring
  have heps_pos : 0 < eps := by rw [heps_eq]; positivity
  have hD0_le' : D0 ≤ eps := by rw [heps_eq]; exact hD0_le
  have h0 : 0 ≤ 3 * (d - 2) * ((d - 2) + 1) := by nlinarith
  have h1 : 0 ≤ 3 * (d - 2) * (((d - 2) - (t - 1) * eps) + 1 + eps) - b ^ 2 * (d + t - 3) * eps := by
    have hq := poly_c3_quad u v w 0 hu hv hw
    simpa [t, b, d, eps] using hq
  have hlin :
      eps * (3 * (d - 2) * (den0 + 1 + D0) - b ^ 2 * (d + t - 3) * D0) =
      (eps - D0) * (3 * (d - 2) * ((d - 2) + 1)) +
      D0 * (3 * (d - 2) * (((d - 2) - (t - 1) * eps) + 1 + eps) - b ^ 2 * (d + t - 3) * eps) := by
    dsimp only [den0]
    ring
  have hgap : 0 ≤ eps - D0 := sub_nonneg.mpr hD0_le'
  have hrhs_nn : 0 ≤ eps * (3 * (d - 2) * (den0 + 1 + D0) - b ^ 2 * (d + t - 3) * D0) := by
    rw [hlin]; positivity
  exact nonneg_of_mul_nonneg_right hrhs_nn heps_pos


private lemma basic_facts (d m r1 r0 e : ℕ) (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgap : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let x0 : ℝ := ((r1 : ℝ) + ↑(min r0 e)) / b
    let θ0 : ℝ := (x0 - m) / b1
    let D0 : ℝ := 1 - θ0
    b = (d : ℝ) - (m : ℝ) ∧ b1 = b - 1 ∧ b2 = b - 2 ∧
    (3 : ℝ) ≤ b ∧ 0 < b ∧ 0 < b1 ∧ 0 < b2 ∧
    D0 = ((d : ℝ) - 1 - x0) / b1 ∧
    (2 : ℝ) / 3 < x0 ∧ x0 ≤ (d : ℝ) - 1 ∧ 0 ≤ D0 ∧
    (r1 : ℝ) / b + 1 / b ≤ x0 := by
  intro b b1 b2 x0 θ0 D0
  have hb_eq : b = (d : ℝ) - (m : ℝ) := by dsimp [b]; rw [Nat.cast_sub (by omega : m ≤ d)]
  have hb1_eq : b1 = b - 1 := by dsimp [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; simp
  have hb2_eq : b2 = b - 2 := by dsimp [b2, b]; rw [Nat.cast_sub (by omega : 2 ≤ d - m)]; simp
  have hb_ge3 : (3 : ℝ) ≤ b := by
    have : 3 ≤ d - m := by omega
    dsimp [b]; exact_mod_cast this
  have hb_pos : 0 < b := by linarith
  have hb1_pos : 0 < b1 := by linarith
  have hb2_pos : 0 < b2 := by linarith
  have hD0_eq : D0 = ((d : ℝ) - 1 - x0) / b1 := by
    dsimp only [D0, θ0]
    have hb1_ne : b1 ≠ 0 := ne_of_gt hb1_pos
    field_simp; linarith [hb_eq, hb1_eq]
  set uN : ℕ := min r0 e
  have huN_ge1 : 1 ≤ uN := by omega
  have hr1u_le : (r1 : ℝ) + (uN : ℝ) ≤ ((d : ℝ) - 1) * b := by
    have h1 : r1 + uN ≤ (d - 1) * (d - m) := by
      have : uN ≤ e := Nat.min_le_right r0 e
      omega
    have h1r : ((r1 + uN : ℕ) : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : m ≤ d)] at h1r
    rw [hb_eq]; linarith
  have hx0_le : x0 ≤ (d : ℝ) - 1 := by dsimp only [x0]; rw [div_le_iff₀ hb_pos]; linarith
  have hD0_nn : 0 ≤ D0 := by rw [hD0_eq]; exact div_nonneg (by linarith) (le_of_lt hb1_pos)
  have hx0_gt_23 : (2 : ℝ) / 3 < x0 := by
    have hnat : m + 2 * (d - m) < 3 * (r1 + uN) := by omega
    have hreal : (m : ℝ) + 2 * b < 3 * ((r1 : ℝ) + (uN : ℝ)) := by
      have h' : ((m + 2 * (d - m) : ℕ) : ℝ) < ((3 * (r1 + uN) : ℕ) : ℝ) := by exact_mod_cast hnat
      dsimp only [b]; push_cast at h'; linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [x0]; rw [div_lt_div_iff₀ (by norm_num) hb_pos]; linarith
  have hx0_ge : (r1 : ℝ) / b + 1 / b ≤ x0 := by
    have hu1 : (1 : ℝ) ≤ (↑(min r0 e) : ℝ) := by exact_mod_cast huN_ge1
    dsimp only [x0]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos)
  exact ⟨hb_eq, hb1_eq, hb2_eq, hb_ge3, hb_pos, hb1_pos, hb2_pos, hD0_eq, hx0_gt_23, hx0_le, hD0_nn, hx0_ge⟩

set_option maxHeartbeats 600000 in
private lemma clause1 (d m r1 r0 e : ℕ) (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgap : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hb4 : 4 ≤ d - m) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let θ0 : ℝ := (((r1 : ℝ) + ↑(min r0 e)) / b - m) / b1
    let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
    let B1 : ℝ := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
    let gam : ℝ := ((r1 : ℝ) / b) * (2 / (b1 * b2)) * xV (m + 1) θ0 * B1
    xV (m + 1) θ0 < (d : ℝ) / 4 + 1 → gam ≤ 2 * (1 + (r1 : ℝ) / b) / d := by
  intro b b1 b2 θ0 xV B1 gam hy0_lt
  obtain ⟨hb_eq, hb1_eq, hb2_eq, _, hb_pos, hb1_pos, hb2_pos, hD0_eq, hx0_gt_23, hx0_le, hD0_nn, hx0_ge_rho_plus⟩ :=
    basic_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap
  set x0 : ℝ := ((r1 : ℝ) + ↑(min r0 e)) / b
  set D0 : ℝ := 1 - θ0
  change b = (d : ℝ) - (m : ℝ) at hb_eq
  change b1 = b - 1 at hb1_eq
  change b2 = b - 2 at hb2_eq
  change 0 < b at hb_pos; change 0 < b1 at hb1_pos; change 0 < b2 at hb2_pos
  change D0 = ((d : ℝ) - 1 - x0) / b1 at hD0_eq
  change (r1 : ℝ) / b + 1 / b ≤ x0 at hx0_ge_rho_plus
  have hd_ge8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb_ge4 : (4 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hb4
  have hb1_ge3 : (3 : ℝ) ≤ b1 := by linarith
  have hb2_ge2 : (2 : ℝ) ≤ b2 := by linarith
  have hr1_nn : (0 : ℝ) ≤ (r1 : ℝ) := Nat.cast_nonneg r1
  have hr1_le_b : (r1 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hr1
  have hx0_pos : 0 < x0 := by linarith
  have hxV_eq : ∀ k : ℕ, xV k θ0 = ((d : ℝ) - 1) - ((d : ℝ) - 1 - (k : ℝ)) * D0 := by
    intro k; dsimp only [xV, D0]; ring
  have hxV_step : ∀ k : ℕ, xV (k + 1) θ0 = xV k θ0 + D0 := by
    intro k; rw [hxV_eq (k + 1), hxV_eq k]; push_cast; ring
  set y0 : ℝ := xV (m + 1) θ0 with hy0_def
  have hxV_m1_eq : y0 = (b2 * x0 + (d : ℝ) - 1) / b1 := by
    rw [hy0_def, hxV_eq (m + 1), hD0_eq]
    have hb1_ne : b1 ≠ 0 := ne_of_gt hb1_pos
    push_cast; field_simp; rw [hb1_eq, hb2_eq, hb_eq]; ring
  have hxV_m1_sub1 : y0 - 1 = (b2 * x0 + (m : ℝ)) / b1 := by
    rw [hxV_m1_eq]; have hb1_ne : b1 ≠ 0 := ne_of_gt hb1_pos
    field_simp; linarith [hb_eq, hb1_eq]
  have hy0_gt1 : 1 < y0 := by
    have : 0 < y0 - 1 := by rw [hxV_m1_sub1]; positivity
    linarith
  have hy0_pos : 0 < y0 := by linarith
  have hy0_m1_pos : 0 < y0 - 1 := by linarith
  have hxV_gt1 : ∀ k, m + 1 ≤ k → 1 < xV k θ0 := by
    intro k hk
    have hkr : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmul : ((d : ℝ) - 1 - (k : ℝ)) * D0 ≤ ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) * D0 :=
      mul_le_mul_of_nonneg_right (by linarith) hD0_nn
    have hge : y0 ≤ xV k θ0 := by rw [hy0_def, hxV_eq (m + 1), hxV_eq k]; linarith
    linarith
  have hy0_lin : y0 = ((d : ℝ) - 1) - b2 * D0 := by
    rw [hy0_def, hxV_eq (m + 1)]; push_cast
    rw [show (d : ℝ) - 1 - ((m : ℝ) + 1) = b2 by linarith [hb_eq, hb2_eq]]
  have hD0_pos : 0 < D0 := by
    have hmul_pos : 0 < b2 * D0 := by linarith
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hb2_pos)
  have hB1_split :
      B1 = b2 / (y0 * (y0 - 1)) +
        ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1)) := by
    dsimp only [B1]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m + 1 < d - 1)]
    have h1 : d - 1 - (m + 1) = d - m - 2 := by omega
    rw [h1]
  set p : ℝ := b - 4
  set q : ℝ := (m : ℝ) - 1
  set a : ℝ := (r1 : ℝ)
  set c : ℝ := b - (r1 : ℝ)
  have hp : 0 ≤ p := by linarith
  have hq : 0 ≤ q := by linarith
  have ha : 0 ≤ a := hr1_nn
  have hc : 0 ≤ c := by linarith
  have hac_eq : a + c = b := by dsimp [a, c]; ring
  have hac : 0 < a + c := by rw [hac_eq]; exact hb_pos
  have hy0_id : b1 * (y0 - 1) = b2 * x0 + (m : ℝ) := by
    rw [hxV_m1_sub1]; field_simp [ne_of_gt hb1_pos]
  by_cases hD1 : 1 ≤ D0
  · have htail :
        (∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))) ≤
        (b2 - 1) * b2 / (y0 * ((d : ℝ) - 1)) := by
      have hshift :
          (∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))) =
          ∑ j ∈ Finset.Ico (m + 1) (d - 2), ↑(d - 1 - (j + 1)) / (xV (j + 1) θ0 * (xV (j + 1) θ0 - 1)) := by
        have hico : Finset.Ico (m + 2) (d - 1) = Finset.Ico ((m + 1) + 1) ((d - 2) + 1) := by
          congr 1; omega
        rw [hico]
        exact sum_Ico_shift (fun j => ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))) (m + 1) (d - 2)
      rw [hshift]
      have hterm : ∀ j ∈ Finset.Ico (m + 1) (d - 2),
          ↑(d - 1 - (j + 1)) / (xV (j + 1) θ0 * (xV (j + 1) θ0 - 1)) ≤
          ((b2 - 1) / D0) * (1 / xV j θ0 - 1 / xV (j + 1) θ0) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hxj : 1 < xV j θ0 := hxV_gt1 j hj.1
        have hxj1 : 1 < xV (j + 1) θ0 := hxV_gt1 (j + 1) (by omega)
        have hstep : xV (j + 1) θ0 = xV j θ0 + D0 := hxV_step j
        have hnum_le : (↑(d - 1 - (j + 1)) : ℝ) ≤ b2 - 1 := by
          have hn : d - 1 - (j + 1) ≤ d - m - 3 := by omega
          have hr : (↑(d - 1 - (j + 1)) : ℝ) ≤ (↑(d - m - 3) : ℝ) := by exact_mod_cast hn
          have h3 : (↑(d - m - 3) : ℝ) = b2 - 1 := by
            dsimp [b2]
            have : d - m - 3 = (d - m - 2) - 1 := by omega
            rw [this, Nat.cast_sub (by omega : 1 ≤ d - m - 2)]; simp
          linarith
        have hinv : 1 / (xV (j + 1) θ0 * (xV (j + 1) θ0 - 1)) ≤ 1 / (xV (j + 1) θ0 * xV j θ0) :=
          one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hid : (1 / D0) * (1 / xV j θ0 - 1 / xV (j + 1) θ0) = 1 / (xV (j + 1) θ0 * xV j θ0) := by
          field_simp [ne_of_gt hD0_pos, show xV j θ0 ≠ 0 by linarith, show xV (j + 1) θ0 ≠ 0 by linarith]
          linarith
        calc ↑(d - 1 - (j + 1)) / (xV (j + 1) θ0 * (xV (j + 1) θ0 - 1))
            = ↑(d - 1 - (j + 1)) * (1 / (xV (j + 1) θ0 * (xV (j + 1) θ0 - 1))) := by ring
          _ ≤ (b2 - 1) * (1 / (xV (j + 1) θ0 * xV j θ0)) :=
              mul_le_mul hnum_le hinv (by positivity) (by linarith)
          _ = ((b2 - 1) / D0) * (1 / xV j θ0 - 1 / xV (j + 1) θ0) := by rw [← hid]; ring
      calc (∑ j ∈ Finset.Ico (m + 1) (d - 2), ↑(d - 1 - (j + 1)) / (xV (j + 1) θ0 * (xV (j + 1) θ0 - 1)))
          ≤ ∑ j ∈ Finset.Ico (m + 1) (d - 2), ((b2 - 1) / D0) * (1 / xV j θ0 - 1 / xV (j + 1) θ0) :=
            Finset.sum_le_sum hterm
        _ = ((b2 - 1) / D0) * ∑ j ∈ Finset.Ico (m + 1) (d - 2), (1 / xV j θ0 - 1 / xV (j + 1) θ0) := by
            rw [← Finset.mul_sum]
        _ = ((b2 - 1) / D0) * (1 / y0 - 1 / xV (d - 2) θ0) := by
            rw [sum_Ico_telescope (fun j => 1 / xV j θ0) (by omega : m + 1 ≤ d - 2), ← hy0_def]
        _ ≤ ((b2 - 1) / D0) * (1 / y0 - 1 / ((d : ℝ) - 1)) := by
            have hxd2_pos : 0 < xV (d - 2) θ0 := by linarith [hxV_gt1 (d - 2) (by omega)]
            have hxd2_le : xV (d - 2) θ0 ≤ (d : ℝ) - 1 := by
              rw [hxV_eq (d - 2)]
              have : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
              rw [this]; have h1 : 0 ≤ ((d : ℝ) - 1 - ((d : ℝ) - 2)) * D0 := mul_nonneg (by norm_num) hD0_nn; linarith
            have hinv : 1 / ((d : ℝ) - 1) ≤ 1 / xV (d - 2) θ0 := one_div_le_one_div_of_le hxd2_pos hxd2_le
            exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (le_of_lt hD0_pos))
        _ = (b2 - 1) * b2 / (y0 * ((d : ℝ) - 1)) := by
            field_simp [ne_of_gt hD0_pos, ne_of_gt hy0_pos, show (d : ℝ) - 1 ≠ 0 by linarith]
            rw [hy0_lin]; ring
    have hB1_le : B1 ≤ b2 / (y0 * (y0 - 1)) + (b2 - 1) * b2 / (y0 * ((d : ℝ) - 1)) := by linarith
    have hfac_nn : 0 ≤ ((r1 : ℝ) / b) * (2 / (b1 * b2)) * y0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hB1_le hfac_nn
    have hrhs_eq :
        ((r1 : ℝ) / b) * (2 / (b1 * b2)) * y0 * (b2 / (y0 * (y0 - 1)) + (b2 - 1) * b2 / (y0 * ((d : ℝ) - 1))) =
        2 * ((r1 : ℝ) / b * (1 / (b2 * x0 + (m : ℝ)) + (b1 - 2) / (b1 * ((d : ℝ) - 1)))) := by
      have hb21 : b2 - 1 = b1 - 2 := by linarith
      rw [hb21]
      field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hy0_pos,
        ne_of_gt hy0_m1_pos, show (d : ℝ) - 1 ≠ 0 by linarith, show b2 * x0 + (m : ℝ) ≠ 0 by positivity]
      rw [← hy0_id]; ring
    have hmono : 1 / (b2 * x0 + (m : ℝ)) ≤ 1 / (b2 * ((r1 : ℝ) / b + 1 / b) + (m : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hx0_ge_rho_plus (le_of_lt hb2_pos); linarith
    have hpoly := poly_c1_ge1 p q a c hp hq ha hc hac
    dsimp only at hpoly
    have h_b : 4 + p = b := by dsimp [p]; ring
    have h_m : 1 + q = (m : ℝ) := by dsimp [q]; ring
    have h_d : (4 + p) + (1 + q) = (d : ℝ) := by rw [h_b, h_m, hb_eq]; ring
    have h_b1 : (4 + p) - 1 = b1 := by rw [h_b, hb1_eq]
    have h_b2 : (4 + p) - 2 = b2 := by rw [h_b, hb2_eq]
    have h_rho : a / (a + c) = (r1 : ℝ) / b := by rw [hac_eq]
    rw [h_d, h_b1, h_b2, h_b, h_m, h_rho] at hpoly
    have hstep2 :
        (r1 : ℝ) / b * (1 / (b2 * x0 + (m : ℝ)) + (b1 - 2) / (b1 * ((d : ℝ) - 1))) ≤
        (1 + (r1 : ℝ) / b) / (d : ℝ) := by
      have := mul_le_mul_of_nonneg_left (show 1 / (b2 * x0 + (m : ℝ)) + (b1 - 2) / (b1 * ((d : ℝ) - 1)) ≤
        1 / (b2 * ((r1 : ℝ) / b + 1 / b) + (m : ℝ)) + (b1 - 2) / (b1 * ((d : ℝ) - 1)) by linarith)
        (div_nonneg hr1_nn (le_of_lt hb_pos))
      linarith
    have hgam_eq : gam = ((r1 : ℝ) / b) * (2 / (b1 * b2)) * y0 * B1 := rfl
    have hdiv_eq : 2 * (1 + (r1 : ℝ) / b) / (d : ℝ) = 2 * ((1 + (r1 : ℝ) / b) / (d : ℝ)) := by ring
    rw [hgam_eq, hdiv_eq]; linarith
  · replace hD1 : D0 < 1 := lt_of_not_ge hD1
    set uN : ℕ := min r0 e
    have hx0_gt_m : (m : ℝ) < x0 := by
      rw [hD0_eq, div_lt_one hb1_pos] at hD1; linarith [hb_eq, hb1_eq]
    have hnat_lt : m * (d - m) < r1 + uN := by
      have hr : (m : ℝ) * b < (r1 : ℝ) + (uN : ℝ) := by
        dsimp only [x0] at hx0_gt_m; rw [lt_div_iff₀ hb_pos] at hx0_gt_m; linarith
      have hr' : ((m * (d - m) : ℕ) : ℝ) < ((r1 + uN : ℕ) : ℝ) := by
        dsimp only [b] at hr; push_cast; linarith
      exact_mod_cast hr'
    have hnat_ge : m * (d - m) + 1 ≤ r1 + uN := by omega
    have hx0_ge_m_plus : (m : ℝ) + 1 / b ≤ x0 := by
      have hr : ((m * (d - m) + 1 : ℕ) : ℝ) ≤ ((r1 + uN : ℕ) : ℝ) := by exact_mod_cast hnat_ge
      have hmin_eq : ((min r0 e : ℕ) : ℝ) = (uN : ℝ) := rfl
      dsimp only [x0]; rw [le_div_iff₀ hb_pos, hmin_eq]
      have hmul_b : ((m : ℝ) + 1 / b) * b = (m : ℝ) * b + 1 := by field_simp [ne_of_gt hb_pos]
      rw [hmul_b]; dsimp only [b]; push_cast at hr; exact hr
    set z : ℝ := x0 - ((m : ℝ) + 1 / b)
    have hz : 0 ≤ z := by linarith
    set y1 : ℝ := xV (m + 2) θ0 with hy1_def
    have hy1_eq : y1 = y0 + D0 := by rw [hy1_def, hy0_def]; exact hxV_step (m + 1)
    have hy1_m1_eq : y1 - 1 = ((b2 - 1) * x0 + (d : ℝ) + (m : ℝ) - 1) / b1 := by
      rw [hy1_eq, hxV_m1_eq, hD0_eq]; field_simp [ne_of_gt hb1_pos]; rw [hb1_eq, hb2_eq, hb_eq]; ring
    have hy1_m1_pos : 0 < y1 - 1 := by linarith
    have htail :
        (∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))) ≤
        (b2 - 1) ^ 2 / ((y1 - 1) * ((d : ℝ) - 2)) := by
      have hterm : ∀ j ∈ Finset.Ico (m + 2) (d - 1),
          ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1)) ≤
          ((b2 - 1) / D0) * (1 / (xV j θ0 - 1) - 1 / (xV (j + 1) θ0 - 1)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hxj : 1 < xV j θ0 := hxV_gt1 j (by omega)
        have hxj1 : 1 < xV (j + 1) θ0 := hxV_gt1 (j + 1) (by omega)
        have hstep : xV (j + 1) θ0 = xV j θ0 + D0 := hxV_step j
        have hnum_le : (↑(d - 1 - j) : ℝ) ≤ b2 - 1 := by
          have hn : d - 1 - j ≤ d - m - 3 := by omega
          have hr : (↑(d - 1 - j) : ℝ) ≤ (↑(d - m - 3) : ℝ) := by exact_mod_cast hn
          have h3 : (↑(d - m - 3) : ℝ) = b2 - 1 := by
            dsimp [b2]
            have : d - m - 3 = (d - m - 2) - 1 := by omega
            rw [this, Nat.cast_sub (by omega : 1 ≤ d - m - 2)]; simp
          linarith
        have hinv : 1 / (xV j θ0 * (xV j θ0 - 1)) ≤ 1 / ((xV (j + 1) θ0 - 1) * (xV j θ0 - 1)) :=
          one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
            (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        have hid : (1 / D0) * (1 / (xV j θ0 - 1) - 1 / (xV (j + 1) θ0 - 1)) =
            1 / ((xV (j + 1) θ0 - 1) * (xV j θ0 - 1)) := by
          field_simp [ne_of_gt hD0_pos, show xV j θ0 - 1 ≠ 0 by linarith, show xV (j + 1) θ0 - 1 ≠ 0 by linarith]
          linarith
        calc ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
            = ↑(d - 1 - j) * (1 / (xV j θ0 * (xV j θ0 - 1))) := by ring
          _ ≤ (b2 - 1) * (1 / ((xV (j + 1) θ0 - 1) * (xV j θ0 - 1))) :=
              mul_le_mul hnum_le hinv (by positivity) (by linarith)
          _ = ((b2 - 1) / D0) * (1 / (xV j θ0 - 1) - 1 / (xV (j + 1) θ0 - 1)) := by rw [← hid]; ring
      calc (∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1)))
          ≤ ∑ j ∈ Finset.Ico (m + 2) (d - 1), ((b2 - 1) / D0) * (1 / (xV j θ0 - 1) - 1 / (xV (j + 1) θ0 - 1)) :=
            Finset.sum_le_sum hterm
        _ = ((b2 - 1) / D0) * ∑ j ∈ Finset.Ico (m + 2) (d - 1), (1 / (xV j θ0 - 1) - 1 / (xV (j + 1) θ0 - 1)) := by
            rw [← Finset.mul_sum]
        _ = ((b2 - 1) / D0) * (1 / (y1 - 1) - 1 / (xV (d - 1) θ0 - 1)) := by
            rw [sum_Ico_telescope (fun j => 1 / (xV j θ0 - 1)) (by omega : m + 2 ≤ d - 1), ← hy1_def]
        _ = (b2 - 1) ^ 2 / ((y1 - 1) * ((d : ℝ) - 2)) := by
            have hxd1 : xV (d - 1) θ0 = (d : ℝ) - 1 := by
              rw [hxV_eq (d - 1), Nat.cast_sub (by omega : 1 ≤ d)]; simp
            have hy1_lin : y1 = ((d : ℝ) - 1) - (b2 - 1) * D0 := by
              rw [hy1_def, hxV_eq (m + 2)]; push_cast
              rw [show (d : ℝ) - 1 - ((m : ℝ) + 2) = b2 - 1 by linarith [hb_eq, hb2_eq]]
            rw [hxd1, show ((d : ℝ) - 1) - 1 = (d : ℝ) - 2 by ring]
            field_simp [ne_of_gt hD0_pos, ne_of_gt hy1_m1_pos, show (d : ℝ) - 2 ≠ 0 by linarith]
            rw [hy1_lin]; ring
    have hB1_le : B1 ≤ b2 / (y0 * (y0 - 1)) + (b2 - 1) ^ 2 / ((y1 - 1) * ((d : ℝ) - 2)) := by linarith
    have hfac_nn : 0 ≤ ((r1 : ℝ) / b) * (2 / (b1 * b2)) * y0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hB1_le hfac_nn
    have hrhs_eq :
        ((r1 : ℝ) / b) * (2 / (b1 * b2)) * y0 * (b2 / (y0 * (y0 - 1)) + (b2 - 1) ^ 2 / ((y1 - 1) * ((d : ℝ) - 2))) =
        2 * ((r1 : ℝ) / b * (1 / (b2 * x0 + (m : ℝ)) + y0 * (b2 - 1) ^ 2 / (b1 * b2 * (y1 - 1) * ((d : ℝ) - 2)))) := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hy0_pos,
        ne_of_gt hy0_m1_pos, ne_of_gt hy1_m1_pos, show (d : ℝ) - 2 ≠ 0 by linarith, show b2 * x0 + (m : ℝ) ≠ 0 by positivity]
      rw [← hy0_id]; ring
    have hpoly := poly_c1_lt1 p q a c z hp hq ha hc hz hac
    dsimp only at hpoly
    have h_b : 4 + p = b := by dsimp [p]; ring
    have h_m : 1 + q = (m : ℝ) := by dsimp [q]; ring
    have h_d : (4 + p) + (1 + q) = (d : ℝ) := by rw [h_b, h_m, hb_eq]; ring
    have h_b1 : (4 + p) - 1 = b1 := by rw [h_b, hb1_eq]
    have h_b2 : (4 + p) - 2 = b2 := by rw [h_b, hb2_eq]
    have h_rho : a / (a + c) = (r1 : ℝ) / b := by rw [hac_eq]
    have h_x0 : (m : ℝ) + 1 / b + z = x0 := by dsimp [z]; ring
    rw [h_d, h_b1, h_b2, h_b, h_m, h_rho, h_x0, ← hxV_m1_eq, ← hy1_m1_eq] at hpoly
    have hgam_eq : gam = ((r1 : ℝ) / b) * (2 / (b1 * b2)) * y0 * B1 := rfl
    have hdiv_eq : 2 * (1 + (r1 : ℝ) / b) / (d : ℝ) = 2 * ((1 + (r1 : ℝ) / b) / (d : ℝ)) := by ring
    rw [hgam_eq, hdiv_eq]; linarith

set_option maxHeartbeats 600000 in
private lemma clause2 (d m r1 r0 e k : ℕ) (gam : ℝ) (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgap : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hkd : k ≤ d - 3)
    (hgam_nn : 0 ≤ gam)
    (hgam_ub : gam ≤ 2 * (1 + (r1 : ℝ) / ↑(d - m)) / d) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let θ0 : ℝ := (((r1 : ℝ) + ↑(min r0 e)) / b - m) / b1
    let xV : ℕ → ℝ → ℝ := fun j θ => (j : ℝ) + θ * ((d : ℝ) - 1 - j)
    let μR : ℕ → ℝ → ℝ := fun j θ => ↑(d - j) * xV j θ
    let cF : ℕ → ℝ := fun j =>
      let s := ↑(d - j - 1) / b1
      gam + (9 / 10 - gam) * (1 - 3 / 10 * s - 7 / 10 * s ^ 3)
    μR (k + 1) θ0 < μR (k + 2) θ0 → 0 < μR (k + 1) θ0 * cF (k + 1) - cF k * μR (k + 2) θ0 := by
  intro b b1 θ0 xV μR cF hmu_lt
  obtain ⟨hb_eq, hb1_eq, hb2_eq, _, hb_pos, hb1_pos, hb2_pos, hD0_eq, hx0_gt_23, hx0_le, hD0_nn, hx0_ge_rho_plus⟩ :=
    basic_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap
  set x0 : ℝ := ((r1 : ℝ) + ↑(min r0 e)) / b
  set D0 : ℝ := 1 - θ0
  change b = (d : ℝ) - (m : ℝ) at hb_eq
  change b1 = b - 1 at hb1_eq
  change 0 < b at hb_pos; change 0 < b1 at hb1_pos
  change D0 = ((d : ℝ) - 1 - x0) / b1 at hD0_eq
  change (r1 : ℝ) / b + 1 / b ≤ x0 at hx0_ge_rho_plus
  change gam ≤ 2 * (1 + (r1 : ℝ) / b) / (d : ℝ) at hgam_ub
  have hd_ge8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr1_le_b : (r1 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hr1
  have hxV_eq : ∀ j : ℕ, xV j θ0 = ((d : ℝ) - 1) - ((d : ℝ) - 1 - (j : ℝ)) * D0 := by
    intro j; dsimp only [xV, D0]; ring
  set tN : ℕ := d - 1 - k
  have htN_ge2 : 2 ≤ tN := by omega
  have htN_le_b1 : tN ≤ d - m - 1 := by omega
  set t : ℝ := (tN : ℝ)
  have ht_eq : t = (d : ℝ) - 1 - (k : ℝ) := by
    dsimp [t, tN]; rw [Nat.cast_sub (by omega : k ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]; simp
  have hmu1_eq : μR (k + 1) θ0 = t * (((d : ℝ) - 1) - (t - 1) * D0) := by
    dsimp only [μR]; rw [hxV_eq (k + 1)]
    have h1 : (↑(d - (k + 1)) : ℝ) = t := by dsimp [t, tN]; congr 1; omega
    rw [h1]; push_cast; rw [show (d : ℝ) - 1 - ((k : ℝ) + 1) = t - 1 by linarith]
  have hmu2_eq : μR (k + 2) θ0 = (t - 1) * (((d : ℝ) - 1) - (t - 2) * D0) := by
    dsimp only [μR]; rw [hxV_eq (k + 2)]
    have h1 : (↑(d - (k + 2)) : ℝ) = t - 1 := by
      dsimp [t, tN]; have : d - (k + 2) = (d - 1 - k) - 1 := by omega
      rw [this, Nat.cast_sub (by omega : 1 ≤ d - 1 - k)]; simp
    rw [h1]; push_cast; rw [show (d : ℝ) - 1 - ((k : ℝ) + 2) = t - 2 by linarith]
  have hs0_eq : (↑(d - k - 1) : ℝ) / b1 = t / b1 := by
    have : d - k - 1 = tN := by omega
    rw [this]
  have hs1_eq : (↑(d - (k + 1) - 1) : ℝ) / b1 = (t - 1) / b1 := by
    have : d - (k + 1) - 1 = tN - 1 := by omega
    dsimp only [t]; rw [this, Nat.cast_sub (by omega : 1 ≤ tN)]; simp
  have hD0_lt : D0 < ((d : ℝ) - 1) / b1 := by
    rw [hD0_eq]; exact div_lt_div_of_pos_right (by linarith) hb1_pos
  have h_2tD : (d : ℝ) - 1 < 2 * (t - 1) * D0 := by
    rw [hmu1_eq, hmu2_eq] at hmu_lt
    have hsub : t * (((d : ℝ) - 1) - (t - 1) * D0) - (t - 1) * (((d : ℝ) - 1) - (t - 2) * D0) =
      ((d : ℝ) - 1) - 2 * (t - 1) * D0 := by ring
    linarith
  have hb1_lt_2t : d - m - 1 < 2 * (tN - 1) := by
    have hr : b1 < 2 * (t - 1) := by
      have ht1 : 0 < 2 * (t - 1) := by
        have : (2 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast htN_ge2
        linarith
      have h1 : (d : ℝ) - 1 < 2 * (t - 1) * (((d : ℝ) - 1) / b1) :=
        lt_trans h_2tD (mul_lt_mul_of_pos_left hD0_lt ht1)
      have h2 : ((d : ℝ) - 1) * b1 < 2 * (t - 1) * ((d : ℝ) - 1) := by
        have hmul := mul_lt_mul_of_pos_right h1 hb1_pos
        have hcancel : 2 * (t - 1) * (((d : ℝ) - 1) / b1) * b1 = 2 * (t - 1) * ((d : ℝ) - 1) := by
          field_simp [ne_of_gt hb1_pos]
        linarith
      exact lt_of_mul_lt_mul_right (by linarith : b1 * ((d : ℝ) - 1) < (2 * (t - 1)) * ((d : ℝ) - 1)) (by linarith)
    have hr' : ((d - m - 1 : ℕ) : ℝ) < ((2 * (tN - 1) : ℕ) : ℝ) := by
      dsimp only [b1, t] at hr
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ tN)]
      push_cast; linarith only [hr]
    exact_mod_cast hr'
  set w1N : ℕ := (d - m - 1) - tN
  set w2N : ℕ := 2 * (tN - 1) - (d - m - 1) - 1
  have htN_rep : tN = w1N + w2N + 3 := by omega
  have hb1N_rep : d - m - 1 = 2 * w1N + w2N + 3 := by omega
  set w1 : ℝ := (w1N : ℝ)
  set w2 : ℝ := (w2N : ℝ)
  set q : ℝ := (m : ℝ) - 1
  have hw1 : 0 ≤ w1 := Nat.cast_nonneg w1N
  have hw2 : 0 ≤ w2 := Nat.cast_nonneg w2N
  have hq : 0 ≤ q := by linarith
  have ht_w : t = w1 + w2 + 3 := by dsimp [t, w1, w2]; rw [htN_rep]; push_cast; ring
  have hb1_w : b1 = 2 * w1 + w2 + 3 := by dsimp [b1, w1, w2]; rw [hb1N_rep]; push_cast; ring
  have hd_w : (d : ℝ) = b1 + 2 + q := by linarith [hb_eq, hb1_eq]
  have hmu1_pos : 0 < μR (k + 1) θ0 := by
    rw [hmu1_eq]
    have ht_pos : 0 < t := by rw [ht_w]; linarith
    have hx_pos : 0 < ((d : ℝ) - 1) - (t - 1) * D0 := by
      have h1 : (t - 1) * D0 ≤ b1 * D0 := mul_le_mul_of_nonneg_right (by rw [ht_w, hb1_w]; linarith) hD0_nn
      have h2 : b1 * D0 = (d : ℝ) - 1 - x0 := by rw [hD0_eq]; field_simp [ne_of_gt hb1_pos]
      linarith
    exact mul_pos ht_pos hx_pos
  have hmono_step : ∀ (gam_hi D_hi : ℝ),
      gam ≤ gam_hi → gam_hi ≤ 9 / 10 → D0 ≤ D_hi →
      let s0 := t / b1
      let s1 := (t - 1) / b1
      let c0 := gam_hi + (9 / 10 - gam_hi) * (1 - 3 / 10 * s0 - 7 / 10 * s0 ^ 3)
      let c1 := gam_hi + (9 / 10 - gam_hi) * (1 - 3 / 10 * s1 - 7 / 10 * s1 ^ 3)
      let mu1 := t * (((d : ℝ) - 1) - (t - 1) * D_hi)
      let mu2 := (t - 1) * (((d : ℝ) - 1) - (t - 2) * D_hi)
      mu1 * c1 - c0 * mu2 ≤ μR (k + 1) θ0 * cF (k + 1) - cF k * μR (k + 2) θ0 := by
    intro gam_hi D_hi hgam_le hgam_lt9 hD_le s0 s1 c0 c1 mu1 mu2
    have hs0_le1 : s0 ≤ 1 := by dsimp only [s0]; rw [div_le_one hb1_pos, ht_w, hb1_w]; linarith
    have hs1_nn : 0 ≤ s1 := by dsimp only [s1]; exact div_nonneg (by rw [ht_w]; linarith) (le_of_lt hb1_pos)
    have hs1_lt_s0 : s1 < s0 := by dsimp only [s0, s1]; exact div_lt_div_of_pos_right (by linarith) hb1_pos
    have h1mp : 0 ≤ 3 / 10 * s1 + 7 / 10 * s1 ^ 3 :=
      add_nonneg (mul_nonneg (by norm_num) hs1_nn) (mul_nonneg (by norm_num) (pow_nonneg hs1_nn 3))
    have h1mp_lt : 3 / 10 * s1 + 7 / 10 * s1 ^ 3 < 3 / 10 * s0 + 7 / 10 * s0 ^ 3 := by
      have hcube : s1 ^ 3 < s0 ^ 3 := pow_lt_pow_left₀ hs1_lt_s0 hs1_nn (by norm_num)
      linarith
    have hA : μR (k + 1) θ0 * c1 - c0 * μR (k + 2) θ0 ≤ μR (k + 1) θ0 * cF (k + 1) - cF k * μR (k + 2) θ0 := by
      have hdiff :
          (μR (k + 1) θ0 * cF (k + 1) - cF k * μR (k + 2) θ0) - (μR (k + 1) θ0 * c1 - c0 * μR (k + 2) θ0) =
          (gam_hi - gam) * (μR (k + 2) θ0 * (3 / 10 * s0 + 7 / 10 * s0 ^ 3) -
            μR (k + 1) θ0 * (3 / 10 * s1 + 7 / 10 * s1 ^ 3)) := by
        dsimp only [cF, c0, c1, s0, s1]; rw [hs0_eq, hs1_eq]; ring
      have hcoeff : 0 ≤ μR (k + 2) θ0 * (3 / 10 * s0 + 7 / 10 * s0 ^ 3) -
          μR (k + 1) θ0 * (3 / 10 * s1 + 7 / 10 * s1 ^ 3) := by
        have := mul_le_mul (le_of_lt hmu_lt) (le_of_lt h1mp_lt) h1mp (by linarith)
        linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hgam_le) hcoeff
      linarith
    have hB : mu1 * c1 - c0 * mu2 ≤ μR (k + 1) θ0 * c1 - c0 * μR (k + 2) θ0 := by
      have hdiff :
          (μR (k + 1) θ0 * c1 - c0 * μR (k + 2) θ0) - (mu1 * c1 - c0 * mu2) =
          (D_hi - D0) * (t - 1) * (t * c1 - (t - 2) * c0) := by
        rw [hmu1_eq, hmu2_eq]; dsimp only [mu1, mu2]; ring
      have hp0_nn : 0 ≤ 1 - 3 / 10 * s0 - 7 / 10 * s0 ^ 3 := by
        have hcube : s0 ^ 3 ≤ 1 := pow_le_one₀ (by linarith) hs0_le1
        linarith
      have hc0_nn : 0 ≤ c0 := by
        dsimp only [c0]; exact add_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hgam_lt9) hp0_nn)
      have hc0_le_c1 : c0 ≤ c1 := by
        dsimp only [c0, c1]
        have := mul_le_mul_of_nonneg_left (show 1 - 3 / 10 * s0 - 7 / 10 * s0 ^ 3 ≤ 1 - 3 / 10 * s1 - 7 / 10 * s1 ^ 3 by linarith)
          (sub_nonneg.mpr hgam_lt9)
        linarith
      have htc : 0 ≤ t * c1 - (t - 2) * c0 := by
        have ht_ge3 : 3 ≤ t := by rw [ht_w]; linarith
        have := mul_le_mul (show t - 2 ≤ t by linarith) hc0_le_c1 hc0_nn (by linarith)
        linarith
      have ht1_nn : 0 ≤ t - 1 := by rw [ht_w]; linarith
      have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr hD_le) ht1_nn) htc
      linarith
    linarith
  rcases le_or_gt ((r1 : ℝ) / b) (2 / 3) with hrho_le | hrho_gt
  · have hgam_le : gam ≤ 10 / (3 * (d : ℝ)) := by
      have h3d : 0 < 3 * (d : ℝ) := by linarith only [hd_pos]
      have hle : 2 * (1 + (r1 : ℝ) / b) / (d : ℝ) ≤ 10 / (3 * (d : ℝ)) := by
        rw [div_le_div_iff₀ hd_pos h3d]
        have hmul := mul_le_mul_of_nonneg_right
          (show 2 * (1 + (r1 : ℝ) / b) * 3 ≤ 10 by linarith only [hrho_le]) (le_of_lt hd_pos)
        linarith only [hmul]
      exact le_trans hgam_ub hle
    have hD_le : D0 ≤ ((d : ℝ) - 1 - 2 / 3) / b1 := by
      rw [hD0_eq]; exact div_le_div_of_nonneg_right (by linarith only [hx0_gt_23]) (le_of_lt hb1_pos)
    have hgam_le9 : 10 / (3 * (d : ℝ)) ≤ 9 / 10 := by
      rw [div_le_iff₀ (show 0 < 3 * (d : ℝ) by linarith only [hd_pos])]; linarith only [hd_ge8]
    have hstep := hmono_step (10 / (3 * (d : ℝ))) (((d : ℝ) - 1 - 2 / 3) / b1) hgam_le hgam_le9 hD_le
    have hpoly := poly_c2_2a w1 w2 q hw1 hw2 hq
    dsimp only at hpoly hstep
    rw [← ht_w, ← hb1_w, ← hd_w] at hpoly
    exact lt_of_lt_of_le hpoly hstep
  · set rho : ℝ := (r1 : ℝ) / b
    have hrho_le1 : rho ≤ 1 := by dsimp [rho]; rw [div_le_one hb_pos]; exact hr1_le_b
    set u1 : ℝ := 1 - rho
    set u2 : ℝ := rho - 2 / 3
    have hu1 : 0 ≤ u1 := by dsimp [u1]; linarith only [hrho_le1]
    have hu2 : 0 ≤ u2 := by dsimp [u2]; linarith only [hrho_gt]
    have hu_pos : 0 < u1 + u2 := by dsimp [u1, u2]; linarith only []
    have hrho_conv : ((2 : ℝ) / 3 * u1 + u2) / (u1 + u2) = rho := by
      dsimp [u1, u2]; field_simp; ring
    have hD_le : D0 ≤ ((d : ℝ) - 1 - rho) / b1 := by
      rw [hD0_eq]
      have h1b : 0 < 1 / b := div_pos (by norm_num : (0 : ℝ) < 1) hb_pos
      exact div_le_div_of_nonneg_right (by linarith only [hx0_ge_rho_plus, h1b]) (le_of_lt hb1_pos)
    have hgam_le9 : 2 * (1 + rho) / (d : ℝ) ≤ 9 / 10 := by
      rw [div_le_iff₀ hd_pos]; linarith only [hrho_le1, hd_ge8]
    have hgam_ub' : gam ≤ 2 * (1 + rho) / (d : ℝ) := hgam_ub
    have hstep := hmono_step (2 * (1 + rho) / (d : ℝ)) (((d : ℝ) - 1 - rho) / b1) hgam_ub' hgam_le9 hD_le
    have hpoly := poly_c2_2b w1 w2 q u1 u2 hw1 hw2 hq hu1 hu2 hu_pos
    dsimp only at hpoly hstep
    rw [← ht_w, ← hb1_w, ← hd_w, hrho_conv] at hpoly
    exact lt_of_lt_of_le hpoly hstep

set_option maxHeartbeats 600000 in
private lemma clause3 (d m r1 r0 e j : ℕ) (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgap : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmj : m ≤ j) (hj4 : j + 4 ≤ d) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let θ0 : ℝ := (((r1 : ℝ) + ↑(min r0 e)) / b - m) / b1
    let θW : ℝ := min 1 (θ0 + ↑(d - 2) / (b * b1))
    let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
    let rR : ℕ → ℝ → ℝ := fun k θ => ↑(d - k) * (xV k θ - 1) - ↑(d - 2)
    let qR : ℕ → ℝ → ℝ := fun k θ => ↑(d - k - 1) * xV k θ
    rR (j + 2) θ0 < rR j θW →
    1 - 3 / b ^ 2 ≤ (qR j θW / rR j θW) / (qR (j + 2) θ0 / rR (j + 2) θ0) := by
  intro b b1 θ0 θW xV rR qR hrR_lt
  obtain ⟨hb_eq, hb1_eq, hb2_eq, _, hb_pos, hb1_pos, hb2_pos, hD0_eq, hx0_gt_23, hx0_le, hD0_nn, _⟩ :=
    basic_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap
  set b2 : ℝ := ↑(d - m - 2)
  set x0 : ℝ := ((r1 : ℝ) + ↑(min r0 e)) / b
  set D0 : ℝ := 1 - θ0
  change b = (d : ℝ) - (m : ℝ) at hb_eq
  change b1 = b - 1 at hb1_eq
  change b2 = b - 2 at hb2_eq
  change 0 < b at hb_pos; change 0 < b1 at hb1_pos; change 0 < b2 at hb2_pos
  change D0 = ((d : ℝ) - 1 - x0) / b1 at hD0_eq
  have hx0_pos : 0 < x0 := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hxV_eq : ∀ k : ℕ, xV k θ0 = ((d : ℝ) - 1) - ((d : ℝ) - 1 - (k : ℝ)) * D0 := by
    intro k; dsimp only [xV, D0]; ring
  set tN : ℕ := d - 1 - j
  have htN_ge3 : 3 ≤ tN := by omega
  have htN_le_b1 : tN ≤ d - m - 1 := by omega
  set t : ℝ := (tN : ℝ)
  have ht_eq : t = (d : ℝ) - 1 - (j : ℝ) := by
    dsimp [t, tN]; rw [Nat.cast_sub (by omega : j ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]; simp
  set uN3 : ℕ := m - 1
  set vN : ℕ := tN - 3
  set wN : ℕ := (d - m - 1) - tN
  set u : ℝ := (uN3 : ℝ)
  set v : ℝ := (vN : ℝ)
  set w : ℝ := (wN : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg uN3
  have hv : 0 ≤ v := Nat.cast_nonneg vN
  have hw : 0 ≤ w := Nat.cast_nonneg wN
  have ht_vw : t = v + 3 := by
    have : tN = vN + 3 := by omega
    dsimp [t, v]; rw [this]; push_cast; ring
  have hb_vw : b = v + w + 4 := by
    have : d - m = vN + wN + 4 := by omega
    dsimp [b, v, w]; rw [this]; push_cast; ring
  have hd_uvw : (d : ℝ) = b + u + 1 := by
    have : d = (d - m) + uN3 + 1 := by omega
    rw [this]; push_cast; rfl
  set eps : ℝ := ((d : ℝ) - 2) / (b * b1)
  have heps_eq : ↑(d - 2) / (b * b1) = eps := by
    dsimp [eps]; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
  set DW : ℝ := 1 - θW
  have hDW_eq : DW = max 0 (D0 - eps) := by
    dsimp only [DW, θW, D0]; rw [heps_eq]
    rcases le_or_gt 1 (θ0 + eps) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]; ring
  set den0 : ℝ := ((d : ℝ) - 2) - (t - 1) * D0
  set denW : ℝ := ((d : ℝ) - 2) - (t + 1) * DW
  have hden0_pos : 0 < den0 := by
    have hle : t - 1 ≤ b2 := by
      have : tN - 1 ≤ d - m - 2 := by omega
      have hr : ((tN - 1 : ℕ) : ℝ) ≤ ((d - m - 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ tN)] at hr
      dsimp only [b2, t]; push_cast at hr ⊢; linarith
    have hb1_den0 : b1 * (((d : ℝ) - 2) - b2 * D0) = b2 * x0 + (m : ℝ) := by
      rw [hD0_eq]; field_simp [ne_of_gt hb1_pos]; rw [hb1_eq, hb2_eq, hb_eq]; ring
    have h1 : 0 < ((d : ℝ) - 2) - b2 * D0 := by
      have hpos : 0 < b1 * (((d : ℝ) - 2) - b2 * D0) := by rw [hb1_den0]; positivity
      exact pos_of_mul_pos_right hpos (le_of_lt hb1_pos)
    have h2 : (t - 1) * D0 ≤ b2 * D0 := mul_le_mul_of_nonneg_right hle hD0_nn
    dsimp only [den0]; linarith
  have hq0_eq : qR (j + 2) θ0 = (t - 2) * (den0 + 1 + D0) := by
    dsimp only [qR, den0]; rw [hxV_eq (j + 2)]
    have h1 : (↑(d - (j + 2) - 1) : ℝ) = t - 2 := by
      have : d - (j + 2) - 1 = tN - 2 := by omega
      dsimp [t]; rw [this, Nat.cast_sub (by omega : 2 ≤ tN)]; simp
    rw [h1]; push_cast; rw [show (d : ℝ) - 1 - ((j : ℝ) + 2) = t - 2 by linarith]; ring
  have hr0_eq : rR (j + 2) θ0 = (t - 2) * den0 := by
    dsimp only [rR, den0]; rw [hxV_eq (j + 2)]
    have h1 : (↑(d - (j + 2)) : ℝ) = t - 1 := by
      have : d - (j + 2) = tN - 1 := by omega
      dsimp [t]; rw [this, Nat.cast_sub (by omega : 1 ≤ tN)]; simp
    have h2 : (↑(d - 2) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
    rw [h1, h2]; push_cast; rw [show (d : ℝ) - 1 - ((j : ℝ) + 2) = t - 2 by linarith]; ring
  have hxVj_W : xV j θW = ((d : ℝ) - 1) - t * DW := by
    have hθW_eq : θW = 1 - DW := by dsimp only [DW]; ring
    dsimp only [xV]; rw [hθW_eq, ht_eq]; ring
  have hqW_eq : qR j θW = t * (denW + 1 + DW) := by
    dsimp only [qR, denW]; rw [hxVj_W]
    have h1 : (↑(d - j - 1) : ℝ) = t := by dsimp only [t]; congr 1; omega
    rw [h1]; ring
  have hrW_eq : rR j θW = t * denW := by
    dsimp only [rR, denW]; rw [hxVj_W]
    have h1 : (↑(d - j) : ℝ) = t + 1 := by
      have : d - j = tN + 1 := by omega
      dsimp [t]; rw [this]; push_cast; ring
    have h2 : (↑(d - 2) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
    rw [h1, h2]; ring
  have ht_ge3 : (3 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast htN_ge3
  have hr0_pos : 0 < rR (j + 2) θ0 := by rw [hr0_eq]; exact mul_pos (by linarith) hden0_pos
  have hrW_pos : 0 < rR j θW := lt_trans hr0_pos hrR_lt
  have hdenW_pos : 0 < denW := by rw [hrW_eq] at hrW_pos; exact pos_of_mul_pos_right hrW_pos (by linarith)
  have hq0_fac_pos : 0 < den0 + 1 + D0 := by linarith
  have hrat_W : qR j θW / rR j θW = (denW + 1 + DW) / denW := by
    rw [hqW_eq, hrW_eq]; exact mul_div_mul_left _ _ (by linarith)
  have hrat_0 : qR (j + 2) θ0 / rR (j + 2) θ0 = (den0 + 1 + D0) / den0 := by
    rw [hq0_eq, hr0_eq]; exact mul_div_mul_left _ _ (by linarith)
  rw [hrat_W, hrat_0]
  have hmain_ineq : 0 ≤ 3 * denW * (den0 + 1 + D0) - b ^ 2 * ((1 + D0) * denW - (1 + DW) * den0) := by
    have hnum_id : (1 + D0) * denW - (1 + DW) * den0 =
        ((d : ℝ) + t - 3) * (D0 - DW) - 2 * DW * (1 + D0) := by
      dsimp only [denW, den0]; ring
    rw [hnum_id]
    rcases le_or_gt D0 eps with hle | hgt
    · have hDW0 : DW = 0 := by rw [hDW_eq]; exact max_eq_left (by linarith)
      have hdenW0 : denW = (d : ℝ) - 2 := by dsimp only [denW]; rw [hDW0]; ring
      rw [hDW0, hdenW0]
      have hpoly := poly_c3_dw0 u v w D0 hu hv hw hD0_nn (by
        have : (v + w + u + 3) / ((v + w + 4) * (v + w + 3)) = eps := by
          dsimp only [eps]; rw [hb1_eq, hd_uvw, hb_vw]; ring
        rw [this]; exact hle)
      dsimp only at hpoly
      have h_t : v + 3 = t := by linarith
      have h_b : v + w + 4 = b := by linarith
      have h_d : (v + w + 4) + u + 1 = (d : ℝ) := by linarith
      rw [h_d, h_t, h_b] at hpoly
      dsimp only [den0]; linarith
    · have hDWp : DW = D0 - eps := by rw [hDW_eq]; exact max_eq_right (by linarith)
      have hD0_eq_p : D0 = DW + eps := by linarith
      have hpoly := poly_c3_quad u v w DW hu hv hw
      dsimp only at hpoly
      have h_t : v + 3 = t := by linarith
      have h_b : v + w + 4 = b := by linarith
      have h_d : (v + w + 4) + u + 1 = (d : ℝ) := by linarith
      have h_b1 : b - 1 = b1 := by linarith
      have h_eps : ((d : ℝ) - 2) / (b * b1) = eps := rfl
      rw [h_d, h_t, h_b, h_b1, h_eps, ← hD0_eq_p] at hpoly
      have h_denW : (d : ℝ) - 2 - (t + 1) * DW = denW := rfl
      have h_den0 : (d : ℝ) - 2 - (t - 1) * D0 = den0 := rfl
      rw [h_denW, h_den0] at hpoly
      rw [show D0 - DW = eps by linarith]; linarith
  have hb2_pos' : 0 < b ^ 2 := by positivity
  have hden_pos : 0 < denW * (den0 + 1 + D0) := mul_pos hdenW_pos hq0_fac_pos
  rw [← sub_nonneg]
  have hsimp :
      ((denW + 1 + DW) / denW) / ((den0 + 1 + D0) / den0) - (1 - 3 / b ^ 2) =
      (3 * denW * (den0 + 1 + D0) - b ^ 2 * ((1 + D0) * denW - (1 + DW) * den0)) /
      (b ^ 2 * (denW * (den0 + 1 + D0))) := by
    field_simp [ne_of_gt hb2_pos', ne_of_gt hdenW_pos, ne_of_gt hq0_fac_pos, ne_of_gt hden0_pos]
    ring
  rw [hsimp]
  exact div_nonneg hmain_ineq (le_of_lt (mul_pos hb2_pos' hden_pos))

end OMA.MO264127R1H2R1H1

theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1.H1 := by
  intro d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap
  refine ⟨?_, ?_, ?_⟩
  · intro hb4 hy0_lt
    exact OMA.MO264127R1H2R1H1.clause1 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap hb4 hy0_lt
  · intro k hmk hkd hgam_ub hmu_lt
    have hgam_nn : 0 ≤
        ((r1 : ℝ) / ↑(d - m)) * (2 / (↑(d - m - 1) * ↑(d - m - 2))) *
        ((↑(m + 1) : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - ↑(m + 1))) *
        (∑ j ∈ Finset.Ico (m + 1) (d - 1),
          ↑(d - 1 - j) /
            (((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) *
             (((j : ℝ) + ((((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - ↑m) / ↑(d - m - 1)) * ((d : ℝ) - 1 - j)) - 1))) := by
      obtain ⟨hb_eq, hb1_eq, hb2_eq, _, hb_pos, hb1_pos, hb2_pos, hD0_eq, hx0_gt_23, hx0_le, hD0_nn, _⟩ :=
        OMA.MO264127R1H2R1H1.basic_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hgap
      set b : ℝ := ↑(d - m)
      set b1 : ℝ := ↑(d - m - 1)
      set b2 : ℝ := ↑(d - m - 2)
      set x0 : ℝ := ((r1 : ℝ) + ↑(min r0 e)) / b
      set θ0 : ℝ := (x0 - ↑m) / b1
      set D0 : ℝ := 1 - θ0
      have hxV_gt1 : ∀ j, m + 1 ≤ j → 1 < (j : ℝ) + θ0 * ((d : ℝ) - 1 - j) := by
        intro j hj
        have hlin : (j : ℝ) + θ0 * ((d : ℝ) - 1 - j) = ((d : ℝ) - 1) - ((d : ℝ) - 1 - j) * D0 := by
          dsimp only [D0]; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) - 1 = (b2 * x0 + (m : ℝ)) / b1 := by
          have h1 : ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) = ((d : ℝ) - 1) - ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) * D0 := by
            dsimp only [D0]; ring
          rw [h1, hD0_eq]; push_cast; field_simp [ne_of_gt hb1_pos]; rw [hb1_eq, hb2_eq, hb_eq]; ring
        have hpos1 : 0 < (b2 * x0 + (m : ℝ)) / b1 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have : 0 < x0 := by linarith
          positivity
        have hjr : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hstep : ((d : ℝ) - 1 - (j : ℝ)) * D0 ≤ ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) * D0 :=
          mul_le_mul_of_nonneg_right (by linarith) hD0_nn
        have hm1_lin : ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) = ((d : ℝ) - 1) - ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) * D0 := by
          dsimp only [D0]; ring
        linarith
      have hB1_nn : 0 ≤ ∑ j ∈ Finset.Ico (m + 1) (d - 1),
          ↑(d - 1 - j) / (((j : ℝ) + θ0 * ((d : ℝ) - 1 - j)) * (((j : ℝ) + θ0 * ((d : ℝ) - 1 - j)) - 1)) := by
        refine Finset.sum_nonneg fun j hj => ?_
        have hxj := hxV_gt1 j (Finset.mem_Ico.mp hj).1
        exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
      have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) + θ0 * ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) := by
        linarith [hxV_gt1 (m + 1) le_rfl]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos))
        (div_nonneg (by norm_num) (mul_nonneg (le_of_lt hb1_pos) (le_of_lt hb2_pos)))) (le_of_lt hm1_pos)) hB1_nn
    exact OMA.MO264127R1H2R1H1.clause2 d m r1 r0 e k _ hd hm hmd hr1 hr0 he hr1e hgap hmk hkd hgam_nn hgam_ub hmu_lt
  · intro j hmj hj4 hrR_lt
    exact OMA.MO264127R1H2R1H1.clause3 d m r1 r0 e j hd hm hmd hr1 hr0 he hr1e hgap hmj hj4 hrR_lt
