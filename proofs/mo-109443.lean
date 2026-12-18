import OMAStatements.S_mo_109443
import Mathlib

-- Problem: Fourier transform of $e^{it|\xi|^{\alpha}}$
-- Upstream: formal-conjectures statements/mo-109443.lean:0 (declaration OMA.S_mo_109443.main)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter MeasureTheory Set GaussianFourier
open scoped SchwartzMap Topology InnerProductSpace ENNReal

namespace OMA.S_mo_109443.Proof

private lemma hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / t) (-c / x ^ 2) x := by
  have h : HasDerivAt (fun t : ℝ => c * t⁻¹) (c * -(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx).const_mul c
  have heq : c * -(x ^ 2)⁻¹ = -c / x ^ 2 := by ring
  simpa only [div_eq_mul_inv, heq] using h

private lemma injOn_const_div {c : ℝ} (hc : 0 < c) : InjOn (fun x : ℝ => c / x) (Ioi 0) := by
  intro x hx y hy h
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have h' : c / x * (x * y) = c / y * (x * y) := congrArg (· * (x * y)) h
  have h1 : c / x * (x * y) = c * y := by field_simp [hx'.ne']
  have h2 : c / y * (x * y) = c * x := by field_simp [hy'.ne']
  linarith [mul_left_cancel₀ hc.ne' (show c * y = c * x by linarith)]

private lemma image_const_div_Ioi {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => c / x) '' Ioi 0 = Ioi 0 := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact div_pos hc hx
  · intro hy; exact ⟨c / y, div_pos hc hy, div_div_cancel₀ hc.ne'⟩

/-! ### Elementary Gamma and factorial bounds for Parts 1 & 2 -/

private lemma Gamma_mono_ge_two {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ Real.Gamma y := by
  by_cases heq : x = y
  · subst heq; rfl
  · have hlt : x < y := lt_of_le_of_ne hxy heq
    have h1x : (1 : ℝ) < x := by linarith
    have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hconv := Real.convexOn_Gamma
    have h2 : (Real.Gamma 2 - Real.Gamma 1) / (2 - 1) ≤
        (Real.Gamma x - Real.Gamma 1) / (x - 1) := by
      by_cases h2x : x = 2
      · subst h2x; rfl
      · have hx2 : 2 < x := lt_of_le_of_ne hx (Ne.symm h2x)
        exact hconv.secant_mono (a := (1 : ℝ)) (x := (2 : ℝ)) (y := x)
          (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
          (show x ∈ Ioi 0 by change 0 < x; linarith)
          (by norm_num) (by linarith) hx2.le
    have h3 : (Real.Gamma x - Real.Gamma 1) / (x - 1) ≤
        (Real.Gamma y - Real.Gamma x) / (y - x) :=
      hconv.slope_mono_adjacent (x := (1 : ℝ)) (y := x) (z := y)
        (show (1 : ℝ) ∈ Ioi 0 by norm_num)
        (show y ∈ Ioi 0 by change 0 < y; linarith) h1x hlt
    have hslope1 := h2.trans h3
    rw [hG1, hG2] at hslope1
    norm_num at hslope1
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have hsub := ((div_nonneg_iff.mp hslope1).resolve_right (fun h => by linarith)).1
    linarith

private lemma Gamma_le_ceil_factorial {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma x ≤ (Nat.ceil x).factorial := by
  by_cases h2 : x ≤ 2
  · have hc : Nat.ceil x = 1 ∨ Nat.ceil x = 2 := by
      have h1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (by
        intro hz; have := Nat.le_ceil x; simp [hz] at this; linarith)
      have h2' : Nat.ceil x ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast h2)
      omega
    have hle : Real.Gamma x ≤ 1 := by
      have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
        (show (2 : ℝ) ∈ Ioi 0 by norm_num)
        (show (0 : ℝ) ≤ 2 - x by linarith) (show (0 : ℝ) ≤ x - 1 by linarith) (by ring)
      simp only [smul_eq_mul, Real.Gamma_one, mul_one] at hconv
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
      rw [hG2, mul_one] at hconv
      have harg : (2 - x) + (x - 1) * 2 = x := by ring
      rw [harg] at hconv; linarith
    rcases hc with h | h <;> rw [h] <;> norm_num <;> linarith
  · push Not at h2
    have hle1 : Real.Gamma x ≤ Real.Gamma (Nat.ceil x : ℝ) :=
      Gamma_mono_ge_two h2.le (Nat.le_ceil x)
    have hle2 : Real.Gamma (Nat.ceil x : ℝ) ≤ Real.Gamma ((Nat.ceil x : ℝ) + 1) :=
      Gamma_mono_ge_two (by linarith [Nat.le_ceil x]) (by linarith)
    rw [Real.Gamma_nat_eq_factorial] at hle2
    exact hle1.trans hle2

private lemma Gamma_ge_floor_sub_one_factorial {x : ℝ} (hx : 3 ≤ x) :
    ((Nat.floor x - 1).factorial : ℝ) ≤ Real.Gamma x := by
  have hf3 : 3 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
  have hf_eq : ((Nat.floor x - 1).factorial : ℝ) = Real.Gamma (Nat.floor x : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial (Nat.floor x - 1)]
    congr 1; exact_mod_cast (by omega : Nat.floor x - 1 + 1 = Nat.floor x)
  rw [hf_eq]
  apply Gamma_mono_ge_two
  · have : (3 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hf3
    linarith
  · exact Nat.floor_le (by linarith)

private lemma factorial_mul_factorial_le (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hc : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  calc a.factorial * b.factorial = 1 * a.factorial * b.factorial := by ring
    _ ≤ (a + b).choose a * a.factorial * b.factorial := by gcongr
    _ = (a + b).factorial := h

private lemma factorial_div_le_pow' {k m : ℕ} (h2m : 2 * m ≤ k) :
    ((k - m).factorial : ℝ) / (k.factorial : ℝ) ≤ (2 / (k : ℝ)) ^ m := by
  by_cases hm0 : m = 0
  · subst hm0; simpa using (div_self (by positivity : (k.factorial : ℝ) ≠ 0)).le
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdesc : ∀ j ≤ m, ((k : ℝ) / 2) ^ j * ((k - j).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hfac : ((k - j).factorial : ℝ) = ((k - j : ℕ) : ℝ) * ((k - (j + 1)).factorial : ℝ) := by
        rw [hsub, Nat.factorial_succ]; push_cast; ring
      have hge : (k : ℝ) / 2 ≤ ((k - j : ℕ) : ℝ) := by
        have : (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - j))
        linarith
      calc ((k : ℝ) / 2) ^ (j + 1) * ((k - (j + 1)).factorial : ℝ)
          = ((k : ℝ) / 2) ^ j * (((k : ℝ) / 2) * ((k - (j + 1)).factorial : ℝ)) := by ring
        _ ≤ ((k : ℝ) / 2) ^ j * (((k - j : ℕ) : ℝ) * ((k - (j + 1)).factorial : ℝ)) := by gcongr
        _ = ((k : ℝ) / 2) ^ j * ((k - j).factorial : ℝ) := by rw [hfac]
        _ ≤ (k.factorial : ℝ) := ih (by omega)
  have hmain := hdesc m le_rfl
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)]
  have hinv : (2 / (k : ℝ)) ^ m = (((k : ℝ) / 2) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
  rw [hinv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### Part 1: Summability of `radialTermBelow` -/

lemma summable_radialTermBelow (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℂ) (r : ℝ) (hr : 0 < r) :
    Summable (fun k : ℕ => OMA.S_mo_109443.radialTermBelow n q z r (k + 1)) := by
  set C : ℝ := (4 : ℝ) ^ (q / 2) * ‖z‖ / r ^ q
  have hC : 0 ≤ C := by positivity
  set K0 : ℝ := 1 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r ^ (n : ℝ))
  have hK0 : 0 ≤ K0 := by positivity
  refine Summable.of_norm_bounded_eventually (g := fun k : ℕ => K0 * (1 / 2 : ℝ) ^ (k + 1)) ?_ ?_
  · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective).mul_left K0
  · set δ : ℝ := (1 - q) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hev : ∀ᶠ k : ℕ in atTop,
        ((n : ℝ) + 4) ≤ (1 - q) / 2 * (k : ℝ) ∧
        1 ≤ (q * (k : ℝ) / 2) ∧
        (2 : ℝ) ≤ (k : ℝ) ∧
        (2 : ℝ) ≤ δ * (k : ℝ) ∧
        C * (2 / (k : ℝ)) ^ (δ / 2) ≤ (1 / 2 : ℝ) := by
      have h1 : ∀ᶠ k : ℕ in atTop, ((n : ℝ) + 4) ≤ (1 - q) / 2 * (k : ℝ) := by
        have hpos : 0 < (1 - q) / 2 := by linarith
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
          (((n : ℝ) + 4) / ((1 - q) / 2))] with k hk
        nlinarith [mul_div_cancel₀ ((n : ℝ) + 4) hpos.ne']
      have h2 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ q * (k : ℝ) / 2 := by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / q)] with k hk
        have : 2 ≤ q * (k : ℝ) := by nlinarith [mul_div_cancel₀ (2 : ℝ) hq0.ne']
        linarith
      have h3 : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ≤ (k : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with k hk; exact_mod_cast hk
      have h4 : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ≤ δ * (k : ℝ) := by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / δ)] with k hk
        nlinarith [mul_div_cancel₀ (2 : ℝ) hδ.ne']
      have h5 : ∀ᶠ k : ℕ in atTop, C * (2 / (k : ℝ)) ^ (δ / 2) ≤ (1 / 2 : ℝ) := by
        have hdiv : Tendsto (fun k : ℕ => (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 2
        have hc := (Real.continuousAt_rpow_const (0 : ℝ) (δ / 2) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith : δ / 2 ≠ 0)] at hc
        have ht : Tendsto (fun k : ℕ => C * (2 / (k : ℝ)) ^ (δ / 2)) atTop (𝓝 0) := by
          simpa using (hc.comp hdiv).const_mul C
        exact ht.eventually (ge_mem_nhds (by norm_num))
      filter_upwards [h1, h2, h3, h4, h5] with k h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    filter_upwards [Filter.Eventually.filter_mono (Nat.cofinite_eq_atTop ▸ le_rfl)
      ((tendsto_add_atTop_nat 1).eventually hev)] with k hk
    set K := k + 1
    rcases hk with ⟨h1, h2, h3, h4, h5⟩
    unfold OMA.S_mo_109443.radialTermBelow
    set b : ℝ := q * (K : ℝ) / 2
    have hb1 : 1 ≤ b := h2
    have hK_pos : (0 : ℝ) < K := by positivity
    have hnorm : ‖((-Real.sin (Real.pi * b) * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) *
        (4 : ℝ) ^ b / (Real.pi ^ ((n : ℝ) / 2 + 1) * (K.factorial : ℝ) * r ^ ((n : ℝ) + 2 * b)) : ℝ) : ℂ) *
        (-z) ^ K‖ ≤
        K0 * C ^ K * (Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) / (K.factorial : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg]
      have hden_pos : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) * (K.factorial : ℝ) * r ^ ((n : ℝ) + 2 * b) := by
        positivity
      rw [abs_div, abs_of_pos hden_pos]
      have hG1 : 0 < Real.Gamma (1 + b) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma ((n : ℝ) / 2 + b) := Real.Gamma_pos_of_pos (by positivity)
      have hsin : |-Real.sin (Real.pi * b)| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one _
      have h4b : (4 : ℝ) ^ b = ((4 : ℝ) ^ (q / 2)) ^ K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1; dsimp only [b]; ring
      have hrb : r ^ ((n : ℝ) + 2 * b) = r ^ (n : ℝ) * (r ^ q) ^ K := by
        rw [Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        congr 2; dsimp only [b]; ring
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hG1, abs_of_pos hG2,
        abs_of_pos (by positivity : (0 : ℝ) < 4 ^ b)]
      calc |-Real.sin (Real.pi * b)| * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
            (Real.pi ^ ((n : ℝ) / 2 + 1) * K.factorial * r ^ ((n : ℝ) + 2 * b)) * ‖z‖ ^ K
          ≤ 1 * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
            (Real.pi ^ ((n : ℝ) / 2 + 1) * K.factorial * r ^ ((n : ℝ) + 2 * b)) * ‖z‖ ^ K := by gcongr
        _ = K0 * C ^ K * (Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) / K.factorial) := by
          rw [h4b, hrb]; simp only [K0, C, div_pow, mul_pow]; field_simp
    refine hnorm.trans ?_
    set na := Nat.ceil (1 + b)
    set nb := Nat.ceil ((n : ℝ) / 2 + b)
    set m := Nat.floor (δ * (K : ℝ))
    have hG1_le : Real.Gamma (1 + b) ≤ (na.factorial : ℝ) := Gamma_le_ceil_factorial (by linarith)
    have hG2_le : Real.Gamma ((n : ℝ) / 2 + b) ≤ (nb.factorial : ℝ) :=
      Gamma_le_ceil_factorial (by linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity])
    have hab_le : na + nb ≤ K - m := by
      have ha_le : (na : ℝ) < (1 + b) + 1 := Nat.ceil_lt_add_one (by linarith)
      have hb_le : (nb : ℝ) < ((n : ℝ) / 2 + b) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm_le : (m : ℝ) ≤ δ * (K : ℝ) := Nat.floor_le (by positivity)
      have h2b : 2 * b = q * (K : ℝ) := by dsimp only [b]; ring
      have hnd : (n : ℝ) / 2 ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hsum : (na + nb + m : ℝ) ≤ (K : ℝ) := by dsimp only [δ] at hm_le ⊢; linarith
      have hnat : na + nb + m ≤ K := by exact_mod_cast hsum
      omega
    have h2m : 2 * m ≤ K := by
      have hm_le : (m : ℝ) ≤ δ * (K : ℝ) := Nat.floor_le (by positivity)
      have : (2 * m : ℝ) ≤ (K : ℝ) := by dsimp only [δ] at hm_le; nlinarith
      exact_mod_cast this
    have hfac_ratio : Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) / (K.factorial : ℝ) ≤
        (2 / (K : ℝ)) ^ m := by
      calc Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) / (K.factorial : ℝ)
          ≤ ((na.factorial : ℝ) * (nb.factorial : ℝ)) / (K.factorial : ℝ) := by gcongr
        _ ≤ ((na + nb).factorial : ℝ) / (K.factorial : ℝ) := by
            gcongr; exact_mod_cast factorial_mul_factorial_le na nb
        _ ≤ ((K - m).factorial : ℝ) / (K.factorial : ℝ) := by
            gcongr
        _ ≤ (2 / (K : ℝ)) ^ m := factorial_div_le_pow' h2m
    have hpow_le : (2 / (K : ℝ)) ^ m ≤ ((2 / (K : ℝ)) ^ (δ / 2)) ^ K := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hbase_le : 2 / (K : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; linarith
      apply Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le
      have hm_gt : δ * (K : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      linarith
    calc K0 * C ^ K * (Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) / K.factorial)
        ≤ K0 * C ^ K * (2 / (K : ℝ)) ^ m := by gcongr
      _ ≤ K0 * C ^ K * ((2 / (K : ℝ)) ^ (δ / 2)) ^ K := by gcongr
      _ = K0 * (C * (2 / (K : ℝ)) ^ (δ / 2)) ^ K := by rw [mul_pow]; ring
      _ ≤ K0 * (1 / 2 : ℝ) ^ K := by gcongr

/-! ### Part 2: Summability of `radialTermAbove` -/

lemma summable_radialTermAbove (n : ℕ) (hn : 0 < n) (q : ℝ) (hq1 : 1 < q)
    (z : ℂ) (hz : z ≠ 0) (r : ℝ) :
    Summable (fun k : ℕ => OMA.S_mo_109443.radialTermAbove n q z r k) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set C : ℝ := r ^ 2 / ‖z‖ ^ (2 / q)
  have hC : 0 ≤ C := by positivity
  set K0 : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) / ‖z‖ ^ ((n : ℝ) / q)
  have hK0 : 0 ≤ K0 := by positivity
  refine Summable.of_norm_bounded_eventually (g := fun k : ℕ => K0 * (1 / 2 : ℝ) ^ k) ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K0
  · set δ : ℝ := (2 - 2 / q) / 4
    have hδ : 0 < δ := by
      have : 2 / q < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      dsimp only [δ]; linarith
    have hev : ∀ᶠ k : ℕ in atTop,
        4 ≤ k ∧
        ((n : ℝ) / q + 3) ≤ (2 - 2 / q) / 2 * (k : ℝ) ∧
        1 ≤ ((n : ℝ) + 2 * (k : ℝ)) / q ∧
        (2 : ℝ) ≤ δ * (k : ℝ) ∧
        C * (2 / ((2 * (k - 1) : ℕ) : ℝ)) ^ (δ / 2) ≤ (1 / 2 : ℝ) := by
      have h1 := eventually_ge_atTop 4
      have h2 : ∀ᶠ k : ℕ in atTop, ((n : ℝ) / q + 3) ≤ (2 - 2 / q) / 2 * (k : ℝ) := by
        have hpos : 0 < (2 - 2 / q) / 2 := by dsimp only [δ] at hδ; linarith
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
          (((n : ℝ) / q + 3) / ((2 - 2 / q) / 2))] with k hk
        nlinarith [mul_div_cancel₀ ((n : ℝ) / q + 3) hpos.ne']
      have h3 : ∀ᶠ k : ℕ in atTop, 1 ≤ ((n : ℝ) + 2 * (k : ℝ)) / q := by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (q / 2)] with k hk
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < q)]
        nlinarith [show (0 : ℝ) ≤ n by positivity, mul_div_cancel₀ q (by norm_num : (2 : ℝ) ≠ 0)]
      have h4 : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ≤ δ * (k : ℝ) := by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / δ)] with k hk
        nlinarith [mul_div_cancel₀ (2 : ℝ) hδ.ne']
      have h5 : ∀ᶠ k : ℕ in atTop, C * (2 / ((2 * (k - 1) : ℕ) : ℝ)) ^ (δ / 2) ≤ (1 / 2 : ℝ) := by
        have ht1 : Tendsto (fun k : ℕ => (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 2
        have hcomp : Tendsto (fun k : ℕ => (2 : ℝ) / ((2 * (k - 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
          refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ ht1
          filter_upwards [eventually_ge_atTop 2] with k hk
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact_mod_cast (by omega : k ≤ 2 * (k - 1))
        have hc := (Real.continuousAt_rpow_const (0 : ℝ) (δ / 2) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith : δ / 2 ≠ 0)] at hc
        have ht0 : Tendsto (fun k : ℕ => C * (2 / ((2 * (k - 1) : ℕ) : ℝ)) ^ (δ / 2)) atTop (𝓝 0) := by
          simpa using (hc.comp hcomp).const_mul C
        exact ht0.eventually (ge_mem_nhds (by norm_num))
      filter_upwards [h1, h2, h3, h4, h5] with k h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    filter_upwards [Filter.Eventually.filter_mono (Nat.cofinite_eq_atTop ▸ le_rfl) hev]
      with k ⟨hk4, h2, h3, h4, h5⟩
    unfold OMA.S_mo_109443.radialTermAbove
    set a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
    have ha_pos : 0 < a := by linarith
    have hnorm_cpow : ‖z ^ (-(a : ℂ))‖ = ‖z‖ ^ (-a) := by
      rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
      simp [Complex.log_re, Real.rpow_def_of_pos hzn]
    have hnorm : ‖((2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (-r ^ 2 / 4) ^ k * Real.Gamma a /
        ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) : ℝ) : ℂ) * z ^ (-(a : ℂ))‖ =
        K0 * (r ^ 2 / 4 / ‖z‖ ^ (2 / q)) ^ k *
          (Real.Gamma a / ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_cpow]
      have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
      have hGn : 0 < Real.Gamma ((n : ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
      have hc_pos : 0 < 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) := by positivity
      have hden_pos : 0 < (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k) := by positivity
      rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos hGa,
        abs_pow, abs_div, abs_neg, abs_of_nonneg (sq_nonneg r), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hza : ‖z‖ ^ (-a) = (‖z‖ ^ ((n : ℝ) / q))⁻¹ * ((‖z‖ ^ (2 / q)) ^ k)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hzn.le, ← Real.rpow_neg hzn.le,
          ← Real.rpow_neg hzn.le, ← Real.rpow_add hzn]
        congr 1; dsimp only [a]; ring
      rw [hza]; simp only [K0, div_pow]; field_simp
    rw [hnorm]
    set na := Nat.ceil a
    set M := 2 * (k - 1)
    set m := Nat.floor (δ * (k : ℝ))
    have hGa_le : Real.Gamma a ≤ (na.factorial : ℝ) := Gamma_le_ceil_factorial h3
    have hGn_ge : ((k - 1).factorial : ℝ) ≤ Real.Gamma ((n : ℝ) / 2 + k) := by
      have hle := Gamma_ge_floor_sub_one_factorial (x := (n : ℝ) / 2 + k)
        (by have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
            linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity])
      refine le_trans ?_ hle
      exact_mod_cast Nat.factorial_le (by
        have hf : k ≤ Nat.floor ((n : ℝ) / 2 + k) :=
          Nat.le_floor (by linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity])
        omega)
    have hkf_ge : ((k - 1).factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le k 1)
    have hM_fac : (M.factorial : ℝ) ≤ (4 : ℝ) ^ k * ((k - 1).factorial : ℝ) ^ 2 := by
      have hch := Nat.choose_mul_factorial_mul_factorial (n := M) (k := k - 1) (by omega)
      have hsub : M - (k - 1) = k - 1 := by omega
      rw [hsub] at hch
      have hle2 : M.choose (k - 1) ≤ 2 ^ M := by
        have := Nat.sum_range_choose M
        have hmem : k - 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
        calc M.choose (k - 1) ≤ ∑ i ∈ Finset.range (M + 1), M.choose i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          _ = 2 ^ M := this
      have hpow4 : 2 ^ M ≤ 4 ^ k := by
        calc 2 ^ M = 2 ^ (2 * (k - 1)) := rfl
          _ = 4 ^ (k - 1) := by rw [pow_mul]; norm_num
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : M.factorial ≤ 4 ^ k * (k - 1).factorial ^ 2 := by
        rw [sq, ← mul_assoc]
        calc M.factorial = M.choose (k - 1) * (k - 1).factorial * (k - 1).factorial := hch.symm
          _ ≤ 4 ^ k * (k - 1).factorial * (k - 1).factorial := by gcongr; exact hle2.trans hpow4
      exact_mod_cast hnat
    have hna_le : na ≤ M - m := by
      have ha_lt : (na : ℝ) < a + 1 := Nat.ceil_lt_add_one ha_pos.le
      have hm_le : (m : ℝ) ≤ δ * (k : ℝ) := Nat.floor_le (by positivity)
      have hM_eq : (M : ℝ) = 2 * (k : ℝ) - 2 := by
        simp only [M]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
      have ha_eq : a = (n : ℝ) / q + (2 / q) * (k : ℝ) := by dsimp only [a]; ring
      have hsum : (na + m : ℝ) ≤ (M : ℝ) := by dsimp only [δ] at hm_le; linarith
      have hnat : na + m ≤ M := by exact_mod_cast hsum
      omega
    have h2m : 2 * m ≤ M := by
      have hm_le : (m : ℝ) ≤ δ * (k : ℝ) := Nat.floor_le (by positivity)
      have hM_eq : (M : ℝ) = 2 * (k : ℝ) - 2 := by
        simp only [M]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
      have hk4r : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      have h2q : 0 < 2 / q := by positivity
      have hδ_le : 2 * δ ≤ 1 := by dsimp only [δ]; linarith
      have : (2 * m : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hM_ratio : Real.Gamma a / ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) ≤
        (4 : ℝ) ^ k * (2 / (M : ℝ)) ^ m := by
      have hden_ge : ((k - 1).factorial : ℝ) ^ 2 ≤ (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k) := by
        rw [sq]; gcongr
      calc Real.Gamma a / ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k))
          ≤ (na.factorial : ℝ) / ((k - 1).factorial : ℝ) ^ 2 := by gcongr
        _ ≤ ((M - m).factorial : ℝ) / ((k - 1).factorial : ℝ) ^ 2 := by
            gcongr
        _ ≤ (4 : ℝ) ^ k * (((M - m).factorial : ℝ) / (M.factorial : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hM_fac, show (0 : ℝ) ≤ ((M - m).factorial : ℝ) by positivity]
        _ ≤ (4 : ℝ) ^ k * (2 / (M : ℝ)) ^ m := by gcongr; exact factorial_div_le_pow' h2m
    have hpow_le : (2 / (M : ℝ)) ^ m ≤ ((2 / (M : ℝ)) ^ (δ / 2)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have hbase_le : 2 / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_pos]; exact_mod_cast (by omega : 2 ≤ M)
      apply Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le
      have hm_gt : δ * (k : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hmerge : (r ^ 2 / 4 / ‖z‖ ^ (2 / q)) ^ k * (4 : ℝ) ^ k = C ^ k := by
      rw [← mul_pow]; congr 1; dsimp only [C]; ring
    calc K0 * (r ^ 2 / 4 / ‖z‖ ^ (2 / q)) ^ k *
          (Real.Gamma a / ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)))
        ≤ K0 * (r ^ 2 / 4 / ‖z‖ ^ (2 / q)) ^ k * ((4 : ℝ) ^ k * (2 / (M : ℝ)) ^ m) := by gcongr
      _ ≤ K0 * (r ^ 2 / 4 / ‖z‖ ^ (2 / q)) ^ k * ((4 : ℝ) ^ k * ((2 / (M : ℝ)) ^ (δ / 2)) ^ k) := by
          gcongr
      _ = K0 * (C * (2 / (M : ℝ)) ^ (δ / 2)) ^ k := by
          rw [mul_pow, ← hmerge]; ring
      _ ≤ K0 * (1 / 2 : ℝ) ^ k := by gcongr

/-! ### Helper: Gamma integral for `u^(-(a+1)) exp(-b/u)` and `q = 1` Poisson kernel -/

private lemma integrable_inv_pow_exp_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ (-(a + 1)) * Real.exp (-b / u)) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => b / t) (-b / u ^ 2) (Ioi 0) u :=
    fun u hu => (hasDerivAt_const_div b hu.ne').hasDerivWithinAt
  have hGi : IntegrableOn (fun w : ℝ => Real.exp (-w) * w ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  rw [← image_const_div_Ioi hb] at hGi
  have hGi' := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv (injOn_const_div hb)
    (g := fun w : ℝ => Real.exp (-w) * w ^ (a - 1))).mp hGi
  refine IntegrableOn.congr_fun (hGi'.const_mul (b ^ (-a))) (fun u hu => ?_) measurableSet_Ioi
  have hu' : 0 < u := hu
  simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hb, abs_of_pos (sq_pos_of_pos hu')]
  rw [show -b / u = -(b / u) by ring, Real.div_rpow hb.le hu'.le]
  have h1 : b ^ (-a) * (b / u ^ 2 * b ^ (a - 1)) = 1 / u ^ 2 := by
    rw [show b / u ^ 2 * b ^ (a - 1) = (b * b ^ (a - 1)) / u ^ 2 by ring,
      show b * b ^ (a - 1) = b ^ a by
        calc b * b ^ (a - 1) = b ^ (1 : ℝ) * b ^ (a - 1) := by rw [Real.rpow_one]
          _ = b ^ ((1 : ℝ) + (a - 1)) := by rw [← Real.rpow_add hb]
          _ = b ^ a := by congr 1; ring]
    rw [mul_div_assoc', ← Real.rpow_add hb]; simp
  have h2 : (1 / u ^ 2) / u ^ (a - 1) = u ^ (-(a + 1)) := by
    rw [div_eq_mul_inv, one_div, ← Real.rpow_natCast u 2, ← Real.rpow_neg hu'.le,
      ← Real.rpow_neg hu'.le, ← Real.rpow_add hu']; congr 1; norm_num; ring
  calc b ^ (-a) * (b / u ^ 2 * (Real.exp (-(b / u)) * (b ^ (a - 1) / u ^ (a - 1))))
      = ((b ^ (-a) * (b / u ^ 2 * b ^ (a - 1))) / u ^ (a - 1)) * Real.exp (-(b / u)) := by ring
    _ = ((1 / u ^ 2) / u ^ (a - 1)) * Real.exp (-(b / u)) := by rw [h1]
    _ = u ^ (-(a + 1)) * Real.exp (-(b / u)) := by rw [h2]

private lemma integral_inv_pow_exp_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), u ^ (-(a + 1)) * Real.exp (-b / u) =
      b ^ (-a) * Real.Gamma a := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => b / x) (-b / u ^ 2) (Ioi 0) u :=
    fun u hu => (hasDerivAt_const_div b hu.ne').hasDerivWithinAt
  have hG := Real.Gamma_eq_integral ha
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    (injOn_const_div hb) (fun w : ℝ => Real.exp (-w) * w ^ (a - 1))
  rw [image_const_div_Ioi hb] at hchg
  rw [hG, hchg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hb, abs_of_pos (sq_pos_of_pos hu')]
  rw [show -b / u = -(b / u) by ring, Real.div_rpow hb.le hu'.le]
  have h1 : b ^ (-a) * (b / u ^ 2 * b ^ (a - 1)) = 1 / u ^ 2 := by
    rw [show b / u ^ 2 * b ^ (a - 1) = (b * b ^ (a - 1)) / u ^ 2 by ring,
      show b * b ^ (a - 1) = b ^ a by
        calc b * b ^ (a - 1) = b ^ (1 : ℝ) * b ^ (a - 1) := by rw [Real.rpow_one]
          _ = b ^ ((1 : ℝ) + (a - 1)) := by rw [← Real.rpow_add hb]
          _ = b ^ a := by congr 1; ring]
    rw [mul_div_assoc', ← Real.rpow_add hb]; simp
  have h2 : (1 / u ^ 2) / u ^ (a - 1) = u ^ (-(a + 1)) := by
    rw [div_eq_mul_inv, one_div, ← Real.rpow_natCast u 2, ← Real.rpow_neg hu'.le,
      ← Real.rpow_neg hu'.le, ← Real.rpow_add hu']; congr 1; norm_num; ring
  calc u ^ (-(a + 1)) * Real.exp (-(b / u))
      = ((1 / u ^ 2) / u ^ (a - 1)) * Real.exp (-(b / u)) := by rw [h2]
    _ = ((b ^ (-a) * (b / u ^ 2 * b ^ (a - 1))) / u ^ (a - 1)) * Real.exp (-(b / u)) := by rw [h1]
    _ = b ^ (-a) * (b / u ^ 2 * (Real.exp (-(b / u)) * (b ^ (a - 1) / u ^ (a - 1)))) := by ring

private lemma glasser_integral (c : ℝ) (hc : 0 ≤ c) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2) = Real.sqrt Real.pi / 2 := by
  by_cases hc0 : c = 0
  · subst hc0
    have hg := integral_gaussian (1 : ℝ)
    simp only [one_mul, neg_mul, div_one] at hg
    rw [show (∫ v in Ioi (0 : ℝ), Real.exp (-(v - 0 / v) ^ 2)) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-v ^ 2) by simp]
    have habs := integral_comp_abs (f := fun x : ℝ => Real.exp (-x ^ 2))
    simp only [sq_abs] at habs; linarith
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hcont : ContinuousOn (fun v : ℝ => Real.exp (-(v - c / v) ^ 2)) (Ioi 0) :=
    ((continuousOn_id.sub (continuousOn_const.div continuousOn_id fun _ hx => hx.ne')).pow 2).neg.rexp
  have hint_pos : IntegrableOn (fun v : ℝ => Real.exp (-(v - c / v) ^ 2)) (Ioi 0) := by
    have hdom : IntegrableOn (fun v : ℝ => Real.exp (2 * c - v ^ 2)) (Ioi 0) := by
      have h1 : Integrable (fun v : ℝ => Real.exp (2 * c) * Real.exp (-v ^ 2)) :=
        ((integrable_exp_neg_mul_sq one_pos).congr (by filter_upwards with v; simp)).const_mul _
      refine h1.integrableOn.congr_fun (fun v _ => by
        dsimp only; rw [← Real.exp_add]; congr 1) measurableSet_Ioi
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hcsq : 0 ≤ (c / v) ^ 2 := sq_nonneg _
    have hcancel : v * (c / v) = c := mul_div_cancel₀ c hv'.ne'
    nlinarith
  have hderiv_inv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => c / x) (-c / v ^ 2) (Ioi 0) v :=
    fun v hv => (hasDerivAt_const_div c hv.ne').hasDerivWithinAt
  have hswap : ∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2) =
      ∫ v in Ioi (0 : ℝ), (c / v ^ 2) * Real.exp (-(v - c / v) ^ 2) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hderiv_inv (injOn_const_div hc_pos) (fun u : ℝ => Real.exp (-(u - c / u) ^ 2))
    rw [image_const_div_Ioi hc_pos] at hchg; rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv' : 0 < v := hv
    simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hc_pos, abs_of_pos (sq_pos_of_pos hv')]
    rw [div_div_cancel₀ hc_pos.ne']; congr 2; ring
  have hint2 : IntegrableOn (fun v : ℝ => (c / v ^ 2) * Real.exp (-(v - c / v) ^ 2)) (Ioi 0) := by
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hderiv_inv (injOn_const_div hc_pos)
      (g := fun u : ℝ => Real.exp (-(u - c / u) ^ 2))
    rw [image_const_div_Ioi hc_pos] at hiff
    refine (hiff.mp hint_pos).congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hv' : 0 < v := hv
    simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hc_pos, abs_of_pos (sq_pos_of_pos hv')]
    rw [div_div_cancel₀ hc_pos.ne']; congr 2; ring
  have hsum : 2 * ∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2) =
      ∫ v in Ioi (0 : ℝ), (1 + c / v ^ 2) * Real.exp (-(v - c / v) ^ 2) := by
    have htwo : 2 * ∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2) =
        (∫ v in Ioi (0 : ℝ), Real.exp (-(v - c / v) ^ 2)) +
          ∫ v in Ioi (0 : ℝ), (c / v ^ 2) * Real.exp (-(v - c / v) ^ 2) := by
      rw [two_mul, ← hswap]
    rw [htwo, ← integral_add hint_pos hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
  have hsub : ∫ v in Ioi (0 : ℝ), (1 + c / v ^ 2) * Real.exp (-(v - c / v) ^ 2) =
      ∫ w : ℝ, Real.exp (-w ^ 2) := by
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x - c / x) (1 + c / v ^ 2) (Ioi 0) v := by
      intro v hv
      have hsub' : HasDerivAt (fun x : ℝ => x - c / x) (1 - -c / v ^ 2) v :=
        (hasDerivAt_id v).sub (hasDerivAt_const_div c hv.ne')
      exact (hsub'.congr_deriv (by ring)).hasDerivWithinAt
    have hinj : InjOn (fun x : ℝ => x - c / x) (Ioi 0) := fun x hx y hy h => by
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      have h' : (x - c / x) * (x * y) = (y - c / y) * (x * y) := congrArg (· * (x * y)) h
      have h1 : (x - y) * (x * y + c) = 0 := by
        have ha : (x - c / x) * (x * y) = x ^ 2 * y - c * y := by field_simp [hx'.ne']
        have hb : (y - c / y) * (x * y) = x * y ^ 2 - c * x := by field_simp [hy'.ne']
        linarith
      rcases mul_eq_zero.mp h1 with hxy | hpos
      · linarith
      · exfalso; linarith [mul_pos hx' hy']
    have himg : (fun x : ℝ => x - c / x) '' Ioi 0 = Set.univ := by
      ext w; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
      set s := Real.sqrt (w ^ 2 + 4 * c)
      have hs2 : s ^ 2 = w ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
      have habs : |w| < s := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
      have hpos : 0 < w + s := by linarith [neg_abs_le w]
      refine ⟨(w + s) / 2, by linarith, ?_⟩
      field_simp [hpos.ne']; nlinarith [hs2]
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hderiv hinj (fun w : ℝ => Real.exp (-w ^ 2))
    rw [himg, setIntegral_univ] at hchg; rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv' : 0 < v := hv
    simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < 1 + c / v ^ 2)]
  have hg := integral_gaussian (1 : ℝ)
  simp only [one_mul, neg_mul, div_one] at hg
  linarith

private lemma subordination_exp_neg_mul {z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r) :
    Real.exp (-z * r) =
      (z / (2 * Real.sqrt Real.pi)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u) - u * r ^ 2) := by
  set φ : ℝ → ℝ := fun v => z ^ 2 / (4 * v ^ 2)
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-(z ^ 2 / (2 * v ^ 3))) (Ioi 0) v := by
    intro v hv
    have hv' : 0 < v := hv
    have hpow2 : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (8 * v) v := by
      have h := (hasDerivAt_pow 2 v).const_mul (4 : ℝ)
      have heq : 4 * ((2 : ℕ) * v ^ (2 - 1)) = 8 * v := by norm_num; ring
      simpa only [heq] using h
    have h1 : HasDerivAt (fun x : ℝ => z ^ 2 * (4 * x ^ 2)⁻¹)
        (z ^ 2 * (-(8 * v) / (4 * v ^ 2) ^ 2)) v :=
      (hpow2.inv (by positivity)).const_mul (z ^ 2)
    have h2 : HasDerivAt φ (-(z ^ 2 / (2 * v ^ 3))) v := by
      refine (h1.congr_deriv (by field_simp [hv'.ne']; ring)).congr_of_eventuallyEq ?_
      filter_upwards with x; simp only [φ, div_eq_mul_inv]
    exact h2.hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun x hx y hy h => by
    simp only [φ] at h
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have h' := congrArg (· * (4 * x ^ 2 * y ^ 2)) h
    have h1 : z ^ 2 / (4 * x ^ 2) * (4 * x ^ 2 * y ^ 2) = z ^ 2 * y ^ 2 := by field_simp [hx'.ne']
    have h2 : z ^ 2 / (4 * y ^ 2) * (4 * x ^ 2 * y ^ 2) = z ^ 2 * x ^ 2 := by field_simp [hy'.ne']
    have hsq : x ^ 2 = y ^ 2 := by nlinarith [sq_pos_of_pos hz]
    nlinarith [hx', hy']
  have himg : φ '' Ioi 0 = Ioi 0 := by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩; simp only [φ]; have hv' : 0 < v := hv
      exact div_pos (sq_pos_of_pos hz) (mul_pos (by norm_num) (sq_pos_of_pos hv'))
    · intro hu; have hu' : 0 < u := hu
      refine ⟨z / (2 * Real.sqrt u),
        div_pos hz (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu')), ?_⟩
      simp only [φ]
      have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu').ne'
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu'.le
      field_simp [hu'.ne', hs]; rw [hsq]; ring
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u) - u * r ^ 2))
  rw [himg] at hchg; rw [hchg]
  have heq : ∫ v in Ioi (0 : ℝ), |-(z ^ 2 / (2 * v ^ 3))| •
      ((φ v) ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * φ v) - φ v * r ^ 2)) =
      (4 / z) * Real.exp (-z * r) * ∫ v in Ioi (0 : ℝ), Real.exp (-(v - (z * r / 2) / v) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv' : 0 < v := hv
    simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < z ^ 2 / (2 * v ^ 3))]
    have hpow : (φ v) ^ (-(3 / 2 : ℝ)) = (2 * v / z) ^ 3 := by
      have hsq : φ v = (z / (2 * v)) ^ 2 := by simp only [φ]; ring
      rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -(3 : ℝ) by norm_num]
      rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← inv_pow, inv_div]
    rw [hpow]
    have harg : -z ^ 2 / (4 * φ v) - φ v * r ^ 2 = -z * r + -(v - (z * r / 2) / v) ^ 2 := by
      simp only [φ]; field_simp [hz.ne', hv'.ne']; ring
    rw [harg, Real.exp_add]; field_simp [hz.ne', hv'.ne']; ring
  rw [heq, glasser_integral (z * r / 2) (by positivity)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hz.ne', hpi]; ring

/-! ### Part 3a: `q = 1` (Poisson kernel) for `0 < z.re` -/

lemma poissonKernel_eq_integral_real (n : ℕ) (hn : 0 < n) {z : ℝ} (hz : 0 < z)
    (x : OMA.S_mo_109443.Space n) :
    OMA.S_mo_109443.poissonKernel n (z : ℂ) ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier 1 (z : ℂ) ξ := by
  have hsub : ∀ ξ : OMA.S_mo_109443.Space n,
      OMA.S_mo_109443.dampedMultiplier 1 (z : ℂ) ξ =
        ((z / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
          ∫ u in Ioi (0 : ℝ),
            ((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
              Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    intro ξ
    unfold OMA.S_mo_109443.dampedMultiplier
    have h := subordination_exp_neg_mul hz (norm_nonneg ξ)
    have hcast : Complex.exp (-(z : ℂ) * ((‖ξ‖ ^ (1 : ℝ) : ℝ) : ℂ)) =
        ((Real.exp (-z * ‖ξ‖) : ℝ) : ℂ) := by
      simp [Complex.ofReal_exp]
    rw [hcast, h, Complex.ofReal_mul]; congr 1
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [show Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
        ((Real.exp (-u * ‖ξ‖ ^ 2) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
      ← Complex.ofReal_mul]; congr 1
    rw [sub_eq_add_neg, Real.exp_add]; ring
  have hjoint : Integrable
      (Function.uncurry fun (ξ : OMA.S_mo_109443.Space n) (u : ℝ) =>
        OMA.S_mo_109443.inversePhase x ξ *
          (((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
            Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2)))
      ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (ξ : OMA.S_mo_109443.Space n) (u : ℝ) =>
          OMA.S_mo_109443.inversePhase x ξ *
            (((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
              Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2)))
        ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume.restrict (Ioi 0))) := by
      have hpr : ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume.restrict (Ioi 0))) =
          ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume : Measure ℝ)).restrict
            ((univ : Set (OMA.S_mo_109443.Space n)) ×ˢ Ioi 0) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hpr]
      refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
      refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
      · unfold OMA.S_mo_109443.inversePhase
        exact (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_fst))).cexp.continuousOn
      · exact Complex.continuous_ofReal.continuousOn.comp
          ((continuousOn_snd.rpow_const fun p hp => Or.inl (show (0 : ℝ) < p.2 from hp.2).ne').mul
            ((continuousOn_const.div (continuousOn_const.mul continuousOn_snd)
              fun p hp => by
                have hp2 : 0 < p.2 := hp.2
                exact mul_ne_zero (by norm_num) hp2.ne').rexp))
          (mapsTo_univ _ _)
      · exact ((continuous_neg.comp (Complex.continuous_ofReal.comp continuous_snd)).mul
          ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow 2)).cexp.continuousOn
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hmeas.prodMk_right] with u hu hmu
      have hu' : 0 < u := hu
      have hG := integrable_cexp_neg_mul_sq_norm_add (V := OMA.S_mo_109443.Space n)
        (b := (u : ℂ)) (by simpa using hu') 0 0
      refine (hG.norm.const_mul (u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)))).mono'
        hmu ?_
      filter_upwards with ξ
      have h1 : ‖OMA.S_mo_109443.inversePhase x ξ‖ = 1 := by
        unfold OMA.S_mo_109443.inversePhase; rw [Complex.norm_exp]; simp
      have h2 : ‖((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ)‖ =
          u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos hu' _) (Real.exp_pos _)).le]
      simp only [Function.uncurry, norm_mul, h1, h2, one_mul, zero_mul, add_zero]
      exact le_rfl
    · have hinner_eq : ∀ u ∈ Ioi (0 : ℝ),
          ∫ ξ : OMA.S_mo_109443.Space n,
            ‖OMA.S_mo_109443.inversePhase x ξ *
              (((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
                Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2))‖ =
            Real.pi ^ ((n : ℝ) / 2) *
              (u ^ (-(((n : ℝ) + 1) / 2 + 1)) * Real.exp (-(z ^ 2 / 4) / u)) := by
        intro u hu
        have hu' : 0 < u := hu
        have hpt : ∀ ξ : OMA.S_mo_109443.Space n,
            ‖OMA.S_mo_109443.inversePhase x ξ *
              (((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
                Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2))‖ =
              (u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u))) * Real.exp (-u * ‖ξ‖ ^ 2) := by
          intro ξ
          have h1 : ‖OMA.S_mo_109443.inversePhase x ξ‖ = 1 := by
            unfold OMA.S_mo_109443.inversePhase; rw [Complex.norm_exp]; simp
          have h2 : ‖((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ)‖ =
              u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) := by
            rw [Complex.norm_real,
              Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos hu' _) (Real.exp_pos _)).le]
          have h3 : ‖Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2)‖ = Real.exp (-u * ‖ξ‖ ^ 2) := by
            rw [Complex.norm_exp]; congr 1
            have : -(u : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-u * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.ofReal_re]
          rw [norm_mul, norm_mul, h1, h2, h3, one_mul]
        simp_rw [hpt, integral_const_mul]
        have hGn := integral_cexp_neg_mul_sq_norm (V := OMA.S_mo_109443.Space n)
          (b := (u : ℂ)) (by simpa using hu')
        have hGn_real : ∫ ξ : OMA.S_mo_109443.Space n, Real.exp (-u * ‖ξ‖ ^ 2) =
            (Real.pi / u) ^ ((n : ℝ) / 2) := by
          have hl : ((∫ ξ : OMA.S_mo_109443.Space n, Real.exp (-u * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
              ∫ ξ : OMA.S_mo_109443.Space n, Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
            rw [← integral_complex_ofReal]; congr 1; ext ξ
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          have hr' : ((Real.pi : ℂ) / (u : ℂ)) ^ ((n : ℂ) / 2) =
              (((Real.pi / u) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
            rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
          have hfin : Module.finrank ℝ (OMA.S_mo_109443.Space n) = n := finrank_euclideanSpace_fin
          rw [hfin, hr'] at hGn
          exact Complex.ofReal_injective (hl.trans hGn)
        rw [hGn_real, Real.div_rpow Real.pi_pos.le hu'.le]
        have hupow : u ^ (-(3 / 2 : ℝ)) / u ^ ((n : ℝ) / 2) = u ^ (-(((n : ℝ) + 1) / 2 + 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hu'.le, ← Real.rpow_add hu']; congr 1; ring
        rw [show -z ^ 2 / (4 * u) = -(z ^ 2 / 4) / u by ring]
        calc u ^ (-(3 / 2 : ℝ)) * Real.exp (-(z ^ 2 / 4) / u) *
              (Real.pi ^ ((n : ℝ) / 2) / u ^ ((n : ℝ) / 2))
            = Real.pi ^ ((n : ℝ) / 2) *
                ((u ^ (-(3 / 2 : ℝ)) / u ^ ((n : ℝ) / 2)) * Real.exp (-(z ^ 2 / 4) / u)) := by ring
          _ = Real.pi ^ ((n : ℝ) / 2) *
                (u ^ (-(((n : ℝ) + 1) / 2 + 1)) * Real.exp (-(z ^ 2 / 4) / u)) := by rw [hupow]
      exact IntegrableOn.congr_fun ((integrable_inv_pow_exp_inv (by positivity) (by positivity)).const_mul
        (Real.pi ^ ((n : ℝ) / 2))) (fun u hu => (hinner_eq u hu).symm) measurableSet_Ioi
  have hrw : ∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier 1 (z : ℂ) ξ =
      ((z / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∫ ξ : OMA.S_mo_109443.Space n, ∫ u in Ioi (0 : ℝ),
          OMA.S_mo_109443.inversePhase x ξ *
            (((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
              Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
    rw [← integral_const_mul]; congr 1; ext ξ
    rw [hsub ξ, ← mul_assoc, mul_comm (OMA.S_mo_109443.inversePhase x ξ), mul_assoc]
    congr 1; rw [← integral_const_mul]
  rw [hrw, MeasureTheory.integral_integral_swap hjoint]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      ∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ *
          (((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
            Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2)) =
        ((Real.pi ^ ((n : ℝ) / 2) *
          (u ^ (-(((n : ℝ) + 1) / 2 + 1)) * Real.exp (-((z ^ 2 + ‖x‖ ^ 2) / 4) / u)) : ℝ) : ℂ) := by
    intro u hu
    have hu' : 0 < u := hu
    have hpull : ∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ *
          (((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
            Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2)) =
        ((u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) : ℝ) : ℂ) *
          ∫ ξ : OMA.S_mo_109443.Space n,
            Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
      rw [← integral_const_mul]; congr 1; ext ξ
      unfold OMA.S_mo_109443.inversePhase
      rw [real_inner_comm x ξ, Complex.exp_add]; ring
    rw [hpull]
    have hGF := integral_cexp_neg_mul_sq_norm_add (V := OMA.S_mo_109443.Space n)
      (b := (u : ℂ)) (by simpa using hu') Complex.I x
    have hfin : Module.finrank ℝ (OMA.S_mo_109443.Space n) = n := finrank_euclideanSpace_fin
    rw [hfin] at hGF
    have hGF' : ∫ ξ : OMA.S_mo_109443.Space n,
        Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
        (((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)) : ℝ) : ℂ) := by
      rw [show (∫ ξ : OMA.S_mo_109443.Space n,
            Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) =
          ∫ ξ : OMA.S_mo_109443.Space n,
            Complex.exp (-(u : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) by
        congr 1; ext ξ; rw [real_inner_comm]]
      rw [hGF]
      have h1 : ((Real.pi : ℂ) / (u : ℂ)) ^ ((n : ℂ) / 2) =
          (((Real.pi / u) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
        rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
      have h2 : Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (u : ℂ))) =
          ((Real.exp (-‖x‖ ^ 2 / (4 * u)) : ℝ) : ℂ) := by
        rw [Complex.I_sq, Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [h1, h2, ← Complex.ofReal_mul]
    rw [hGF', ← Complex.ofReal_mul]; congr 1
    rw [Real.div_rpow Real.pi_pos.le hu'.le]
    have hupow : u ^ (-(3 / 2 : ℝ)) / u ^ ((n : ℝ) / 2) = u ^ (-(((n : ℝ) + 1) / 2 + 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hu'.le, ← Real.rpow_add hu']; congr 1; ring
    have hexp : Real.exp (-z ^ 2 / (4 * u)) * Real.exp (-‖x‖ ^ 2 / (4 * u)) =
        Real.exp (-((z ^ 2 + ‖x‖ ^ 2) / 4) / u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) *
          (Real.pi ^ ((n : ℝ) / 2) / u ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)))
        = Real.pi ^ ((n : ℝ) / 2) * ((u ^ (-(3 / 2 : ℝ)) / u ^ ((n : ℝ) / 2)) *
            (Real.exp (-z ^ 2 / (4 * u)) * Real.exp (-‖x‖ ^ 2 / (4 * u)))) := by ring
      _ = Real.pi ^ ((n : ℝ) / 2) *
            (u ^ (-(((n : ℝ) + 1) / 2 + 1)) * Real.exp (-((z ^ 2 + ‖x‖ ^ 2) / 4) / u)) := by
          rw [hupow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal,
    integral_const_mul, integral_inv_pow_exp_inv (by positivity : 0 < ((n : ℝ) + 1) / 2)
      (by positivity : 0 < (z ^ 2 + ‖x‖ ^ 2) / 4)]
  unfold OMA.S_mo_109443.poissonKernel
  set a : ℝ := ((n : ℝ) + 1) / 2
  have hcast : (((z : ℂ) ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ)) ^ (a : ℂ)) =
      (((z ^ 2 + ‖x‖ ^ 2) ^ a : ℝ) : ℂ) := by
    rw [show (z : ℂ) ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ) = ((z ^ 2 + ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  change (Real.Gamma a / Real.pi ^ a : ℝ) * (z : ℂ) /
      (((z : ℂ) ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ)) ^ (a : ℂ)) = _
  rw [hcast]
  have hreal : (Real.Gamma a / Real.pi ^ a) * z / (z ^ 2 + ‖x‖ ^ 2) ^ a =
      (1 / (2 * Real.pi) ^ n) * (z / (2 * Real.sqrt Real.pi)) *
        (Real.pi ^ ((n : ℝ) / 2) * (((z ^ 2 + ‖x‖ ^ 2) / 4) ^ (-a) * Real.Gamma a)) := by
    have h4a : (4 : ℝ) ^ a = (2 : ℝ) ^ (n + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((2 : ℕ) : ℝ) * a = ((n + 1 : ℕ) : ℝ) by dsimp only [a]; push_cast; ring,
        Real.rpow_natCast]
    have hb_eq : ((z ^ 2 + ‖x‖ ^ 2) / 4) ^ (-a) = (2 : ℝ) ^ (n + 1) / (z ^ 2 + ‖x‖ ^ 2) ^ a := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num), inv_div, h4a]
    have hpi_eq : Real.pi ^ a = Real.pi ^ ((n : ℝ) / 2) * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; dsimp only [a]; ring
    have hpi_n : (2 * Real.pi) ^ n = (2 : ℝ) ^ n * Real.pi ^ (n : ℝ) := by
      rw [mul_pow, Real.rpow_natCast]
    have hpi_n2 : Real.pi ^ (n : ℝ) = Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
    rw [hb_eq, hpi_eq, hpi_n, hpi_n2, pow_succ]
    have h1 : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    have h2 : Real.sqrt Real.pi ≠ 0 := by positivity
    have h3 : (z ^ 2 + ‖x‖ ^ 2) ^ a ≠ 0 := by positivity
    field_simp [h1, h2, h3]; rw [pow_succ]; ring
  have hc := congrArg (fun t : ℝ => (t : ℂ)) hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, mul_assoc] using hc

/-! ### Radial moment measure & integrability of `‖ξ‖^p exp(-c ‖ξ‖^q)` -/

private lemma norm_exp_neg_mul_rpow {n : ℕ} (q : ℝ) (z : ℂ) (ξ : OMA.S_mo_109443.Space n) :
    ‖OMA.S_mo_109443.dampedMultiplier q z ξ‖ = Real.exp (-z.re * ‖ξ‖ ^ q) := by
  unfold OMA.S_mo_109443.dampedMultiplier
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re]

private lemma norm_inversePhase {n : ℕ} (x ξ : OMA.S_mo_109443.Space n) :
    ‖OMA.S_mo_109443.inversePhase x ξ‖ = 1 := by
  unfold OMA.S_mo_109443.inversePhase
  rw [Complex.norm_exp]; simp

private lemma integral_Ioi_rpow_mul_exp_neg_mul_rpow {p q c : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Real.exp (-c * r ^ q) =
      (1 / q) * c ^ (-(p / q)) * Real.Gamma (p / q) := by
  have hsub := MeasureTheory.integral_comp_rpow_Ioi
    (g := fun y : ℝ => y ^ (p / q - 1) * Real.exp (-c * y)) hq.ne'
  rw [abs_of_pos hq] at hsub
  have hlhs : ∫ r in Ioi (0 : ℝ), (q * r ^ (q - 1)) • ((r ^ q) ^ (p / q - 1) * Real.exp (-c * r ^ q)) =
      q * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Real.exp (-c * r ^ q) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    simp only [smul_eq_mul]
    rw [← Real.rpow_mul hr'.le]
    have hexp : r ^ (q - 1) * r ^ (q * (p / q - 1)) = r ^ (p - 1) := by
      rw [← Real.rpow_add hr']; congr 1; field_simp [hq.ne']; ring
    calc q * r ^ (q - 1) * (r ^ (q * (p / q - 1)) * Real.exp (-c * r ^ q))
        = q * ((r ^ (q - 1) * r ^ (q * (p / q - 1))) * Real.exp (-c * r ^ q)) := by ring
      _ = q * (r ^ (p - 1) * Real.exp (-c * r ^ q)) := by rw [hexp]
  have hrhs : ∫ y in Ioi (0 : ℝ), y ^ (p / q - 1) * Real.exp (-c * y) =
      c ^ (-(p / q)) * Real.Gamma (p / q) := by
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => u ^ (p / q - 1) * Real.exp (-u)) 0 hc
    simp only [mul_zero, smul_eq_mul] at hmul
    rw [Real.Gamma_eq_integral (div_pos hp hq)]
    have heq : ∫ y in Ioi (0 : ℝ), (c * y) ^ (p / q - 1) * Real.exp (-(c * y)) =
        c ^ (p / q - 1) * ∫ y in Ioi (0 : ℝ), y ^ (p / q - 1) * Real.exp (-c * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy' : 0 < y := hy
      rw [Real.mul_rpow hc.le hy'.le, show -(c * y) = -c * y by ring]; ring
    rw [heq] at hmul
    have hcpow : c⁻¹ * (c ^ (p / q - 1))⁻¹ = c ^ (-(p / q)) := by
      rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one c, ← Real.rpow_add hc]; congr 1; ring
    have hne : c ^ (p / q - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hmul2 : ∫ y in Ioi (0 : ℝ), y ^ (p / q - 1) * Real.exp (-c * y) =
        c⁻¹ * (c ^ (p / q - 1))⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (p / q - 1) := by
      have hcomm : ∫ u in Ioi (0 : ℝ), u ^ (p / q - 1) * Real.exp (-u) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (p / q - 1) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
      rw [← hcomm]
      have := congrArg (fun t : ℝ => (c ^ (p / q - 1))⁻¹ * t) hmul
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this
      rw [this]; ring
    rw [hmul2, hcpow]
  rw [hlhs, hrhs] at hsub
  have : ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Real.exp (-c * r ^ q) =
      q⁻¹ * (c ^ (-(p / q)) * Real.Gamma (p / q)) := by
    field_simp [hq.ne'] at hsub ⊢; linarith
  rw [this]; ring

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow {p q c : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r ^ (p - 1) * Real.exp (-c * r ^ q)) (Ioi 0) := by
  have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (p / q - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (div_pos hp hq)
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => c * r ^ q)
      (c * q * r ^ (q - 1)) (Ioi 0) r := by
    intro r hr
    have h := (Real.hasDerivAt_rpow_const (p := q) (Or.inl (show 0 < r from hr).ne')).const_mul c
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ => c * r ^ q) (Ioi 0) := fun x hx y hy h => by
    have h1 : x ^ q = y ^ q := mul_left_cancel₀ hc.ne' h
    have h2 := congrArg (fun t : ℝ => t ^ q⁻¹) h1
    simpa only [← Real.rpow_mul (show 0 < x from hx).le, ← Real.rpow_mul (show 0 < y from hy).le,
      mul_inv_cancel₀ hq.ne', Real.rpow_one] using h2
  have himg : (fun r : ℝ => c * r ^ q) '' Ioi 0 = Ioi 0 := by
    ext u; constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hc (Real.rpow_pos_of_pos hr q)
    · intro hu; have hu' : 0 < u := hu
      refine ⟨(u / c) ^ q⁻¹, Real.rpow_pos_of_pos (div_pos hu' hc) _, ?_⟩
      dsimp only
      rw [← Real.rpow_mul (div_pos hu' hc).le, inv_mul_cancel₀ hq.ne', Real.rpow_one,
        mul_div_cancel₀ _ hc.ne']
  rw [← himg] at hG
  have hpull := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (g := fun u : ℝ => Real.exp (-u) * u ^ (p / q - 1))).mp hG
  refine IntegrableOn.congr_fun (hpull.const_mul ((c * q * c ^ (p / q - 1))⁻¹))
    (fun r hr => ?_) measurableSet_Ioi
  have hr' : 0 < r := hr
  have hpos_d : 0 < c * q * r ^ (q - 1) := by positivity
  simp only [smul_eq_mul, abs_of_pos hpos_d]
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hr'.le q), ← Real.rpow_mul hr'.le,
    show -(c * r ^ q) = -c * r ^ q by ring]
  have hpow : r ^ (q - 1) * r ^ (q * (p / q - 1)) = r ^ (p - 1) := by
    rw [← Real.rpow_add hr']; congr 1; field_simp [hq.ne']; ring
  have hne : c * q * c ^ (p / q - 1) ≠ 0 := by positivity
  calc (c * q * c ^ (p / q - 1))⁻¹ *
        (c * q * r ^ (q - 1) * (Real.exp (-c * r ^ q) * (c ^ (p / q - 1) * r ^ (q * (p / q - 1)))))
      = ((c * q * c ^ (p / q - 1))⁻¹ * (c * q * c ^ (p / q - 1))) *
          ((r ^ (q - 1) * r ^ (q * (p / q - 1))) * Real.exp (-c * r ^ q)) := by ring
    _ = r ^ (p - 1) * Real.exp (-c * r ^ q) := by rw [inv_mul_cancel₀ hne, one_mul, hpow]

private lemma radial_moment_const_pos (n k : ℕ) (hn : 0 < n) :
    0 < ∫ ξ : OMA.S_mo_109443.Space n,
      (Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1).indicator
        (fun ξ => (ξ ⟨0, hn⟩) ^ (2 * k)) ξ := by
  let f : OMA.S_mo_109443.Space n → ℝ := fun ξ => (ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)
  let s : Set (OMA.S_mo_109443.Space n) := Metric.closedBall 0 1
  have hf_cont : Continuous f := (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.pow (2 * k)
  have hint : Integrable (s.indicator f) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
  have hnn : 0 ≤ s.indicator f := fun ξ => by
    by_cases h : ξ ∈ s
    · rw [Set.indicator_of_mem h]; dsimp only [f]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    · rw [Set.indicator_of_notMem h]; exact le_rfl
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint]
  let ξ₀ : OMA.S_mo_109443.Space n := (1 / 2 : ℝ) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have hξ₀_mem : ξ₀ ∈ Metric.ball (0 : OMA.S_mo_109443.Space n) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]
    norm_num
  have hξ₀_ne : f ξ₀ ≠ 0 := by
    dsimp only [f, ξ₀]; simp
  have hopen : IsOpen (Metric.ball (0 : OMA.S_mo_109443.Space n) 1 ∩ {ξ | f ξ ≠ 0}) :=
    Metric.isOpen_ball.inter (isOpen_ne.preimage hf_cont)
  have hsub : Metric.ball (0 : OMA.S_mo_109443.Space n) 1 ∩ {ξ | f ξ ≠ 0} ⊆
      Function.support (s.indicator f) := by
    intro ξ ⟨hb, hne⟩
    rw [Function.mem_support, Set.indicator_of_mem (Metric.ball_subset_closedBall hb)]
    exact hne
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩) (measure_mono hsub)

private lemma radial_moment_measure_eq (n k : ℕ) (hn : 0 < n) :
    let I₁ : ℝ := ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1,
      (ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)
    Measure.map (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖)
        ((volume : Measure (OMA.S_mo_109443.Space n)).withDensity
          (fun ξ => ENNReal.ofReal ((ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)))) =
      ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun r => ENNReal.ofReal (((n + 2 * k : ℕ) : ℝ) * I₁ * r ^ (n + 2 * k - 1))) := by
  intro I₁
  let f : OMA.S_mo_109443.Space n → ℝ := fun ξ => (ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)
  have hf_cont : Continuous f := (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.pow (2 * k)
  have hf_nn : ∀ ξ, 0 ≤ f ξ := fun ξ => by dsimp only [f]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_closedBall fun ξ _ => hf_nn ξ
  set μ : Measure ℝ := Measure.map (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖)
    ((volume : Measure (OMA.S_mo_109443.Space n)).withDensity (fun ξ => ENNReal.ofReal (f ξ)))
  set ν : Measure ℝ := ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (((n + 2 * k : ℕ) : ℝ) * I₁ * r ^ (n + 2 * k - 1)))
  have hIic : ∀ t : ℝ, μ (Iic t) = ν (Iic t) := by
    intro t
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic,
      withDensity_apply _ (continuous_norm.measurable measurableSet_Iic),
      withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    by_cases ht : 0 < t
    · have hpre : (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖) ⁻¹' Iic t =
          Metric.closedBall (0 : OMA.S_mo_109443.Space n) t := by
        ext ξ; simp [Metric.mem_closedBall, dist_zero_right]
      rw [hpre]
      have hint_t : IntegrableOn f (Metric.closedBall 0 t) :=
        hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)
      have hμ_eq : ∫⁻ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) t, ENNReal.ofReal (f ξ) =
          ENNReal.ofReal (∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) t, f ξ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ hf_nn)]
      have hscale : ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) t, f ξ =
          t ^ (n + 2 * k) * I₁ := by
        have h1 : ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) t, f ξ =
            ∫ ξ : OMA.S_mo_109443.Space n, (Metric.closedBall 0 t).indicator f ξ :=
          (integral_indicator measurableSet_closedBall).symm
        have h2 := MeasureTheory.Measure.integral_comp_smul
          (volume : Measure (OMA.S_mo_109443.Space n))
          ((Metric.closedBall (0 : OMA.S_mo_109443.Space n) t).indicator f) t
        have hfin : Module.finrank ℝ (OMA.S_mo_109443.Space n) = n := finrank_euclideanSpace_fin
        rw [hfin, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos ht n))] at h2
        have hl : ∫ ξ : OMA.S_mo_109443.Space n,
              (Metric.closedBall (0 : OMA.S_mo_109443.Space n) t).indicator f (t • ξ) =
            t ^ (2 * k) * I₁ := by
          have : I₁ = ∫ ξ : OMA.S_mo_109443.Space n, (Metric.closedBall 0 1).indicator f ξ :=
            (integral_indicator measurableSet_closedBall).symm
          rw [this, ← integral_const_mul]; congr 1; ext ξ
          by_cases hmem : ξ ∈ Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1
          · have hmem' : t • ξ ∈ Metric.closedBall (0 : OMA.S_mo_109443.Space n) t := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
              rw [Metric.mem_closedBall, dist_zero_right] at hmem
              nlinarith
            rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
            dsimp only [f]; simp [mul_pow]
          · have hmem' : t • ξ ∉ Metric.closedBall (0 : OMA.S_mo_109443.Space n) t := by
              intro h
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le] at h
              apply hmem; rw [Metric.mem_closedBall, dist_zero_right]
              nlinarith
            rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, mul_zero]
        rw [hl] at h2
        rw [h1]
        have htn : (t ^ n : ℝ) ≠ 0 := (pow_pos ht n).ne'
        have : ∫ ξ : OMA.S_mo_109443.Space n, (Metric.closedBall 0 t).indicator f ξ =
            t ^ n * (t ^ (2 * k) * I₁) := by
          field_simp [htn] at h2; linarith
        rw [this, pow_add]; ring
      rw [hμ_eq, hscale]
      have hset : Iic t ∩ Ioi (0 : ℝ) = Ioc 0 t := by ext r; simp [and_comm]
      rw [hset]
      have hν_int : IntegrableOn (fun r : ℝ => ((n + 2 * k : ℕ) : ℝ) * I₁ * r ^ (n + 2 * k - 1))
          (Ioc 0 t) :=
        ((continuous_const.mul (continuous_pow (n + 2 * k - 1))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hν_int (ae_restrict_of_forall_mem measurableSet_Ioc
        fun r hr => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hI₁_nn) (pow_nonneg (show 0 < r from hr.1).le _))]
      congr 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ => I₁ * r ^ (n + 2 * k))
        (f' := fun r : ℝ => ((n + 2 * k : ℕ) : ℝ) * I₁ * r ^ (n + 2 * k - 1))
        (fun r _ => by
          have hd := (hasDerivAt_pow (n + 2 * k) r).const_mul I₁
          exact hd.congr_deriv (by ring))
        ((continuous_const.mul (continuous_pow (n + 2 * k - 1))).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_of_le ht.le] at hftc
      have hpos : n + 2 * k ≠ 0 := by omega
      simp [zero_pow hpos] at hftc
      push_cast; linarith
    · push Not at ht
      have hnull1 : (volume : Measure (OMA.S_mo_109443.Space n))
          ((fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖) ⁻¹' Iic t) = 0 := by
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have : Nontrivial (OMA.S_mo_109443.Space n) := by
          refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h => ?_⟩⟩
          have := congrArg (fun v : OMA.S_mo_109443.Space n => v (⟨0, hn⟩ : Fin n)) h
          simp at this
        refine measure_mono_null (fun ξ hξ => ?_) (measure_singleton (0 : OMA.S_mo_109443.Space n))
        have hle : ‖ξ‖ ≤ 0 := le_trans hξ ht
        exact norm_le_zero_iff.mp hle
      have hnull2 : Iic t ∩ Ioi (0 : ℝ) = ∅ := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩; linarith
      rw [Measure.restrict_eq_zero.mpr hnull1, lintegral_zero_measure, hnull2,
        Measure.restrict_empty, lintegral_zero_measure]
  refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun m : ℕ => Iic (m : ℝ))
    (borel_eq_generateFrom_Iic ℝ) ?_ ?_ (fun m => ⟨m, rfl⟩) ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, by ext x; simp⟩
  · ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  · intro m
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic,
      withDensity_apply _ (continuous_norm.measurable measurableSet_Iic)]
    have hpre : (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖) ⁻¹' Iic (m : ℝ) =
        Metric.closedBall (0 : OMA.S_mo_109443.Space n) (m : ℝ) := by
      ext ξ; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hpre]
    have hint_m : IntegrableOn f (Metric.closedBall 0 (m : ℝ)) :=
      hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (m : ℝ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_ne_top
  · rintro _ ⟨t, rfl⟩; exact hIic t

private lemma Gamma_nat_add_half (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) =
      ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ)) * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    norm_num [Real.Gamma_one_half_eq]
  | succ k ih =>
    have hadd : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one (by positivity), ih]
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hkf : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, hkf, pow_succ]
    push_cast
    have h1 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2, h3]; rw [pow_succ]; ring

private lemma integral_even_pow_gaussian (k : ℕ) :
    ∫ t : ℝ, t ^ (2 * k) * Real.exp (-t ^ 2) = Real.Gamma ((k : ℝ) + 1 / 2) := by
  have heven : ∫ t : ℝ, t ^ (2 * k) * Real.exp (-t ^ 2) =
      2 * ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-t ^ 2) := by
    have habs := integral_comp_abs (f := fun t : ℝ => t ^ (2 * k) * Real.exp (-t ^ 2))
    have hcongr : (fun t : ℝ => |t| ^ (2 * k) * Real.exp (-|t| ^ 2)) =
        fun t : ℝ => t ^ (2 * k) * Real.exp (-t ^ 2) := by
      ext t; rw [pow_mul, sq_abs, ← pow_mul]
    rw [hcongr] at habs; exact habs
  rw [heven]
  have hrpow := integral_Ioi_rpow_mul_exp_neg_mul_rpow (p := (2 * k : ℝ) + 1) (q := 2) (c := 1)
    (by positivity) (by norm_num) one_pos
  have heq : (∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-t ^ 2)) =
      ∫ r in Ioi (0 : ℝ), r ^ (((2 * k : ℝ) + 1) - 1) * Real.exp (-1 * r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [show ((2 * k : ℝ) + 1) - 1 = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, show (-1 : ℝ) * r ^ (2 : ℝ) = -r ^ 2 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
  rw [heq, hrpow, show ((2 * k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring]
  simp [Real.one_rpow]

private lemma radial_moment_raw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n k : ℕ) (hn : 0 < n) (h : ℝ → E)
    (hh : AEStronglyMeasurable h
      (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun r => ENNReal.ofReal
          ((((n + 2 * k : ℕ) : ℝ) *
            ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1, (ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)) *
            r ^ (n + 2 * k - 1))))) :
    ∫ ξ : OMA.S_mo_109443.Space n, ((ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)) • h ‖ξ‖ =
      (((n + 2 * k : ℕ) : ℝ) *
        ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1, (ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)) •
        ∫ r in Ioi (0 : ℝ), (r ^ (n + 2 * k - 1)) • h r := by
  let f : OMA.S_mo_109443.Space n → ℝ := fun ξ => (ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)
  let I₁ : ℝ := ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1, f ξ
  let Ck : ℝ := ((n + 2 * k : ℕ) : ℝ) * I₁
  have hf_cont : Continuous f := (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.pow (2 * k)
  have hf_nn : ∀ ξ, 0 ≤ f ξ := fun ξ => by dsimp only [f]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_closedBall fun ξ _ => hf_nn ξ
  have hCk_nn : 0 ≤ Ck := mul_nonneg (Nat.cast_nonneg _) hI₁_nn
  have hmeas := radial_moment_measure_eq n k hn
  have h1 := integral_withDensity_eq_integral_toReal_smul
    (μ := (volume : Measure (OMA.S_mo_109443.Space n)))
    (f := fun ξ => ENNReal.ofReal (f ξ))
    (ENNReal.continuous_ofReal.comp hf_cont).measurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
    (fun ξ => h ‖ξ‖)
  have h1' : ∫ ξ : OMA.S_mo_109443.Space n, f ξ • h ‖ξ‖ =
      ∫ ξ : OMA.S_mo_109443.Space n, h ‖ξ‖
        ∂((volume : Measure (OMA.S_mo_109443.Space n)).withDensity (fun ξ => ENNReal.ofReal (f ξ))) := by
    rw [h1]; congr 1; ext ξ; rw [ENNReal.toReal_ofReal (hf_nn ξ)]
  have h2 := integral_map continuous_norm.measurable.aemeasurable (hmeas ▸ hh)
  have h3 := integral_withDensity_eq_integral_toReal_smul
    (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun r => ENNReal.ofReal (Ck * r ^ (n + 2 * k - 1)))
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_pow _))).measurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) h
  rw [h1', ← h2, hmeas, h3, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  rw [ENNReal.toReal_ofReal (mul_nonneg hCk_nn (pow_nonneg hr'.le _)), mul_smul]

private lemma radial_moment_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n k : ℕ) (hn : 0 < n) (g : ℝ → E)
    (hg : AEStronglyMeasurable g
      (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun r => ENNReal.ofReal
          ((2 * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
            Real.Gamma ((n : ℝ) / 2 + k)) * r ^ (n + 2 * k - 1))))) :
    ∫ ξ : OMA.S_mo_109443.Space n, ((ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)) • g ‖ξ‖ =
      (2 * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
        Real.Gamma ((n : ℝ) / 2 + k)) •
        ∫ r in Ioi (0 : ℝ), (r ^ (n + 2 * k - 1)) • g r := by
  let f : OMA.S_mo_109443.Space n → ℝ := fun ξ => (ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)
  let I₁ : ℝ := ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1, f ξ
  let Ck : ℝ := ((n + 2 * k : ℕ) : ℝ) * I₁
  let target : ℝ := 2 * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
    Real.Gamma ((n : ℝ) / 2 + k)
  have hCk_eq : Ck = target := by
    have hcal := radial_moment_raw n k hn (fun r : ℝ => Real.exp (-r ^ 2))
      ((continuous_neg.comp (continuous_pow 2)).rexp.aestronglyMeasurable)
    have hlhs : ∫ ξ : OMA.S_mo_109443.Space n, f ξ • Real.exp (-‖ξ‖ ^ 2) =
        Real.Gamma ((k : ℝ) + 1 / 2) * Real.pi ^ (((n : ℝ) - 1) / 2) := by
      have hvp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
      let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
      have hmap : ∫ ξ : OMA.S_mo_109443.Space n, f ξ • Real.exp (-‖ξ‖ ^ 2) =
          ∫ y : Fin n → ℝ, (∏ i : Fin n, if i = ⟨0, hn⟩ then (y i) ^ (2 * k) * Real.exp (-(y i) ^ 2)
            else Real.exp (-(y i) ^ 2)) := by
        have hrhs_eq : (fun y : Fin n → ℝ =>
            ∏ i : Fin n, if i = ⟨0, hn⟩ then (y i) ^ (2 * k) * Real.exp (-(y i) ^ 2)
              else Real.exp (-(y i) ^ 2)) =
            fun y : Fin n → ℝ => (y ⟨0, hn⟩) ^ (2 * k) * Real.exp (-∑ i : Fin n, (y i) ^ 2) := by
          ext y
          have hprod : (∏ i : Fin n, if i = ⟨0, hn⟩ then (y i) ^ (2 * k) * Real.exp (-(y i) ^ 2)
              else Real.exp (-(y i) ^ 2)) =
              (y ⟨0, hn⟩) ^ (2 * k) * ∏ i : Fin n, Real.exp (-(y i) ^ 2) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
              ← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-(y i) ^ 2))
                (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
            simp only [ite_true]
            have hrest : (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
                if i = ⟨0, hn⟩ then (y i) ^ (2 * k) * Real.exp (-(y i) ^ 2)
                else Real.exp (-(y i) ^ 2)) =
                ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.exp (-(y i) ^ 2) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [if_neg (Finset.ne_of_mem_erase hi)]
            rw [hrest]; ring
          rw [hprod, ← Real.exp_sum, Finset.sum_neg_distrib]
        rw [hrhs_eq, ← hvp.integral_comp' (g := fun y : Fin n → ℝ =>
          (y ⟨0, hn⟩) ^ (2 * k) * Real.exp (-∑ i : Fin n, (y i) ^ 2))]
        congr 1; ext ξ
        simp only [smul_eq_mul, f, EuclideanSpace.norm_eq]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      have hprod_eq := MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin n => (volume : Measure ℝ))
        (f := fun (i : Fin n) (t : ℝ) =>
          if i = ⟨0, hn⟩ then t ^ (2 * k) * Real.exp (-t ^ 2) else Real.exp (-t ^ 2))
      rw [hmap]
      have hvol_pi : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n => volume := rfl
      rw [hvol_pi, hprod_eq,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      simp only [ite_true]
      rw [integral_even_pow_gaussian k]
      congr 1
      have hrest : (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          ∫ t : ℝ, if i = ⟨0, hn⟩ then t ^ (2 * k) * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)) =
          ∏ _i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.sqrt Real.pi := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [if_neg (Finset.ne_of_mem_erase hi)]
        have hg := integral_gaussian (1 : ℝ)
        simpa using hg
      rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1; rw [Nat.cast_sub hn]; push_cast; ring
    have hrhs : ∫ r in Ioi (0 : ℝ), r ^ (n + 2 * k - 1) • Real.exp (-r ^ 2) =
        Real.Gamma ((n : ℝ) / 2 + k) / 2 := by
      have hI := integral_Ioi_rpow_mul_exp_neg_mul_rpow (p := (n : ℝ) + 2 * (k : ℝ)) (q := 2) (c := 1)
        (by positivity) (by norm_num) one_pos
      have heq : (∫ r in Ioi (0 : ℝ), r ^ (n + 2 * k - 1) • Real.exp (-r ^ 2)) =
          ∫ r in Ioi (0 : ℝ), r ^ (((n : ℝ) + 2 * (k : ℝ)) - 1) * Real.exp (-1 * r ^ (2 : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        simp only [smul_eq_mul]
        rw [show ((n : ℝ) + 2 * (k : ℝ)) - 1 = ((n + 2 * k - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ n + 2 * k)]; push_cast; ring,
          Real.rpow_natCast, show (-1 : ℝ) * r ^ (2 : ℝ) = -r ^ 2 by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
      rw [heq, hI, show ((n : ℝ) + 2 * (k : ℝ)) / 2 = (n : ℝ) / 2 + k by ring]
      simp [Real.one_rpow]; ring
    rw [hlhs, hrhs, smul_eq_mul] at hcal
    have hGn : Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    dsimp only [target]; field_simp [hGn] at hcal ⊢; linarith
  have h1 := radial_moment_raw n k hn g (by
    change AEStronglyMeasurable g (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun r => ENNReal.ofReal (Ck * r ^ (n + 2 * k - 1))))
    rw [hCk_eq]; exact hg)
  change ∫ ξ : OMA.S_mo_109443.Space n, f ξ • g ‖ξ‖ =
    target • ∫ r in Ioi (0 : ℝ), r ^ (n + 2 * k - 1) • g r
  change ∫ ξ : OMA.S_mo_109443.Space n, f ξ • g ‖ξ‖ =
    Ck • ∫ r in Ioi (0 : ℝ), r ^ (n + 2 * k - 1) • g r at h1
  rw [hCk_eq] at h1; exact h1

/-! ### Integrability of `‖ξ‖^p exp(-c ‖ξ‖^q)` on `Space n` -/

private lemma integrable_norm_rpow_mul_exp_neg_rpow (n : ℕ) (hn : 0 < n) {p q c : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hc : 0 < c) :
    Integrable (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖ ^ p * Real.exp (-c * ‖ξ‖ ^ q)) := by
  have hcont : Continuous (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖ ^ p * Real.exp (-c * ‖ξ‖ ^ q)) :=
    (continuous_norm.rpow_const fun _ => Or.inr hp).mul
      ((continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hq.le)).rexp)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ ξ : OMA.S_mo_109443.Space n, 0 ≤ ‖ξ‖ ^ p * Real.exp (-c * ‖ξ‖ ^ q) :=
    fun ξ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  simp_rw [Real.enorm_of_nonneg (hnn _)]
  have hmeas := radial_moment_measure_eq n 0 hn
  simp only [mul_zero, pow_zero, ENNReal.ofReal_one] at hmeas
  let I₀ : ℝ := ∫ _ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1, (1 : ℝ)
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_closedBall fun _ _ => zero_le_one
  have hmeas_g : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ p * Real.exp (-c * r ^ q))) :=
    (ENNReal.continuous_ofReal.comp ((continuous_id.rpow_const fun _ => Or.inr hp).mul
      ((continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hq.le)).rexp))).measurable
  have hmeas_1 : (volume : Measure (OMA.S_mo_109443.Space n)).withDensity
      (fun _ => (1 : ENNReal)) = volume := by
    change (volume : Measure (OMA.S_mo_109443.Space n)).withDensity 1 = volume
    exact withDensity_one
  rw [hmeas_1] at hmeas
  have hl := lintegral_map (μ := (volume : Measure (OMA.S_mo_109443.Space n)))
    hmeas_g continuous_norm.measurable
  rw [← hl, hmeas, lintegral_withDensity_eq_lintegral_mul₀
    (f := fun r : ℝ => ENNReal.ofReal ((↑(n + 0) * I₀) * r ^ (n + 0 - 1)))
    (g := fun r : ℝ => ENNReal.ofReal (r ^ p * Real.exp (-c * r ^ q)))
    (ENNReal.continuous_ofReal.comp
      ((continuous_const : Continuous fun _ : ℝ => (↑(n + 0) * I₀)).mul (continuous_pow (n + 0 - 1)))).measurable.aemeasurable
    hmeas_g.aemeasurable]
  have hint := (integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow
    (p := (n : ℝ) + p) (q := q) (c := c) (by positivity) hq hc).const_mul ((n : ℝ) * I₀)
  have hfin := hint.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  refine lt_of_le_of_lt ?_ hfin
  refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  have hr' : 0 < r := hr
  simp only [Pi.mul_apply, Nat.add_zero]
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hI₀_nn) (pow_nonneg hr'.le _))]
  have heq : (n : ℝ) * I₀ * r ^ (n - 1) * (r ^ p * Real.exp (-c * r ^ q)) =
      (n : ℝ) * I₀ * (r ^ ((n : ℝ) + p - 1) * Real.exp (-c * r ^ q)) := by
    have hrpow : r ^ (n - 1) * r ^ p = r ^ ((n : ℝ) + p - 1) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr']
      congr 1; rw [Nat.cast_sub hn]; push_cast; ring
    calc (n : ℝ) * I₀ * r ^ (n - 1) * (r ^ p * Real.exp (-c * r ^ q))
        = (n : ℝ) * I₀ * ((r ^ (n - 1) * r ^ p) * Real.exp (-c * r ^ q)) := by ring
      _ = (n : ℝ) * I₀ * (r ^ ((n : ℝ) + p - 1) * Real.exp (-c * r ^ q)) := by rw [hrpow]
  rw [heq]
  have hnn' : 0 ≤ (n : ℝ) * I₀ * (r ^ ((n : ℝ) + p - 1) * Real.exp (-c * r ^ q)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hI₀_nn)
      (mul_nonneg (Real.rpow_nonneg hr'.le _) (Real.exp_pos _).le)
  rw [Real.enorm_of_nonneg hnn']

private lemma integrable_norm_mul_exp_neg_rpow (n : ℕ) (hn : 0 < n) {p q c : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hc : 0 < c) :
    Integrable (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖ ^ p * Real.exp (-c * ‖ξ‖ ^ q)) :=
  integrable_norm_rpow_mul_exp_neg_rpow n hn hp hq hc

/-! ### Helper: Differentiability of the Fourier integral `z ↦ ∫ e^{i⟨x,ξ⟩} e^{-z‖ξ‖^q} dξ` -/

private lemma differentiableOn_fourier_damped (n : ℕ) (hn : 0 < n) {q : ℝ} (hq : 0 < q)
    (x : OMA.S_mo_109443.Space n) :
    DifferentiableOn ℂ
      (fun z : ℂ => (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ)
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  set δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set s : Set ℂ := {z : ℂ | δ < z.re}
  have hs_nhds : s ∈ 𝓝 z₀ := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show δ < z₀.re by dsimp only [δ]; linarith)
  have hbound_int : Integrable (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖ ^ q * Real.exp (-δ * ‖ξ‖ ^ q)) :=
    integrable_norm_rpow_mul_exp_neg_rpow n hn hq.le hq hδ
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun ξ : OMA.S_mo_109443.Space n =>
        OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ) volume := by
    intro z
    unfold OMA.S_mo_109443.inversePhase OMA.S_mo_109443.dampedMultiplier
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).cexp.mul
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_norm.rpow_const fun _ => Or.inr hq.le))).cexp)).aestronglyMeasurable
  have hint_z₀ : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
      OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z₀ ξ) volume := by
    refine (integrable_norm_rpow_mul_exp_neg_rpow n hn le_rfl hq hz₀').mono' (hmeas_F z₀) ?_
    filter_upwards with ξ
    rw [norm_mul, norm_inversePhase, one_mul, norm_exp_neg_mul_rpow, Real.rpow_zero, one_mul]
  let F' : ℂ → OMA.S_mo_109443.Space n → ℂ := fun z ξ =>
    OMA.S_mo_109443.inversePhase x ξ *
      (-((‖ξ‖ ^ q : ℝ) : ℂ) * OMA.S_mo_109443.dampedMultiplier q z ξ)
  have hmeas_F' : AEStronglyMeasurable (F' z₀) volume := by
    dsimp only [F']
    unfold OMA.S_mo_109443.inversePhase OMA.S_mo_109443.dampedMultiplier
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).cexp.mul
      ((Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hq.le)).neg.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_norm.rpow_const fun _ => Or.inr hq.le))).cexp))).aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (x₀ := z₀) (s := s)
    (F := fun z ξ => OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ)
    (F' := F')
    (bound := fun ξ => ‖ξ‖ ^ q * Real.exp (-δ * ‖ξ‖ ^ q))
    hs_nhds (Eventually.of_forall hmeas_F) hint_z₀ hmeas_F' ?_ hbound_int ?_).2
  · exact (hderiv.const_mul ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ)).differentiableAt.differentiableWithinAt
  · filter_upwards with ξ z hz
    have hz' : δ < z.re := hz
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, norm_inversePhase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) q), norm_exp_neg_mul_rpow]
    gcongr
  · filter_upwards with ξ z _
    have hlin : HasDerivAt (fun w : ℂ => -w * ((‖ξ‖ ^ q : ℝ) : ℂ)) (-((‖ξ‖ ^ q : ℝ) : ℂ)) z := by
      have h := ((hasDerivAt_id z).neg).mul_const ((‖ξ‖ ^ q : ℝ) : ℂ)
      exact h.congr_deriv (by ring)
    have hexp := hlin.cexp
    have hmul := hexp.const_mul (OMA.S_mo_109443.inversePhase x ξ)
    exact hmul.congr_deriv (by dsimp only [F', OMA.S_mo_109443.dampedMultiplier]; ring)

/-! ### Part 3a (complex `0 < z.re`): `poissonKernel_eq_integral` -/

lemma poissonKernel_eq_integral (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : 0 < z.re)
    (x : OMA.S_mo_109443.Space n) :
    OMA.S_mo_109443.poissonKernel n z ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier 1 z ξ := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let f : ℂ → ℂ := fun w => OMA.S_mo_109443.poissonKernel n w ‖x‖
  let g : ℂ → ℂ := fun w => (1 / (2 * Real.pi) ^ n : ℝ) *
    ∫ ξ : OMA.S_mo_109443.Space n,
      OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier 1 w ξ
  have hslit : ∀ w ∈ U, w ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    intro w hw
    have hw' : 0 < w.re := hw
    rw [Complex.mem_slitPlane_iff]
    by_cases him : w.im = 0
    · left
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, him, mul_zero, sub_zero]
      nlinarith [sq_nonneg ‖x‖]
    · right
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, add_zero]
      have : w.re * w.im + w.im * w.re = 2 * w.re * w.im := by ring
      rw [this]; exact mul_ne_zero (mul_ne_zero (by norm_num) hw'.ne') him
  have hf_diff : DifferentiableOn ℂ f U := by
    intro w hw
    dsimp only [f, OMA.S_mo_109443.poissonKernel]
    set a : ℝ := ((n : ℝ) + 1) / 2
    have hnum : HasDerivAt (fun t : ℂ => ((Real.Gamma a / Real.pi ^ a : ℝ) : ℂ) * t) _ w :=
      (hasDerivAt_id w).const_mul _
    have hbase : HasDerivAt (fun t : ℂ => t ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ)) (2 * w) w := by
      simpa using (hasDerivAt_pow 2 w).add_const ((‖x‖ ^ 2 : ℝ) : ℂ)
    have hden := hbase.cpow_const (c := (a : ℂ)) (hslit w hw)
    have hden_ne : (w ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ)) ^ (a : ℂ) ≠ 0 := by
      intro h0
      have hne0 : w ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (hslit w hw)
      exact hne0 (by
        by_contra hne
        exact absurd h0 (Complex.cpow_ne_zero_iff.mpr (Or.inl hne)))
    exact (hnum.div hden hden_ne).differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := differentiableOn_fourier_damped n hn one_pos x
  have hfreq : ∃ᶠ w in 𝓝[{(1 : ℂ)}ᶜ] (1 : ℂ), f w = g w := by
    have ht : Tendsto (fun k : ℕ => ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[{(1 : ℂ)}ᶜ] 1) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      · filter_upwards with k
        simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have hr : (1 : ℝ) + 1 / ((k : ℝ) + 1) = 1 := Complex.ofReal_injective h
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨k, hk⟩ := (ht.eventually hs).exists
    exact ⟨_, hk, poissonKernel_eq_integral_real n hn (by positivity) x⟩
  exact (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.analyticOnNhd hU_open) hU_pre (by simp [U]) hfreq hz

/-! ### Part 3b (`1 < q`): Householder reflection & series representation -/

private theorem householder_equiv {n : ℕ} (hn : 0 < n) (x : OMA.S_mo_109443.Space n) :
    ∃ U : OMA.S_mo_109443.Space n ≃ₗᵢ[ℝ] OMA.S_mo_109443.Space n,
      U (‖x‖ • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = x := by
  classical
  let e0 : OMA.S_mo_109443.Space n := ‖x‖ • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have hnorm_e0 : ‖e0‖ = ‖x‖ := by
    simp [e0, norm_smul, PiLp.norm_single]
  by_cases h : e0 = x
  · exact ⟨LinearIsometryEquiv.refl ℝ _, h⟩
  · let u : OMA.S_mo_109443.Space n := e0 - x
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr h
    have hu_sq : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu_ne)).ne'
    let ref : OMA.S_mo_109443.Space n →ₗ[ℝ] OMA.S_mo_109443.Space n :=
      { toFun := fun v => v - (2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u
        map_add' := fun v w => by
          rw [inner_add_right]
          have : 2 * (⟪u, v⟫_ℝ + ⟪u, w⟫_ℝ) / ‖u‖ ^ 2 =
              2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2 + 2 * ⟪u, w⟫_ℝ / ‖u‖ ^ 2 := by ring
          rw [this, add_smul]; abel
        map_smul' := fun c v => by
          rw [real_inner_smul_right]; simp only [RingHom.id_apply]
          have : 2 * (c * ⟪u, v⟫_ℝ) / ‖u‖ ^ 2 = c * (2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2) := by ring
          rw [this, mul_smul, ← smul_sub] }
    have hinv : ∀ v, ref (ref v) = v := by
      intro v; change (v - (2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u) -
        (2 * ⟪u, v - (2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u⟫_ℝ / ‖u‖ ^ 2) • u = v
      have hin : ⟪u, v - (2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u⟫_ℝ = -⟪u, v⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hu_sq]; ring
      rw [hin, show 2 * -⟪u, v⟫_ℝ / ‖u‖ ^ 2 = -(2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2) by ring, neg_smul]
      abel
    have hnorm : ∀ v, ‖ref v‖ = ‖v‖ := by
      intro v
      set t : ℝ := 2 * ⟪u, v⟫_ℝ / ‖u‖ ^ 2
      have hsq : ‖v - t • u‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm u v]
        have hsq' : ‖v‖ ^ 2 - 2 * (t * ⟪u, v⟫_ℝ) + t ^ 2 * ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
          have htu : t * ‖u‖ ^ 2 = 2 * ⟪u, v⟫_ℝ := div_mul_cancel₀ _ hu_sq
          rw [show t ^ 2 * ‖u‖ ^ 2 = t * (t * ‖u‖ ^ 2) by ring, htu]; ring
        exact hsq'
      change ‖v - t • u‖ = ‖v‖
      nlinarith [norm_nonneg (v - t • u), norm_nonneg v]
    let U : OMA.S_mo_109443.Space n ≃ₗᵢ[ℝ] OMA.S_mo_109443.Space n :=
      { toLinearEquiv := LinearEquiv.ofInvolutive ref hinv
        norm_map' := hnorm }
    refine ⟨U, ?_⟩
    change e0 - (2 * ⟪u, e0⟫_ℝ / ‖u‖ ^ 2) • u = x
    have hdot : 2 * ⟪u, e0⟫_ℝ = ‖u‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hnorm_e0,
        real_inner_comm x e0]
      ring
    rw [hdot, div_self hu_sq, one_smul]
    dsimp only [u]; abel

lemma tsum_radialTermAbove_eq_integral_real (n : ℕ) (hn : 0 < n) {q : ℝ} (hq1 : 1 < q)
    {z : ℝ} (hz : 0 < z) (x : OMA.S_mo_109443.Space n) :
    (∑' k : ℕ, OMA.S_mo_109443.radialTermAbove n q (z : ℂ) ‖x‖ k) =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q (z : ℂ) ξ := by
  have hq0 : 0 < q := by linarith
  obtain ⟨U, hU⟩ := householder_equiv hn x
  have hmp : MeasurePreserving U.toHomeomorph.toMeasurableEquiv volume volume := U.measurePreserving
  have hrot : ∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q (z : ℂ) ξ =
      ∫ ξ : OMA.S_mo_109443.Space n,
        Complex.exp (Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) *
          ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) := by
    rw [← hmp.integral_comp' (g := fun ξ =>
      OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q (z : ℂ) ξ)]
    congr 1; ext ξ
    unfold OMA.S_mo_109443.inversePhase OMA.S_mo_109443.dampedMultiplier
    have hinner : ⟪x, U.toHomeomorph.toMeasurableEquiv ξ⟫_ℝ = ‖x‖ * ξ (⟨0, hn⟩ : Fin n) := by
      change ⟪x, U ξ⟫_ℝ = ‖x‖ * ξ (⟨0, hn⟩ : Fin n)
      rw [← hU, U.inner_map_map, real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp [norm_smul, U.norm_map, PiLp.norm_single, mul_comm]
    have hnm : ‖U.toHomeomorph.toMeasurableEquiv ξ‖ = ‖ξ‖ := U.norm_map ξ
    change Complex.exp (Complex.I * (⟪x, U.toHomeomorph.toMeasurableEquiv ξ⟫_ℝ : ℂ)) *
        Complex.exp (-(z : ℂ) * ((‖U.toHomeomorph.toMeasurableEquiv ξ‖ ^ q : ℝ) : ℂ)) = _
    rw [hinner, hnm, Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [hrot]
  have hseries_pt : ∀ ξ : OMA.S_mo_109443.Space n,
      Complex.exp (Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) *
        ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) =
      ∑' m : ℕ, ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
        ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) := by
    intro ξ
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
  simp_rw [hseries_pt]
  have hmeas_m : ∀ m : ℕ, AEStronglyMeasurable
      (fun ξ : OMA.S_mo_109443.Space n =>
        ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
          ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)) volume := by
    intro m
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous))).pow m).div_const _).mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul
        (continuous_norm.rpow_const fun _ => Or.inr hq0.le)).rexp)) |>.aestronglyMeasurable
  have hterm_norm : ∀ (m : ℕ) (ξ : OMA.S_mo_109443.Space n),
      ‖((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
        ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)‖ ≤
      (‖x‖ ^ m / (m.factorial : ℝ)) * (‖ξ‖ ^ (m : ℝ) * Real.exp (-z * ‖ξ‖ ^ q)) := by
    intro m ξ
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg x), mul_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.rpow_natCast]
    have hcoord : |ξ (⟨0, hn⟩ : Fin n)| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (⟨0, hn⟩ : Fin n)
    have hle : |ξ (⟨0, hn⟩ : Fin n)| ^ m ≤ ‖ξ‖ ^ m := pow_le_pow_left₀ (abs_nonneg _) hcoord m
    calc ‖x‖ ^ m * |ξ (⟨0, hn⟩ : Fin n)| ^ m / (m.factorial : ℝ) * Real.exp (-z * ‖ξ‖ ^ q)
        ≤ ‖x‖ ^ m * ‖ξ‖ ^ m / (m.factorial : ℝ) * Real.exp (-z * ‖ξ‖ ^ q) := by gcongr
      _ = ‖x‖ ^ m / (m.factorial : ℝ) * (‖ξ‖ ^ m * Real.exp (-z * ‖ξ‖ ^ q)) := by ring
  have hsum_lint : ∑' m : ℕ, ∫⁻ ξ : OMA.S_mo_109443.Space n,
        ‖((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
          ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)‖ₑ ≠ ⊤ := by
    have hdom_int : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
        Real.exp (‖x‖ * ‖ξ‖ - z * ‖ξ‖ ^ q)) := by
      -- Since q > 1, ‖x‖ * r ≤ (z/2) * r^q + C for all r ≥ 0
      set C : ℝ := (2 * ‖x‖ / z) ^ (1 / (q - 1)) * ‖x‖
      have hC_nn : 0 ≤ C := by positivity
      have hle : ∀ ξ : OMA.S_mo_109443.Space n,
          Real.exp (‖x‖ * ‖ξ‖ - z * ‖ξ‖ ^ q) ≤ Real.exp C * Real.exp (-(z / 2) * ‖ξ‖ ^ q) := by
        intro ξ
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        set r := ‖ξ‖
        by_cases hbig : (2 * ‖x‖ / z) ^ (1 / (q - 1)) ≤ r
        · have hr_nn : 0 ≤ r := norm_nonneg ξ
          have hpow : 2 * ‖x‖ / z ≤ r ^ (q - 1) := by
            have := Real.rpow_le_rpow (by positivity) hbig (show 0 ≤ q - 1 by linarith)
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : q - 1 ≠ 0),
              Real.rpow_one] at this
          have hmul : ‖x‖ * r ≤ (z / 2) * r ^ q := by
            by_cases hr0 : r = 0
            · rw [hr0]; simp [Real.zero_rpow hq0.ne']
            · have hrpos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
              have h1 : r ^ q = r ^ (q - 1) * r := by
                rw [← Real.rpow_add_one hrpos.ne']; congr 1; ring
              rw [h1]
              have h2 : 2 * ‖x‖ ≤ z * r ^ (q - 1) := by
                have := mul_le_mul_of_nonneg_left hpow hz.le
                rwa [mul_div_cancel₀ _ hz.ne'] at this
              nlinarith
          linarith
        · push Not at hbig
          have h1 : ‖x‖ * r ≤ C := by dsimp only [C]; nlinarith [norm_nonneg x]
          have h2 : 0 ≤ (z / 2) * r ^ q := by positivity
          linarith
      refine ((integrable_norm_rpow_mul_exp_neg_rpow n hn le_rfl hq0 (by linarith : 0 < z / 2)).const_mul
        (Real.exp C)).mono'
        ((continuous_const.mul continuous_norm).sub
          (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hq0.le))).rexp.aestronglyMeasurable
        (ae_of_all _ fun ξ => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, one_mul]
          exact hle ξ)
    have hsum_le : ∑' m : ℕ, ∫⁻ ξ : OMA.S_mo_109443.Space n,
          ‖((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
            ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)‖ₑ ≤
        ∫⁻ ξ : OMA.S_mo_109443.Space n, ENNReal.ofReal (Real.exp (‖x‖ * ‖ξ‖ - z * ‖ξ‖ ^ q)) := by
      rw [← lintegral_tsum (fun m => (hmeas_m m).enorm)]
      refine lintegral_mono fun ξ => ?_
      have hterm_le : ∀ m : ℕ,
          ‖((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
            ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)‖ₑ ≤
          ENNReal.ofReal (((‖x‖ * ‖ξ‖) ^ m / (m.factorial : ℝ)) * Real.exp (-z * ‖ξ‖ ^ q)) := by
        intro m
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have h := hterm_norm m ξ
        rw [Real.rpow_natCast] at h
        refine h.trans_eq ?_
        rw [mul_pow]; ring
      calc ∑' m : ℕ, ‖((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
              ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)‖ₑ
          ≤ ∑' m : ℕ, ENNReal.ofReal (((‖x‖ * ‖ξ‖) ^ m / (m.factorial : ℝ)) * Real.exp (-z * ‖ξ‖ ^ q)) :=
            ENNReal.tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' m : ℕ, ((‖x‖ * ‖ξ‖) ^ m / (m.factorial : ℝ)) * Real.exp (-z * ‖ξ‖ ^ q)) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
              ((Real.summable_pow_div_factorial (‖x‖ * ‖ξ‖)).mul_right _)]
        _ = ENNReal.ofReal (Real.exp (‖x‖ * ‖ξ‖ - z * ‖ξ‖ ^ q)) := by
            congr 1
            rw [tsum_mul_right,
              show ‖x‖ * ‖ξ‖ - z * ‖ξ‖ ^ q = ‖x‖ * ‖ξ‖ + (-z * ‖ξ‖ ^ q) by ring, Real.exp_add]
            congr 1
            rw [Real.exp_eq_exp_ℝ]
            exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (‖x‖ * ‖ξ‖)).symm
    exact ne_top_of_le_ne_top (by
      have hf := hdom_int.hasFiniteIntegral; rw [HasFiniteIntegral] at hf
      have : ∫⁻ ξ : OMA.S_mo_109443.Space n, ENNReal.ofReal (Real.exp (‖x‖ * ‖ξ‖ - z * ‖ξ‖ ^ q)) =
          ∫⁻ ξ : OMA.S_mo_109443.Space n, ‖Real.exp (‖x‖ * ‖ξ‖ - z * ‖ξ‖ ^ q)‖ₑ := by
        refine lintegral_congr fun ξ => ?_
        rw [Real.enorm_of_nonneg (Real.exp_pos _).le]
      rw [this]; exact hf.ne) hsum_le
  rw [MeasureTheory.integral_tsum hmeas_m hsum_lint, ← tsum_mul_left]
  have hodd : ∀ k : ℕ,
      ∫ ξ : OMA.S_mo_109443.Space n,
        ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℂ)) * ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) = 0 := by
    intro k
    let φ : OMA.S_mo_109443.Space n → ℂ := fun ξ =>
      ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℂ)) * ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)
    have hneg : ∫ ξ, φ (-ξ) = ∫ ξ, φ ξ := MeasureTheory.integral_neg_eq_self φ volume
    have hodd_pt : ∀ ξ, φ (-ξ) = -φ ξ := by
      intro ξ; dsimp only [φ]
      have h0 : (-ξ) (⟨0, hn⟩ : Fin n) = -ξ (⟨0, hn⟩ : Fin n) := rfl
      rw [h0, norm_neg, mul_neg, Complex.ofReal_neg, mul_neg,
        Odd.neg_pow ⟨k, rfl⟩]
      ring
    simp_rw [hodd_pt, integral_neg] at hneg
    have h2 : (2 : ℂ) * ∫ ξ, φ ξ = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have heven_eq : ∀ k : ℕ,
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ (2 * k) /
            ((2 * k).factorial : ℂ)) * ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) =
      OMA.S_mo_109443.radialTermAbove n q (z : ℂ) ‖x‖ k := by
    intro k
    have hpull : ∫ ξ : OMA.S_mo_109443.Space n,
          ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ (2 * k) /
            ((2 * k).factorial : ℂ)) * ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) =
        (((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) *
          ((∫ ξ : OMA.S_mo_109443.Space n,
            ((ξ (⟨0, hn⟩ : Fin n)) ^ (2 * k)) • Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      congr 1; ext ξ
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
      simp only [smul_eq_mul]
      push_cast; ring
    rw [hpull]
    have hrad := radial_moment_integral_eq n k hn (fun r : ℝ => Real.exp (-z * r ^ q))
      ((continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hq0.le)).rexp.aestronglyMeasurable)
    rw [hrad, smul_eq_mul]
    have hI := integral_Ioi_rpow_mul_exp_neg_mul_rpow (p := (n : ℝ) + 2 * (k : ℝ)) (q := q) (c := z)
      (by positivity) hq0 hz
    have hI_eq : (∫ r in Ioi (0 : ℝ), r ^ (n + 2 * k - 1) • Real.exp (-z * r ^ q)) =
        ∫ r in Ioi (0 : ℝ), r ^ (((n : ℝ) + 2 * (k : ℝ)) - 1) * Real.exp (-z * r ^ q) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [smul_eq_mul]
      rw [show ((n : ℝ) + 2 * (k : ℝ)) - 1 = ((n + 2 * k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ n + 2 * k)]; push_cast; ring,
        Real.rpow_natCast]
    rw [hI_eq, hI, Gamma_nat_add_half k]
    unfold OMA.S_mo_109443.radialTermAbove
    dsimp only
    set a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
    have hza : ((z : ℂ) ^ (-(a : ℂ))) = ((z ^ (-a) : ℝ) : ℂ) := by
      rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hz.le]
    rw [hza]
    simp only [← Complex.ofReal_mul]
    congr 1
    have hpi_split : Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi = Real.pi ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    have hpi_n : (2 * Real.pi) ^ n = (2 : ℝ) ^ n * (Real.pi ^ ((n : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, sq, ← Real.rpow_add Real.pi_pos, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
        Real.rpow_natCast]
    have hxpow : (-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / (4 : ℝ) ^ k = (-‖x‖ ^ 2 / 4) ^ k := by
      rw [show (-‖x‖ ^ 2 / 4 : ℝ) = (-1) * (‖x‖ ^ 2 / 4) by ring, mul_pow, div_pow, ← pow_mul]
      ring
    have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hGn_ne : Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc 1 / (2 * Real.pi) ^ n *
          ((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / (2 * k).factorial *
            (2 * Real.pi ^ (((n : ℝ) - 1) / 2) *
              (((2 * k).factorial : ℝ) / (4 ^ k * k.factorial) * Real.sqrt Real.pi) /
              Real.Gamma ((n : ℝ) / 2 + k) * (1 / q * z ^ (-a) * Real.Gamma a)))
        = 2 / ((2 : ℝ) ^ n * (Real.pi ^ ((n : ℝ) / 2)) ^ 2 * q) *
            (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi) *
            ((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / (4 : ℝ) ^ k) *
            Real.Gamma a / (k.factorial * Real.Gamma ((n : ℝ) / 2 + k)) * z ^ (-a) := by
          rw [hpi_n]; field_simp [hfac_ne, hkf_ne, hGn_ne, hpi_ne, h4_ne, h2n_ne, hq0.ne']
      _ = 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (-‖x‖ ^ 2 / 4) ^ k *
            Real.Gamma a / (k.factorial * Real.Gamma ((n : ℝ) / 2 + k)) * z ^ (-a) := by
          rw [hpi_split, hxpow]; field_simp [hpi_ne, h2n_ne, hq0.ne', hkf_ne, hGn_ne]
  have htsum_even : (∑' m : ℕ, ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
            ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)) =
      ∑' k : ℕ, ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ (2 * k) /
            ((2 * k).factorial : ℂ)) * ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ) := by
    let term : ℕ → ℂ := fun m => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ ξ : OMA.S_mo_109443.Space n,
        ((Complex.I * ((‖x‖ * ξ (⟨0, hn⟩ : Fin n) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) *
          ((Real.exp (-z * ‖ξ‖ ^ q) : ℝ) : ℂ)
    change (∑' m : ℕ, term m) = ∑' k : ℕ, term (2 * k)
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun k : ↑(Function.support fun k => term (2 * k)) => 2 * k.val) ?_ ?_ ?_
    · intro a b h; exact Subtype.ext (by
        have h' : 2 * a.val = 2 * b.val := h
        omega)
    · intro m hm
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hmk : m = 2 * k := by omega
        refine ⟨⟨k, by rwa [Function.mem_support, ← hmk]⟩, hmk.symm⟩
      · exfalso; apply hm
        have hmk : m = 2 * k + 1 := by omega
        rw [hmk]; dsimp only [term]; rw [hodd k, mul_zero]
    · intro k; rfl
  rw [htsum_even]
  exact tsum_congr (fun k => (heven_eq k).symm)

lemma tsum_radialTermAbove_eq_integral (n : ℕ) (hn : 0 < n) {q : ℝ} (hq1 : 1 < q)
    (z : ℂ) (hz : 0 < z.re) (x : OMA.S_mo_109443.Space n) :
    (∑' k : ℕ, OMA.S_mo_109443.radialTermAbove n q z ‖x‖ k) =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let f : ℂ → ℂ := fun w => ∑' k : ℕ, OMA.S_mo_109443.radialTermAbove n q w ‖x‖ k
  let g : ℂ → ℂ := fun w => (1 / (2 * Real.pi) ^ n : ℝ) *
    ∫ ξ : OMA.S_mo_109443.Space n,
      OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q w ξ
  have hf_diff : DifferentiableOn ℂ f U := by
    intro w₀ hw₀
    have hw₀' : 0 < w₀.re := hw₀
    set δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hball : Metric.ball w₀ δ ⊆ U := fun w hw => by
      have : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
      have hdist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre_abs : |w.re - w₀.re| < δ := lt_of_le_of_lt this hdist
      change 0 < w.re; linarith [neg_abs_le (w.re - w₀.re), hre_abs, show δ = w₀.re / 2 from rfl]
    have hsum_δ : Summable (fun k : ℕ =>
        ‖OMA.S_mo_109443.radialTermAbove n q (δ : ℂ) ‖x‖ k‖) :=
      (summable_radialTermAbove n hn q hq1 (δ : ℂ) (by exact_mod_cast hδ.ne') ‖x‖).norm
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun w => OMA.S_mo_109443.radialTermAbove n q w ‖x‖ k) U := by
      intro k w hw
      unfold OMA.S_mo_109443.radialTermAbove
      exact ((hasDerivAt_id w).cpow_const (Or.inl hw)).const_mul _ |>.differentiableAt.differentiableWithinAt
    have hbound : ∀ k : ℕ, ∀ w ∈ Metric.ball w₀ δ,
        ‖OMA.S_mo_109443.radialTermAbove n q w ‖x‖ k‖ ≤
          ‖OMA.S_mo_109443.radialTermAbove n q (δ : ℂ) ‖x‖ k‖ := by
      intro k w hw
      have hre : δ < w.re := by
        have : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
        have hdist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hre_abs : |w.re - w₀.re| < δ := lt_of_le_of_lt this hdist
        linarith [neg_abs_le (w.re - w₀.re), hre_abs, show δ = w₀.re / 2 from rfl]
      have hwn : δ ≤ ‖w‖ := hre.le.trans (Complex.re_le_norm w)
      have hw_ne : w ≠ 0 := by intro h; simp [h] at hre; linarith
      unfold OMA.S_mo_109443.radialTermAbove
      set a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
      have ha_pos : 0 < a := by positivity
      rw [norm_mul, norm_mul,
        show ‖w ^ (-(a : ℂ))‖ = ‖w‖ ^ (-a) by
          rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
          simp [Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne)],
        show ‖((δ : ℂ)) ^ (-(a : ℂ))‖ = δ ^ (-a) by
          rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hδ.le,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ hwn (by linarith [ha_pos])) (norm_nonneg _)
    have hdiff_ball : DifferentiableOn ℂ f (Metric.ball w₀ δ) :=
      Complex.differentiableOn_tsum_of_summable_norm hsum_δ
        (fun k => (hterm_diff k).mono hball) Metric.isOpen_ball hbound
    exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := differentiableOn_fourier_damped n hn (by linarith) x
  have hfreq : ∃ᶠ w in 𝓝[{(1 : ℂ)}ᶜ] (1 : ℂ), f w = g w := by
    have ht : Tendsto (fun k : ℕ => ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[{(1 : ℂ)}ᶜ] 1) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      · filter_upwards with k
        simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have hr : (1 : ℝ) + 1 / ((k : ℝ) + 1) = 1 := Complex.ofReal_injective h
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨k, hk⟩ := (ht.eventually hs).exists
    exact ⟨_, hk, tsum_radialTermAbove_eq_integral_real n hn hq1 (by positivity) x⟩
  exact (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.analyticOnNhd hU_open) hU_pre (by simp [U]) hfreq hz


/-! ### Part 3c (`0 < q < 1`, `x ≠ 0`, `0 < z.re`): Regularized Mellin-IBP proof -/

private lemma rpow_neg_mul_exp_neg_div_le {p B t : ℝ} (hp : 0 < p) (hB : 0 < B) (ht : 0 < t) :
    t ^ (-p) * Real.exp (-B / t) ≤ (p / B) ^ p := by
  have hu : 0 < B / (p * t) := by positivity
  have h1 : B / (p * t) ≤ Real.exp (B / (p * t)) := by linarith [Real.add_one_le_exp (B / (p * t))]
  have h2 : (B / (p * t)) ^ p ≤ Real.exp (B / t) := by
    calc (B / (p * t)) ^ p ≤ (Real.exp (B / (p * t))) ^ p :=
          Real.rpow_le_rpow hu.le h1 hp.le
      _ = Real.exp (B / (p * t) * p) := (Real.exp_mul _ p).symm
      _ = Real.exp (B / t) := by congr 1; field_simp [hp.ne', ht.ne']
  have h3 : Real.exp (-B / t) ≤ (B / (p * t)) ^ (-p) := by
    rw [show -B / t = -(B / t) by ring, Real.exp_neg, Real.rpow_neg hu.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hu p) h2
  have h4 : (B / (p * t)) ^ (-p) = (p / B) ^ p * t ^ p := by
    rw [Real.rpow_neg hu.le, Real.div_rpow hB.le (by positivity), inv_div,
      Real.mul_rpow hp.le ht.le, Real.div_rpow hp.le hB.le]
    ring
  calc t ^ (-p) * Real.exp (-B / t)
      ≤ t ^ (-p) * ((p / B) ^ p * t ^ p) := by rw [← h4]; gcongr
    _ = (p / B) ^ p * (t ^ (-p) * t ^ p) := by ring
    _ = (p / B) ^ p := by rw [← Real.rpow_add ht]; simp

private lemma Gamma_one_add_ge_exp_neg_two {c : ℝ} (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) :
    Real.exp (-2) ≤ Real.Gamma (1 + c) := by
  rw [Real.Gamma_eq_integral (by linarith : 0 < 1 + c)]
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun u hu => show (0 : ℝ) < u by linarith [hu.1]
  have hint := Real.GammaIntegral_convergent (by linarith : 0 < 1 + c)
  have hmono : ∫ u in Ioc (1 : ℝ) 2, Real.exp (-u) * u ^ (1 + c - 1) ≤
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 + c - 1) :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (show 0 < u from hu).le _))
      hsub.eventuallyLE
  have hlow : Real.exp (-2) ≤ ∫ u in Ioc (1 : ℝ) 2, Real.exp (-u) * u ^ (1 + c - 1) := by
    have hconst : ∫ _u in Ioc (1 : ℝ) 2, Real.exp (-2) = Real.exp (-2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun u hu => ?_
    have h1 : Real.exp (-2) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    have h2 : (1 : ℝ) ≤ u ^ (1 + c - 1) := by
      rw [show 1 + c - 1 = c by ring]
      exact Real.one_le_rpow hu.1.le hc0
    calc Real.exp (-2) = Real.exp (-2) * 1 := by ring
      _ ≤ Real.exp (-u) * u ^ (1 + c - 1) := by gcongr
  exact hlow.trans hmono

private lemma rpow_self_le_exp_mul_ceil_factorial {s : ℝ} (hs : 1 ≤ s) :
    s ^ s ≤ Real.exp s * ((Nat.ceil s).factorial : ℝ) := by
  set m := Nat.ceil s
  have hm_ge : s ≤ (m : ℝ) := Nat.le_ceil s
  have hs_pos : 0 < s := by linarith
  have hterm : s ^ m / (m.factorial : ℝ) ≤ Real.exp s := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact Summable.le_tsum (Real.summable_pow_div_factorial s) m (fun j _ => by positivity)
  calc s ^ s ≤ s ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hs hm_ge
    _ = s ^ m := Real.rpow_natCast s m
    _ = (s ^ m / (m.factorial : ℝ)) * (m.factorial : ℝ) := by
        field_simp [(by positivity : (m.factorial : ℝ) ≠ 0)]
    _ ≤ Real.exp s * (m.factorial : ℝ) := by gcongr

private noncomputable def gaussKern (n : ℕ) (x : OMA.S_mo_109443.Space n) (w : ℂ) : ℂ :=
  ((Real.pi : ℂ) / w) ^ ((n : ℂ) / 2) * Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * w))

private lemma div_mem_slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    (Real.pi : ℂ) / w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr (by intro h; simp [h] at hw)
  rw [Complex.div_re]; simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_div]
  exact div_pos (mul_pos Real.pi_pos hw) hns

private lemma differentiableOn_gaussKern (n : ℕ) (x : OMA.S_mo_109443.Space n) :
    DifferentiableOn ℂ (gaussKern n x) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw_ne : w ≠ 0 := by intro h; simp [h] at hw
  unfold gaussKern
  have h1 : HasDerivAt (fun t : ℂ => (Real.pi : ℂ) / t) _ w :=
    (hasDerivAt_const w (Real.pi : ℂ)).div (hasDerivAt_id w) hw_ne
  have h2 := h1.cpow_const (c := (n : ℂ) / 2) (div_mem_slitPlane_of_re_pos hw)
  have h3 : HasDerivAt (fun t : ℂ => -((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * t)) _ w :=
    (hasDerivAt_const w (-((‖x‖ ^ 2 : ℝ) : ℂ))).div ((hasDerivAt_id w).const_mul 4)
      (mul_ne_zero (by norm_num) hw_ne)
  exact (h2.mul h3.cexp).differentiableAt.differentiableWithinAt

private lemma iteratedDeriv_gaussKern_eq_integral (n : ℕ) (hn : 0 < n)
    (x : OMA.S_mo_109443.Space n) (m : ℕ) :
    ∀ {w : ℂ}, 0 < w.re →
      (-1 : ℂ) ^ m * iteratedDeriv m (gaussKern n x) w =
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ *
            (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-w * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
  induction m with
  | zero =>
    intro w hw
    simp only [pow_zero, one_mul, iteratedDeriv_zero, mul_zero, Complex.ofReal_one, one_mul]
    have hGF := integral_cexp_neg_mul_sq_norm_add (V := OMA.S_mo_109443.Space n) (b := w) hw Complex.I x
    have hfin : Module.finrank ℝ (OMA.S_mo_109443.Space n) = n := finrank_euclideanSpace_fin
    rw [hfin] at hGF
    unfold gaussKern
    rw [show -((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * w) = Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * w) by
      rw [Complex.I_sq]; push_cast; ring, ← hGF]
    congr 1; ext ξ; unfold OMA.S_mo_109443.inversePhase
    rw [real_inner_comm ξ x, Complex.exp_add]; push_cast; ring
  | succ m ih =>
    intro w hw
    set δ : ℝ := w.re / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set s : Set ℂ := {t : ℂ | δ < t.re}
    have hs_nhds : s ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show δ < w.re by dsimp only [δ]; linarith)
    have hmeas_F : ∀ t : ℂ, AEStronglyMeasurable
        (fun ξ : OMA.S_mo_109443.Space n =>
          OMA.S_mo_109443.inversePhase x ξ *
            (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-t * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) volume := by
      intro t; unfold OMA.S_mo_109443.inversePhase
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).cexp.mul
        ((Complex.continuous_ofReal.comp (continuous_norm.pow (2 * m))).mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).cexp))).aestronglyMeasurable
    have hbound_int : ∀ {p c : ℝ}, 0 ≤ p → 0 < c →
        Integrable (fun ξ : OMA.S_mo_109443.Space n => ‖ξ‖ ^ p * Real.exp (-c * ‖ξ‖ ^ 2)) := by
      intro p c hp hc
      simpa [Real.rpow_two] using integrable_norm_rpow_mul_exp_neg_rpow n hn hp (by norm_num : (0 : ℝ) < 2) hc
    have hint_w : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
        OMA.S_mo_109443.inversePhase x ξ *
          (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-w * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) volume := by
      refine (hbound_int (p := (2 * m : ℝ)) (c := w.re) (by positivity) hw).mono' (hmeas_F w) ?_
      filter_upwards with ξ
      rw [norm_mul, norm_mul, norm_inversePhase, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg ξ) _), Complex.norm_exp,
        show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      have : (-w * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -w.re * ‖ξ‖ ^ 2 := by
        rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [this]
    let F' : ℂ → OMA.S_mo_109443.Space n → ℂ := fun t ξ =>
      OMA.S_mo_109443.inversePhase x ξ *
        (-(((‖ξ‖ ^ (2 * (m + 1)) : ℝ) : ℂ)) * Complex.exp (-t * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))
    have hmeas_F' : AEStronglyMeasurable (F' w) volume := by
      dsimp only [F']; unfold OMA.S_mo_109443.inversePhase
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).cexp.mul
        ((Complex.continuous_ofReal.comp (continuous_norm.pow (2 * (m + 1)))).neg.mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).cexp))).aestronglyMeasurable
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (x₀ := w) (s := s)
      (F := fun t ξ => OMA.S_mo_109443.inversePhase x ξ *
        (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-t * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))
      (F' := F')
      (bound := fun ξ => ‖ξ‖ ^ ((2 * (m + 1) : ℕ) : ℝ) * Real.exp (-δ * ‖ξ‖ ^ 2))
      hs_nhds (Eventually.of_forall hmeas_F) hint_w hmeas_F' ?_
      (hbound_int (by positivity) hδ) ?_).2
    · have hev : (fun t => (-1 : ℂ) ^ m * iteratedDeriv m (gaussKern n x) t) =ᶠ[𝓝 w]
          (fun t => ∫ ξ : OMA.S_mo_109443.Space n,
            OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-t * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with t ht
        exact ih ht
      have hd_eq : deriv (fun t => (-1 : ℂ) ^ m * iteratedDeriv m (gaussKern n x) t) w =
          ∫ ξ : OMA.S_mo_109443.Space n, F' w ξ := (hev.deriv_eq).trans hderiv.deriv
      rw [deriv_const_mul_field'] at hd_eq
      dsimp only at hd_eq
      rw [iteratedDeriv_succ, pow_succ, mul_assoc,
        show (-1 : ℂ) ^ m * ((-1 : ℂ) * deriv (iteratedDeriv m (gaussKern n x)) w) =
          -((-1 : ℂ) ^ m * deriv (iteratedDeriv m (gaussKern n x)) w) by ring,
        hd_eq, ← integral_neg]
      congr 1; ext ξ; dsimp only [F']; ring
    · filter_upwards with ξ t ht
      have ht' : δ < t.re := ht
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_neg, norm_inversePhase, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg ξ) _), Complex.norm_exp, Real.rpow_natCast]
      have : (-t * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -t.re * ‖ξ‖ ^ 2 := by
        rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [this]; gcongr
    · filter_upwards with ξ t _
      have hlin : HasDerivAt (fun u : ℂ => -u * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) t :=
        ((hasDerivAt_id t).neg.mul_const _).congr_deriv (by ring)
      have hmul := (hlin.cexp.const_mul ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ)).const_mul
        (OMA.S_mo_109443.inversePhase x ξ)
      exact hmul.congr_deriv (by
        dsimp only [F']; push_cast
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring)

private lemma norm_iteratedDeriv_gaussKern_le (n : ℕ) (hn : 0 < n)
    (x : OMA.S_mo_109443.Space n) (s : ℕ) {a : ℝ} (ha : 0 < a) :
    ‖iteratedDeriv s (gaussKern n x) (a : ℂ)‖ ≤
      (s.factorial : ℝ) * (2 / a) ^ s * (2 * Real.pi / a) ^ ((n : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (18 * a)) := by
  have hball_sub : Metric.closedBall (a : ℂ) (a / 2) ⊆ {w : ℂ | 0 < w.re} := by
    intro w hw
    have hdist : ‖w - (a : ℂ)‖ ≤ a / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hre : |w.re - a| ≤ a / 2 :=
      (show |w.re - a| ≤ ‖w - (a : ℂ)‖ by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (a : ℂ))).trans hdist
    change 0 < w.re; linarith [neg_abs_le (w.re - a)]
  have hdiff_cl : DiffContOnCl ℂ (gaussKern n x) (Metric.ball (a : ℂ) (a / 2)) :=
    ((differentiableOn_gaussKern n x).mono hball_sub).diffContOnCl_ball (subset_refl _)
  have hsphere : ∀ w ∈ Metric.sphere (a : ℂ) (a / 2),
      ‖gaussKern n x w‖ ≤ (2 * Real.pi / a) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (18 * a)) := by
    intro w hw
    have hdist : ‖w - (a : ℂ)‖ = a / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hre_abs : |w.re - a| ≤ a / 2 :=
      (show |w.re - a| ≤ ‖w - (a : ℂ)‖ by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (a : ℂ))).trans hdist.le
    have hre_lo : a / 2 ≤ w.re := by linarith [neg_abs_le (w.re - a)]
    have hnorm_lo : a / 2 ≤ ‖w‖ := hre_lo.trans (Complex.re_le_norm w)
    have hnorm_hi : ‖w‖ ≤ 3 * a / 2 := by
      have htri := norm_add_le (w - (a : ℂ)) (a : ℂ)
      simp only [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg ha.le] at htri
      linarith
    have hw_ne : w ≠ 0 := by intro h; simp [h] at hre_lo; linarith
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    unfold gaussKern
    rw [norm_mul, Complex.norm_exp]
    have h1 : ‖((Real.pi : ℂ) / w) ^ ((n : ℂ) / 2)‖ = (Real.pi / ‖w‖) ^ ((n : ℝ) / 2) := by
      rw [Complex.cpow_def_of_ne_zero (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hw_ne),
        Complex.norm_exp]
      rw [show ((Real.pi : ℂ) / w).log * ((n : ℂ) / 2) =
          Complex.log ((Real.pi : ℂ) / w) * (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re, norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.rpow_def_of_pos (div_pos Real.pi_pos hwn)]
    have h1_le : (Real.pi / ‖w‖) ^ ((n : ℝ) / 2) ≤ (2 * Real.pi / a) ^ ((n : ℝ) / 2) := by
      apply Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [show 2 * Real.pi / a = Real.pi / (a / 2) by ring]
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hnorm_lo
    have h2_re : (-((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * w)).re =
        -(‖x‖ ^ 2 / 4) * (w.re / ‖w‖ ^ 2) := by
      have h4w : Complex.normSq (4 * w) = 16 * ‖w‖ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, norm_mul]; norm_num; ring
      rw [Complex.div_re]; simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, h4w]
      have h4re : (4 * w).re = 4 * w.re := by
        rw [Complex.mul_re]; norm_num
      rw [h4re]; ring
    have h2_le : Real.exp (-(‖x‖ ^ 2 / 4) * (w.re / ‖w‖ ^ 2)) ≤ Real.exp (-‖x‖ ^ 2 / (18 * a)) := by
      apply Real.exp_le_exp.mpr
      have hquot : 2 / (9 * a) ≤ w.re / ‖w‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hwn)]
        have hsq : ‖w‖ ^ 2 ≤ (3 * a / 2) ^ 2 := by nlinarith
        nlinarith
      rw [show -‖x‖ ^ 2 / (18 * a) = -(‖x‖ ^ 2 / 4) * (2 / (9 * a)) by ring]
      exact mul_le_mul_of_nonpos_left hquot (by nlinarith [sq_nonneg ‖x‖])
    rw [h1, h2_re]
    exact mul_le_mul h1_le h2_le (Real.exp_pos _).le (by positivity)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s (by linarith : 0 < a / 2)
    hdiff_cl hsphere
  calc ‖iteratedDeriv s (gaussKern n x) (a : ℂ)‖
      ≤ (s.factorial : ℝ) * ((2 * Real.pi / a) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (18 * a))) /
          (a / 2) ^ s := hC
    _ = (s.factorial : ℝ) * (2 / a) ^ s * (2 * Real.pi / a) ^ ((n : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / (18 * a)) := by
        rw [div_eq_mul_inv, ← inv_pow, inv_div]; ring

private lemma differentiableOn_iteratedDeriv_gaussKern (n : ℕ) (x : OMA.S_mo_109443.Space n) (s : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv s (gaussKern n x)) {w : ℂ | 0 < w.re} := by
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k (gaussKern n x)) {w : ℂ | 0 < w.re} := by
    intro k; induction k with
    | zero => simpa [iteratedDeriv_zero] using differentiableOn_gaussKern n x
    | succ k ih =>
      have : iteratedDeriv (k + 1) (gaussKern n x) = deriv (iteratedDeriv k (gaussKern n x)) :=
        iteratedDeriv_succ
      rw [this]; exact ih.deriv hU_open
  exact hdiff s

private lemma gaussKern_deriv_comp_ofReal (n : ℕ) (x : OMA.S_mo_109443.Space n)
    (s : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => iteratedDeriv s (gaussKern n x) (t : ℂ))
      (iteratedDeriv (s + 1) (gaussKern n x) (u : ℂ)) u := by
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableAt ℂ (iteratedDeriv s (gaussKern n x)) (u : ℂ) :=
    (differentiableOn_iteratedDeriv_gaussKern n x s).differentiableAt
      (hU_open.mem_nhds (by simpa using hu))
  have hd : HasDerivAt (iteratedDeriv s (gaussKern n x))
      (iteratedDeriv (s + 1) (gaussKern n x) (u : ℂ)) (u : ℂ) := by
    rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt
  simpa using hd.comp_ofReal

private lemma integrableOn_gaussKern_term (n : ℕ) (hn : 0 < n)
    (x : OMA.S_mo_109443.Space n) (hx : x ≠ 0) (j : ℕ) {β : ℝ} (hβ : β < (n : ℝ) / 2 + (j : ℝ) - 1) :
    IntegrableOn (fun u : ℝ => ((u ^ β : ℝ) : ℂ) *
      ((-1 : ℂ) ^ j * iteratedDeriv j (gaussKern n x) (u : ℂ))) (Ioi 0) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set B : ℝ := ‖x‖ ^ 2 / 18
  have hB : 0 < B := by positivity
  set p : ℝ := (n : ℝ) / 2 + (j : ℝ) - β - 1
  have hp : 0 < p := by dsimp only [p]; linarith
  set C : ℝ := (j.factorial : ℝ) * (2 : ℝ) ^ j * (2 * Real.pi) ^ ((n : ℝ) / 2)
  have hcont : ContinuousOn (fun u : ℝ => ((u ^ β : ℝ) : ℂ) *
      ((-1 : ℂ) ^ j * iteratedDeriv j (gaussKern n x) (u : ℂ))) (Ioi 0) := by
    refine (Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_id.rpow_const fun u hu => Or.inl (show (0 : ℝ) < u from hu).ne')
      (mapsTo_univ _ _)).mul ?_
    exact continuousOn_const.mul (fun u hu =>
      (gaussKern_deriv_comp_ofReal n x j hu).continuousAt.continuousWithinAt)
  refine ((integrable_inv_pow_exp_inv hp hB).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _),
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc u ^ β * ‖iteratedDeriv j (gaussKern n x) (u : ℂ)‖
      ≤ u ^ β * ((j.factorial : ℝ) * (2 / u) ^ j * (2 * Real.pi / u) ^ ((n : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / (18 * u))) := by
        gcongr; exact norm_iteratedDeriv_gaussKern_le n hn x j hu'
    _ = C * (u ^ (-(p + 1)) * Real.exp (-B / u)) := by
        rw [div_pow, Real.div_rpow (by positivity) hu'.le,
          show -‖x‖ ^ 2 / (18 * u) = -B / u by dsimp only [B]; ring]
        have hupow : u ^ β / u ^ j / u ^ ((n : ℝ) / 2) = u ^ (-(p + 1)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_natCast u j,
            ← Real.rpow_neg hu'.le, ← Real.rpow_neg hu'.le,
            ← Real.rpow_add hu', ← Real.rpow_add hu']
          congr 1; dsimp only [p]; ring
        calc u ^ β * ((j.factorial : ℝ) * (2 ^ j / u ^ j) *
              ((2 * Real.pi) ^ ((n : ℝ) / 2) / u ^ ((n : ℝ) / 2)) * Real.exp (-B / u))
            = C * ((u ^ β / u ^ j / u ^ ((n : ℝ) / 2)) * Real.exp (-B / u)) := by
              dsimp only [C]; ring
          _ = C * (u ^ (-(p + 1)) * Real.exp (-B / u)) := by rw [hupow]

private lemma tendsto_gaussKern_term_zero_and_atTop (n : ℕ) (hn : 0 < n)
    (x : OMA.S_mo_109443.Space n) (hx : x ≠ 0) (s : ℕ) {α : ℝ} (hα : α ≤ 0) :
    Tendsto (fun u : ℝ => ((u ^ α : ℝ) : ℂ) * ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)))
        (𝓝[Ioi 0] 0) (𝓝 0) ∧
    Tendsto (fun u : ℝ => ((u ^ α : ℝ) : ℂ) * ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)))
        atTop (𝓝 0) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set B : ℝ := ‖x‖ ^ 2 / 18
  have hB : 0 < B := by positivity
  set C : ℝ := (s.factorial : ℝ) * (2 : ℝ) ^ s * (2 * Real.pi) ^ ((n : ℝ) / 2)
  have hnorm_le : ∀ u : ℝ, 0 < u →
      ‖((u ^ α : ℝ) : ℂ) * ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ))‖ ≤
        C * (u ^ (-((n : ℝ) / 2 + (s : ℝ) - α)) * Real.exp (-B / u)) := by
    intro u hu'
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _),
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc u ^ α * ‖iteratedDeriv s (gaussKern n x) (u : ℂ)‖
        ≤ u ^ α * ((s.factorial : ℝ) * (2 / u) ^ s * (2 * Real.pi / u) ^ ((n : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / (18 * u))) := by
          gcongr; exact norm_iteratedDeriv_gaussKern_le n hn x s hu'
      _ = C * (u ^ (-((n : ℝ) / 2 + (s : ℝ) - α)) * Real.exp (-B / u)) := by
          rw [div_pow, Real.div_rpow (by positivity) hu'.le,
            show -‖x‖ ^ 2 / (18 * u) = -B / u by dsimp only [B]; ring]
          have hupow : u ^ α / u ^ s / u ^ ((n : ℝ) / 2) = u ^ (-((n : ℝ) / 2 + (s : ℝ) - α)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_natCast u s,
              ← Real.rpow_neg hu'.le, ← Real.rpow_neg hu'.le,
              ← Real.rpow_add hu', ← Real.rpow_add hu']
            congr 1; ring
          calc u ^ α * ((s.factorial : ℝ) * (2 ^ s / u ^ s) *
                ((2 * Real.pi) ^ ((n : ℝ) / 2) / u ^ ((n : ℝ) / 2)) * Real.exp (-B / u))
              = C * ((u ^ α / u ^ s / u ^ ((n : ℝ) / 2)) * Real.exp (-B / u)) := by
                dsimp only [C]; ring
            _ = C * (u ^ (-((n : ℝ) / 2 + (s : ℝ) - α)) * Real.exp (-B / u)) := by rw [hupow]
  constructor
  · set p : ℝ := (n : ℝ) / 2 + (s : ℝ) - α + 1
    have hp : 0 < p := by
      dsimp only [p]
      linarith [show (0 : ℝ) < (n : ℝ) / 2 by positivity, show (0 : ℝ) ≤ (s : ℝ) by positivity]
    refine squeeze_zero_norm' ?_ (by
      have hc0 : Continuous (fun u : ℝ => C * (p / B) ^ p * u) := continuous_const.mul continuous_id
      have ht0 : Tendsto (fun u : ℝ => C * (p / B) ^ p * u) (𝓝[Ioi 0] 0) (𝓝 0) := by
        simpa using (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact ht0)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    refine (hnorm_le u hu').trans ?_
    have hsplit : u ^ (-((n : ℝ) / 2 + (s : ℝ) - α)) = u * u ^ (-p) := by
      calc u ^ (-((n : ℝ) / 2 + (s : ℝ) - α))
          = u ^ ((1 : ℝ) + (-p)) := by congr 1; dsimp only [p]; ring
        _ = u ^ (1 : ℝ) * u ^ (-p) := Real.rpow_add hu' _ _
        _ = u * u ^ (-p) := by rw [Real.rpow_one]
    have hbd := rpow_neg_mul_exp_neg_div_le hp hB hu'
    rw [hsplit]
    calc C * (u * u ^ (-p) * Real.exp (-B / u))
        = C * (u * (u ^ (-p) * Real.exp (-B / u))) := by ring
      _ ≤ C * (u * (p / B) ^ p) := by gcongr
      _ = C * (p / B) ^ p * u := by ring
  · set r0 : ℝ := (n : ℝ) / 2 + (s : ℝ) - α
    have hr0 : 0 < r0 := by dsimp only [r0]; linarith [show (0 : ℝ) < (n : ℝ) / 2 by positivity]
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_rpow_neg_atTop hr0).const_mul C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu'
    refine (hnorm_le u hu').trans ?_
    have hexp : Real.exp (-B / u) ≤ 1 := by
      rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hu'.le
    calc C * (u ^ (-r0) * Real.exp (-B / u))
        ≤ C * (u ^ (-r0) * 1) := by gcongr
      _ = C * u ^ (-r0) := by ring

private lemma ibp_gaussKern_step (n : ℕ) (hn : 0 < n) (x : OMA.S_mo_109443.Space n) (hx : x ≠ 0)
    (s : ℕ) {α : ℝ} (hα : α ≤ 0) :
    ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (s + 1) * iteratedDeriv (s + 1) (gaussKern n x) (u : ℂ)) =
      (α : ℂ) * ∫ u in Ioi (0 : ℝ), ((u ^ (α - 1) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)) := by
  let f : ℝ → ℂ := fun u =>
    if u = 0 then 0 else -(((u ^ α : ℝ) : ℂ) * ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)))
  let f' : ℝ → ℂ := fun u =>
    ((u ^ α : ℝ) : ℂ) * ((-1 : ℂ) ^ (s + 1) * iteratedDeriv (s + 1) (gaussKern n x) (u : ℂ)) -
      (α : ℂ) * (((u ^ (α - 1) : ℝ) : ℂ) * ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)))
  have ⟨h0, hinf⟩ := tendsto_gaussKern_term_zero_and_atTop n hn x hx s hα
  have hcont0 : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, show f 0 = 0 by simp [f]]
    rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext u; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_insert, tendsto_sup]
    constructor
    · simpa [f] using (tendsto_pure_nhds f 0)
    · have h0n : Tendsto (fun u : ℝ => -(((u ^ α : ℝ) : ℂ) *
          ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)))) (𝓝[Ioi 0] 0) (𝓝 0) := by
        simpa [neg_zero] using h0.neg
      refine h0n.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [f, (show 0 < u from hu).ne']
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (f' u) u := by
    intro u hu
    have hu' : 0 < u := hu
    have hd1 : HasDerivAt (fun t : ℝ => ((t ^ α : ℝ) : ℂ)) (((α * u ^ (α - 1) : ℝ) : ℂ)) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu'.ne')).ofReal_comp
    have hd2 : HasDerivAt (fun t : ℝ => (-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (t : ℂ))
        ((-1 : ℂ) ^ s * iteratedDeriv (s + 1) (gaussKern n x) (u : ℂ)) u :=
      (gaussKern_deriv_comp_ofReal n x s hu').const_mul _
    have hneg := (hd1.mul hd2).neg
    have hcongr : f =ᶠ[𝓝 u] fun t : ℝ =>
        -(((t ^ α : ℝ) : ℂ) * ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (t : ℂ))) := by
      filter_upwards [Ioi_mem_nhds hu'] with t ht
      simp [f, (show 0 < t from ht).ne']
    exact (hneg.congr_of_eventuallyEq hcongr).congr_deriv (by
      dsimp only [f']; push_cast; rw [pow_succ]; ring)
  have hint1 : IntegrableOn (fun u : ℝ => ((u ^ α : ℝ) : ℂ) *
      ((-1 : ℂ) ^ (s + 1) * iteratedDeriv (s + 1) (gaussKern n x) (u : ℂ))) (Ioi 0) :=
    integrableOn_gaussKern_term n hn x hx (s + 1) (by push_cast; linarith [show (0 : ℝ) < (n : ℝ) / 2 by positivity])
  have hint2 : IntegrableOn (fun u : ℝ => ((u ^ (α - 1) : ℝ) : ℂ) *
      ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ))) (Ioi 0) :=
    integrableOn_gaussKern_term n hn x hx s (by linarith [show (0 : ℝ) < (n : ℝ) / 2 by positivity])
  have hf'_int : IntegrableOn f' (Ioi 0) := hint1.sub (hint2.const_mul _)
  have hf_inf : Tendsto f atTop (𝓝 0) := by
    have hin : Tendsto (fun u : ℝ => -(((u ^ α : ℝ) : ℂ) *
        ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)))) atTop (𝓝 0) := by
      simpa [neg_zero] using hinf.neg
    refine hin.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp [f, hu.ne']
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hf'_int hf_inf
  simp only [show f 0 = 0 by simp [f], sub_zero] at hftc
  rw [integral_sub hint1 (hint2.const_mul _), integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

private lemma ibp_gaussKern_gen (n : ℕ) (hn : 0 < n) (x : OMA.S_mo_109443.Space n) (hx : x ≠ 0) :
    ∀ (k s : ℕ) {α : ℝ}, α ≤ 0 →
      ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (s + k) * iteratedDeriv (s + k) (gaussKern n x) (u : ℂ)) =
        (∏ i ∈ Finset.range k, ((α - (i : ℝ) : ℝ) : ℂ)) *
          ∫ u in Ioi (0 : ℝ), ((u ^ (α - (k : ℝ)) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ s * iteratedDeriv s (gaussKern n x) (u : ℂ)) := by
  intro k
  induction k with
  | zero => intro s α _; simp
  | succ k ih =>
    intro s α hα
    have hstep := ibp_gaussKern_step n hn x hx (s + k) hα
    rw [show s + (k + 1) = (s + k) + 1 by omega, hstep]
    have hih := ih s (α := α - 1) (by linarith)
    rw [hih, ← mul_assoc, Finset.prod_range_succ']
    congr 1
    · rw [mul_comm]; congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_; push_cast; ring
      · simp
    · congr 1; ext u; push_cast; ring_nf

private lemma prod_sub_div_Gamma_eq {b : ℝ} (hb : 0 < b) :
    let m := Nat.floor b + 1
    let c := (m : ℝ) - b
    (∏ i ∈ Finset.range m, (c - 1 - (i : ℝ))) / Real.Gamma c =
      -Real.sin (Real.pi * b) * Real.Gamma (1 + b) / Real.pi := by
  intro m c
  have hc0 : 0 < c := by
    dsimp only [c, m]; push_cast; linarith [Nat.lt_floor_add_one b]
  have hc1 : c ≤ 1 := by
    dsimp only [c, m]; push_cast; linarith [Nat.floor_le hb.le]
  by_cases hceq : c = 1
  · have hzero : ∏ i ∈ Finset.range m, (c - 1 - (i : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by dsimp only [m]; omega : 0 < m))
        (by rw [hceq]; simp)
    have hb_eq : b = ((Nat.floor b : ℕ) : ℝ) := by
      dsimp only [c, m] at hceq; push_cast at hceq; linarith
    have hsin : Real.sin (Real.pi * b) = 0 := by
      rw [hb_eq, mul_comm]; exact Real.sin_nat_mul_pi (Nat.floor b)
    rw [hzero, zero_div, hsin]; simp
  · have hclt : c < 1 := lt_of_le_of_ne hc1 hceq
    have hprod : ∀ j : ℕ, ∏ i ∈ Finset.range j, (c - 1 - (i : ℝ)) =
        (-1 : ℝ) ^ j * (Real.Gamma ((j : ℝ) + 1 - c) / Real.Gamma (1 - c)) := by
      intro j
      induction j with
      | zero =>
        simp [div_self (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - c)).ne']
      | succ j ih =>
        rw [Finset.prod_range_succ, ih, pow_succ]
        have hG : Real.Gamma (((j + 1 : ℕ) : ℝ) + 1 - c) =
            ((j : ℝ) + 1 - c) * Real.Gamma ((j : ℝ) + 1 - c) := by
          rw [show ((j + 1 : ℕ) : ℝ) + 1 - c = ((j : ℝ) + 1 - c) + 1 by push_cast; ring,
            Real.Gamma_add_one (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity] : ((j : ℝ) + 1 - c) ≠ 0)]
        rw [hG]; ring
    rw [hprod m, show (m : ℝ) + 1 - c = 1 + b by dsimp only [c]; ring]
    have hrefl := Real.Gamma_mul_Gamma_one_sub c
    have hsin_c : Real.sin (Real.pi * c) = -(-1 : ℝ) ^ m * Real.sin (Real.pi * b) := by
      rw [show Real.pi * c = -(Real.pi * b) + (m : ℝ) * Real.pi by dsimp only [c]; ring,
        Real.sin_add_nat_mul_pi, Real.sin_neg]
      ring
    have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc0).ne'
    have hG1c_ne : Real.Gamma (1 - c) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsin_ne : Real.sin (Real.pi * c) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hc0)
        (by nlinarith [Real.pi_pos])).ne'
    have hmul : Real.Gamma (1 - c) * Real.Gamma c = Real.pi / Real.sin (Real.pi * c) := by
      rw [mul_comm, hrefl]
    calc (-1 : ℝ) ^ m * (Real.Gamma (1 + b) / Real.Gamma (1 - c)) / Real.Gamma c
        = (-1 : ℝ) ^ m * Real.Gamma (1 + b) / (Real.Gamma (1 - c) * Real.Gamma c) := by
          field_simp [hGc_ne, hG1c_ne]
      _ = (-1 : ℝ) ^ m * Real.Gamma (1 + b) * Real.sin (Real.pi * c) / Real.pi := by
          rw [hmul]; field_simp [Real.pi_ne_zero, hsin_ne]
      _ = -(((-1 : ℝ) ^ m) ^ 2) * Real.sin (Real.pi * b) * Real.Gamma (1 + b) / Real.pi := by
          rw [hsin_c]; ring
      _ = -Real.sin (Real.pi * b) * Real.Gamma (1 + b) / Real.pi := by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num

set_option maxHeartbeats 800000 in
lemma tsum_radialTermBelow_eq_integral (n : ℕ) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℂ) (hz : 0 < z.re) (x : OMA.S_mo_109443.Space n) (hx : x ≠ 0) :
    (∑' k : ℕ, OMA.S_mo_109443.radialTermBelow n q z ‖x‖ (k + 1)) =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set B : ℝ := ‖x‖ ^ 2 / 18
  have hB : 0 < B := by positivity
  -- Define regularized term I_k(ε) = (1/Γ(c)) ∫_0^∞ u^{c-1} (-1)^m G^{(m)}(ε+u) du for k ≥ 1
  let Ik : ℕ → ℝ → ℂ := fun k ε =>
    let b : ℝ := q * (k : ℝ) / 2
    let m : ℕ := Nat.floor b + 1
    let c : ℝ := (m : ℝ) - b
    ((1 / Real.Gamma c : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ),
      ((u ^ (c - 1) : ℝ) : ℂ) * ((-1 : ℂ) ^ m * iteratedDeriv m (gaussKern n x) ((ε + u : ℝ) : ℂ))
  -- Step 1: Uniform bound on ‖(-z)^k / k! * Ik k ε‖ for ALL ε ≥ 0, k ≥ 1
  let dom : ℕ → ℝ := fun k =>
    let b : ℝ := q * (k : ℝ) / 2
    let m : ℕ := Nat.floor b + 1
    let c : ℝ := (m : ℝ) - b
    let p : ℝ := (n : ℝ) / 2 + b
    let s : ℝ := (n : ℝ) / 2 + (m : ℝ)
    (‖z‖ ^ k / (k.factorial : ℝ)) *
      ((m.factorial : ℝ) * (2 : ℝ) ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
        (Real.exp 2 * (s / B) ^ s + 1 / (p * Real.exp (-2))))
  have hIk_bound : ∀ (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε),
      let b : ℝ := q * (k : ℝ) / 2
      let m : ℕ := Nat.floor b + 1
      let c : ℝ := (m : ℝ) - b
      let p : ℝ := (n : ℝ) / 2 + b
      let s : ℝ := (n : ℝ) / 2 + (m : ℝ)
      (∀ u ∈ Ioi (0 : ℝ),
        ‖((u ^ (c - 1) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ m * iteratedDeriv m (gaussKern n x) ((ε + u : ℝ) : ℂ))‖ ≤
        (m.factorial : ℝ) * (2 : ℝ) ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
          (u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))))) := by
    intro k hk ε hε b m c p s u hu
    have hu' : 0 < u := hu
    have hεu : 0 < ε + u := by linarith
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hc0 : 0 < c := by dsimp only [c, m]; push_cast; linarith [Nat.lt_floor_add_one b]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _),
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hGbd := norm_iteratedDeriv_gaussKern_le n hn x m hεu
    have hfactor : (m.factorial : ℝ) * (2 / (ε + u)) ^ m * (2 * Real.pi / (ε + u)) ^ ((n : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (18 * (ε + u))) =
        (m.factorial : ℝ) * (2 : ℝ) ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
          ((ε + u) ^ (-s) * Real.exp (-B / (ε + u))) := by
      rw [div_pow, Real.div_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hεu.le]
      rw [show -‖x‖ ^ 2 / (18 * (ε + u)) = -B / (ε + u) by dsimp only [B]; field_simp [hεu.ne']]
      have hspow : ((ε + u) ^ m : ℝ)⁻¹ * ((ε + u) ^ ((n : ℝ) / 2))⁻¹ = (ε + u) ^ (-s) := by
        rw [← Real.rpow_natCast (ε + u) m, ← Real.rpow_neg hεu.le, ← Real.rpow_neg hεu.le,
          ← Real.rpow_add hεu]
        congr 1; dsimp only [s]; ring
      calc (m.factorial : ℝ) * (2 ^ m / (ε + u) ^ m) *
            ((2 * Real.pi) ^ ((n : ℝ) / 2) / (ε + u) ^ ((n : ℝ) / 2)) * Real.exp (-B / (ε + u))
          = (m.factorial : ℝ) * 2 ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
              (((ε + u) ^ m)⁻¹ * ((ε + u) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-B / (ε + u))) := by ring
        _ = (m.factorial : ℝ) * 2 ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
              ((ε + u) ^ (-s) * Real.exp (-B / (ε + u))) := by rw [hspow]
    calc u ^ (c - 1) * ‖iteratedDeriv m (gaussKern n x) ((ε + u : ℝ) : ℂ)‖
        ≤ u ^ (c - 1) * ((m.factorial : ℝ) * (2 / (ε + u)) ^ m *
            (2 * Real.pi / (ε + u)) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (18 * (ε + u)))) := by
          gcongr
      _ = (m.factorial : ℝ) * 2 ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
            (u ^ (c - 1) * ((ε + u) ^ (-s) * Real.exp (-B / (ε + u)))) := by rw [hfactor]; ring
      _ ≤ (m.factorial : ℝ) * 2 ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
            (u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c)))) := by
          gcongr
          by_cases hu1 : u ≤ 1
          · rw [if_pos hu1]; exact rpow_neg_mul_exp_neg_div_le hs_pos hB hεu
          · rw [if_neg hu1]
            have hexp : Real.exp (-B / (ε + u)) ≤ 1 := by
              rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
              exact div_nonpos_of_nonpos_of_nonneg (by linarith) hεu.le
            have hpc : p + c = s := by dsimp only [p, c, s]; ring
            calc (ε + u) ^ (-s) * Real.exp (-B / (ε + u))
                ≤ (ε + u) ^ (-s) * 1 := by gcongr
              _ = (ε + u) ^ (-s) := mul_one _
              _ ≤ u ^ (-s) := Real.rpow_le_rpow_of_nonpos hu' (by linarith) (by linarith)
              _ = u ^ (-(p + c)) := by rw [hpc]
  -- Step 2: Summability of `dom (k + 1)`
  have hdom_sum : Summable (fun k : ℕ => dom (k + 1)) := by
    have h1 : ∀ (k : ℕ), 0 ≤ dom (k + 1) := by intro k; dsimp only [dom]; positivity
    -- Bound m! * (s/B)^s ≤ (m + ⌈s⌉)! * (e / B)^s ≤ (K - m')! * C^K
    set D : ℝ := max (Real.exp 1 / B) 1 * 2
    set C0 : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) *
      (Real.exp 2 + 2 * Real.exp 2) * (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2)
    set C : ℝ := ‖z‖ * (2 * max (Real.exp 1 / B) 1) ^ q
    have hC_nn : 0 ≤ C := by positivity
    have hC0_nn : 0 ≤ C0 := by positivity
    refine Summable.of_norm_bounded_eventually (g := fun k : ℕ => (2 * C0) * (1 / 2 : ℝ) ^ (k + 1)) ?_ ?_
    · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective).mul_left (2 * C0)
    · set δ : ℝ := (1 - q) / 4
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hev : ∀ᶠ K : ℕ in atTop,
          ((n : ℝ) + 6) ≤ (1 - q) / 2 * (K : ℝ) ∧
          (2 : ℝ) ≤ (K : ℝ) ∧
          (2 : ℝ) ≤ δ * (K : ℝ) ∧
          C * (2 / (K : ℝ)) ^ (δ / 2) ≤ (1 / 2 : ℝ) := by
        have hpos : 0 < (1 - q) / 2 := by linarith
        have a1 : ∀ᶠ K : ℕ in atTop, ((n : ℝ) + 6) ≤ (1 - q) / 2 * (K : ℝ) := by
          filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
            (((n : ℝ) + 6) / ((1 - q) / 2))] with K hK
          nlinarith [mul_div_cancel₀ ((n : ℝ) + 6) hpos.ne']
        have a2 : ∀ᶠ K : ℕ in atTop, (2 : ℝ) ≤ (K : ℝ) := by
          filter_upwards [eventually_ge_atTop 2] with K hK; exact_mod_cast hK
        have a3 : ∀ᶠ K : ℕ in atTop, (2 : ℝ) ≤ δ * (K : ℝ) := by
          filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / δ)] with K hK
          nlinarith [mul_div_cancel₀ (2 : ℝ) hδ.ne']
        have a4 : ∀ᶠ K : ℕ in atTop, C * (2 / (K : ℝ)) ^ (δ / 2) ≤ (1 / 2 : ℝ) := by
          have hdiv : Tendsto (fun K : ℕ => (2 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
            tendsto_const_div_atTop_nhds_zero_nat 2
          have hc := (Real.continuousAt_rpow_const (0 : ℝ) (δ / 2) (Or.inr (by linarith))).tendsto
          rw [Real.zero_rpow (by linarith : δ / 2 ≠ 0)] at hc
          have ht : Tendsto (fun K : ℕ => C * (2 / (K : ℝ)) ^ (δ / 2)) atTop (𝓝 0) := by
            simpa using (hc.comp hdiv).const_mul C
          exact ht.eventually (ge_mem_nhds (by norm_num))
        filter_upwards [a1, a2, a3, a4] with K a1 a2 a3 a4
        exact ⟨a1, a2, a3, a4⟩
      filter_upwards [Filter.Eventually.filter_mono (Nat.cofinite_eq_atTop ▸ le_rfl)
        ((tendsto_add_atTop_nat 1).eventually hev)] with k ⟨ha1, ha2, ha3, ha4⟩
      set K := k + 1
      rw [Real.norm_of_nonneg (h1 k)]
      dsimp only [dom]
      set b : ℝ := q * (K : ℝ) / 2
      set m : ℕ := Nat.floor b + 1
      set s : ℝ := (n : ℝ) / 2 + (m : ℝ)
      set p : ℝ := (n : ℝ) / 2 + b
      set ms : ℕ := Nat.ceil s
      set m' : ℕ := Nat.floor (δ * (K : ℝ))
      have hb_nn : 0 ≤ b := by positivity
      have hm_le : (m : ℝ) ≤ b + 1 := by dsimp only [m]; push_cast; linarith [Nat.floor_le hb_nn]
      have hs1 : 1 ≤ s := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 1 ≤ m)
        dsimp only [s]; linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity]
      have hs_le : s ≤ (n : ℝ) / 2 + b + 1 := by dsimp only [s]; linarith
      have hss : (s / B) ^ s ≤ (max (Real.exp 1 / B) 1) ^ s * (ms.factorial : ℝ) := by
        rw [Real.div_rpow (by linarith) hB.le]
        have h1' := rpow_self_le_exp_mul_ceil_factorial hs1
        have he_s : Real.exp s / B ^ s = (Real.exp 1 / B) ^ s := by
          rw [Real.div_rpow (Real.exp_pos 1).le hB.le, ← Real.exp_mul, one_mul]
        calc s ^ s / B ^ s
            ≤ (Real.exp s * (ms.factorial : ℝ)) / B ^ s := by gcongr
          _ = (Real.exp 1 / B) ^ s * (ms.factorial : ℝ) := by rw [← he_s]; ring
          _ ≤ (max (Real.exp 1 / B) 1) ^ s * (ms.factorial : ℝ) := by
              gcongr; exact le_max_left _ _
      have hbase_le : (max (Real.exp 1 / B) 1) ^ s ≤
          (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) * (max (Real.exp 1 / B) 1) ^ b := by
        rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
        exact Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (by linarith)
      have h2m_le : (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ b := by
        rw [← Real.rpow_natCast 2 m, show (2 : ℝ) * (2 : ℝ) ^ b = (2 : ℝ) ^ (1 + b) by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hms_fac : 1 ≤ (ms.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ms
      have hm_fac : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hp_ge : (1 / 2 : ℝ) ≤ p := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [p]; linarith
      have hinner_le : Real.exp 2 * (s / B) ^ s + 1 / (p * Real.exp (-2)) ≤
          (Real.exp 2 + 2 * Real.exp 2) * (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
            (max (Real.exp 1 / B) 1) ^ b * (ms.factorial : ℝ) := by
        have h1p : 1 / (p * Real.exp (-2)) ≤ 2 * Real.exp 2 := by
          rw [show 1 / (p * Real.exp (-2)) = (1 / p) * Real.exp 2 by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos 2).ne']]
          have : 1 / p ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          nlinarith [Real.exp_pos 2]
        have hbase_ge1 : 1 ≤ (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
            (max (Real.exp 1 / B) 1) ^ b := by
          have ha : 1 ≤ (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) :=
            Real.one_le_rpow (le_max_right _ _) (by positivity)
          have hb' : 1 ≤ (max (Real.exp 1 / B) 1) ^ b :=
            Real.one_le_rpow (le_max_right _ _) hb_nn
          nlinarith
        have hA : Real.exp 2 * (s / B) ^ s ≤
            Real.exp 2 * (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
              (max (Real.exp 1 / B) 1) ^ b * (ms.factorial : ℝ) := by
          calc Real.exp 2 * (s / B) ^ s
              ≤ Real.exp 2 * ((max (Real.exp 1 / B) 1) ^ s * (ms.factorial : ℝ)) := by gcongr
            _ ≤ Real.exp 2 * ((max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
                  (max (Real.exp 1 / B) 1) ^ b * (ms.factorial : ℝ)) := by gcongr
            _ = _ := by ring
        have h2e : 1 / (p * Real.exp (-2)) ≤
            2 * Real.exp 2 * (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
              (max (Real.exp 1 / B) 1) ^ b * (ms.factorial : ℝ) := by
          calc 1 / (p * Real.exp (-2)) ≤ 2 * Real.exp 2 := h1p
            _ = 2 * Real.exp 2 * 1 * 1 := by ring
            _ ≤ 2 * Real.exp 2 * ((max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
                  (max (Real.exp 1 / B) 1) ^ b) * (ms.factorial : ℝ) := by
                have h2e_nn : 0 ≤ 2 * Real.exp 2 := by positivity
                calc 2 * Real.exp 2 * 1 * 1
                    ≤ 2 * Real.exp 2 * ((max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
                        (max (Real.exp 1 / B) 1) ^ b) * 1 :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase_ge1 h2e_nn) zero_le_one
                  _ ≤ _ := mul_le_mul_of_nonneg_left hms_fac (by positivity)
            _ = _ := by ring
        calc Real.exp 2 * (s / B) ^ s + 1 / (p * Real.exp (-2))
            ≤ Real.exp 2 * (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
                (max (Real.exp 1 / B) 1) ^ b * (ms.factorial : ℝ) +
              2 * Real.exp 2 * (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
                (max (Real.exp 1 / B) 1) ^ b * (ms.factorial : ℝ) := add_le_add hA h2e
          _ = _ := by ring
      have hfac_le : m + ms ≤ K - m' := by
        have hms_lt : (ms : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
        have hm'_le : (m' : ℝ) ≤ δ * (K : ℝ) := Nat.floor_le (by positivity)
        have h2b : 2 * b = q * (K : ℝ) := by dsimp only [b]; ring
        have hnd : (n : ℝ) / 2 ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
        have hsum : (m + ms + m' : ℝ) ≤ (K : ℝ) := by dsimp only [δ] at hm'_le; linarith
        have hnat : m + ms + m' ≤ K := by exact_mod_cast hsum
        omega
      have h2m' : 2 * m' ≤ K := by
        have hm'_le : (m' : ℝ) ≤ δ * (K : ℝ) := Nat.floor_le (by positivity)
        have : (2 * m' : ℝ) ≤ (K : ℝ) := by dsimp only [δ] at hm'_le; nlinarith
        exact_mod_cast this
      have hratio : (m.factorial : ℝ) * (ms.factorial : ℝ) / (K.factorial : ℝ) ≤
          (2 / (K : ℝ)) ^ m' := by
        calc (m.factorial : ℝ) * (ms.factorial : ℝ) / (K.factorial : ℝ)
            ≤ ((m + ms).factorial : ℝ) / (K.factorial : ℝ) := by
              gcongr; exact_mod_cast factorial_mul_factorial_le m ms
          _ ≤ ((K - m').factorial : ℝ) / (K.factorial : ℝ) := by
              gcongr
          _ ≤ (2 / (K : ℝ)) ^ m' := factorial_div_le_pow' h2m'
      have hpow_le : (2 / (K : ℝ)) ^ m' ≤ ((2 / (K : ℝ)) ^ (δ / 2)) ^ K := by
        have hK_pos : (0 : ℝ) < K := by positivity
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hbase_le1 : 2 / (K : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; linarith
        apply Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1
        have hm'_gt : δ * (K : ℝ) - 1 < (m' : ℝ) := Nat.sub_one_lt_floor _
        linarith
      have h2Mb_le : (2 : ℝ) ^ b * (max (Real.exp 1 / B) 1) ^ b ≤
          ((2 * max (Real.exp 1 / B) 1) ^ q) ^ K := by
        rw [← Real.mul_rpow (by norm_num) (le_trans zero_le_one (le_max_right _ _)),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        apply Real.rpow_le_rpow_of_exponent_le
        · linarith [le_max_right (Real.exp 1 / B) 1]
        · dsimp only [b]; linarith [mul_nonneg hq0.le (Nat.cast_nonneg K)]
      calc (‖z‖ ^ K / (K.factorial : ℝ)) *
            ((m.factorial : ℝ) * (2 : ℝ) ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
              (Real.exp 2 * (s / B) ^ s + 1 / (p * Real.exp (-2))))
          ≤ (‖z‖ ^ K / (K.factorial : ℝ)) *
              ((m.factorial : ℝ) * (2 * (2 : ℝ) ^ b) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
                ((Real.exp 2 + 2 * Real.exp 2) * (max (Real.exp 1 / B) 1) ^ ((n : ℝ) / 2 + 2) *
                  (max (Real.exp 1 / B) 1) ^ b * (ms.factorial : ℝ))) := by gcongr
        _ = 2 * C0 * (‖z‖ ^ K * ((2 : ℝ) ^ b * (max (Real.exp 1 / B) 1) ^ b)) *
              ((m.factorial : ℝ) * (ms.factorial : ℝ) / (K.factorial : ℝ)) := by
            dsimp only [C0]; ring
        _ ≤ 2 * C0 * (‖z‖ ^ K * ((2 * max (Real.exp 1 / B) 1) ^ q) ^ K) *
              (2 / (K : ℝ)) ^ m' := by gcongr
        _ ≤ 2 * C0 * (‖z‖ ^ K * ((2 * max (Real.exp 1 / B) 1) ^ q) ^ K) *
              ((2 / (K : ℝ)) ^ (δ / 2)) ^ K := by gcongr
        _ = 2 * C0 * (C * (2 / (K : ℝ)) ^ (δ / 2)) ^ K := by
            dsimp only [C]; rw [mul_pow, mul_pow]; ring
        _ ≤ 2 * C0 * (1 / 2 : ℝ) ^ K := by gcongr
  -- Step 3: For every ε > 0, express ∫ e^{i⟨x,ξ⟩} e^{-ε‖ξ‖^2 - z‖ξ‖^q} = G(ε) + ∑' k, (-z)^{k+1}/(k+1)! * Ik (k+1) ε
  have hreg_eq : ∀ (ε : ℝ) (hε : 0 < ε),
      ∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ *
          (Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * OMA.S_mo_109443.dampedMultiplier q z ξ) =
      gaussKern n x (ε : ℂ) +
        ∑' k : ℕ, ((-z) ^ (k + 1) / ((k + 1).factorial : ℂ)) * Ik (k + 1) ε := by
    intro ε hε
    have hexp_series : ∀ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ *
          (Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * OMA.S_mo_109443.dampedMultiplier q z ξ) =
        ∑' k : ℕ, ((-z) ^ k / (k.factorial : ℂ)) *
          (OMA.S_mo_109443.inversePhase x ξ *
            (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) := by
      intro ξ
      have hdm : OMA.S_mo_109443.dampedMultiplier q z ξ =
          ∑' k : ℕ, ((-z) * ((‖ξ‖ ^ q : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) := by
        unfold OMA.S_mo_109443.dampedMultiplier
        rw [show -z * ((‖ξ‖ ^ q : ℝ) : ℂ) = (-z) * ((‖ξ‖ ^ q : ℝ) : ℂ) by ring,
          Complex.exp_eq_exp_ℂ]
        exact congrFun NormedSpace.exp_eq_tsum_div ((-z) * ((‖ξ‖ ^ q : ℝ) : ℂ))
      rw [hdm, ← tsum_mul_left, ← tsum_mul_left]
      congr 1; ext k
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (‖ξ‖ ^ q) k,
        ← Real.rpow_mul (norm_nonneg ξ)]
      ring
    simp_rw [hexp_series]
    have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
        (fun ξ : OMA.S_mo_109443.Space n =>
          ((-z) ^ k / (k.factorial : ℂ)) *
            (OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))) volume := by
      intro k; unfold OMA.S_mo_109443.inversePhase
      exact (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).cexp.mul
        ((Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr (by positivity))).mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).cexp)))).aestronglyMeasurable
    have hdom_int : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
        Real.exp (‖z‖ * ‖ξ‖ ^ q - ε * ‖ξ‖ ^ 2)) := by
      set R0 : ℝ := (2 * ‖z‖ / ε) ^ (1 / (2 - q))
      set C : ℝ := ‖z‖ * R0 ^ q
      have hle : ∀ ξ : OMA.S_mo_109443.Space n,
          Real.exp (‖z‖ * ‖ξ‖ ^ q - ε * ‖ξ‖ ^ 2) ≤ Real.exp C * Real.exp (-(ε / 2) * ‖ξ‖ ^ 2) := by
        intro ξ; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        set r := ‖ξ‖
        by_cases hbig : R0 ≤ r
        · have hpow : 2 * ‖z‖ / ε ≤ r ^ (2 - q) := by
            have := Real.rpow_le_rpow (by positivity) hbig (show 0 ≤ 2 - q by linarith)
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 2 - q ≠ 0),
              Real.rpow_one] at this
          have hmul : ‖z‖ * r ^ q ≤ (ε / 2) * r ^ 2 := by
            by_cases hr0 : r = 0
            · rw [hr0]; simp [Real.zero_rpow hq0.ne']
            · have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hr0)
              have h1 : r ^ 2 = r ^ (2 - q) * r ^ q := by
                rw [← Real.rpow_natCast r 2, ← Real.rpow_add hrpos]; congr 1; push_cast; ring
              rw [h1]
              have h2 : 2 * ‖z‖ ≤ ε * r ^ (2 - q) := by
                have := mul_le_mul_of_nonneg_left hpow hε.le
                rwa [mul_div_cancel₀ _ hε.ne'] at this
              have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hrpos.le q)
              linarith
          have hC_nn : 0 ≤ C := by positivity
          linarith
        · push Not at hbig
          have h1 : ‖z‖ * r ^ q ≤ C := by
            dsimp only [C]; gcongr
          have h2 : 0 ≤ (ε / 2) * r ^ 2 := by positivity
          linarith
      refine ((integrable_norm_rpow_mul_exp_neg_rpow n hn le_rfl (by norm_num : (0 : ℝ) < 2)
        (by linarith : 0 < ε / 2)).const_mul (Real.exp C)).mono'
        ((continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hq0.le)).sub
          (continuous_const.mul (continuous_norm.pow 2))).rexp.aestronglyMeasurable
        (ae_of_all _ fun ξ => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, one_mul, Real.rpow_two]
          exact hle ξ)
    have hsum_lint : ∑' k : ℕ, ∫⁻ ξ : OMA.S_mo_109443.Space n,
          ‖((-z) ^ k / (k.factorial : ℂ)) *
            (OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))‖ₑ ≠ ⊤ := by
      have hsum_le : ∑' k : ℕ, ∫⁻ ξ : OMA.S_mo_109443.Space n,
            ‖((-z) ^ k / (k.factorial : ℂ)) *
              (OMA.S_mo_109443.inversePhase x ξ *
                (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))‖ₑ ≤
          ∫⁻ ξ : OMA.S_mo_109443.Space n, ENNReal.ofReal (Real.exp (‖z‖ * ‖ξ‖ ^ q - ε * ‖ξ‖ ^ 2)) := by
        rw [← lintegral_tsum (fun k => (hmeas_k k).enorm)]
        refine lintegral_mono fun ξ => ?_
        have hterm_le : ∀ k : ℕ,
            ‖((-z) ^ k / (k.factorial : ℂ)) *
              (OMA.S_mo_109443.inversePhase x ξ *
                (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))‖ₑ ≤
            ENNReal.ofReal (((‖z‖ * ‖ξ‖ ^ q) ^ k / (k.factorial : ℝ)) * Real.exp (-ε * ‖ξ‖ ^ 2)) := by
          intro k; rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
            norm_inversePhase, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _), Complex.norm_exp]
          have hre : (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -ε * ‖ξ‖ ^ 2 := by
            rw [show -(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((-ε * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_re]
          have hrk : ‖ξ‖ ^ (q * (k : ℝ)) = (‖ξ‖ ^ q) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]
          rw [hre, hrk, mul_pow]
          have : (‖z‖ ^ k / (k.factorial : ℝ)) * ((‖ξ‖ ^ q) ^ k * Real.exp (-ε * ‖ξ‖ ^ 2)) =
              ‖z‖ ^ k * (‖ξ‖ ^ q) ^ k / (k.factorial : ℝ) * Real.exp (-ε * ‖ξ‖ ^ 2) := by ring
          exact this.le
        calc ∑' k : ℕ, _
            ≤ ∑' k : ℕ, ENNReal.ofReal (((‖z‖ * ‖ξ‖ ^ q) ^ k / (k.factorial : ℝ)) * Real.exp (-ε * ‖ξ‖ ^ 2)) :=
              ENNReal.tsum_le_tsum hterm_le
          _ = ENNReal.ofReal (∑' k : ℕ, ((‖z‖ * ‖ξ‖ ^ q) ^ k / (k.factorial : ℝ)) * Real.exp (-ε * ‖ξ‖ ^ 2)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
                ((Real.summable_pow_div_factorial (‖z‖ * ‖ξ‖ ^ q)).mul_right _)).symm
          _ = ENNReal.ofReal (Real.exp (‖z‖ * ‖ξ‖ ^ q - ε * ‖ξ‖ ^ 2)) := by
              congr 1; rw [tsum_mul_right,
                show ‖z‖ * ‖ξ‖ ^ q - ε * ‖ξ‖ ^ 2 = ‖z‖ * ‖ξ‖ ^ q + (-ε * ‖ξ‖ ^ 2) by ring, Real.exp_add]
              congr 1; rw [Real.exp_eq_exp_ℝ]
              exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (‖z‖ * ‖ξ‖ ^ q)).symm
      exact ne_top_of_le_ne_top (by
        have hf := hdom_int.hasFiniteIntegral; rw [HasFiniteIntegral] at hf
        have : ∫⁻ ξ : OMA.S_mo_109443.Space n, ENNReal.ofReal (Real.exp (‖z‖ * ‖ξ‖ ^ q - ε * ‖ξ‖ ^ 2)) =
            ∫⁻ ξ : OMA.S_mo_109443.Space n, ‖Real.exp (‖z‖ * ‖ξ‖ ^ q - ε * ‖ξ‖ ^ 2)‖ₑ :=
          lintegral_congr fun ξ => (Real.enorm_of_nonneg (Real.exp_pos _).le).symm
        rw [this]; exact hf.ne) hsum_le
    have hsumm_int : Summable (fun k : ℕ =>
        ∫ ξ : OMA.S_mo_109443.Space n,
          ((-z) ^ k / (k.factorial : ℂ)) *
            (OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ =>
        (∫⁻ ξ : OMA.S_mo_109443.Space n,
          ‖((-z) ^ k / (k.factorial : ℂ)) *
            (OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))‖ₑ).toReal)
        (ENNReal.summable_toReal hsum_lint) fun k => ?_
      have hne : ∫⁻ ξ, ‖((-z) ^ k / (k.factorial : ℂ)) *
          (OMA.S_mo_109443.inversePhase x ξ *
            (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))‖ₑ ≠ ⊤ :=
        ENNReal.ne_top_of_tsum_ne_top hsum_lint k
      have hint_k : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
          ((-z) ^ k / (k.factorial : ℂ)) *
            (OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (q * (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))) :=
        ⟨hmeas_k k, lt_top_iff_ne_top.mpr hne⟩
      calc ‖∫ ξ, _‖ ≤ ∫ ξ, ‖_‖ := norm_integral_le_integral_norm _
        _ = (∫⁻ ξ, ‖_‖ₑ).toReal := by
            rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
              (hmeas_k k).norm]
            congr 1; congr 1; ext ξ; exact ofReal_norm _
    rw [MeasureTheory.integral_tsum hmeas_k hsum_lint, hsumm_int.tsum_eq_zero_add]
    congr 1
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      have h0 := iteratedDeriv_gaussKern_eq_integral n hn x 0 (w := (ε : ℂ)) (by simpa using hε)
      simpa [iteratedDeriv_zero] using h0.symm
    · refine tsum_congr fun k => ?_
      set K := k + 1
      set b : ℝ := q * (K : ℝ) / 2
      set m : ℕ := Nat.floor b + 1
      set c : ℝ := (m : ℝ) - b
      have hb_pos : 0 < b := by positivity
      have hc0 : 0 < c := by dsimp only [c, m]; push_cast; linarith [Nat.lt_floor_add_one b]
      have hc1 : c ≤ 1 := by dsimp only [c, m]; push_cast; linarith [Nat.floor_le hb_pos.le]
      rw [integral_const_mul]; congr 1
      have hsub_pt : ∀ ξ : OMA.S_mo_109443.Space n,
          ((‖ξ‖ ^ (q * (K : ℝ)) : ℝ) : ℂ) =
          ((1 / Real.Gamma c : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ),
            ((u ^ (c - 1) : ℝ) : ℂ) *
              (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
        intro ξ
        by_cases hξ : ξ = 0
        · subst hξ
          simp [Real.zero_rpow (by positivity : q * (K : ℝ) ≠ 0),
            zero_pow (by dsimp only [m]; omega : 2 * m ≠ 0)]
        · have hrξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          have hrw : (∫ u in Ioi (0 : ℝ),
              ((u ^ (c - 1) : ℝ) : ℂ) *
                (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
              ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) *
                ((∫ u in Ioi (0 : ℝ), u ^ (c - 1) * Real.exp (-(‖ξ‖ ^ 2) * u ^ (1 : ℝ)) : ℝ) : ℂ) := by
            rw [← integral_complex_ofReal, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
            rw [Real.rpow_one, show -(‖ξ‖ ^ 2) * u = -u * ‖ξ‖ ^ 2 by ring,
              Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
          rw [hrw, integral_Ioi_rpow_mul_exp_neg_mul_rpow hc0 one_pos (sq_pos_of_pos hrξ)]
          simp only [div_one, one_mul, ← Complex.ofReal_mul]
          congr 1
          have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc0).ne'
          have hpow : ‖ξ‖ ^ (2 * m) * (‖ξ‖ ^ 2) ^ (-c) = ‖ξ‖ ^ (q * (K : ℝ)) := by
            rw [← Real.rpow_natCast ‖ξ‖ (2 * m), ← Real.rpow_natCast ‖ξ‖ 2,
              ← Real.rpow_mul hrξ.le, ← Real.rpow_add hrξ]
            congr 1; dsimp only [c, b]; push_cast; ring
          calc ‖ξ‖ ^ (q * (K : ℝ))
              = (1 / Real.Gamma c) * (‖ξ‖ ^ (2 * m) * ((‖ξ‖ ^ 2) ^ (-c) * Real.Gamma c)) := by
                have hcancel : (1 / Real.Gamma c) * (‖ξ‖ ^ (2 * m) * ((‖ξ‖ ^ 2) ^ (-c) * Real.Gamma c)) =
                    ((1 / Real.Gamma c) * Real.Gamma c) * (‖ξ‖ ^ (2 * m) * (‖ξ‖ ^ 2) ^ (-c)) := by ring
                rw [hcancel, one_div_mul_cancel hGc, one_mul, hpow]
            _ = _ := by ring
      have hswap_eq : ∫ ξ : OMA.S_mo_109443.Space n,
            OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (q * (K : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) =
          ((1 / Real.Gamma c : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ),
            ((u ^ (c - 1) : ℝ) : ℂ) * ∫ ξ : OMA.S_mo_109443.Space n,
              OMA.S_mo_109443.inversePhase x ξ *
                (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-((ε + u : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
        let Gfn : OMA.S_mo_109443.Space n → ℝ → ℂ := fun ξ u =>
          ((u ^ (c - 1) : ℝ) : ℂ) *
            (OMA.S_mo_109443.inversePhase x ξ *
              (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-((ε + u : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))))
        have hmeas_G : AEStronglyMeasurable (Function.uncurry Gfn)
            ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume.restrict (Ioi 0))) := by
          have hpr : ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume.restrict (Ioi 0))) =
              ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume : Measure ℝ)).restrict
                ((univ : Set (OMA.S_mo_109443.Space n)) ×ˢ Ioi 0) := by
            rw [← Measure.prod_restrict, Measure.restrict_univ]
          rw [hpr]
          refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
          refine (Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_snd.rpow_const fun p hp => Or.inl (show (0 : ℝ) < p.2 from hp.2).ne')
            (mapsTo_univ _ _)).mul ?_
          unfold OMA.S_mo_109443.inversePhase
          have h1 : Continuous (fun p : OMA.S_mo_109443.Space n × ℝ =>
              Complex.exp (Complex.I * (⟪x, p.1⟫_ℝ : ℂ))) :=
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_fst))).cexp
          have h2 : Continuous (fun p : OMA.S_mo_109443.Space n × ℝ =>
              ((‖p.1‖ ^ (2 * m) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_fst).pow (2 * m))
          have h3 : Continuous (fun p : OMA.S_mo_109443.Space n × ℝ =>
              Complex.exp (-((ε + p.2 : ℝ) : ℂ) * ((‖p.1‖ ^ 2 : ℝ) : ℂ))) :=
            (((Complex.continuous_ofReal.comp (continuous_const.add continuous_snd)).neg).mul
              (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_fst).pow 2))).cexp
          exact (h1.mul (h2.mul h3)).continuousOn
        have hjoint_G : Integrable (Function.uncurry Gfn)
            ((volume : Measure (OMA.S_mo_109443.Space n)).prod (volume.restrict (Ioi 0))) := by
          rw [integrable_prod_iff' hmeas_G]
          constructor
          · filter_upwards [ae_restrict_mem measurableSet_Ioi, hmeas_G.prodMk_right] with u hu hmu
            have hu' : 0 < u := hu
            have hbd_int : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
                ‖ξ‖ ^ ((2 * m : ℕ) : ℝ) * Real.exp (-(ε + u) * ‖ξ‖ ^ (2 : ℝ))) :=
              integrable_norm_rpow_mul_exp_neg_rpow n hn (by positivity) (by norm_num) (by linarith)
            refine (hbd_int.const_mul (u ^ (c - 1))).mono' hmu ?_
            filter_upwards with ξ
            dsimp only [Function.uncurry, Gfn]
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _), norm_inversePhase, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg ξ) _),
              Complex.norm_exp, Real.rpow_natCast, Real.rpow_two]
            have hre : (-((ε + u : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -(ε + u) * ‖ξ‖ ^ 2 := by
              have : -((ε + u : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((-(ε + u) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
                push_cast; ring
              rw [this, Complex.ofReal_re]
            rw [hre]
          · -- Inner integral of norm ≤ C_m * u^{c-1} * (ε+u)^{-(n/2+m)}
            have hI0_val : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ a : ℝ, 0 < a →
                ∫ ξ : OMA.S_mo_109443.Space n, ‖ξ‖ ^ (2 * m) * Real.exp (-a * ‖ξ‖ ^ 2) =
                  C0 * a ^ (-((n : ℝ) / 2 + (m : ℝ))) := by
              let I0 := ∫ ξ in Metric.closedBall (0 : OMA.S_mo_109443.Space n) 1, (1 : ℝ)
              refine ⟨(n : ℝ) * I0 * (1 / 2) * Real.Gamma ((n : ℝ) / 2 + (m : ℝ)), by
                have : 0 ≤ I0 := setIntegral_nonneg measurableSet_closedBall fun _ _ => zero_le_one
                positivity, fun a ha => ?_⟩
              have hmeas0 := radial_moment_measure_eq n 0 hn
              simp only [mul_zero, pow_zero, Nat.add_zero] at hmeas0
              have h1 : (volume : Measure (OMA.S_mo_109443.Space n)).withDensity
                  (fun _ => ENNReal.ofReal (1 : ℝ)) = volume := by
                have : (fun _ : OMA.S_mo_109443.Space n => ENNReal.ofReal (1 : ℝ)) = 1 := by
                  ext _; simp
                rw [this, withDensity_one]
              rw [h1] at hmeas0
              have hm_g : AEStronglyMeasurable (fun r : ℝ => r ^ (2 * m) * Real.exp (-a * r ^ 2))
                  (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
                    (fun r => ENNReal.ofReal ((n : ℝ) * I0 * r ^ (n - 1)))) :=
                ((continuous_pow (2 * m)).mul ((continuous_const.mul (continuous_pow 2)).rexp)).aestronglyMeasurable
              have hmap := integral_map continuous_norm.measurable.aemeasurable (hmeas0 ▸ hm_g)
              have hwd := integral_withDensity_eq_integral_toReal_smul
                (μ := (volume : Measure ℝ).restrict (Ioi 0))
                (f := fun r => ENNReal.ofReal ((n : ℝ) * I0 * r ^ (n - 1)))
                (ENNReal.continuous_ofReal.comp
                  ((continuous_const : Continuous fun _ : ℝ => (n : ℝ) * I0).mul (continuous_pow (n - 1)))).measurable
                (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
                (fun r : ℝ => r ^ (2 * m) * Real.exp (-a * r ^ 2))
              have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_closedBall fun _ _ => zero_le_one
              rw [← hmap, hmeas0, hwd]
              have hrw_int : ∫ r in Ioi (0 : ℝ), (ENNReal.ofReal ((n : ℝ) * I0 * r ^ (n - 1))).toReal •
                    (r ^ (2 * m) * Real.exp (-a * r ^ 2)) =
                  (n : ℝ) * I0 * ∫ r in Ioi (0 : ℝ),
                    r ^ (((n : ℝ) + 2 * (m : ℝ)) - 1) * Real.exp (-a * r ^ (2 : ℝ)) := by
                rw [← integral_const_mul ((n : ℝ) * I0)
                  (fun r : ℝ => r ^ (((n : ℝ) + 2 * (m : ℝ)) - 1) * Real.exp (-a * r ^ (2 : ℝ)))]
                refine integral_congr_ae (ae_restrict_of_forall_mem (μ := (volume : Measure ℝ))
                  (measurableSet_Ioi (a := (0 : ℝ))) fun (r : ℝ) hr => ?_)
                have hr' : 0 < r := hr
                change (ENNReal.ofReal ((n : ℝ) * I0 * r ^ (n - 1))).toReal •
                    (r ^ (2 * m) * Real.exp (-a * r ^ 2)) = _
                dsimp only
                rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hI0_nn)
                  (pow_nonneg hr'.le _)), smul_eq_mul, Real.rpow_two]
                have hpow : r ^ (n - 1) * r ^ (2 * m) = r ^ (((n : ℝ) + 2 * (m : ℝ)) - 1) := by
                  rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_natCast r (2 * m), ← Real.rpow_add hr']
                  congr 1; rw [Nat.cast_sub hn]; push_cast; ring
                calc (n : ℝ) * I0 * r ^ (n - 1) * (r ^ (2 * m) * Real.exp (-a * r ^ 2))
                    = (n : ℝ) * I0 * ((r ^ (n - 1) * r ^ (2 * m)) * Real.exp (-a * r ^ 2)) := by ring
                  _ = (n : ℝ) * I0 * (r ^ (((n : ℝ) + 2 * (m : ℝ)) - 1) * Real.exp (-a * r ^ 2)) := by rw [hpow]
              rw [hrw_int, integral_Ioi_rpow_mul_exp_neg_mul_rpow (by positivity) (by norm_num) ha,
                show ((n : ℝ) + 2 * (m : ℝ)) / 2 = (n : ℝ) / 2 + (m : ℝ) by ring]
              ring
            obtain ⟨C0, hC0_nn, hC0_eq⟩ := hI0_val
            set s : ℝ := (n : ℝ) / 2 + (m : ℝ)
            have hdom_u : IntegrableOn (fun u : ℝ =>
                C0 * (u ^ (c - 1) * (if u ≤ 1 then ε ^ (-s) else u ^ (-s)))) (Ioi 0) := by
              have hsplit : (Ioi (0 : ℝ)) = Ioc 0 1 ∪ Ioi 1 := by
                ext u; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
                · intro hu; by_cases h : u ≤ 1; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
                · rintro (⟨hu, _⟩ | hu); exact hu; linarith
              rw [hsplit]
              refine IntegrableOn.union ?_ ?_
              · have h1 : IntegrableOn (fun u : ℝ => (C0 * ε ^ (-s)) * u ^ (c - 1)) (Ioc 0 1) :=
                  ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).1).const_mul _
                refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioc
                simp [hu.2]; ring
              · have h2 : IntegrableOn (fun u : ℝ => C0 * u ^ (-((n : ℝ) / 2 + b + 1))) (Ioi 1) :=
                  (integrableOn_Ioi_rpow_of_lt (by linarith [show (0 : ℝ) < (n : ℝ) / 2 + b by positivity])
                    one_pos).const_mul C0
                refine h2.congr_fun (fun u hu => ?_) measurableSet_Ioi
                have hu1 : ¬ u ≤ 1 := not_le.mpr hu
                simp only [if_neg hu1]
                congr 1; rw [← Real.rpow_add (by linarith : 0 < u)]
                congr 1; dsimp only [c, s]; ring
            have hpt_all : ∀ u ∈ Ioi (0 : ℝ),
                ∫ ξ : OMA.S_mo_109443.Space n, ‖Function.uncurry Gfn (ξ, u)‖ =
                  u ^ (c - 1) * (C0 * (ε + u) ^ (-s)) := by
              intro u hu
              have hu' : 0 < u := hu
              have hpt : ∫ ξ : OMA.S_mo_109443.Space n, ‖Gfn ξ u‖ =
                  u ^ (c - 1) * ∫ ξ : OMA.S_mo_109443.Space n,
                    ‖ξ‖ ^ (2 * m) * Real.exp (-(ε + u) * ‖ξ‖ ^ 2) := by
                rw [← integral_const_mul]; congr 1; ext ξ
                dsimp only [Gfn]
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (Real.rpow_nonneg hu'.le _), norm_inversePhase, one_mul,
                  Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg ξ) _),
                  Complex.norm_exp]
                have hre : (-((ε + u : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -(ε + u) * ‖ξ‖ ^ 2 := by
                  have : -((ε + u : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((-(ε + u) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
                    push_cast; ring
                  rw [this, Complex.ofReal_re]
                rw [hre]
              change ∫ ξ : OMA.S_mo_109443.Space n, ‖Gfn ξ u‖ = _
              rw [hpt, hC0_eq (ε + u) (by linarith)]
            refine hdom_u.mono' ?_ ?_
            · have hcont_u : ContinuousOn (fun u : ℝ => u ^ (c - 1) * (C0 * (ε + u) ^ (-s))) (Ioi 0) :=
                (continuousOn_id.rpow_const fun u hu => Or.inl (show (0 : ℝ) < u from hu).ne').mul
                  (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
                    fun u hu => Or.inl (by linarith [show (0 : ℝ) < u from hu] : ε + u ≠ 0)))
              exact (hcont_u.aestronglyMeasurable measurableSet_Ioi).congr
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hpt_all u hu).symm)
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              have hu' : 0 < u := hu
              rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hpt_all u hu]
              have hs_pos : 0 < s := by dsimp only [s]; positivity
              by_cases hu1 : u ≤ 1
              · rw [if_pos hu1]
                have : (ε + u) ^ (-s) ≤ ε ^ (-s) :=
                  Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)
                calc u ^ (c - 1) * (C0 * (ε + u) ^ (-s))
                    = C0 * (u ^ (c - 1) * (ε + u) ^ (-s)) := by ring
                  _ ≤ C0 * (u ^ (c - 1) * ε ^ (-s)) := by gcongr
              · rw [if_neg hu1]
                have : (ε + u) ^ (-s) ≤ u ^ (-s) :=
                  Real.rpow_le_rpow_of_nonpos hu' (by linarith) (by linarith)
                calc u ^ (c - 1) * (C0 * (ε + u) ^ (-s))
                    = C0 * (u ^ (c - 1) * (ε + u) ^ (-s)) := by ring
                  _ ≤ C0 * (u ^ (c - 1) * u ^ (-s)) := by gcongr
        have hlhs_eq : ∫ ξ : OMA.S_mo_109443.Space n,
              OMA.S_mo_109443.inversePhase x ξ *
                (((‖ξ‖ ^ (q * (K : ℝ)) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) =
            ((1 / Real.Gamma c : ℝ) : ℂ) * ∫ ξ : OMA.S_mo_109443.Space n, ∫ u in Ioi (0 : ℝ), Gfn ξ u := by
          rw [← integral_const_mul]; congr 1; ext ξ
          rw [hsub_pt ξ]
          have : ((1 / Real.Gamma c : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), Gfn ξ u =
              OMA.S_mo_109443.inversePhase x ξ *
                ((((1 / Real.Gamma c : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ),
                  ((u ^ (c - 1) : ℝ) : ℂ) *
                    (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) *
                  Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
            calc ((1 / Real.Gamma c : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), Gfn ξ u
                = ((1 / Real.Gamma c : ℝ) : ℂ) *
                    ((OMA.S_mo_109443.inversePhase x ξ * Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
                      ∫ u in Ioi (0 : ℝ), ((u ^ (c - 1) : ℝ) : ℂ) *
                        (((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) := by
                  congr 1; rw [← integral_const_mul]
                  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
                  dsimp only [Gfn]
                  have hexp : Complex.exp (-((ε + u : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) =
                      Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                        Complex.exp (-(u : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
                    rw [← Complex.exp_add]; congr 1; push_cast; ring
                  rw [hexp]; ring
              _ = _ := by ring
          exact this.symm
        rw [hlhs_eq, MeasureTheory.integral_integral_swap hjoint_G]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        dsimp only [Gfn]; rw [integral_const_mul]
      rw [hswap_eq]; dsimp only [Ik]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu' : 0 < u := hu
      congr 1
      exact (iteratedDeriv_gaussKern_eq_integral n hn x m (w := ((ε + u : ℝ) : ℂ))
        (by simpa using add_pos hε hu')).symm
  -- Step 4: Take ε → 0⁺ on both sides
  have hlhs_lim : Tendsto (fun ε : ℝ =>
      ∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ *
          (Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * OMA.S_mo_109443.dampedMultiplier q z ξ))
      (𝓝[Ioi 0] 0)
      (𝓝 (∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ξ => Real.exp (-z.re * ‖ξ‖ ^ q)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      unfold OMA.S_mo_109443.inversePhase OMA.S_mo_109443.dampedMultiplier
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).cexp.mul
        (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).cexp).mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_norm.rpow_const fun _ => Or.inr hq0.le))).cexp))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with ξ
      have hε' : 0 < ε := hε
      rw [norm_mul, norm_mul, norm_inversePhase, one_mul, norm_exp_neg_mul_rpow, Complex.norm_exp]
      have hre : (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -ε * ‖ξ‖ ^ 2 := by
        have : -(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((-ε * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have hle1 : Real.exp (-ε * ‖ξ‖ ^ 2) ≤ 1 := by
        rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg ‖ξ‖]
      calc Real.exp (-ε * ‖ξ‖ ^ 2) * Real.exp (-z.re * ‖ξ‖ ^ q)
          ≤ 1 * Real.exp (-z.re * ‖ξ‖ ^ q) := by gcongr
        _ = Real.exp (-z.re * ‖ξ‖ ^ q) := one_mul _
    · simpa [Real.rpow_zero] using integrable_norm_rpow_mul_exp_neg_rpow n hn le_rfl hq0 hz
    · filter_upwards with ξ
      have hc : Continuous (fun ε : ℝ =>
          OMA.S_mo_109443.inversePhase x ξ *
            (Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * OMA.S_mo_109443.dampedMultiplier q z ξ)) :=
        continuous_const.mul (((Complex.continuous_ofReal.neg.mul continuous_const).cexp).mul continuous_const)
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hG0_lim : Tendsto (fun ε : ℝ => gaussKern n x (ε : ℂ)) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have ⟨h0, _⟩ := tendsto_gaussKern_term_zero_and_atTop n hn x hx 0 (α := 0) le_rfl
    simpa [iteratedDeriv_zero] using h0
  have hIk_lim : ∀ k : ℕ, Tendsto (fun ε : ℝ => Ik (k + 1) ε) (𝓝[Ioi 0] 0) (𝓝 (Ik (k + 1) 0)) := by
    intro k
    set K := k + 1
    set b : ℝ := q * (K : ℝ) / 2
    set m : ℕ := Nat.floor b + 1
    set c : ℝ := (m : ℝ) - b
    set p : ℝ := (n : ℝ) / 2 + b
    set s : ℝ := (n : ℝ) / 2 + (m : ℝ)
    have hb_pos : 0 < b := by positivity
    have hc0 : 0 < c := by dsimp only [c, m]; push_cast; linarith [Nat.lt_floor_add_one b]
    have hc1 : c ≤ 1 := by dsimp only [c, m]; push_cast; linarith [Nat.floor_le hb_pos.le]
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    dsimp only [Ik]
    refine Tendsto.const_mul _ ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => (m.factorial : ℝ) * (2 : ℝ) ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) *
        (u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))))) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      refine (Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_id.rpow_const fun u hu => Or.inl (show (0 : ℝ) < u from hu).ne')
        (mapsTo_univ _ _)).mul (continuousOn_const.mul fun u hu => ?_)
      have hεu : 0 < ε + u := by linarith [show 0 < u from hu]
      exact ((gaussKern_deriv_comp_ofReal n x m hεu).continuousAt.comp
        ((continuous_const.add continuous_id).continuousAt)).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hIk_bound K (by omega) ε (show 0 < ε from hε).le u hu
    · have hsplit : (Ioi (0 : ℝ)) = Ioc 0 1 ∪ Ioi 1 := by
        ext u; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
        · intro hu; by_cases h : u ≤ 1; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
        · rintro (⟨hu, _⟩ | hu); exact hu; linarith
      refine Integrable.const_mul ?_ _
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · have h1 : IntegrableOn (fun u : ℝ => (s / B) ^ s * u ^ (c - 1)) (Ioc 0 1) :=
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).1).const_mul _
        refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioc
        simp [hu.2]; ring
      · have h2 : IntegrableOn (fun u : ℝ => u ^ (-(p + 1))) (Ioi 1) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
        refine h2.congr_fun (fun u hu => ?_) measurableSet_Ioi
        rw [if_neg (not_le.mpr hu), ← Real.rpow_add (by linarith [show (1 : ℝ) < u from hu] : 0 < u)]
        congr 1; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      have hd := gaussKern_deriv_comp_ofReal n x m hu'
      have ht : Tendsto (fun ε : ℝ => ε + u) (𝓝[Ioi 0] 0) (𝓝 u) := by
        have hc' : Continuous (fun ε : ℝ => ε + u) := continuous_id.add continuous_const
        simpa using (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hlim_g : Tendsto (fun ε : ℝ => iteratedDeriv m (gaussKern n x) ((ε + u : ℝ) : ℂ))
          (𝓝[Ioi 0] 0) (𝓝 (iteratedDeriv m (gaussKern n x) ((0 + u : ℝ) : ℂ))) := by
        have h := hd.continuousAt.tendsto.comp ht
        simpa only [Function.comp_def, zero_add] using h
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hlim_g)
  have htsum_bound : ∀ (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε),
      ‖((-z) ^ (k + 1) / ((k + 1).factorial : ℂ)) * Ik (k + 1) ε‖ ≤ dom (k + 1) := by
    intro k ε hε
    set K := k + 1
    set b : ℝ := q * (K : ℝ) / 2
    set m : ℕ := Nat.floor b + 1
    set c : ℝ := (m : ℝ) - b
    set p : ℝ := (n : ℝ) / 2 + b
    set s : ℝ := (n : ℝ) / 2 + (m : ℝ)
    have hb_pos : 0 < b := by positivity
    have hc0 : 0 < c := by dsimp only [c, m]; push_cast; linarith [Nat.lt_floor_add_one b]
    have hc1 : c ≤ 1 := by dsimp only [c, m]; push_cast; linarith [Nat.floor_le hb_pos.le]
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have hGc_pos : 0 < Real.Gamma c := Real.Gamma_pos_of_pos hc0
    have hGc_lo : Real.exp (-2) ≤ c * Real.Gamma c := by
      have : c * Real.Gamma c = Real.Gamma (1 + c) := by
        rw [add_comm, Real.Gamma_add_one hc0.ne']
      rw [this]; exact Gamma_one_add_ge_exp_neg_two hc0.le hc1
    set Ck : ℝ := (m.factorial : ℝ) * (2 : ℝ) ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2)
    have hIk_norm : ‖Ik K ε‖ ≤ Ck * (Real.exp 2 * (s / B) ^ s + 1 / (p * Real.exp (-2))) := by
      dsimp only [Ik]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hdom_int_u : IntegrableOn (fun u : ℝ =>
          Ck * (u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))))) (Ioi 0) := by
        have hsplit : (Ioi (0 : ℝ)) = Ioc 0 1 ∪ Ioi 1 := by
          ext u; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
          · intro hu; by_cases h : u ≤ 1; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
          · rintro (⟨hu, _⟩ | hu); exact hu; linarith
        refine Integrable.const_mul ?_ _
        rw [hsplit]; refine IntegrableOn.union ?_ ?_
        · exact IntegrableOn.congr_fun (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).1).const_mul
            ((s / B) ^ s)) (fun u hu => by simp [hu.2]; ring) measurableSet_Ioc
        · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -(p + 1) < -1) one_pos).congr_fun
            (fun u hu => by rw [if_neg (not_le.mpr hu), ← Real.rpow_add (show (0 : ℝ) < u by linarith [show (1 : ℝ) < u from hu])]; congr 1; ring)
            measurableSet_Ioi
      have hint_val : ∫ u in Ioi (0 : ℝ),
            u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))) =
          (s / B) ^ s / c + 1 / p := by
        have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
          ext u; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
          · intro hu; by_cases h : u ≤ 1; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
          · rintro (⟨hu, _⟩ | hu); exact hu; linarith
        have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
          rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, show (1 : ℝ) < u from h2]
        have hi1 : IntegrableOn (fun u : ℝ =>
            u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c)))) (Ioc 0 1) :=
          IntegrableOn.congr_fun (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).1).const_mul
            ((s / B) ^ s)) (fun u hu => by simp [hu.2]; ring) measurableSet_Ioc
        have hi2 : IntegrableOn (fun u : ℝ =>
            u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c)))) (Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith : -(p + 1) < -1) one_pos).congr_fun
            (fun u hu => by rw [if_neg (not_le.mpr hu), ← Real.rpow_add (show (0 : ℝ) < u by linarith [show (1 : ℝ) < u from hu])]; congr 1; ring)
            measurableSet_Ioi
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
        have hv1 : ∫ u in Ioc (0 : ℝ) 1,
            u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))) = (s / B) ^ s / c := by
          have : ∫ u in Ioc (0 : ℝ) 1,
              u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))) =
              (s / B) ^ s * ∫ u in (0 : ℝ)..1, u ^ (c - 1) := by
            rw [intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun u hu => by simp [hu.2]; ring
          rw [this, integral_rpow (Or.inl (by linarith : -1 < c - 1))]
          simp [Real.zero_rpow hc0.ne', show c - 1 + 1 = c by ring]; ring
        have hv2 : ∫ u in Ioi (1 : ℝ),
            u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))) = 1 / p := by
          have : ∫ u in Ioi (1 : ℝ),
              u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c))) =
              ∫ u in Ioi (1 : ℝ), u ^ (-(p + 1)) :=
            setIntegral_congr_fun measurableSet_Ioi fun u hu => by
              rw [if_neg (not_le.mpr hu), ← Real.rpow_add (show (0 : ℝ) < u by linarith [show (1 : ℝ) < u from hu])]; congr 1; ring
          rw [this, integral_Ioi_rpow_of_lt (by linarith : -(p + 1) < -1) one_pos]
          simp
        rw [hv1, hv2]
      have hni : ‖∫ u in Ioi (0 : ℝ), ((u ^ (c - 1) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ m * iteratedDeriv m (gaussKern n x) ((ε + u : ℝ) : ℂ))‖ ≤
          Ck * ((s / B) ^ s / c + 1 / p) := by
        calc ‖∫ u in Ioi (0 : ℝ), _‖
            ≤ ∫ u in Ioi (0 : ℝ), Ck * (u ^ (c - 1) * (if u ≤ 1 then (s / B) ^ s else u ^ (-(p + c)))) :=
              norm_integral_le_of_norm_le hdom_int_u
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => hIk_bound K (by omega) ε hε u hu)
          _ = Ck * ((s / B) ^ s / c + 1 / p) := by rw [integral_const_mul, hint_val]
      have hterm1 : (1 / Real.Gamma c) * ((s / B) ^ s / c) ≤ Real.exp 2 * (s / B) ^ s := by
        rw [show (1 / Real.Gamma c) * ((s / B) ^ s / c) = (1 / (c * Real.Gamma c)) * (s / B) ^ s by ring]
        gcongr
        rw [div_le_iff₀ (mul_pos hc0 hGc_pos)]
        have : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos 2]
      have hterm2 : (1 / Real.Gamma c) * (1 / p) ≤ 1 / (p * Real.exp (-2)) := by
        have hGc_ge : Real.exp (-2) ≤ Real.Gamma c := by
          calc Real.exp (-2) ≤ c * Real.Gamma c := hGc_lo
            _ ≤ 1 * Real.Gamma c := by gcongr
            _ = Real.Gamma c := one_mul _
        rw [show (1 / Real.Gamma c) * (1 / p) = 1 / (p * Real.Gamma c) by ring]
        exact one_div_le_one_div_of_le (mul_pos hp_pos (Real.exp_pos _))
          (mul_le_mul_of_nonneg_left hGc_ge hp_pos.le)
      calc (1 / Real.Gamma c) * ‖∫ u in Ioi (0 : ℝ), _‖
          ≤ (1 / Real.Gamma c) * (Ck * ((s / B) ^ s / c + 1 / p)) := by gcongr
        _ = Ck * ((1 / Real.Gamma c) * ((s / B) ^ s / c) + (1 / Real.Gamma c) * (1 / p)) := by ring
        _ ≤ Ck * (Real.exp 2 * (s / B) ^ s + 1 / (p * Real.exp (-2))) := by gcongr
    rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hIk_norm (by positivity)
  have htsum_lim : Tendsto (fun ε : ℝ =>
      ∑' k : ℕ, ((-z) ^ (k + 1) / ((k + 1).factorial : ℂ)) * Ik (k + 1) ε)
      (𝓝[Ioi 0] 0)
      (𝓝 (∑' k : ℕ, ((-z) ^ (k + 1) / ((k + 1).factorial : ℂ)) * Ik (k + 1) 0)) :=
    tendsto_tsum_of_dominated_convergence hdom_sum
      (fun k => (hIk_lim k).const_mul _)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε k
          exact htsum_bound k ε (show 0 < ε from hε).le)
  have hlim_eq : ∫ ξ : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ =
      ∑' k : ℕ, ((-z) ^ (k + 1) / ((k + 1).factorial : ℂ)) * Ik (k + 1) 0 := by
    have h1 := (hG0_lim.add htsum_lim).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hreg_eq ε hε).symm)
    rw [zero_add] at h1
    exact tendsto_nhds_unique hlhs_lim h1
  -- Step 5: Evaluate Ik (k+1) 0 using m-fold IBP + Euler reflection + integral_inv_pow_exp_inv
  rw [hlim_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  set K := k + 1
  set b : ℝ := q * (K : ℝ) / 2
  set m : ℕ := Nat.floor b + 1
  set c : ℝ := (m : ℝ) - b
  have hb_pos : 0 < b := by positivity
  have hc0 : 0 < c := by dsimp only [c, m]; push_cast; linarith [Nat.lt_floor_add_one b]
  have hc1 : c ≤ 1 := by dsimp only [c, m]; push_cast; linarith [Nat.floor_le hb_pos.le]
  have hIk0 : Ik K 0 =
      ((-Real.sin (Real.pi * b) * Real.Gamma (1 + b) / Real.pi : ℝ) : ℂ) *
        ((Real.pi ^ ((n : ℝ) / 2) * ((‖x‖ ^ 2 / 4) ^ (-((n : ℝ) / 2 + b)) *
          Real.Gamma ((n : ℝ) / 2 + b)) : ℝ) : ℂ) := by
    dsimp only [Ik]
    simp_rw [zero_add]
    have hibp := ibp_gaussKern_gen n hn x hx m 0 (α := c - 1) (by linarith)
    simp only [zero_add, pow_zero, one_mul, iteratedDeriv_zero] at hibp
    rw [hibp, ← mul_assoc]
    congr 1
    · rw [show (∏ i ∈ Finset.range m, ((c - 1 - (i : ℝ) : ℝ) : ℂ)) =
          ((∏ i ∈ Finset.range m, (c - 1 - (i : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul]
      congr 1
      rw [one_div_mul_eq_div]
      exact prod_sub_div_Gamma_eq hb_pos
    · have hreal_G : ∫ u in Ioi (0 : ℝ), ((u ^ (c - 1 - (m : ℝ)) : ℝ) : ℂ) * gaussKern n x (u : ℂ) =
          ((Real.pi ^ ((n : ℝ) / 2) *
            ∫ u in Ioi (0 : ℝ), u ^ (-(((n : ℝ) / 2 + b) + 1)) * Real.exp (-(‖x‖ ^ 2 / 4) / u) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu' : 0 < u := hu
        unfold gaussKern
        have h1 : ((Real.pi : ℂ) / (u : ℂ)) ^ ((n : ℂ) / 2) =
            (((Real.pi / u) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
          rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
        have h2 : Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * (u : ℂ))) =
            ((Real.exp (-(‖x‖ ^ 2 / 4) / u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        rw [Real.div_rpow Real.pi_pos.le hu'.le]
        have hupow : u ^ (c - 1 - (m : ℝ)) / u ^ ((n : ℝ) / 2) = u ^ (-(((n : ℝ) / 2 + b) + 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hu'.le, ← Real.rpow_add hu']
          congr 1; dsimp only [c]; ring
        calc u ^ (c - 1 - (m : ℝ)) * (Real.pi ^ ((n : ℝ) / 2) / u ^ ((n : ℝ) / 2) *
              Real.exp (-(‖x‖ ^ 2 / 4) / u))
            = Real.pi ^ ((n : ℝ) / 2) * ((u ^ (c - 1 - (m : ℝ)) / u ^ ((n : ℝ) / 2)) *
                Real.exp (-(‖x‖ ^ 2 / 4) / u)) := by ring
          _ = _ := by rw [hupow]
      rw [hreal_G, integral_inv_pow_exp_inv (by positivity) (by positivity)]
  rw [hIk0]
  unfold OMA.S_mo_109443.radialTermBelow
  dsimp only
  have hr_eq : (‖x‖ ^ 2 / 4) ^ (-((n : ℝ) / 2 + b)) =
      (2 : ℝ) ^ n * (4 : ℝ) ^ b / ‖x‖ ^ ((n : ℝ) + 2 * b) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow (sq_nonneg ‖x‖) (by norm_num), inv_div,
      Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      show (4 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ n by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast],
      show (‖x‖ ^ 2) ^ ((n : ℝ) / 2 + b) = ‖x‖ ^ ((n : ℝ) + 2 * b) by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring]
  have hpi_n : (2 * Real.pi) ^ n = (2 : ℝ) ^ n * Real.pi ^ (n : ℝ) := by
    rw [mul_pow, Real.rpow_natCast]
  have hpi_pow : Real.pi ^ (n : ℝ) * Real.pi / Real.pi ^ ((n : ℝ) / 2) =
      Real.pi ^ ((n : ℝ) / 2 + 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add_one Real.pi_pos.ne',
      ← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hreal_c : -Real.sin (Real.pi * b) * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
        (Real.pi ^ ((n : ℝ) / 2 + 1) * (K.factorial : ℝ) * ‖x‖ ^ ((n : ℝ) + 2 * b)) =
      (1 / (2 * Real.pi) ^ n) * (1 / (K.factorial : ℝ)) *
        (-Real.sin (Real.pi * b) * Real.Gamma (1 + b) / Real.pi) *
        (Real.pi ^ ((n : ℝ) / 2) * ((‖x‖ ^ 2 / 4) ^ (-((n : ℝ) / 2 + b)) *
          Real.Gamma ((n : ℝ) / 2 + b))) := by
    rw [hr_eq, hpi_n, ← hpi_pow]
    have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2 : Real.pi ^ (n : ℝ) ≠ 0 := by positivity
    have h3 : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    have h4 : (K.factorial : ℝ) ≠ 0 := by positivity
    have h5 : ‖x‖ ^ ((n : ℝ) + 2 * b) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5, Real.pi_ne_zero]
  have hc := congrArg (fun t : ℝ => (t : ℂ) * (-z) ^ K) hreal_c
  refine hc.trans ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

/-! ### Part 3 combined, Part 4 (Abel limit), Part 5 (boundary value), and main theorem -/

lemma explicitKernel_eq_integral (n : ℕ) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    (z : ℂ) (hz : 0 < z.re) (x : OMA.S_mo_109443.Space n) (hx : 1 ≤ q ∨ x ≠ 0) :
    OMA.S_mo_109443.explicitKernel n q z ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ := by
  unfold OMA.S_mo_109443.explicitKernel
  split_ifs with hlt heq
  · have hne : x ≠ 0 := hx.resolve_left (not_le.mpr hlt)
    exact tsum_radialTermBelow_eq_integral n hn hq0 hlt z hz x hne
  · subst heq; exact poissonKernel_eq_integral n hn z hz x
  · have hgt : 1 < q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    exact tsum_radialTermAbove_eq_integral n hn hgt z hz x

set_option maxHeartbeats 800000 in
lemma tendsto_abel_pairing (n : ℕ) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    (t : ℝ) (φ : 𝓢(OMA.S_mo_109443.Space n, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ x : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (OMA.S_mo_109443.boundaryPair q t φ)) := by
  have hswap : ∀ ε : ℝ, 0 < ε →
      ∫ x : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x =
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ *
            ∫ x : OMA.S_mo_109443.Space n, OMA.S_mo_109443.inversePhase x ξ * φ x := by
    intro ε hε
    set z : ℂ := (ε : ℂ) - Complex.I * (t : ℂ)
    have hz_re : z.re = ε := by simp [z]
    have hae : ∀ᵐ x : OMA.S_mo_109443.Space n ∂volume,
        OMA.S_mo_109443.explicitKernel n q z ‖x‖ * φ x =
          ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
            ∫ ξ : OMA.S_mo_109443.Space n,
              OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ * φ x := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have : Nontrivial (OMA.S_mo_109443.Space n) := by
        refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h => ?_⟩⟩
        have := congrArg (fun v : OMA.S_mo_109443.Space n => v (⟨0, hn⟩ : Fin n)) h
        simp at this
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : OMA.S_mo_109443.Space n))] with x hx
      rw [explicitKernel_eq_integral n hn hq0 z (by linarith) x (Or.inr hx), mul_assoc]
      congr 1; exact (integral_mul_const _ _).symm
    rw [integral_congr_ae hae, integral_const_mul]
    congr 1
    have hjoint : Integrable
        (Function.uncurry fun (x ξ : OMA.S_mo_109443.Space n) =>
          OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ * φ x)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun (x ξ : OMA.S_mo_109443.Space n) =>
            OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q z ξ * φ x)
          (volume.prod volume) := by
        unfold OMA.S_mo_109443.inversePhase OMA.S_mo_109443.dampedMultiplier
        have h1 : Continuous (fun p : OMA.S_mo_109443.Space n × OMA.S_mo_109443.Space n =>
            Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))) :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.inner continuous_snd))).cexp
        have h2 : Continuous (fun p : OMA.S_mo_109443.Space n × OMA.S_mo_109443.Space n =>
            Complex.exp (-z * ((‖p.2‖ ^ q : ℝ) : ℂ))) :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_norm.comp continuous_snd).rpow_const fun _ => Or.inr hq0.le))).cexp
        have h3 : Continuous (fun p : OMA.S_mo_109443.Space n × OMA.S_mo_109443.Space n => φ p.1) :=
          φ.continuous.comp continuous_fst
        exact ((h1.mul h2).mul h3).aestronglyMeasurable
      have hprod_dom : Integrable
          (fun p : OMA.S_mo_109443.Space n × OMA.S_mo_109443.Space n =>
            ‖φ p.1‖ * Real.exp (-ε * ‖p.2‖ ^ q)) (volume.prod volume) := by
        have h2 : Integrable (fun ξ : OMA.S_mo_109443.Space n => Real.exp (-ε * ‖ξ‖ ^ q)) :=
          (integrable_norm_rpow_mul_exp_neg_rpow n hn le_rfl hq0 hε).congr
            (ae_of_all _ fun ξ => by simp [Real.rpow_zero])
        exact φ.integrable.norm.mul_prod h2
      refine hprod_dom.mono' hmeas (ae_of_all _ fun ⟨x, ξ⟩ => ?_)
      simp only [Function.uncurry, norm_mul, norm_inversePhase, one_mul, norm_exp_neg_mul_rpow, hz_re]
      rw [mul_comm]
    rw [MeasureTheory.integral_integral_swap hjoint]
    congr 1; ext ξ
    rw [← integral_const_mul]; congr 1; ext x; ring
  have hphi_hat_int : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
      ∫ x : OMA.S_mo_109443.Space n, OMA.S_mo_109443.inversePhase x ξ * φ x) volume := by
    have hF : Integrable (⇑(SchwartzMap.fourierTransformCLM ℂ φ)) volume :=
      (SchwartzMap.fourierTransformCLM ℂ φ).integrable
    have hF_comp : Integrable (fun ξ : OMA.S_mo_109443.Space n =>
        FourierTransform.fourier (⇑φ) (-(1 / (2 * Real.pi)) • ξ)) volume := by
      have h := hF.comp_smul (R := -(1 / (2 * Real.pi))) (by
        have : 2 * Real.pi ≠ 0 := by positivity
        exact neg_ne_zero.mpr (one_div_ne_zero this))
      simpa [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe] using h
    refine hF_comp.congr (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [Real.fourier_eq]
    congr 1; ext x
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    unfold OMA.S_mo_109443.inversePhase
    congr 2; rw [real_inner_smul_right]; push_cast; field_simp [Real.pi_ne_zero]
  have hlim_rhs : Tendsto (fun ε : ℝ =>
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : OMA.S_mo_109443.Space n,
          OMA.S_mo_109443.dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ *
            ∫ x : OMA.S_mo_109443.Space n, OMA.S_mo_109443.inversePhase x ξ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (OMA.S_mo_109443.boundaryPair q t φ)) := by
    unfold OMA.S_mo_109443.boundaryPair
    refine Tendsto.const_mul _ ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ξ => ‖∫ x : OMA.S_mo_109443.Space n, OMA.S_mo_109443.inversePhase x ξ * φ x‖)
      ?_ ?_ hphi_hat_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine (Continuous.aestronglyMeasurable ?_).mul hphi_hat_int.aestronglyMeasurable
      unfold OMA.S_mo_109443.dampedMultiplier
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_norm.rpow_const fun _ => Or.inr hq0.le))).cexp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with ξ
      have hε' : 0 < ε := hε
      rw [norm_mul, norm_exp_neg_mul_rpow]
      have hre : ((ε : ℂ) - Complex.I * (t : ℂ)).re = ε := by simp
      rw [hre]
      have hle1 : Real.exp (-ε * ‖ξ‖ ^ q) ≤ 1 := by
        rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
        nlinarith [Real.rpow_nonneg (norm_nonneg ξ) q]
      calc Real.exp (-ε * ‖ξ‖ ^ q) * ‖∫ x, OMA.S_mo_109443.inversePhase x ξ * φ x‖
          ≤ 1 * ‖∫ x, OMA.S_mo_109443.inversePhase x ξ * φ x‖ := by gcongr
        _ = _ := one_mul _
    · filter_upwards with ξ
      have hc : Continuous (fun ε : ℝ =>
          OMA.S_mo_109443.dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ) := by
        unfold OMA.S_mo_109443.dampedMultiplier
        exact (((Complex.continuous_ofReal.sub continuous_const).neg).mul continuous_const).cexp
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht.mul_const (∫ x, OMA.S_mo_109443.inversePhase x ξ * φ x)
  exact hlim_rhs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hswap ε hε).symm)

set_option maxHeartbeats 800000 in
lemma boundaryPair_eq_integral (n : ℕ) (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    (t : ℝ) (ht : t ≠ 0) (φ : 𝓢(OMA.S_mo_109443.Space n, ℂ))
    (hsupp : HasCompactSupport φ) (hqne : q ≠ 1) (h0 : q < 1 → 0 ∉ tsupport φ) :
    OMA.S_mo_109443.boundaryPair q t φ =
      ∫ x : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x := by
  have habel := tendsto_abel_pairing n hn hq0 t φ
  have hmem_Ioo : Ioo (0 : ℝ) 1 ∈ 𝓝[Ioi 0] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun ε ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hdir : Tendsto (fun ε : ℝ => ∫ x : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0)
      (𝓝 (∫ x : OMA.S_mo_109443.Space n,
        OMA.S_mo_109443.explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x)) := by
    by_cases hlt : q < 1
    · have h0_not : (0 : OMA.S_mo_109443.Space n) ∉ tsupport φ := h0 hlt
      have hK_cpt : IsCompact (tsupport φ) := hsupp
      have hr0_ex : ∃ r0 : ℝ, 0 < r0 ∧ ∀ x ∈ tsupport φ, r0 ≤ ‖x‖ := by
        by_cases hne : (tsupport φ).Nonempty
        · obtain ⟨x0, hx0, hmin⟩ := hK_cpt.exists_isMinOn hne continuous_norm.continuousOn
          exact ⟨‖x0‖, norm_pos_iff.mpr (fun h => h0_not (h ▸ hx0)), fun x hx => hmin hx⟩
        · exact ⟨1, one_pos, fun x hx => (hne ⟨x, hx⟩).elim⟩
      obtain ⟨r0, hr0, hmin_r⟩ := hr0_ex
      have hsum_maj := (summable_radialTermBelow n hn q hq0 hlt ((1 + |t| : ℝ) : ℂ) r0 hr0).norm
      set M : ℝ := ∑' k : ℕ, ‖OMA.S_mo_109443.radialTermBelow n q ((1 + |t| : ℝ) : ℂ) r0 (k + 1)‖
      have hterm_le : ∀ (ε : ℝ), ε ∈ Ioo (0 : ℝ) 1 → ∀ x ∈ tsupport φ, ∀ k : ℕ,
          ‖OMA.S_mo_109443.radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1)‖ ≤
            ‖OMA.S_mo_109443.radialTermBelow n q ((1 + |t| : ℝ) : ℂ) r0 (k + 1)‖ := by
        intro ε hε x hx k
        set zε : ℂ := (ε : ℂ) - Complex.I * (t : ℂ)
        have hzn : ‖zε‖ ≤ 1 + |t| := by
          have h1 := norm_sub_le (ε : ℂ) (Complex.I * (t : ℂ))
          simp only [Complex.norm_real, Real.norm_of_nonneg hε.1.le, norm_mul, Complex.norm_I,
            one_mul, Real.norm_eq_abs] at h1
          linarith [hε.2]
        have hr_ge : r0 ≤ ‖x‖ := hmin_r x hx
        have hrx_pos : 0 < ‖x‖ := lt_of_lt_of_le hr0 hr_ge
        unfold OMA.S_mo_109443.radialTermBelow
        set b : ℝ := q * ((k + 1 : ℕ) : ℝ) / 2
        have hden1 : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) * ((k + 1).factorial : ℝ) * ‖x‖ ^ ((n : ℝ) + 2 * b) := by
          positivity
        have hden2 : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) * ((k + 1).factorial : ℝ) * r0 ^ ((n : ℝ) + 2 * b) := by
          positivity
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg,
          abs_div, abs_of_pos hden1, abs_of_pos hden2,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
        gcongr
      have hcont_K : ∀ z : ℂ, ContinuousOn (fun x : OMA.S_mo_109443.Space n =>
          OMA.S_mo_109443.explicitKernel n q z ‖x‖) (tsupport φ) := by
        intro z
        have heq : (fun x : OMA.S_mo_109443.Space n => OMA.S_mo_109443.explicitKernel n q z ‖x‖) =
            fun x => ∑' k : ℕ, OMA.S_mo_109443.radialTermBelow n q z ‖x‖ (k + 1) := by
          ext x; unfold OMA.S_mo_109443.explicitKernel; rw [if_pos hlt]
        rw [heq]
        refine continuousOn_tsum (u := fun k => ‖OMA.S_mo_109443.radialTermBelow n q ((‖z‖ : ℝ) : ℂ) r0 (k + 1)‖)
          (fun k => by
            unfold OMA.S_mo_109443.radialTermBelow
            exact ((Complex.continuous_ofReal.continuousOn.comp
              (continuousOn_const.div (continuousOn_const.mul
                (continuous_norm.continuousOn.rpow_const fun x hx => Or.inl (norm_pos_iff.mpr (fun h => h0_not (h ▸ hx))).ne'))
                fun x hx => by
                  have hrx : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => h0_not (h ▸ hx))
                  exact mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hrx _).ne')
              (mapsTo_univ _ _)).mul continuousOn_const))
          (summable_radialTermBelow n hn q hq0 hlt ((‖z‖ : ℝ) : ℂ) r0 hr0).norm
          (fun k x hx => by
            have hr_ge : r0 ≤ ‖x‖ := hmin_r x hx
            have hrx_pos : 0 < ‖x‖ := lt_of_lt_of_le hr0 hr_ge
            unfold OMA.S_mo_109443.radialTermBelow
            set b : ℝ := q * ((k + 1 : ℕ) : ℝ) / 2
            have hden1 : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) * ((k + 1).factorial : ℝ) * ‖x‖ ^ ((n : ℝ) + 2 * b) := by
              positivity
            have hden2 : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) * ((k + 1).factorial : ℝ) * r0 ^ ((n : ℝ) + 2 * b) := by
              positivity
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg,
              abs_div, abs_of_pos hden1, abs_of_pos hden2,
              Real.norm_of_nonneg (norm_nonneg z)]
            gcongr)
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x => M * ‖φ x‖) ?_ ?_ (φ.integrable.norm.const_mul M) ?_
      · filter_upwards [hmem_Ioo] with ε _
        have hcont_on : ContinuousOn (fun x : OMA.S_mo_109443.Space n =>
            OMA.S_mo_109443.explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) (tsupport φ) :=
          (hcont_K _).mul φ.continuous.continuousOn
        have hmeas_ind : AEStronglyMeasurable ((tsupport φ).indicator fun x : OMA.S_mo_109443.Space n =>
            OMA.S_mo_109443.explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) volume :=
          (aestronglyMeasurable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
            (hcont_on.aestronglyMeasurable (isClosed_tsupport φ).measurableSet)
        refine hmeas_ind.congr (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport φ
        · exact Set.indicator_of_mem hx _
        · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      · filter_upwards [hmem_Ioo] with ε hε
        filter_upwards with x
        by_cases hx : x ∈ tsupport φ
        · rw [norm_mul]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          unfold OMA.S_mo_109443.explicitKernel; rw [if_pos hlt]
          exact (norm_tsum_le_tsum_norm (summable_radialTermBelow n hn q hq0 hlt _ ‖x‖
            (lt_of_lt_of_le hr0 (hmin_r x hx))).norm).trans
            (Summable.tsum_le_tsum (hterm_le ε hε x hx)
              (summable_radialTermBelow n hn q hq0 hlt _ ‖x‖ (lt_of_lt_of_le hr0 (hmin_r x hx))).norm
              hsum_maj)
        · simp [image_eq_zero_of_notMem_tsupport hx]
      · filter_upwards with x
        by_cases hx : x ∈ tsupport φ
        · refine Tendsto.mul_const _ ?_
          unfold OMA.S_mo_109443.explicitKernel; simp only [if_pos hlt]
          exact tendsto_tsum_of_dominated_convergence hsum_maj
            (fun k => by
              unfold OMA.S_mo_109443.radialTermBelow
              have hc : Continuous (fun ε : ℝ => ((ε : ℂ) - Complex.I * (t : ℂ))) :=
                Complex.continuous_ofReal.sub continuous_const
              have ht_z : Tendsto (fun ε : ℝ => ((ε : ℂ) - Complex.I * (t : ℂ)))
                  (𝓝[Ioi 0] 0) (𝓝 (-Complex.I * (t : ℂ))) := by
                simpa [neg_mul] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
              exact (ht_z.neg.pow (k + 1)).const_mul _)
            (by filter_upwards [hmem_Ioo] with ε hε k; exact hterm_le ε hε x hx k)
        · simp [image_eq_zero_of_notMem_tsupport hx]
    · have hgt : 1 < q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hqne)
      have hK_cpt : IsCompact (tsupport φ) := hsupp
      have hR_ex : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ tsupport φ, ‖x‖ ≤ R := by
        by_cases hne : (tsupport φ).Nonempty
        · obtain ⟨x0, _, hmax⟩ := hK_cpt.exists_isMaxOn hne continuous_norm.continuousOn
          exact ⟨‖x0‖, norm_nonneg x0, fun x hx => hmax hx⟩
        · exact ⟨0, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim⟩
      obtain ⟨R, hR, hmax_r⟩ := hR_ex
      have ht_pos : 0 < |t| := abs_pos.mpr ht
      have hsum_maj := (summable_radialTermAbove n hn q hgt ((|t| : ℝ) : ℂ)
        (by exact_mod_cast ht_pos.ne') R).norm
      set M : ℝ := ∑' k : ℕ, ‖OMA.S_mo_109443.radialTermAbove n q ((|t| : ℝ) : ℂ) R k‖
      have hterm_le : ∀ (ε : ℝ), ε ∈ Ioo (0 : ℝ) 1 → ∀ x ∈ tsupport φ, ∀ k : ℕ,
          ‖OMA.S_mo_109443.radialTermAbove n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ k‖ ≤
            ‖OMA.S_mo_109443.radialTermAbove n q ((|t| : ℝ) : ℂ) R k‖ := by
        intro ε _ x hx k
        set zε : ℂ := (ε : ℂ) - Complex.I * (t : ℂ)
        have hzn_ge : |t| ≤ ‖zε‖ := by
          have : |zε.im| ≤ ‖zε‖ := Complex.abs_im_le_norm zε
          simpa [zε] using this
        have hz_ne : zε ≠ 0 := by
          intro h; rw [h, norm_zero] at hzn_ge; linarith [abs_pos.mpr ht]
        have hr_le : ‖x‖ ≤ R := hmax_r x hx
        unfold OMA.S_mo_109443.radialTermAbove
        set a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
        have ha_pos : 0 < a := by positivity
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          show ‖zε ^ (-(a : ℂ))‖ = ‖zε‖ ^ (-a) by
            rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
            simp [Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz_ne)],
          show ‖((|t| : ℝ) : ℂ) ^ (-(a : ℂ))‖ = |t| ^ (-a) by
            rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht_pos.le,
              Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]]
        have h1 : |2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (-‖x‖ ^ 2 / 4) ^ k * Real.Gamma a /
              ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k))| ≤
            |2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) * (-R ^ 2 / 4) ^ k * Real.Gamma a /
              ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k))| := by
          have hc_pos : 0 < 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) := by positivity
          have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
          have hden : 0 < (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k) := by
            have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2 + k); positivity
          simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hc_pos, abs_of_pos hGa,
            abs_of_pos hden, abs_of_nonneg (sq_nonneg ‖x‖), abs_of_nonneg (sq_nonneg R),
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          gcongr
        have h2 : ‖zε‖ ^ (-a) ≤ |t| ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos ht_pos hzn_ge (by linarith)
        exact mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x => M * ‖φ x‖) ?_ ?_ (φ.integrable.norm.const_mul M) ?_
      · filter_upwards [hmem_Ioo] with ε hε
        have hε' : 0 < ε := hε.1
        set zε : ℂ := (ε : ℂ) - Complex.I * (t : ℂ)
        have hcont_z : Continuous (fun x : OMA.S_mo_109443.Space n =>
            OMA.S_mo_109443.explicitKernel n q zε ‖x‖) := by
          have heq : (fun x : OMA.S_mo_109443.Space n => OMA.S_mo_109443.explicitKernel n q zε ‖x‖) =
              fun x => (1 / (2 * Real.pi) ^ n : ℝ) *
                ∫ ξ : OMA.S_mo_109443.Space n,
                  OMA.S_mo_109443.inversePhase x ξ * OMA.S_mo_109443.dampedMultiplier q zε ξ := by
            ext x; exact explicitKernel_eq_integral n hn hq0 zε (by simp [zε]; exact hε') x (Or.inl hgt.le)
          rw [heq]
          refine continuous_const.mul (MeasureTheory.continuous_of_dominated
            (bound := fun ξ => Real.exp (-ε * ‖ξ‖ ^ q)) ?_ ?_
            (by simpa [Real.rpow_zero] using integrable_norm_rpow_mul_exp_neg_rpow n hn le_rfl hq0 hε') ?_)
          · intro x; unfold OMA.S_mo_109443.inversePhase OMA.S_mo_109443.dampedMultiplier
            exact ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id))).cexp.mul
              ((continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_norm.rpow_const fun _ => Or.inr hq0.le))).cexp)).aestronglyMeasurable
          · intro x; filter_upwards with ξ
            rw [norm_mul, norm_inversePhase, one_mul, norm_exp_neg_mul_rpow]
            simp [zε]
          · filter_upwards with ξ
            unfold OMA.S_mo_109443.inversePhase
            exact ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const))).cexp).mul continuous_const
        exact (hcont_z.mul φ.continuous).aestronglyMeasurable
      · filter_upwards [hmem_Ioo] with ε hε
        filter_upwards with x
        by_cases hx : x ∈ tsupport φ
        · rw [norm_mul]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          unfold OMA.S_mo_109443.explicitKernel; rw [if_neg hlt, if_neg hqne]
          have hzn_ge : |t| ≤ ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ := by
            have := Complex.abs_im_le_norm ((ε : ℂ) - Complex.I * (t : ℂ)); simpa using this
          have hz_ne : (ε : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
            intro h; rw [h, norm_zero] at hzn_ge; linarith [abs_pos.mpr ht]
          exact (norm_tsum_le_tsum_norm (summable_radialTermAbove n hn q hgt _ hz_ne ‖x‖).norm).trans
            (Summable.tsum_le_tsum (hterm_le ε hε x hx)
              (summable_radialTermAbove n hn q hgt _ hz_ne ‖x‖).norm hsum_maj)
        · simp [image_eq_zero_of_notMem_tsupport hx]
      · filter_upwards with x
        by_cases hx : x ∈ tsupport φ
        · refine Tendsto.mul_const _ ?_
          unfold OMA.S_mo_109443.explicitKernel; simp only [if_neg hlt, if_neg hqne]
          exact tendsto_tsum_of_dominated_convergence hsum_maj
            (fun k => by
              unfold OMA.S_mo_109443.radialTermAbove
              set a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
              have hslit : -Complex.I * (t : ℂ) ∈ Complex.slitPlane := by
                rw [Complex.mem_slitPlane_iff]; right; simpa using ht
              have hc := (hasDerivAt_id (-Complex.I * (t : ℂ))).cpow_const (c := -(a : ℂ)) hslit
              have ht_z : Tendsto (fun ε : ℝ => ((ε : ℂ) - Complex.I * (t : ℂ)))
                  (𝓝[Ioi 0] 0) (𝓝 (-Complex.I * (t : ℂ))) := by
                have hc' : Continuous (fun ε : ℝ => ((ε : ℂ) - Complex.I * (t : ℂ))) :=
                  Complex.continuous_ofReal.sub continuous_const
                simpa [neg_mul] using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
              exact (hc.continuousAt.tendsto.comp ht_z).const_mul _)
            (by filter_upwards [hmem_Ioo] with ε hε k; exact hterm_le ε hε x hx k)
        · simp [image_eq_zero_of_notMem_tsupport hx]
  exact tendsto_nhds_unique habel hdir

end OMA.S_mo_109443.Proof

theorem OMA.solution : type_of% @OMA.S_mo_109443.main := by
  intro n hn α hα
  dsimp only
  have hq0 : 0 < 2 * α := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z _ x hlt hx
    exact OMA.S_mo_109443.Proof.summable_radialTermBelow n hn (2 * α) hq0 hlt z ‖x‖
      (norm_pos_iff.mpr hx)
  · intro z hz x hgt
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
    exact OMA.S_mo_109443.Proof.summable_radialTermAbove n hn (2 * α) hgt z hz_ne ‖x‖
  · intro z hz x hx
    exact OMA.S_mo_109443.Proof.explicitKernel_eq_integral n hn hq0 z hz x hx
  · intro t φ
    exact OMA.S_mo_109443.Proof.tendsto_abel_pairing n hn hq0 t φ
  · intro t ht φ hsupp hqne h0
    exact OMA.S_mo_109443.Proof.boundaryPair_eq_integral n hn hq0 t ht φ hsupp hqne h0



