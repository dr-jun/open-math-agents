import OMAStatements.S_mo_198419_c2

namespace OMA.P_mo_198419_c2

open OMA.S_mo_198419_c2 Filter Topology Finset

private noncomputable def h (x : ℝ) : ℝ :=
  x * Real.log x * Real.log (Real.log x)

private noncomputable def a (m : ℕ) : ℕ :=
  ⌊h (m : ℝ)⌋₊

private noncomputable def L (x : ℝ) : ℝ :=
  Real.log (Real.log (Real.log x))

/-! ### Basic logarithmic bounds -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1

private lemma log_three_lt : Real.log 3 < 6 / 5 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
    linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hexp : (3 : ℝ) < Real.exp (6 / 5) := by
    have hsplit : Real.exp (6 / 5 : ℝ) = Real.exp 1 * Real.exp (1 / 5) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    nlinarith
  calc Real.log 3 < Real.log (Real.exp (6 / 5)) :=
        Real.log_lt_log (by norm_num) hexp
    _ = 6 / 5 := Real.log_exp (6 / 5)

private lemma h_three_lt_one : h 3 < 1 := by
  unfold h
  have hl3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three
  have hl3_lt : Real.log 3 < 6 / 5 := log_three_lt
  have hll3_lt : Real.log (Real.log 3) < 1 / 5 := by
    linarith [Real.log_le_sub_one_of_pos hl3_pos]
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos one_lt_log_three
  nlinarith

private lemma a_three_eq_zero : a 3 = 0 := by
  unfold a
  exact Nat.floor_eq_zero.mpr (by simpa using h_three_lt_one)

private lemma four_thirds_lt_log_four : (4 / 3 : ℝ) < Real.log 4 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (4 / 3 : ℝ) ^ 3 < (4 : ℝ) ^ 3 := by
    have : Real.exp (4 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [this]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith
    have h4 : Real.exp 1 ^ 4 < 2.72 ^ 4 := by nlinarith
    norm_num at h4 ⊢
    linarith
  have hexp : Real.exp (4 / 3 : ℝ) < 4 := by
    by_contra hge
    push Not at hge
    have : (4 : ℝ) ^ 3 ≤ Real.exp (4 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  calc (4 / 3 : ℝ) = Real.log (Real.exp (4 / 3)) := (Real.log_exp (4 / 3)).symm
    _ < Real.log 4 := Real.log_lt_log (Real.exp_pos _) hexp

private lemma quarter_le_log_log_four : (1 / 4 : ℝ) ≤ Real.log (Real.log 4) := by
  have hl4 : (4 / 3 : ℝ) < Real.log 4 := four_thirds_lt_log_four
  have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
    have h2 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    linarith
  exact le_trans hlog43 (Real.log_le_log (by norm_num) hl4.le)

private lemma log_gt_one_of_ge_three {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)

private lemma log_log_pos_of_ge_three {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) :=
  Real.log_pos (log_gt_one_of_ge_three hx)

private lemma h_ge_div_three {x : ℝ} (hx : 4 ≤ x) : x / 3 ≤ h x := by
  unfold h
  have hlx : (4 / 3 : ℝ) ≤ Real.log x :=
    le_trans four_thirds_lt_log_four.le (Real.log_le_log (by norm_num) hx)
  have hllx : (1 / 4 : ℝ) ≤ Real.log (Real.log x) :=
    le_trans quarter_le_log_log_four
      (Real.log_le_log (lt_trans (by norm_num) four_thirds_lt_log_four)
        (Real.log_le_log (by norm_num) hx))
  have h1 : (1 / 3 : ℝ) ≤ Real.log x * Real.log (Real.log x) := by nlinarith
  have h2 : x * (1 / 3) ≤ x * (Real.log x * Real.log (Real.log x)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

private lemma h_four_ge : (4 / 3 : ℝ) ≤ h 4 := by
  have := h_ge_div_three (show (4 : ℝ) ≤ 4 by norm_num)
  linarith

private lemma h_pos_of_ge_four {x : ℝ} (hx : 4 ≤ x) : 0 < h x :=
  lt_of_lt_of_le (by linarith) (h_ge_div_three hx)

/-! ### Derivatives and strict monotonicity -/

private lemma hasDerivAt_h {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt h ((Real.log x + 1) * Real.log (Real.log x) + 1) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlx_pos : 0 < Real.log x := lt_trans zero_lt_one (log_gt_one_of_ge_three hx)
  have hlx0 : Real.log x ≠ 0 := hlx_pos.ne'
  have hd1 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
  have hd2 : HasDerivAt (fun y : ℝ => Real.log (Real.log y)) (x⁻¹ / Real.log x) x :=
    ((Real.hasDerivAt_log hlx0).comp x (Real.hasDerivAt_log hx0)).congr_deriv (by
      field_simp [hx0, hlx0])
  exact (hd1.mul hd2).congr_deriv (by
    field_simp [hx0, hlx0])

private lemma hasDerivAt_L {x : ℝ} (hx : 3 ≤ x) : HasDerivAt L (1 / h x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlx_pos : 0 < Real.log x := lt_trans zero_lt_one (log_gt_one_of_ge_three hx)
  have hllx_pos : 0 < Real.log (Real.log x) := log_log_pos_of_ge_three hx
  have d1 := Real.hasDerivAt_log hx0
  have d2 := (Real.hasDerivAt_log hlx_pos.ne').comp x d1
  have d3 := (Real.hasDerivAt_log hllx_pos.ne').comp x d2
  exact d3.congr_deriv (by
    unfold h
    field_simp [hx0, hlx_pos.ne', hllx_pos.ne'])

private lemma strictMonoOn_h_sub_id : StrictMonoOn (fun x : ℝ => h x - x) (Set.Ici 3) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 3)
  · intro x hx
    exact ((hasDerivAt_h hx).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx3 : 3 ≤ x := hx.le
    have hd : HasDerivAt (fun y : ℝ => h y - y) ((Real.log x + 1) * Real.log (Real.log x) + 1 - 1) x :=
      (hasDerivAt_h hx3).sub (hasDerivAt_id x)
    rw [hd.deriv]
    have hlx : 1 < Real.log x := log_gt_one_of_ge_three hx3
    have hllx : 0 < Real.log (Real.log x) := log_log_pos_of_ge_three hx3
    nlinarith

private lemma h_add_one_lt {x : ℝ} (hx : 3 ≤ x) : h x + 1 < h (x + 1) := by
  have hlt := strictMonoOn_h_sub_id hx (show 3 ≤ x + 1 by linarith) (by linarith)
  linarith

private lemma strictMonoOn_h : StrictMonoOn h (Set.Ici 3) := by
  intro x hx y hy hxy
  have hlt := strictMonoOn_h_sub_id hx hy hxy
  linarith

private lemma a_step {m : ℕ} (hm : 4 ≤ m) : a m + 1 ≤ a (m + 1) := by
  unfold a
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hstep : h (m : ℝ) + 1 ≤ h ((m + 1 : ℕ) : ℝ) := by
    have := (h_add_one_lt hm3).le
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hnonneg : 0 ≤ h (m : ℝ) := (h_pos_of_ge_four hm4).le
  calc ⌊h (m : ℝ)⌋₊ + 1 = ⌊h (m : ℝ) + 1⌋₊ := (Nat.floor_add_one hnonneg).symm
    _ ≤ ⌊h ((m + 1 : ℕ) : ℝ)⌋₊ := Nat.floor_mono hstep

private lemma one_le_a_four : 1 ≤ a 4 := by
  unfold a
  have h1 : (1 : ℝ) ≤ h (4 : ℕ) := by
    have := h_four_ge
    norm_num at this ⊢
    linarith
  exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'

private lemma strictMonoOn_a : StrictMonoOn a (Set.Ici 4) := by
  intro m hm k hk hmk
  have hm4 : 4 ≤ m := hm
  have : ∀ d : ℕ, a m + d ≤ a (m + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hst := a_step (show 4 ≤ m + d by omega)
      rw [show m + (d + 1) = (m + d) + 1 by omega]
      omega
  have := this (k - m)
  rw [show m + (k - m) = k by omega] at this
  omega

private lemma a_ge_sub_three {m : ℕ} (hm : 4 ≤ m) : m - 3 ≤ a m := by
  have : ∀ d : ℕ, 1 + d ≤ a (4 + d) := by
    intro d
    induction d with
    | zero => simpa using one_le_a_four
    | succ d ih =>
      have hst := a_step (show 4 ≤ 4 + d by omega)
      rw [show 4 + (d + 1) = (4 + d) + 1 by omega]
      omega
  have := this (m - 4)
  rw [show 4 + (m - 4) = m by omega] at this
  omega

private lemma one_le_a {m : ℕ} (hm : 4 ≤ m) : 1 ≤ a m := by
  have := a_ge_sub_three hm
  omega

/-! ### Rewriting `partialSum n` using the upper index `M n` -/

private noncomputable def M (n : ℕ) : ℕ :=
  if hn : a 4 ≤ n then
    ((Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n)).max'
      ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by have := one_le_a_four; omega⟩, hn⟩⟩
  else 4

private lemma M_ge_four {n : ℕ} (hn : a 4 ≤ n) : 4 ≤ M n := by
  unfold M
  rw [dif_pos hn]
  have hmem := Finset.max'_mem ((Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n))
    ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by have := one_le_a_four; omega⟩, hn⟩⟩
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1

private lemma a_M_le {n : ℕ} (hn : a 4 ≤ n) : a (M n) ≤ n := by
  unfold M
  rw [dif_pos hn]
  have hmem := Finset.max'_mem ((Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n))
    ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by have := one_le_a_four; omega⟩, hn⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma lt_a_M_succ {n : ℕ} (hn : a 4 ≤ n) : n < a (M n + 1) := by
  by_contra hle
  push Not at hle
  have hM4 : 4 ≤ M n := M_ge_four hn
  have hbound : M n + 1 ≤ n + 3 := by
    have := a_ge_sub_three (show 4 ≤ M n + 1 by omega)
    omega
  have hmem : M n + 1 ∈ (Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hbound⟩, hle⟩
  have hmax : M n + 1 ≤ M n := by
    have h1 := Finset.le_max' ((Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n)) (M n + 1) hmem
    have hM_eq : M n = ((Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n)).max'
      ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by have := one_le_a_four; omega⟩, hn⟩⟩ := by
      unfold M; rw [dif_pos hn]
    omega
  omega

private lemma tendsto_M_atTop : Tendsto M atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨a (max 4 b), fun n hn => ?_⟩
  have ha4 : a 4 ≤ n := by
    have hle : a 4 ≤ a (max 4 b) :=
      strictMonoOn_a.monotoneOn (by simp) (by simp) (le_max_left 4 b)
    omega
  have hmem : max 4 b ∈ (Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_max_left 4 b, ?_⟩, hn⟩
    have := a_ge_sub_three (le_max_left 4 b)
    omega
  have hle : max 4 b ≤ M n := by
    unfold M
    rw [dif_pos ha4]
    exact Finset.le_max' _ _ hmem
  exact le_trans (le_max_right 4 b) hle

open Classical in
private lemma partialSum_eq_sum_M {n : ℕ} (hn : a 4 ≤ n) :
    partialSum n = ∑ m ∈ Finset.Icc 4 (M n), 1 / (a m : ℝ) := by
  unfold partialSum
  have hset : ((Finset.Icc 1 n).filter (fun k => k ∈ A)) = (Finset.Icc 4 (M n)).image a := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    simp only [A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, _, m, hm3, hkm⟩
      have hkm' : k = a m := hkm
      have hm4 : 4 ≤ m := by
        by_contra hlt
        have hm_eq : m = 3 := by omega
        subst hm_eq
        rw [a_three_eq_zero] at hkm'
        omega
      have hmem : m ∈ (Finset.Icc 4 (n + 3)).filter (fun m => a m ≤ n) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm4, ?_⟩, by omega⟩
        have := a_ge_sub_three hm4
        omega
      have hmM : m ≤ M n := by
        unfold M
        rw [dif_pos hn]
        exact Finset.le_max' _ _ hmem
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm4, hmM⟩, hkm'.symm⟩
    · rintro ⟨m, hmI, rfl⟩
      have ⟨hm4, hmM⟩ := Finset.mem_Icc.mp hmI
      have ham1 : 1 ≤ a m := one_le_a hm4
      have hamn : a m ≤ n := by
        have hM4 : 4 ≤ M n := M_ge_four hn
        exact le_trans (strictMonoOn_a.monotoneOn hm4 hM4 hmM) (a_M_le hn)
      exact ⟨⟨ham1, hamn⟩, ham1, m, by omega, rfl⟩
  calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∈ A), 1 / (k : ℝ)
      = ∑ k ∈ (Finset.Icc 4 (M n)).image a, 1 / (k : ℝ) := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        rw [← hset]
    _ = ∑ m ∈ Finset.Icc 4 (M n), 1 / (a m : ℝ) :=
        Finset.sum_image (f := fun k : ℕ => 1 / (k : ℝ)) fun x hx y hy hxy =>
          strictMonoOn_a.injOn (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hy).1 hxy

private lemma sum_Icc_four_eq_range (g : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.Icc 4 K, g m = ∑ i ∈ Finset.range (K - 3), g (i + 4) := by
  by_cases hK : 4 ≤ K
  · apply Finset.sum_bij (fun m _ => m - 4)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨i + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      congr 1; omega
  · have h1 : Finset.Icc 4 K = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : K - 3 = 0 := by omega
    simp [h1, h2]

/-! ### Part 1(i): convergence of `∑ (1 / a m - 1 / h m)` -/

private noncomputable def d₁ (i : ℕ) : ℝ :=
  1 / (a (i + 4) : ℝ) - 1 / h (i + 4)

private lemma d₁_nonneg (i : ℕ) : 0 ≤ d₁ i := by
  unfold d₁
  have hm4 : 4 ≤ i + 4 := by omega
  have ha_pos : (0 : ℝ) < (a (i + 4) : ℝ) := by exact_mod_cast one_le_a hm4
  have ha_le : (a (i + 4) : ℝ) ≤ h ((i + 4 : ℕ) : ℝ) :=
    Nat.floor_le (h_pos_of_ge_four (by exact_mod_cast hm4)).le
  have ha_le' : (a (i + 4) : ℝ) ≤ h (i + 4) := by simpa [Nat.cast_add] using ha_le
  exact sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos ha_le')

private lemma d₁_le_tele (i : ℕ) : d₁ i ≤ 36 * (1 / (i + 1 : ℝ) - 1 / (i + 2 : ℝ)) := by
  unfold d₁
  have hm4 : (4 : ℝ) ≤ (i : ℝ) + 4 := by linarith
  have hh_ge : ((i : ℝ) + 4) / 3 ≤ h ((i : ℝ) + 4) := h_ge_div_three hm4
  have hh_ge_43 : (4 / 3 : ℝ) ≤ h ((i : ℝ) + 4) := by linarith
  have hh_pos : 0 < h ((i : ℝ) + 4) := by linarith
  have ha_cast : (a (i + 4) : ℝ) = (⌊h ((i : ℝ) + 4)⌋₊ : ℝ) := by
    unfold a; congr 2; push_cast; ring
  have ha_gt : h ((i : ℝ) + 4) - 1 < (a (i + 4) : ℝ) := by
    rw [ha_cast]
    linarith [Nat.lt_floor_add_one (h ((i : ℝ) + 4))]
  have ha_le : (a (i + 4) : ℝ) ≤ h ((i : ℝ) + 4) := by
    rw [ha_cast]
    exact Nat.floor_le hh_pos.le
  have ha_ge : h ((i : ℝ) + 4) / 4 ≤ (a (i + 4) : ℝ) := by linarith
  have ha_pos : 0 < (a (i + 4) : ℝ) := by linarith
  have hstep1 : 1 / (a (i + 4) : ℝ) - 1 / h ((i : ℝ) + 4) ≤ 4 / (h ((i : ℝ) + 4)) ^ 2 := by
    have hdiff : h ((i : ℝ) + 4) - (a (i + 4) : ℝ) ≤ 1 := by linarith
    have heq : 1 / (a (i + 4) : ℝ) - 1 / h ((i : ℝ) + 4) =
        (h ((i : ℝ) + 4) - (a (i + 4) : ℝ)) / ((a (i + 4) : ℝ) * h ((i : ℝ) + 4)) := by
      field_simp [ha_pos.ne', hh_pos.ne']
    rw [heq]
    have hden : (h ((i : ℝ) + 4)) ^ 2 / 4 ≤ (a (i + 4) : ℝ) * h ((i : ℝ) + 4) := by
      nlinarith
    have hden_pos : 0 < (h ((i : ℝ) + 4)) ^ 2 / 4 := by positivity
    calc (h ((i : ℝ) + 4) - (a (i + 4) : ℝ)) / ((a (i + 4) : ℝ) * h ((i : ℝ) + 4))
        ≤ 1 / ((a (i + 4) : ℝ) * h ((i : ℝ) + 4)) :=
          div_le_div_of_nonneg_right hdiff (by positivity)
      _ ≤ 1 / ((h ((i : ℝ) + 4)) ^ 2 / 4) :=
          one_div_le_one_div_of_le hden_pos hden
      _ = 4 / (h ((i : ℝ) + 4)) ^ 2 := by field_simp
  have hstep2 : 4 / (h ((i : ℝ) + 4)) ^ 2 ≤ 36 / ((i : ℝ) + 4) ^ 2 := by
    have hsq : ((i : ℝ) + 4) ^ 2 / 9 ≤ (h ((i : ℝ) + 4)) ^ 2 := by nlinarith
    have hpos9 : 0 < ((i : ℝ) + 4) ^ 2 / 9 := by positivity
    calc 4 / (h ((i : ℝ) + 4)) ^ 2
        ≤ 4 / (((i : ℝ) + 4) ^ 2 / 9) :=
          div_le_div_of_nonneg_left (by norm_num) hpos9 hsq
      _ = 36 / ((i : ℝ) + 4) ^ 2 := by field_simp; ring
  have hstep3 : 36 / ((i : ℝ) + 4) ^ 2 ≤ 36 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
    have hp1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hp2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have heq : 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) = 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    rw [heq]
    have hcmp : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ ((i : ℝ) + 4) ^ 2 := by nlinarith
    calc 36 / ((i : ℝ) + 4) ^ 2
        ≤ 36 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hcmp
      _ = 36 * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) := by ring
  linarith

private lemma summable_d₁ : Summable d₁ := by
  refine summable_of_sum_range_le d₁_nonneg (c := 36) fun N => ?_
  calc ∑ i ∈ Finset.range N, d₁ i
      ≤ ∑ i ∈ Finset.range N, 36 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) :=
        Finset.sum_le_sum (fun i _ => d₁_le_tele i)
    _ = 36 * ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
        rw [← Finset.mul_sum]
    _ = 36 * (1 / ((0 : ℕ) + 1 : ℝ) - 1 / ((N : ℝ) + 1)) := by
        congr 1
        have := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1)) N
        convert this using 2 with i
        push_cast; ring
    _ ≤ 36 := by
        have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
        norm_num
        linarith

/-! ### Part 1(ii): convergence of `∑ 1 / h m - L m` -/

private noncomputable def d₂ (i : ℕ) : ℝ :=
  1 / h ((i : ℝ) + 4) - (L ((i : ℝ) + 5) - L ((i : ℝ) + 4))

private lemma L_diff_bounds {x : ℝ} (hx : 4 ≤ x) :
    1 / h (x + 1) ≤ L (x + 1) - L x ∧ L (x + 1) - L x ≤ 1 / h x := by
  have hcont : ContinuousOn L (Set.Icc x (x + 1)) := fun y hy =>
    (hasDerivAt_L (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ L (Set.Ioo x (x + 1)) := fun y hy =>
    (hasDerivAt_L (by linarith [hy.1])).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope L (show x < x + 1 by linarith) hcont hdiff
  have hd : deriv L c = 1 / h c := (hasDerivAt_L (by linarith [hc.1])).deriv
  rw [hd, show x + 1 - x = 1 by ring, div_one] at hslope
  have hx_pos : 0 < h x := h_pos_of_ge_four hx
  have hc_ge : h x ≤ h c :=
    strictMonoOn_h.monotoneOn (show 3 ≤ x by linarith) (show 3 ≤ c by linarith [hc.1]) hc.1.le
  have hc_le : h c ≤ h (x + 1) :=
    strictMonoOn_h.monotoneOn (show 3 ≤ c by linarith [hc.1]) (show 3 ≤ x + 1 by linarith) hc.2.le
  have hc_pos : 0 < h c := lt_of_lt_of_le hx_pos hc_ge
  exact ⟨by rw [← hslope]; exact one_div_le_one_div_of_le hc_pos hc_le,
         by rw [← hslope]; exact one_div_le_one_div_of_le hx_pos hc_ge⟩

private lemma d₂_nonneg (i : ℕ) : 0 ≤ d₂ i := by
  unfold d₂
  have hb := (L_diff_bounds (show (4 : ℝ) ≤ (i : ℝ) + 4 by linarith)).2
  have heq : (i : ℝ) + 4 + 1 = (i : ℝ) + 5 := by ring
  rw [heq] at hb
  linarith

private lemma d₂_le_tele (i : ℕ) : d₂ i ≤ 1 / h ((i : ℝ) + 4) - 1 / h ((i : ℝ) + 5) := by
  unfold d₂
  have hb := (L_diff_bounds (show (4 : ℝ) ≤ (i : ℝ) + 4 by linarith)).1
  have heq : (i : ℝ) + 4 + 1 = (i : ℝ) + 5 := by ring
  rw [heq] at hb
  linarith

private lemma summable_d₂ : Summable d₂ := by
  refine summable_of_sum_range_le d₂_nonneg (c := 1 / h 4) fun N => ?_
  calc ∑ i ∈ Finset.range N, d₂ i
      ≤ ∑ i ∈ Finset.range N, (1 / h ((i : ℝ) + 4) - 1 / h ((i : ℝ) + 5)) :=
        Finset.sum_le_sum (fun i _ => d₂_le_tele i)
    _ = 1 / h ((0 : ℕ) + 4 : ℝ) - 1 / h ((N : ℝ) + 4) := by
        have := Finset.sum_range_sub' (fun k : ℕ => 1 / h ((k : ℝ) + 4)) N
        convert this using 2 with i
        push_cast; ring
    _ ≤ 1 / h 4 := by
        have hpos : 0 < h ((N : ℝ) + 4) := h_pos_of_ge_four (by linarith)
        have : 0 ≤ 1 / h ((N : ℝ) + 4) := by positivity
        norm_num
        linarith

/-! ### Part 1(iii): `L (M n) - L n → 0` -/

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hy_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hy_pos
  rw [Real.log_rpow hx] at h1
  linarith

private lemma h_bounds_large {m : ℕ} (hm : 1024 ≤ m) :
    (m : ℝ) ≤ h (m : ℝ) - 1 ∧ h ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 := by
  have hmR : (1024 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  constructor
  · have hl3 : (1 : ℝ) < Real.log 3 := one_lt_log_three
    have hlm : 3 < Real.log (m : ℝ) := by
      have h27 : (27 : ℝ) ≤ (m : ℝ) := by linarith
      calc (3 : ℝ) = 3 * 1 := by ring
        _ < 3 * Real.log 3 := by linarith
        _ = Real.log ((3 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
        _ = Real.log 27 := by norm_num
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) h27
    have hllm : 1 < Real.log (Real.log (m : ℝ)) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (Real.log (m : ℝ)) := Real.log_lt_log (Real.exp_pos 1) (lt_trans he hlm)
    unfold h
    have hprod : 3 ≤ Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ (m : ℝ) by linarith)
    linarith
  · set x : ℝ := (m : ℝ) + 1 with hx_def
    have hx_ge : (1024 : ℝ) ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hlx_pos : 0 < Real.log x := lt_trans zero_lt_one (log_gt_one_of_ge_three (by linarith))
    have hllx_le : Real.log (Real.log x) ≤ Real.log x := by
      linarith [Real.log_le_sub_one_of_pos hlx_pos]
    have hlog_bd : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hx_pos
    have hsq_rpow : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hhalf_sq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hhalf_ge : (32 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h32 : (32 : ℝ) ^ 2 ≤ (x ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [hhalf_sq]; linarith
      nlinarith [Real.rpow_nonneg hx_pos.le (1 / 2 : ℝ)]
    have hlog_sq : (Real.log x) ^ 2 ≤ x / 2 := by
      have h1 : (Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlx_pos.le hlog_bd 2
      have h2 : (4 * x ^ (1 / 4 : ℝ)) ^ 2 = 16 * x ^ (1 / 2 : ℝ) := by
        rw [mul_pow, hsq_rpow]; norm_num
      nlinarith
    have hx2 : x ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by rw [hx_def]; nlinarith
    unfold h
    have hmul1 : x * Real.log x * Real.log (Real.log x) ≤ x * (Real.log x) ^ 2 := by
      have : Real.log x * Real.log (Real.log x) ≤ Real.log x * Real.log x :=
        mul_le_mul_of_nonneg_left hllx_le hlx_pos.le
      nlinarith
    nlinarith

private lemma L_diff_sandwich {m n : ℕ} (hm : 1024 ≤ m) (hlo : (m : ℝ) ≤ (n : ℝ))
    (hhi : (n : ℝ) ≤ (m : ℝ) ^ 2) :
    0 ≤ L (n : ℝ) - L (m : ℝ) ∧ L (n : ℝ) - L (m : ℝ) ≤ 1 / Real.log (Real.log (m : ℝ)) := by
  have hmR : (1024 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlm_gt : 1 < Real.log (m : ℝ) := log_gt_one_of_ge_three (by linarith)
  have hllm_gt : 1 < Real.log (Real.log (m : ℝ)) := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h27 : (27 : ℝ) ≤ (m : ℝ) := by linarith
    have hlm3 : 3 < Real.log (m : ℝ) := by
      calc (3 : ℝ) = 3 * 1 := by ring
        _ < 3 * Real.log 3 := by linarith [one_lt_log_three]
        _ = Real.log ((3 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
        _ = Real.log 27 := by norm_num
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) h27
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.log (m : ℝ)) := Real.log_lt_log (Real.exp_pos 1) (lt_trans he hlm3)
  have hlm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hllm_pos : 0 < Real.log (Real.log (m : ℝ)) := by linarith
  have hln_ge : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos hlo
  have hln_le : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    calc Real.log (n : ℝ) ≤ Real.log ((m : ℝ) ^ 2) := Real.log_le_log (by linarith) hhi
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
  have hlln_ge : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlm_pos hln_ge
  have hlln_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (m : ℝ)) + 1 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc Real.log (Real.log (n : ℝ)) ≤ Real.log (2 * Real.log (m : ℝ)) :=
          Real.log_le_log (by linarith) hln_le
      _ = Real.log 2 + Real.log (Real.log (m : ℝ)) := Real.log_mul (by norm_num) hlm_pos.ne'
      _ ≤ Real.log (Real.log (m : ℝ)) + 1 := by linarith
  unfold L
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hllm_pos hlln_ge)
  · have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hstep : Real.log (Real.log (Real.log (n : ℝ))) - Real.log (Real.log (Real.log (m : ℝ))) =
        Real.log (Real.log (Real.log (n : ℝ)) / Real.log (Real.log (m : ℝ))) :=
      (Real.log_div hlln_pos.ne' hllm_pos.ne').symm
    rw [hstep]
    have hdiv_pos : 0 < Real.log (Real.log (n : ℝ)) / Real.log (Real.log (m : ℝ)) :=
      div_pos hlln_pos hllm_pos
    calc Real.log (Real.log (Real.log (n : ℝ)) / Real.log (Real.log (m : ℝ)))
        ≤ Real.log (Real.log (n : ℝ)) / Real.log (Real.log (m : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos hdiv_pos
      _ ≤ (Real.log (Real.log (m : ℝ)) + 1) / Real.log (Real.log (m : ℝ)) - 1 := by
          linarith [div_le_div_of_nonneg_right hlln_le hllm_pos.le]
      _ = 1 / Real.log (Real.log (m : ℝ)) := by
          field_simp [hllm_pos.ne']; ring

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_L_M_sub_L :
    Tendsto (fun n : ℕ => L (M n : ℝ) - L (n : ℝ)) atTop (nhds 0) := by
  have hev_M : ∀ᶠ n : ℕ in atTop, 1024 ≤ M n :=
    tendsto_M_atTop.eventually (eventually_ge_atTop 1024)
  have hev_a4 : ∀ᶠ n : ℕ in atTop, a 4 ≤ n := eventually_ge_atTop (a 4)
  have hbound : ∀ᶠ n : ℕ in atTop,
      -(1 / Real.log (Real.log (M n : ℝ))) ≤ L (M n : ℝ) - L (n : ℝ) ∧
      L (M n : ℝ) - L (n : ℝ) ≤ 0 := by
    filter_upwards [hev_M, hev_a4] with n hM ha4
    have ⟨h1, h2⟩ := h_bounds_large hM
    have hM4 : 4 ≤ M n := by omega
    have hlo : (M n : ℝ) ≤ (n : ℝ) := by
      have haM_le : (a (M n) : ℝ) ≤ (n : ℝ) := by exact_mod_cast a_M_le ha4
      have hgt : h (M n : ℝ) - 1 < (a (M n) : ℝ) := by
        unfold a; linarith [Nat.lt_floor_add_one (h (M n : ℝ))]
      linarith
    have hhi : (n : ℝ) ≤ (M n : ℝ) ^ 2 := by
      have hn_lt : (n : ℝ) ≤ (a (M n + 1) : ℝ) := by exact_mod_cast (lt_a_M_succ ha4).le
      have hfl : (a (M n + 1) : ℝ) ≤ h ((M n + 1 : ℕ) : ℝ) := by
        unfold a
        exact Nat.floor_le (h_pos_of_ge_four (by exact_mod_cast (show 4 ≤ M n + 1 by omega))).le
      have hcast : ((M n + 1 : ℕ) : ℝ) = (M n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hfl
      linarith
    have ⟨hs1, hs2⟩ := L_diff_sandwich hM hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hzero : Tendsto (fun n : ℕ => -(1 / Real.log (Real.log (M n : ℝ)))) atTop (nhds 0) := by
    have hpos : Tendsto (fun n : ℕ => (Real.log (Real.log (M n : ℝ)))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_log_log_nat_atTop.comp tendsto_M_atTop)
    simpa [one_div] using hpos.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-! ### Part 1: Full convergence of `partialSum n - L n` -/

private lemma part1 :
    ∃ γ : ℝ, Tendsto (fun n : ℕ => partialSum n - L (n : ℝ)) atTop (nhds γ) := by
  set c₁ : ℝ := ∑' i, d₁ i
  set c₂ : ℝ := ∑' i, d₂ i
  refine ⟨c₁ + c₂ - L 4, ?_⟩
  have hMsub : Tendsto (fun n : ℕ => M n - 3) atTop atTop :=
    (tendsto_sub_atTop_nat 3).comp tendsto_M_atTop
  have ht1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (M n - 3), d₁ i) atTop (nhds c₁) :=
    summable_d₁.hasSum.tendsto_sum_nat.comp hMsub
  have ht2 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (M n - 3), d₂ i) atTop (nhds c₂) :=
    summable_d₂.hasSum.tendsto_sum_nat.comp hMsub
  have ht3 : Tendsto (fun n : ℕ => L ((M n : ℝ) + 1) - L (M n : ℝ)) atTop (nhds 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        0 ≤ L ((M n : ℝ) + 1) - L (M n : ℝ) ∧
        L ((M n : ℝ) + 1) - L (M n : ℝ) ≤ 3 / (M n : ℝ) := by
      filter_upwards [eventually_ge_atTop (a 4)] with n ha4
      have hM4 : (4 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast M_ge_four ha4
      have ⟨hb1, hb2⟩ := L_diff_bounds hM4
      have hh_pos : 0 < h (M n : ℝ) := h_pos_of_ge_four hM4
      have h3 : 1 / h (M n : ℝ) ≤ 3 / (M n : ℝ) := by
        have := h_ge_div_three hM4
        calc 1 / h (M n : ℝ) ≤ 1 / ((M n : ℝ) / 3) :=
              one_div_le_one_div_of_le (by linarith) this
          _ = 3 / (M n : ℝ) := by field_simp
      exact ⟨le_trans (by positivity [h_pos_of_ge_four (show (4 : ℝ) ≤ (M n : ℝ) + 1 by linarith)]) hb1,
             le_trans hb2 h3⟩
    have hzero : Tendsto (fun n : ℕ => 3 / (M n : ℝ)) atTop (nhds 0) := by
      have hMreal : Tendsto (fun n : ℕ => (M n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp tendsto_M_atTop
      have := (tendsto_inv_atTop_zero.comp hMreal).const_mul 3
      simpa [div_eq_mul_inv] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  have ht_sum : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (M n - 3), d₁ i) +
      (∑ i ∈ Finset.range (M n - 3), d₂ i) - L 4 +
      (L ((M n : ℝ) + 1) - L (M n : ℝ)) +
      (L (M n : ℝ) - L (n : ℝ))) atTop (nhds (c₁ + c₂ - L 4)) := by
    have := (((ht1.add ht2).sub (tendsto_const_nhds (x := L 4))).add ht3).add tendsto_L_M_sub_L
    simpa using this
  refine ht_sum.congr' ?_
  filter_upwards [eventually_ge_atTop (a 4)] with n ha4
  have hM4 : 4 ≤ M n := M_ge_four ha4
  rw [partialSum_eq_sum_M ha4, sum_Icc_four_eq_range]
  have htele : ∑ i ∈ Finset.range (M n - 3), (L ((i : ℝ) + 5) - L ((i : ℝ) + 4)) =
      L ((M n : ℝ) + 1) - L 4 := by
    have h := Finset.sum_range_sub (fun k : ℕ => L ((k : ℝ) + 4)) (M n - 3)
    have hcast : ((M n - 3 : ℕ) : ℝ) + 4 = (M n : ℝ) + 1 := by
      have : (M n - 3 : ℕ) + 4 = M n + 1 := by omega
      exact_mod_cast this
    rw [hcast] at h
    norm_num at h
    rw [← h, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> congr 1 <;> ring
  have hsum1 : ∑ i ∈ Finset.range (M n - 3), d₁ i =
      (∑ i ∈ Finset.range (M n - 3), 1 / (a (i + 4) : ℝ)) -
      ∑ i ∈ Finset.range (M n - 3), 1 / h ((i : ℝ) + 4) := by
    simp only [d₁, Finset.sum_sub_distrib]
  have hsum2 : ∑ i ∈ Finset.range (M n - 3), d₂ i =
      (∑ i ∈ Finset.range (M n - 3), 1 / h ((i : ℝ) + 4)) -
      (L ((M n : ℝ) + 1) - L 4) := by
    simp only [d₂, Finset.sum_sub_distrib, htele]
  rw [hsum1, hsum2]
  ring

/-! ### Part 2: Elementary Euler-product lower bound for `primeSum n` -/

private lemma log_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 n, 1 / (m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : Real.log ((n + 1 : ℕ) + 1 : ℝ) - Real.log ((n : ℝ) + 1) ≤
        1 / ((n + 1 : ℕ) : ℝ) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← Real.log_div hn2.ne' hn1.ne']
      calc Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1))
          ≤ (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
        _ = 1 / ((n + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    linarith

private lemma geom_sum_le_inv_one_sub {p n : ℕ} (hp : 2 ≤ p) :
    ∑ e ∈ Finset.range (n + 1), (1 / (p : ℝ)) ^ e ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hr_nonneg : 0 ≤ 1 / (p : ℝ) := by positivity
  have hr_lt : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one hp_pos]; exact_mod_cast (show 1 < p by omega)
  rw [geom_sum_eq hr_lt.ne]
  have hden_pos : 0 < 1 - 1 / (p : ℝ) := by linarith
  have heq : ((1 / (p : ℝ)) ^ (n + 1) - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ (n + 1)) / (1 - 1 / (p : ℝ)) := by
    rw [show 1 / (p : ℝ) - 1 = -(1 - 1 / (p : ℝ)) by ring,
        show (1 / (p : ℝ)) ^ (n + 1) - 1 = -(1 - (1 / (p : ℝ)) ^ (n + 1)) by ring,
        neg_div_neg_eq]
  rw [heq, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg (n + 1)]) hden_pos.le

open Classical in
private lemma euler_product_bound (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ S), 1 / (m : ℝ) ≤
    ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Finset.prod_empty]
    have hsub : (Finset.Icc 1 n).filter (fun m => ∀ p, p.Prime → p ∣ m → False) ⊆ {1} := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
      by_contra hne
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
      exact hm.2 p hp hpm
    calc ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ∀ p, p.Prime → p ∣ m → False), 1 / (m : ℝ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), 1 / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert q S hqS ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqS]
    set T := (Finset.Icc 1 n).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ S)
    set U := (Finset.Icc 1 n).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ insert q S)
    have hsub_prod : U ⊆ (Finset.range (n + 1) ×ˢ T).image (fun p : ℕ × ℕ => q ^ p.1 * p.2) := by
      intro m hm
      simp only [U, Finset.mem_filter, Finset.mem_Icc] at hm
      set e := m.factorization q
      set r := m / q ^ e
      have hqdvd : q ^ e ∣ m := Nat.ordProj_dvd m q
      have hm_eq : q ^ e * r = m := Nat.mul_div_cancel' hqdvd
      have hm_ne : m ≠ 0 := by omega
      have he_le : e ≤ n := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq_prime.two_le e
        have h3 : q ^ e ≤ m := Nat.le_of_dvd (by omega) hqdvd
        omega
      have hr_pos : 1 ≤ r :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
      have hr_le : r ≤ n := by
        have h1 : r ≤ q ^ e * r := Nat.le_mul_of_pos_left r (Nat.pow_pos hq_prime.pos)
        omega
      have hr_mem : r ∈ T := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, fun p hp hpr => ?_⟩
        have hpm : p ∣ m := by rw [← hm_eq]; exact dvd_mul_of_dvd_right hpr _
        have hpin := hm.2 p hp hpm
        rcases Finset.mem_insert.mp hpin with hpq | hpS
        · exfalso
          subst hpq
          have : p ^ (e + 1) ∣ m := by
            rw [← hm_eq, pow_succ]
            exact mul_dvd_mul_left (p ^ e) hpr
          have hle_e := (hp.pow_dvd_iff_le_factorization hm_ne).mp this
          omega
        · exact hpS
      exact Finset.mem_image.mpr ⟨(e, r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hr_mem⟩, hm_eq⟩
    calc ∑ m ∈ U, 1 / (m : ℝ)
        ≤ ∑ m ∈ (Finset.range (n + 1) ×ˢ T).image (fun p : ℕ × ℕ => q ^ p.1 * p.2), 1 / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_prod (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ Finset.range (n + 1) ×ˢ T, 1 / ((q ^ p.1 * p.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun m : ℕ => 1 / (m : ℝ)) (fun _ _ => by positivity)
      _ = (∑ e ∈ Finset.range (n + 1), (1 / (q : ℝ)) ^ e) * (∑ r ∈ T, 1 / (r : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Nat.cast_mul, Nat.cast_pow, one_div, mul_inv_rev, inv_pow, mul_comm]
      _ ≤ (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ :=
          mul_le_mul (geom_sum_le_inv_one_sub hq_prime.two_le) (ih hS')
            (Finset.sum_nonneg fun _ _ => by positivity)
            (by
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
              have : 1 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; exact_mod_cast hq_prime.one_lt
              exact inv_nonneg.mpr (by linarith))

private lemma neg_log_one_sub_le {p : ℕ} (hp : 2 ≤ p) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1u_pos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  rw [← Real.log_inv]
  calc Real.log (1 - 1 / (p : ℝ))⁻¹
      ≤ (1 - 1 / (p : ℝ))⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    _ = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hpm1, h1u_pos.ne']; ring

private lemma sum_inv_mul_pred_le_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  by_cases hn : 2 ≤ n
  · have hbij : ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * ((k : ℝ) - 1)) =
        ∑ i ∈ Finset.range (n - 1), (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
      apply Finset.sum_bij (fun k _ => k - 2)
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : (k - 2 : ℕ) + 1 = k - 1 := by omega
        have hk2 : (k - 2 : ℕ) + 2 = k := by omega
        have h1 : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
          have : (k - 2 : ℕ) + 1 + 1 = k := by omega
          have h' : ((k - 2 : ℕ) : ℝ) + 1 + 1 = (k : ℝ) := by exact_mod_cast this
          linarith
        have h2 : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast hk2
        rw [h1, h2]
        have hp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hpm1 : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          linarith
        field_simp [hp.ne', hpm1.ne']; ring
    rw [hbij]
    have htele := Finset.sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1)) (n - 1)
    have heq : ∑ i ∈ Finset.range (n - 1), (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
        1 / ((0 : ℕ) + 1 : ℝ) - 1 / (((n - 1 : ℕ) : ℝ) + 1) := by
      convert htele using 2 with i
      push_cast; ring
    rw [heq]
    have : 0 ≤ 1 / (((n - 1 : ℕ) : ℝ) + 1) := by positivity
    norm_num
    linarith
  · rw [Finset.Icc_eq_empty (by omega)]; simp

private lemma log_log_sub_one_le_primeSum {n : ℕ} (hn : 3 ≤ n) :
    Real.log (Real.log (n : ℝ)) - 1 ≤ primeSum n := by
  set P := (Finset.Icc 1 n).filter Nat.Prime
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_trans zero_lt_one (log_gt_one_of_ge_three (by exact_mod_cast hn))
  have hharm : Real.log (n : ℝ) ≤ ∑ m ∈ Finset.Icc 1 n, 1 / (m : ℝ) :=
    le_trans (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by linarith))
      (log_le_harmonic n)
  have heuler : ∑ m ∈ Finset.Icc 1 n, 1 / (m : ℝ) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
    classical
    have h := euler_product_bound n P (fun p hp => (Finset.mem_filter.mp hp).2)
    have hfilt : (Finset.Icc 1 n).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ P) =
        Finset.Icc 1 n := by
      apply Finset.filter_true_of_mem
      intro m hm p hp hpm
      have hmI := Finset.mem_Icc.mp hm
      have hple : p ≤ n := le_trans (Nat.le_of_dvd (by omega) hpm) hmI.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hple⟩, hp⟩
    rw [hfilt] at h
    exact h
  have hlog_prod : Real.log (Real.log (n : ℝ)) ≤ ∑ p ∈ P, -Real.log (1 - 1 / (p : ℝ)) := by
    calc Real.log (Real.log (n : ℝ))
        ≤ Real.log (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) :=
          Real.log_le_log hlog_pos (le_trans hharm heuler)
      _ = ∑ p ∈ P, Real.log (1 - 1 / (p : ℝ))⁻¹ := by
          refine Real.log_prod fun p hp => ?_
          have hpP := (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
          have : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hpP.one_lt
          exact inv_ne_zero (by linarith)
      _ = ∑ p ∈ P, -Real.log (1 - 1 / (p : ℝ)) := by
          simp only [Real.log_inv]
  have hsum_bd : ∑ p ∈ P, -Real.log (1 - 1 / (p : ℝ)) ≤
      primeSum n + ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    calc ∑ p ∈ P, -Real.log (1 - 1 / (p : ℝ))
        ≤ ∑ p ∈ P, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum fun p hp => neg_log_one_sub_le (Finset.mem_filter.mp hp).2.two_le
      _ = primeSum n + ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib]; rfl
  have hsub_Icc : P ⊆ Finset.Icc 2 n := fun p hp => by
    have ⟨hI, hpP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hpP.two_le, (Finset.mem_Icc.mp hI).2⟩
  have htail : ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    calc ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun k hk _ => by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
            positivity
      _ ≤ 1 := sum_inv_mul_pred_le_one n
  linarith

private lemma main_proof :
    (∃ γ : ℝ, Tendsto (fun n : ℕ => partialSum n - Real.log (Real.log (Real.log n))) atTop (nhds γ)) ∧
    Tendsto (fun n : ℕ => partialSum n / primeSum n) atTop (nhds 0) := by
  have hp1 : ∃ γ : ℝ, Tendsto (fun n : ℕ => partialSum n - L (n : ℝ)) atTop (nhds γ) := part1
  refine ⟨hp1, ?_⟩
  obtain ⟨γ, hγ⟩ := hp1
  have hev_diff : ∀ᶠ n : ℕ in atTop, partialSum n - L (n : ℝ) ≤ |γ| + 1 := by
    have h1 := (tendsto_order.mp hγ).2 (γ + 1) (by linarith)
    filter_upwards [h1] with n hn
    linarith [le_abs_self γ]
  have hev_u : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop 2)
  have hev_n : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  set C : ℝ := |γ| + 1
  have hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ partialSum n / primeSum n ∧
      partialSum n / primeSum n ≤
        4 / Real.sqrt (Real.log (Real.log (n : ℝ))) +
        2 * C / Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hev_diff, hev_u, hev_n] with n hdiff hu hn
    set u : ℝ := Real.log (Real.log (n : ℝ))
    have hps_nn : 0 ≤ partialSum n := Finset.sum_nonneg fun _ _ => by positivity
    have hprime_ge : u / 2 ≤ primeSum n := by
      have := log_log_sub_one_le_primeSum hn
      linarith
    have hprime_pos : 0 < primeSum n := by linarith
    constructor
    · exact div_nonneg hps_nn hprime_pos.le
    · have hlogu : Real.log u ≤ 2 * Real.sqrt u := by
        have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
        have hsq : Real.log u = 2 * Real.log (Real.sqrt u) := by
          calc Real.log u = Real.log (Real.sqrt u ^ 2) := by rw [Real.sq_sqrt (by linarith)]
            _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow]; norm_num
        rw [hsq]
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      have hps_le : partialSum n ≤ 2 * Real.sqrt u + C := by
        have : L (n : ℝ) = Real.log u := rfl
        linarith
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
      have hu_pos : 0 < u := by linarith
      calc partialSum n / primeSum n
          ≤ (2 * Real.sqrt u + C) / (u / 2) := by
            refine div_le_div₀ (by positivity) hps_le (by linarith) hprime_ge
        _ = 4 / Real.sqrt u + 2 * C / u := by
            have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
            field_simp [hsqrt_pos.ne', hu_pos.ne']
            nlinarith
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (max b 0 ^ 2))] with n hn
      exact le_trans (le_max_left b 0) (by
        have := Real.sqrt_le_sqrt hn
        rwa [Real.sqrt_sq (le_max_right b 0)] at this)
  have hzero : Tendsto (fun n : ℕ =>
      4 / Real.sqrt (Real.log (Real.log (n : ℝ))) +
      2 * C / Real.log (Real.log (n : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 / Real.sqrt (Real.log (Real.log (n : ℝ)))) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul 4
    have h2 : Tendsto (fun n : ℕ => 2 * C / Real.log (Real.log (n : ℝ))) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_log_log_nat_atTop).const_mul (2 * C)
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

end OMA.P_mo_198419_c2

theorem OMA.solution : type_of% @OMA.S_mo_198419_c2.main :=
  OMA.P_mo_198419_c2.main_proof
