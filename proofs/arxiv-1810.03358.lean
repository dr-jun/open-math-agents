import OMAStatements.S_arxiv_1810_03358
import Mathlib

/-!
# Proof of `arxiv-1810.03358`: OPLS macromolecular energy coercivity, collision barrier, and smooth descent convergence

Proves all three parts of `OMA.S_arxiv_1810_03358.main`:
1. Pairwise nonbonded OPLS (12-6 Lennard–Jones + Coulomb) global lower bound and strict sublevel
   collision barrier (`δ ≤ r`).
2. Global lower bound and uniform strict interatomic clearance (`∀ i ≠ j, δ ≤ ‖x_i - x_j‖`) on
   every sublevel set for an arbitrary `N`-atom OPLS protein structure.
3. Monotone descent inequality and `O(1/k)` stationary-point convergence of fixed-step gradient
   descent on any `L`-smooth energy landscape bounded below on `ℝ^m`.
-/

namespace OMA.P_arxiv_1810_03358

open Set
open scoped BigOperators RealInnerProductSpace
open OMA.S_arxiv_1810_03358

noncomputable section

/-! ### 1. Pairwise Nonbonded OPLS Energy Bounds & Collision Barrier -/

private lemma pair_energy_core_bound {ε σ α r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    let β : ℝ := |α| / σ
    let K : ℝ := max 1 (β / ε)
    ε * (σ / r) ^ 12 - 2 * ε - β * K ≤ nonbondedPairEnergy ε σ α r := by
  intro β K
  set u : ℝ := σ / r
  have hu : 0 < u := div_pos hσ hr
  have hβ : 0 ≤ β := div_nonneg (abs_nonneg α) (le_of_lt hσ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge : β / ε ≤ K := le_max_right _ _
  have hβ_le : β ≤ ε * K := by linarith [(div_le_iff₀ hε).mp hK_ge]
  have h1 : -2 * ε ≤ 2 * ε * u ^ 12 - 4 * ε * u ^ 6 := by
    have hsq : 0 ≤ (u ^ 6 - 1) ^ 2 := sq_nonneg _
    have hmul : 0 ≤ 2 * ε * (u ^ 6 - 1) ^ 2 := mul_nonneg (by linarith) hsq
    have hexp : 2 * ε * (u ^ 6 - 1) ^ 2 = 2 * ε * u ^ 12 - 4 * ε * u ^ 6 + 2 * ε := by ring
    linarith
  have h2 : -(β * K) ≤ ε * u ^ 12 + (α / σ) * u := by
    have hα : -(β * u) ≤ (α / σ) * u := by
      have hneg : -|α| ≤ α := neg_abs_le α
      have hdiv : -β ≤ α / σ := by
        dsimp only [β]
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hneg (le_of_lt hσ)
      have := mul_le_mul_of_nonneg_right hdiv (le_of_lt hu)
      linarith
    by_cases huK : u ≤ K
    · have hbu : β * u ≤ β * K := mul_le_mul_of_nonneg_left huK hβ
      have hu12 : 0 ≤ ε * u ^ 12 := by positivity
      linarith
    · push Not at huK
      have hu1 : 1 ≤ u := le_trans hK1 (le_of_lt huK)
      have hK_le_pow : K ≤ u ^ 11 := by
        have h11 : u ^ 1 ≤ u ^ 11 := pow_le_pow_right₀ hu1 (by norm_num)
        simp only [pow_one] at h11
        linarith
      have hdom : β * u ≤ ε * u ^ 12 := by
        have hstep1 : β * u ≤ (ε * K) * u := mul_le_mul_of_nonneg_right hβ_le (le_of_lt hu)
        have hstep2 : (ε * K) * u ≤ (ε * u ^ 11) * u := by
          have := mul_le_mul_of_nonneg_left hK_le_pow (le_of_lt hε)
          exact mul_le_mul_of_nonneg_right this (le_of_lt hu)
        have hpow : (ε * u ^ 11) * u = ε * u ^ 12 := by ring
        linarith
      have hβK0 : 0 ≤ β * K := mul_nonneg hβ (by linarith)
      linarith
  have hrew : nonbondedPairEnergy ε σ α r =
      ε * u ^ 12 + (2 * ε * u ^ 12 - 4 * ε * u ^ 6) + (ε * u ^ 12 + (α / σ) * u) := by
    unfold nonbondedPairEnergy
    dsimp only [u]
    have hσne : σ ≠ 0 := ne_of_gt hσ
    field_simp [hσne]
    ring
  rw [hrew]
  linarith

private theorem pairwise_nonbonded_bounds (ε σ α : ℝ) (hε : 0 < ε) (hσ : 0 < σ) :
    (∃ M : ℝ, ∀ r : ℝ, 0 < r → M ≤ nonbondedPairEnergy ε σ α r) ∧
    (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → nonbondedPairEnergy ε σ α r ≤ E_cap → δ ≤ r) := by
  set β : ℝ := |α| / σ
  set K : ℝ := max 1 (β / ε)
  refine ⟨⟨-(2 * ε + β * K), fun r hr => ?_⟩, fun E_cap => ?_⟩
  · have hcore := pair_energy_core_bound (α := α) hε hσ hr
    have hu12 : 0 ≤ ε * (σ / r) ^ 12 := by positivity
    linarith
  · set R : ℝ := max 1 ((E_cap + 2 * ε + β * K) / ε)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    refine ⟨σ / R, div_pos hσ hR_pos, fun r hr hle => ?_⟩
    by_contra hlt
    push Not at hlt
    have hcore := pair_energy_core_bound (α := α) hε hσ hr
    set u : ℝ := σ / r
    have hu_gt : R < u := by
      dsimp only [u]
      rw [lt_div_iff₀ hr]
      have hmul := (lt_div_iff₀ hR_pos).mp hlt
      linarith
    have hu1 : 1 ≤ u := le_trans hR1 (le_of_lt hu_gt)
    have hu_le_pow : u ≤ u ^ 12 := by
      have := pow_le_pow_right₀ hu1 (show 1 ≤ 12 by norm_num)
      simpa using this
    have hR_ge : (E_cap + 2 * ε + β * K) / ε ≤ R := le_max_right _ _
    have hu12_gt : (E_cap + 2 * ε + β * K) / ε < u ^ 12 := lt_of_le_of_lt hR_ge (lt_of_lt_of_le hu_gt hu_le_pow)
    have hmul := (div_lt_iff₀ hε).mp hu12_gt
    linarith

/-! ### 2. Arbitrary `N`-Atom OPLS Protein Sublevel Confinement -/

private lemma stretchEnergy_nonneg {N : ℕ} (bonds : List (BondTerm N))
    (hK : ∀ b ∈ bonds, 0 ≤ b.K) (x : Conformation N) :
    0 ≤ stretchEnergy bonds x := by
  unfold stretchEnergy
  apply List.sum_nonneg
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨b, hb, rfl⟩ := hv
  exact mul_nonneg (hK b hb) (sq_nonneg _)

private theorem protein_opls_confinement
    (N : ℕ) (bonds : List (BondTerm N)) (ε σ q : Fin N → ℝ) (C_cul : ℝ)
    (auxEnergy : Conformation N → ℝ) (M_aux : ℝ)
    (hK : ∀ b ∈ bonds, 0 ≤ b.K)
    (hε : ∀ i, 0 < ε i)
    (hσ : ∀ i, 0 < σ i)
    (haux : ∀ x, M_aux ≤ auxEnergy x) :
    (∃ E_min : ℝ, ∀ x : Conformation N, IsCollisionFree x →
      E_min ≤ oplsEnergy bonds ε σ q C_cul auxEnergy x) ∧
    (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : Conformation N, IsCollisionFree x →
        oplsEnergy bonds ε σ q C_cul auxEnergy x ≤ E_cap →
        ∀ i j : Fin N, i ≠ j → δ ≤ ‖x i - x j‖) := by
  have hpair : ∀ i j : Fin N,
      (∃ M : ℝ, ∀ r : ℝ, 0 < r →
        M ≤ nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j)) (C_cul * q i * q j) r) ∧
      (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ r : ℝ, 0 < r →
          nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j)) (C_cul * q i * q j) r ≤ E_cap →
          δ ≤ r) :=
    fun i j => pairwise_nonbonded_bounds
      (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j)) (C_cul * q i * q j)
      (Real.sqrt_pos.mpr (mul_pos (hε i) (hε j)))
      (Real.sqrt_pos.mpr (mul_pos (hσ i) (hσ j)))
  let Mij : Fin N → Fin N → ℝ := fun i j => (hpair i j).1.choose
  have hMij : ∀ (i j : Fin N) (r : ℝ), 0 < r →
      Mij i j ≤ nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j))
        (C_cul * q i * q j) r :=
    fun i j => (hpair i j).1.choose_spec
  set M_nb : ℝ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Mij i j
  have hnb_ge : ∀ x : Conformation N, IsCollisionFree x → M_nb ≤ nonbondedEnergy ε σ q C_cul x := by
    intro x hx
    unfold nonbondedEnergy
    dsimp only [M_nb]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    exact hMij i j ‖x i - x j‖ (hx i j hij)
  constructor
  · refine ⟨M_nb + M_aux, fun x hx => ?_⟩
    unfold oplsEnergy
    linarith [stretchEnergy_nonneg bonds hK x, hnb_ge x hx, haux x]
  · intro E_cap
    let δij : Fin N → Fin N → ℝ := fun i j =>
      ((hpair i j).2 (E_cap - M_aux - M_nb + Mij i j)).choose
    have hδij_pos : ∀ i j : Fin N, 0 < δij i j :=
      fun i j => ((hpair i j).2 (E_cap - M_aux - M_nb + Mij i j)).choose_spec.1
    have hδij_spec : ∀ (i j : Fin N) (r : ℝ), 0 < r →
        nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j))
          (C_cul * q i * q j) r ≤ E_cap - M_aux - M_nb + Mij i j →
        δij i j ≤ r :=
      fun i j => ((hpair i j).2 (E_cap - M_aux - M_nb + Mij i j)).choose_spec.2
    let pairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    by_cases hne : pairs.Nonempty
    · set δ : ℝ := pairs.inf' hne (fun p => δij p.1 p.2)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro p _
        exact hδij_pos p.1 p.2
      refine ⟨δ, hδ_pos, fun x hx hE i j hij => ?_⟩
      have hordered : ∀ a b : Fin N, a < b → δ ≤ ‖x a - x b‖ := by
        intro a b hab
        have hmem_p : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        have hδ_le : δ ≤ δij a b := Finset.inf'_le (fun p : Fin N × Fin N => δij p.1 p.2) hmem_p
        have hpair_le :
            nonbondedPairEnergy (Real.sqrt (ε a * ε b)) (Real.sqrt (σ a * σ b))
              (C_cul * q a * q b) ‖x a - x b‖ - Mij a b ≤
            nonbondedEnergy ε σ q C_cul x - M_nb := by
          unfold nonbondedEnergy
          dsimp only [M_nb]
          rw [← Finset.sum_sub_distrib]
          have hinner_nn : ∀ i : Fin N,
              0 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
                nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j))
                  (C_cul * q i * q j) ‖x i - x j‖) -
                (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Mij i j) := by
            intro i
            rw [sub_nonneg]
            refine Finset.sum_le_sum fun j hj => ?_
            exact hMij i j ‖x i - x j‖ (hx i j (ne_of_lt (Finset.mem_filter.mp hj).2))
          have houter := Finset.single_le_sum (fun i _ => hinner_nn i) (Finset.mem_univ a)
          have hinner_sub :
              nonbondedPairEnergy (Real.sqrt (ε a * ε b)) (Real.sqrt (σ a * σ b))
                (C_cul * q a * q b) ‖x a - x b‖ - Mij a b ≤
              (∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j),
                nonbondedPairEnergy (Real.sqrt (ε a * ε j)) (Real.sqrt (σ a * σ j))
                  (C_cul * q a * q j) ‖x a - x j‖) -
              (∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j), Mij a j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.single_le_sum (f := fun j =>
              nonbondedPairEnergy (Real.sqrt (ε a * ε j)) (Real.sqrt (σ a * σ j))
                (C_cul * q a * q j) ‖x a - x j‖ - Mij a j) ?_
              (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
            intro j hj
            rw [sub_nonneg]
            exact hMij a j ‖x a - x j‖ (hx a j (ne_of_lt (Finset.mem_filter.mp hj).2))
          linarith
        unfold oplsEnergy at hE
        have hU_le : nonbondedPairEnergy (Real.sqrt (ε a * ε b)) (Real.sqrt (σ a * σ b))
            (C_cul * q a * q b) ‖x a - x b‖ ≤ E_cap - M_aux - M_nb + Mij a b := by
          linarith [stretchEnergy_nonneg bonds hK x, haux x]
        exact le_trans hδ_le (hδij_spec a b ‖x a - x b‖ (hx a b (ne_of_lt hab)) hU_le)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hordered i j hlt
      · rw [norm_sub_rev]
        exact hordered j i hgt
    · refine ⟨1, zero_lt_one, fun _ _ _ i j hij => ?_⟩
      exfalso
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      · exact hne ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩

/-! ### 3. Smooth Descent Lemma and `O(1/k)` Gradient-Descent Convergence -/

private lemma inner_gradRn_eq_fderiv {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    ⟪gradRn E x, v⟫ = fderiv ℝ E x v := by
  unfold gradRn
  exact InnerProductSpace.toDual_symm_apply

private lemma descent_lemma {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ)
    (hE : Differentiable ℝ E)
    (hLip : ∀ x y, ‖gradRn E x - gradRn E y‖ ≤ L * ‖x - y‖)
    (x v : EuclideanSpace ℝ (Fin m)) :
    E (x + v) ≤ E x + ⟪gradRn E x, v⟫ + (L / 2) * ‖v‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t => E (x + t • v)
  let φ' : ℝ → ℝ := fun t => ⟪gradRn E (x + t • v), v⟫
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
        (hasDerivAt_id t).smul_const v
      simpa using h1.const_add x
    have hcomp := (hE (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline
    change HasDerivAt φ (fderiv ℝ E (x + t • v) v) t at hcomp
    exact hcomp.congr_deriv (inner_gradRn_eq_fderiv E (x + t • v) v).symm
  have hgrad_cont : Continuous (gradRn E) := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / (|L| + 1), by positivity, fun b hb => ?_⟩
    rw [dist_eq_norm] at hb ⊢
    have h1 := hLip b a
    have h2 : L * ‖b - a‖ ≤ |L| * ‖b - a‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
    have h3 : |L| * ‖b - a‖ < (|L| + 1) * (ε / (|L| + 1)) := by
      have hlt : ‖b - a‖ < ε / (|L| + 1) := hb
      have hnn : 0 ≤ |L| := abs_nonneg L
      nlinarith [norm_nonneg (b - a)]
    have h4 : (|L| + 1) * (ε / (|L| + 1)) = ε := by
      have hne : |L| + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hφ'_cont : Continuous φ' := by
    have hpath : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hgrad_cont.comp hpath).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hφ'_cont.intervalIntegrable 0 1)
  have hφ1 : φ 1 = E (x + v) := by simp [φ]
  have hφ0 : φ 0 = E x := by simp [φ]
  have hle_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      φ' t ≤ ⟪gradRn E x, v⟫ + L * ‖v‖ ^ 2 * t := by
    intro t ht
    have hsub : φ' t - ⟪gradRn E x, v⟫ = ⟪gradRn E (x + t • v) - gradRn E x, v⟫ := by
      dsimp only [φ']
      rw [inner_sub_left]
    have hcs : ⟪gradRn E (x + t • v) - gradRn E x, v⟫ ≤
        ‖gradRn E (x + t • v) - gradRn E x‖ * ‖v‖ := real_inner_le_norm _ _
    have hlip_t : ‖gradRn E (x + t • v) - gradRn E x‖ ≤ L * ‖(x + t • v) - x‖ := hLip _ _
    have hnorm_t : ‖(x + t • v) - x‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [hnorm_t] at hlip_t
    have hmul : ‖gradRn E (x + t • v) - gradRn E x‖ * ‖v‖ ≤ (L * (t * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right hlip_t (norm_nonneg v)
    linarith
  have hint_le : (∫ t in (0 : ℝ)..1, φ' t) ≤
      ∫ t in (0 : ℝ)..1, (⟪gradRn E x, v⟫ + L * ‖v‖ ^ 2 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hφ'_cont.intervalIntegrable 0 1)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    exact hle_pt
  have hrhs : (∫ t in (0 : ℝ)..1, (⟪gradRn E x, v⟫ + L * ‖v‖ ^ 2 * t)) =
      ⟪gradRn E x, v⟫ + (L / 2) * ‖v‖ ^ 2 := by
    have hadd := intervalIntegral.integral_add
      (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      (f := fun _ : ℝ => ⟪gradRn E x, v⟫) (g := fun t : ℝ => L * ‖v‖ ^ 2 * t)
      (continuous_const.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  linarith

private theorem gradient_descent_convergence
    (m : ℕ) (E : EuclideanSpace ℝ (Fin m) → ℝ) (L E_inf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (hL : 0 < L)
    (hE : Differentiable ℝ E)
    (hLip : ∀ x y, ‖gradRn E x - gradRn E y‖ ≤ L * ‖x - y‖)
    (hInf : ∀ x, E_inf ≤ E x) :
    (∀ t : ℕ,
      E (gdStep E L (t + 1) x₀) ≤ E (gdStep E L t x₀) - (1 / (2 * L)) * ‖gradRn E (gdStep E L t x₀)‖ ^ 2) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃ t < k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤ 2 * L * (E x₀ - E_inf) / (k : ℝ)) := by
  have hstep : ∀ t : ℕ,
      E (gdStep E L (t + 1) x₀) ≤
        E (gdStep E L t x₀) - (1 / (2 * L)) * ‖gradRn E (gdStep E L t x₀)‖ ^ 2 := by
    intro t
    set xt := gdStep E L t x₀
    set g := gradRn E xt
    have hnext : gdStep E L (t + 1) x₀ = xt + (-(L⁻¹) • g) := by
      simp [gdStep, xt, g, sub_eq_add_neg, neg_smul]
    rw [hnext]
    have hdesc := descent_lemma E L hE hLip xt (-(L⁻¹) • g)
    have hinner : ⟪g, -(L⁻¹) • g⟫ = -(L⁻¹) * ‖g‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖-(L⁻¹) • g‖ ^ 2 = (L⁻¹) ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hL), mul_pow]
    rw [hinner, hnorm] at hdesc
    have halg : -(L⁻¹) * ‖g‖ ^ 2 + L / 2 * ((L⁻¹) ^ 2 * ‖g‖ ^ 2) =
        -(1 / (2 * L)) * ‖g‖ ^ 2 := by
      have hLne : L ≠ 0 := ne_of_gt hL
      field_simp [hLne]
      ring
    linarith
  have hsum_all : ∀ n : ℕ,
      (1 / (2 * L)) * ∑ t ∈ Finset.range n, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤
        E x₀ - E (gdStep E L n x₀) := by
    intro n
    induction n with
    | zero => simp [gdStep]
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hs := hstep m
        linarith
  refine ⟨hstep, fun k hk => ?_⟩
  have hsum := hsum_all k
  have hsum_bound : ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤
      2 * L * (E x₀ - E_inf) := by
    have h1 : (1 / (2 * L)) * ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤
        E x₀ - E_inf := le_trans hsum (by linarith [hInf (gdStep E L k x₀)])
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by linarith)
    have hcancel : 2 * L * (1 / (2 * L) * ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2) =
        ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 := by
      have hne : 2 * L ≠ 0 := by linarith
      field_simp [hne]
    linarith
  by_contra hall
  push Not at hall
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hne_range : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hstrict :
      (∑ _t ∈ Finset.range k, (2 * L * (E x₀ - E_inf) / (k : ℝ))) <
      ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne_range (fun t ht => hall t (Finset.mem_range.mp ht))
  have hconst :
      (∑ _t ∈ Finset.range k, (2 * L * (E x₀ - E_inf) / (k : ℝ))) = 2 * L * (E x₀ - E_inf) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hk_pos]
  linarith

/-! ### 4. Main Assembly -/

theorem main : type_of% @OMA.S_arxiv_1810_03358.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε σ α hε hσ
    exact pairwise_nonbonded_bounds ε σ α hε hσ
  · intro N bonds ε σ q C_cul auxEnergy M_aux hK hε hσ haux
    exact protein_opls_confinement N bonds ε σ q C_cul auxEnergy M_aux hK hε hσ haux
  · intro m E L E_inf x₀ hL hE hLip hInf
    exact gradient_descent_convergence m E L E_inf x₀ hL hE hLip hInf

end

end OMA.P_arxiv_1810_03358

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03358.main :=
  OMA.P_arxiv_1810_03358.main
