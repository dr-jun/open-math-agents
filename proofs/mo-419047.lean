import OMAStatements.S_mo_419047

/-!
# Constant upper bound on the VC-dimension of regular convex k-gons

Proves `OMA.S_mo_419047.main`: there exists `N : ℕ` independent of `k` such that
for every `k ≥ 3`, no set `C : Finset ℂ` of size `> N` is shattered by `regularPolygons k`.
-/

namespace MO419047Proof

open OMA.S_mo_419047
open scoped BigOperators

section VCAndRadon

/-- Number of subsets of `S` of cardinality at most `d` is at most `(S.card + 1) ^ d`. -/
lemma card_powerset_filter_le {α : Type*} [DecidableEq α] (S : Finset α) :
    ∀ d : ℕ, (S.powerset.filter (fun t => t.card ≤ d)).card ≤ (S.card + 1) ^ d
  | 0 => by
    have hsub : S.powerset.filter (fun t => t.card ≤ 0) ⊆ {∅} := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_powerset, Nat.le_zero, Finset.card_eq_zero] at ht
      simp [ht.2]
    calc (S.powerset.filter (fun t => t.card ≤ 0)).card
        ≤ ({∅} : Finset (Finset α)).card := Finset.card_le_card hsub
      _ = 1 := by simp
      _ = (S.card + 1) ^ 0 := by simp
  | d + 1 => by
    let prev := S.powerset.filter (fun t => t.card ≤ d)
    let img := (S ×ˢ prev).image (fun p => insert p.1 p.2)
    have hsub : S.powerset.filter (fun t => t.card ≤ d + 1) ⊆ insert ∅ img := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_powerset] at ht
      by_cases hne : t.Nonempty
      · obtain ⟨a, ha⟩ := hne
        refine Finset.mem_insert_of_mem ?_
        refine Finset.mem_image.mpr ⟨(a, t.erase a), ?_, Finset.insert_erase ha⟩
        refine Finset.mem_product.mpr ⟨ht.1 ha, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · exact (Finset.erase_subset a t).trans ht.1
        · have hc : (t.erase a).card = t.card - 1 := Finset.card_erase_of_mem ha
          dsimp only
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Finset.mem_insert_self _ _
    have hcard : (insert ∅ img).card ≤ img.card + 1 := Finset.card_insert_le _ _
    have himg : img.card ≤ S.card * prev.card := by
      calc img.card ≤ (S ×ˢ prev).card := Finset.card_image_le
        _ = S.card * prev.card := Finset.card_product _ _
    have ih := card_powerset_filter_le S d
    have h1 : 1 ≤ (S.card + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc (S.powerset.filter (fun t => t.card ≤ d + 1)).card
        ≤ (insert ∅ img).card := Finset.card_le_card hsub
      _ ≤ img.card + 1 := hcard
      _ ≤ S.card * prev.card + 1 := Nat.add_le_add_right himg 1
      _ ≤ S.card * (S.card + 1) ^ d + (S.card + 1) ^ d :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih) h1
      _ = (S.card + 1) ^ (d + 1) := by ring

/-- Radon's theorem for non-strict affine half-spaces in `Fin d → ℝ`. -/
lemma affine_halfspace_le_not_shatter {α : Type*} [DecidableEq α]
    (d : ℕ) (v : α → Fin d → ℝ) (S : Finset α) (hS : d + 2 ≤ S.card) :
    ¬ ∀ D ⊆ S, ∃ (w : Fin d → ℝ) (b : ℝ),
        ∀ x ∈ S, ((∑ i : Fin d, w i * v x i) + b ≤ 0) ↔ x ∈ D := by
  intro hshat
  let lift : S → (Fin (d + 1) → ℝ) := fun x j =>
    Fin.lastCases 1 (fun i => v x.1 i) j
  have hnotlin : ¬ LinearIndependent ℝ lift := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnotlin
  push Not at hnotlin
  obtain ⟨c, hsum, x0, hx0⟩ := hnotlin
  have hsum_last : ∑ x : S, c x = 0 := by
    have h := congr_fun hsum (Fin.last d)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lift,
      Fin.lastCases_last, mul_one] at h
    exact h
  have hsum_coord : ∀ i : Fin d, ∑ x : S, c x * v x.1 i = 0 := by
    intro i
    have h := congr_fun hsum i.castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lift,
      Fin.lastCases_castSucc] at h
    exact h
  have hex_neg : ∃ y : S, c y < 0 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ x : S, c x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hall z)).mp hsum_last x (Finset.mem_univ x)
    exact hx0 (hall0 x0)
  obtain ⟨yneg, hyneg⟩ := hex_neg
  let D : Finset α := S.filter (fun a => ∃ ha : a ∈ S, 0 < c ⟨a, ha⟩)
  have hDS : D ⊆ S := Finset.filter_subset _ _
  obtain ⟨w, b, hwb⟩ := hshat D hDS
  let L : S → ℝ := fun x => (∑ i : Fin d, w i * v x.1 i) + b
  have htot0 : ∑ x : S, c x * L x = 0 := by
    calc ∑ x : S, c x * L x
        = ∑ x : S, ((∑ i : Fin d, w i * (c x * v x.1 i)) + b * c x) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp only [L, mul_add, Finset.mul_sum]
            rw [mul_comm (c x) b]
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
      _ = (∑ i : Fin d, w i * (∑ x : S, c x * v x.1 i)) + b * (∑ x : S, c x) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.mul_sum]
      _ = 0 := by
            have h1 : ∀ i : Fin d, w i * (∑ x : S, c x * v x.1 i) = 0 := fun i => by
              rw [hsum_coord i, mul_zero]
            simp only [h1, Finset.sum_const_zero, hsum_last, mul_zero, add_zero]
  have hterm_le : ∀ x : S, c x * L x ≤ 0 := by
    intro x
    by_cases hpos : 0 < c x
    · have hxD : x.1 ∈ D := Finset.mem_filter.mpr ⟨x.2, ⟨x.2, hpos⟩⟩
      have hL : L x ≤ 0 := (hwb x.1 x.2).mpr hxD
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le hL
    · have hxD : x.1 ∉ D := by
        intro hmem
        obtain ⟨_, _, hgt⟩ := Finset.mem_filter.mp hmem
        exact hpos hgt
      have hL : 0 < L x := by
        by_contra hle
        push Not at hle
        exact hxD ((hwb x.1 x.2).mp hle)
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) hL.le
  have hy_lt : c yneg * L yneg < 0 := by
    have hyD : yneg.1 ∉ D := by
      intro hmem
      obtain ⟨_, _, hgt⟩ := Finset.mem_filter.mp hmem
      linarith
    have hLy : 0 < L yneg := by
      by_contra hle
      push Not at hle
      exact hyD ((hwb yneg.1 yneg.2).mp hle)
    exact mul_neg_of_neg_of_pos hyneg hLy
  have hsum_neg : ∑ x : S, c x * L x < 0 := by
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun x : S => c x * L x) (g := fun _ : S => (0 : ℝ))
      (fun x _ => hterm_le x) ⟨yneg, Finset.mem_univ _, hy_lt⟩
    simpa using hlt
  linarith

lemma card_affine_halfspace_le_cuts {α : Type*} [DecidableEq α]
    (d : ℕ) (S : Finset α) (v : α → Fin d → ℝ)
    (𝒜 : Finset (Finset α))
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ S ∧ ∃ (w : Fin d → ℝ) (b : ℝ),
        ∀ x ∈ S, ((∑ i : Fin d, w i * v x i) + b ≤ 0) ↔ x ∈ A) :
    𝒜.card ≤ (S.card + 1) ^ (d + 1) := by
  have hsh : 𝒜.shatterer ⊆ S.powerset.filter (fun t => t.card ≤ d + 1) := by
    intro t ht
    rw [Finset.mem_shatterer] at ht
    have htS : t ⊆ S := by
      obtain ⟨A, hA, hAt⟩ := ht Finset.Subset.rfl
      intro x hx
      have hxA : x ∈ A := (Finset.mem_inter.mp (hAt.symm ▸ hx)).2
      exact (h𝒜 A hA).1 hxA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr htS, ?_⟩
    by_contra hgt
    push Not at hgt
    refine affine_halfspace_le_not_shatter d v t hgt ?_
    intro D hDt
    obtain ⟨A, hA, hAD⟩ := ht hDt
    obtain ⟨_, w, b, hwb⟩ := h𝒜 A hA
    refine ⟨w, b, fun x hx => ?_⟩
    rw [hwb x (htS hx)]
    constructor
    · intro hxA
      rw [← hAD]
      exact Finset.mem_inter.mpr ⟨hx, hxA⟩
    · intro hxD
      rw [← hAD] at hxD
      exact (Finset.mem_inter.mp hxD).2
  calc 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ (S.powerset.filter (fun t => t.card ≤ d + 1)).card := Finset.card_le_card hsh
    _ ≤ (S.card + 1) ^ (d + 1) := card_powerset_filter_le S (d + 1)

lemma card_affine_halfspace_lt_cuts {α : Type*} [DecidableEq α]
    (d : ℕ) (S : Finset α) (v : α → Fin d → ℝ)
    (𝒜 : Finset (Finset α))
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ S ∧ ∃ (w : Fin d → ℝ) (b : ℝ),
        ∀ x ∈ S, ((∑ i : Fin d, w i * v x i) + b < 0) ↔ x ∈ A) :
    𝒜.card ≤ (S.card + 1) ^ (d + 1) := by
  let ℬ : Finset (Finset α) := 𝒜.image (fun A => S \ A)
  have hinj : Set.InjOn (fun A => S \ A) (𝒜 : Set (Finset α)) := by
    intro A1 hA1 A2 hA2 heq
    have h1 := (h𝒜 A1 hA1).1
    have h2 := (h𝒜 A2 hA2).1
    have := congrArg (fun X => S \ X) heq
    simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
  have hcard : 𝒜.card = ℬ.card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  refine card_affine_halfspace_le_cuts d S v ℬ ?_
  intro B hB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨hAS, w, b, hwb⟩ := h𝒜 A hA
  refine ⟨Finset.sdiff_subset, -w, -b, fun x hx => ?_⟩
  have hneg : (∑ i : Fin d, (-w) i * v x i) + (-b) = -((∑ i : Fin d, w i * v x i) + b) := by
    simp [Finset.sum_neg_distrib]
    ring
  rw [hneg, neg_nonpos, Finset.mem_sdiff]
  constructor
  · intro hge
    refine ⟨hx, fun hxA => ?_⟩
    exact not_lt.mpr hge ((hwb x hx).mpr hxA)
  · intro ⟨_, hxA⟩
    by_contra hlt
    push Not at hlt
    exact hxA ((hwb x hx).mp hlt)

end VCAndRadon

section PolygonGeometry

/-- Outward unit normal to edge `j` of `regularPolygon k c r θ`. -/
noncomputable def edgeNormal (k : ℕ) (θ : ℝ) (j : Fin k) : ℂ :=
  Complex.exp (((θ + (2 * (j : ℕ) + 1) * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Vertex `m` of `regularPolygon k c r θ`. -/
noncomputable def polyVertex (k : ℕ) (c : ℂ) (r θ : ℝ) (m : Fin k) : ℂ :=
  c + (r : ℂ) * Complex.exp (((θ + 2 * Real.pi * ((m : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I)

lemma norm_edgeNormal (k : ℕ) (θ : ℝ) (j : Fin k) : ‖edgeNormal k θ j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma star_exp_ofReal_mul_I (t : ℝ) :
    star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
  change starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj]
  simp [Complex.conj_I]

lemma re_mul_star_exp_I (a b : ℝ) :
    (Complex.exp ((a : ℂ) * Complex.I) * star (Complex.exp ((b : ℂ) * Complex.I))).re =
      Real.cos (a - b) := by
  rw [star_exp_ofReal_mul_I, ← Complex.exp_add]
  have h : (a : ℂ) * Complex.I + ((-b : ℝ) : ℂ) * Complex.I = ((a - b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma cos_odd_pi_div_le (k : ℕ) (hk : 3 ≤ k) (n : ℤ) :
    Real.cos (((2 * n - 1 : ℤ) : ℝ) * Real.pi / (k : ℝ)) ≤ Real.cos (Real.pi / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := by positivity
  let m : ℤ := (2 * n - 1) % (2 * (k : ℤ))
  let q : ℤ := (2 * n - 1) / (2 * (k : ℤ))
  have hdiv : (2 * n - 1 : ℤ) = m + 2 * (k : ℤ) * q := by
    have := Int.mul_ediv_add_emod (2 * n - 1) (2 * (k : ℤ))
    linarith
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg _ (by omega)
  have hm_lt : m < 2 * (k : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hm_odd : m % 2 = 1 := by
    have h1 : (2 * n - 1) % 2 = 1 := by omega
    have h2 : (m + 2 * (k : ℤ) * q) % 2 = m % 2 := by
      have : m + 2 * (k : ℤ) * q = m + 2 * ((k : ℤ) * q) := by ring
      rw [this, Int.add_mul_emod_self_left]
    omega
  have hm_lo : 1 ≤ m := by omega
  have hm_hi : m ≤ 2 * (k : ℤ) - 1 := by omega
  have hangle : ((2 * n - 1 : ℤ) : ℝ) * Real.pi / (k : ℝ) =
      (m : ℝ) * Real.pi / (k : ℝ) + (q : ℝ) * (2 * Real.pi) := by
    have hcast : ((2 * n - 1 : ℤ) : ℝ) = (m : ℝ) + 2 * (k : ℝ) * (q : ℝ) := by exact_mod_cast hdiv
    rw [hcast]
    field_simp [hkpos.ne']
  rw [hangle, Real.cos_add_int_mul_two_pi]
  have hpi_k_nonneg : 0 ≤ Real.pi / (k : ℝ) := by positivity
  have hpi_k_le : Real.pi / (k : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hkpos]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [Real.pi_pos]
  by_cases hhalf : m ≤ (k : ℤ)
  · have h1 : Real.pi / (k : ℝ) ≤ (m : ℝ) * Real.pi / (k : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_lo
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hkpos.le
    have h2 : (m : ℝ) * Real.pi / (k : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hkpos]
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast hhalf
      nlinarith [Real.pi_pos]
    exact Real.antitoneOn_cos ⟨hpi_k_nonneg, hpi_k_le⟩ ⟨by linarith, h2⟩ h1
  · push Not at hhalf
    rw [← Real.cos_two_pi_sub]
    have h1 : Real.pi / (k : ℝ) ≤ 2 * Real.pi - (m : ℝ) * Real.pi / (k : ℝ) := by
      have hmhi : (m : ℝ) ≤ 2 * (k : ℝ) - 1 := by exact_mod_cast hm_hi
      have : ((m : ℝ) + 1) * Real.pi / (k : ℝ) ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hkpos]; nlinarith [Real.pi_pos]
      linarith [show ((m : ℝ) + 1) * Real.pi / (k : ℝ) = (m : ℝ) * Real.pi / (k : ℝ) + Real.pi / (k : ℝ) by ring]
    have h2 : 2 * Real.pi - (m : ℝ) * Real.pi / (k : ℝ) ≤ Real.pi := by
      have hmk : (k : ℝ) ≤ m := by exact_mod_cast hhalf.le
      have : Real.pi ≤ (m : ℝ) * Real.pi / (k : ℝ) := by
        rw [le_div_iff₀ hkpos]; nlinarith [Real.pi_pos]
      linarith
    exact Real.antitoneOn_cos ⟨hpi_k_nonneg, hpi_k_le⟩ ⟨by linarith, h2⟩ h1

lemma mem_regularPolygon_imp_halfplanes (k : ℕ) (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ) (hr : 0 < r)
    {z : ℂ} (hz : z ∈ regularPolygon k c r θ) (j : Fin k) :
    ((z - c) * star (edgeNormal k θ j)).re ≤ r * Real.cos (Real.pi / (k : ℝ)) := by
  let H : Set ℂ := {w | ((w - c) * star (edgeNormal k θ j)).re ≤ r * Real.cos (Real.pi / (k : ℝ))}
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change (((a • x + b • y) - c) * star (edgeNormal k θ j)).re ≤ _
    have hlin : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      simp only [Complex.real_smul]
      have hc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination c * hc
    rw [hlin, add_mul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    calc a * ((x - c) * star (edgeNormal k θ j)).re + b * ((y - c) * star (edgeNormal k θ j)).re
        ≤ a * (r * Real.cos (Real.pi / (k : ℝ))) + b * (r * Real.cos (Real.pi / (k : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * (r * Real.cos (Real.pi / (k : ℝ))) := by ring
      _ = r * Real.cos (Real.pi / (k : ℝ)) := by rw [hab, one_mul]
  have hverts : Set.range (polyVertex k c r θ) ⊆ H := by
    rintro _ ⟨m, rfl⟩
    change ((polyVertex k c r θ m - c) * star (edgeNormal k θ j)).re ≤ _
    simp only [polyVertex, add_sub_cancel_left, edgeNormal, mul_assoc, Complex.re_ofReal_mul]
    rw [re_mul_star_exp_I]
    have hdiff : θ + 2 * (Real.pi * ((m : ℕ) : ℝ)) / (k : ℝ) -
        (θ + (2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ)) =
        (((2 * ((m : ℤ) - (j : ℤ)) - 1 : ℤ) : ℝ) * Real.pi / (k : ℝ)) := by
      push_cast; ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (cos_odd_pi_div_le k hk ((m : ℤ) - (j : ℤ))) hr.le
  exact convexHull_min hverts hconv hz

lemma halfplanes_imp_mem_regularPolygon (k : ℕ) (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ) (hr : 0 < r)
    {z : ℂ} (h : ∀ j : Fin k, ((z - c) * star (edgeNormal k θ j)).re ≤ r * Real.cos (Real.pi / (k : ℝ))) :
    z ∈ regularPolygon k c r θ := by
  have hkpos : (0 : ℝ) < k := by positivity
  let rot : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let w : ℂ := ((r⁻¹ : ℝ) : ℂ) * star rot * (z - c)
  have hrot_mul : rot * star rot = 1 := by
    rw [star_exp_ofReal_mul_I, ← Complex.exp_add]
    have : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have hzw : z = c + (r : ℂ) * rot * w := by
    symm
    simp only [w]
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    calc c + (r : ℂ) * rot * (((r⁻¹ : ℝ) : ℂ) * star rot * (z - c))
        = c + ((r : ℂ) * (r : ℂ)⁻¹) * (rot * star rot) * (z - c) := by push_cast; ring
      _ = z := by rw [mul_inv_cancel₀ hrne, hrot_mul]; ring
  have hw_hp : ∀ j : Fin k, (w * star (edgeNormal k 0 j)).re ≤ Real.cos (Real.pi / (k : ℝ)) := by
    intro j
    have hed : star (edgeNormal k θ j) = star rot * star (edgeNormal k 0 j) := by
      simp only [edgeNormal, rot, star_exp_ofReal_mul_I, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hrel : w * star (edgeNormal k 0 j) = ((r⁻¹ : ℝ) : ℂ) * ((z - c) * star (edgeNormal k θ j)) := by
      simp only [w, hed]; ring
    rw [hrel, Complex.re_ofReal_mul]
    have hj := h j
    calc r⁻¹ * ((z - c) * star (edgeNormal k θ j)).re
        ≤ r⁻¹ * (r * Real.cos (Real.pi / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hr.le)
      _ = Real.cos (Real.pi / (k : ℝ)) := by field_simp [hr.ne']
  let u : Fin k → ℂ := fun m => Complex.exp (((2 * Real.pi * ((m : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I)
  have hconv_u : w ∈ convexHull ℝ (Set.range u) := by
    have h0_mem : (0 : ℂ) ∈ convexHull ℝ (Set.range u) := by
      let ζ : ℂ := Complex.exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I)
      have hu_pow : ∀ m : Fin k, u m = ζ ^ (m : ℕ) := by
        intro m
        simp only [u, ζ, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have hζk : ζ ^ k = 1 := by
        simp only [ζ, ← Complex.exp_nat_mul]
        have harg : (k : ℂ) * (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
            (2 * Real.pi : ℂ) * Complex.I := by
          have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hkC]
        rw [harg, Complex.exp_two_pi_mul_I]
      have hζne : ζ ≠ 1 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp only [ζ, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
        have h1 : 0 < 2 * Real.pi / (k : ℝ) := by positivity
        have h2 : 2 * Real.pi / (k : ℝ) < 2 * Real.pi := by
          rw [div_lt_iff₀ hkpos]
          have : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
          nlinarith [Real.pi_pos]
        have hlt : Real.cos (2 * Real.pi / (k : ℝ)) < 1 := by
          by_cases hle : 2 * Real.pi / (k : ℝ) ≤ Real.pi
          · exact lt_of_lt_of_le (Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h1.le, hle⟩ h1) (by simp)
          · push Not at hle
            rw [← Real.cos_two_pi_sub]
            have h3 : 0 < 2 * Real.pi - 2 * Real.pi / (k : ℝ) := by linarith
            have h4 : 2 * Real.pi - 2 * Real.pi / (k : ℝ) < Real.pi := by linarith
            exact lt_of_lt_of_le (Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h3.le, h4.le⟩ h3) (by simp)
        linarith
      have hsum0 : ∑ m : Fin k, u m = 0 := by
        have h1 : (ζ - 1) * ∑ m : Fin k, ζ ^ (m : ℕ) = ζ ^ k - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n)]
          simpa [mul_comm] using geom_sum_mul ζ k
        have h2 : ∑ m : Fin k, u m = ∑ m : Fin k, ζ ^ (m : ℕ) :=
          Finset.sum_congr rfl (fun m _ => hu_pow m)
        rw [h2]
        apply (mul_eq_zero.mp (h1.trans (sub_eq_zero.mpr hζk))).resolve_left
        exact sub_ne_zero.mpr hζne
      have hcm : (Finset.univ : Finset (Fin k)).centerMass (fun _ => (1 : ℝ)) u = 0 := by
        rw [Finset.centerMass]
        simp [hsum0]
      rw [← hcm]
      exact (convex_convexHull ℝ (Set.range u)).centerMass_mem
        (fun _ _ => zero_le_one)
        (by simp [hkpos])
        (fun m _ => subset_convexHull ℝ _ (Set.mem_range_self m))
    by_cases hw0 : w = 0
    · exact hw0 ▸ h0_mem
    · let arg2 : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
      have harg2_lo : 0 ≤ arg2 := by
        simp only [arg2]
        split_ifs with h
        · exact h
        · linarith [Complex.neg_pi_lt_arg w]
      have harg2_hi : arg2 < 2 * Real.pi := by
        simp only [arg2]
        split_ifs with h
        · linarith [Complex.arg_le_pi w, Real.pi_pos]
        · linarith
      have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((arg2 : ℂ) * Complex.I) := by
        have hbase := Complex.norm_mul_exp_arg_mul_I w
        simp only [arg2]
        split_ifs
        · exact hbase.symm
        · have hexp : Complex.exp (((w.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((w.arg : ℂ) * Complex.I) := by
            have : ((w.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
                (w.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
            rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          rw [hexp, hbase]
      let jNat : ℕ := Nat.floor (arg2 * (k : ℝ) / (2 * Real.pi))
      have hj_lt : jNat < k := by
        rw [Nat.floor_lt (by positivity)]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      let j : Fin k := ⟨jNat, hj_lt⟩
      let j' : Fin k := ⟨(jNat + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hfl_le : (jNat : ℝ) ≤ arg2 * (k : ℝ) / (2 * Real.pi) := Nat.floor_le (by positivity)
      have hfl_lt : arg2 * (k : ℝ) / (2 * Real.pi) < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
      let δ : ℝ := arg2 - 2 * Real.pi * (jNat : ℝ) / (k : ℝ)
      let step : ℝ := 2 * Real.pi / (k : ℝ)
      have hδ_lo : 0 ≤ δ := by
        have : 2 * Real.pi * (jNat : ℝ) ≤ arg2 * (k : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl_le
          linarith
        have : 2 * Real.pi * (jNat : ℝ) / (k : ℝ) ≤ arg2 := (div_le_iff₀ hkpos).mpr this
        linarith
      have hδ_hi : δ ≤ step := by
        have : arg2 * (k : ℝ) < ((jNat : ℝ) + 1) * (2 * Real.pi) :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl_lt
        have : arg2 < ((jNat : ℝ) + 1) * (2 * Real.pi) / (k : ℝ) := (lt_div_iff₀ hkpos).mpr this
        have hrew : ((jNat : ℝ) + 1) * (2 * Real.pi) / (k : ℝ) =
            2 * Real.pi * (jNat : ℝ) / (k : ℝ) + step := by simp only [step]; ring
        linarith
      have hstep_pos : 0 < step := by positivity
      have hstep_lt_pi : step < Real.pi := by
        simp only [step]
        rw [div_lt_iff₀ hkpos]
        have : (2 : ℝ) < k := by exact_mod_cast (by omega : 2 < k)
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin step := Real.sin_pos_of_pos_of_lt_pi hstep_pos hstep_lt_pi
      have hcos_pos : 0 < Real.cos (Real.pi / (k : ℝ)) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · linarith [show 0 < Real.pi / (k : ℝ) by positivity]
        · rw [div_lt_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
          have : (2 : ℝ) < k := by exact_mod_cast (by omega : 2 < k)
          nlinarith [Real.pi_pos]
      let α : ℝ := ‖w‖ * Real.sin (step - δ) / Real.sin step
      let β : ℝ := ‖w‖ * Real.sin δ / Real.sin step
      have hα_nn : 0 ≤ α := by
        refine div_nonneg (mul_nonneg (norm_nonneg w) ?_) hsin_pos.le
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hβ_nn : 0 ≤ β := by
        refine div_nonneg (mul_nonneg (norm_nonneg w) ?_) hsin_pos.le
        exact Real.sin_nonneg_of_nonneg_of_le_pi hδ_lo (by linarith)
      have huj'_eq : u j' = u j * Complex.exp ((step : ℂ) * Complex.I) := by
        simp only [u, j, j', step, ← Complex.exp_add]
        by_cases hwrap : jNat + 1 < k
        · rw [Nat.mod_eq_of_lt hwrap]
          congr 1; push_cast; ring
        · have hjeq : jNat + 1 = k := by omega
          rw [hjeq, Nat.mod_self]
          have h2pi : ((2 * Real.pi * (jNat : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I +
              ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I = (2 * Real.pi : ℂ) * Complex.I := by
            have hcast : (jNat : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hjeq
            have hnum : 2 * Real.pi * (jNat : ℝ) / (k : ℝ) + 2 * Real.pi / (k : ℝ) = 2 * Real.pi := by
              field_simp [hkpos.ne']; nlinarith
            calc _ = ((2 * Real.pi * (jNat : ℝ) / (k : ℝ) + 2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
              _ = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by rw [hnum]
              _ = (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
          rw [h2pi, Complex.exp_two_pi_mul_I]
          simp
      have hw_comb : w = α • u j + β • u j' := by
        have hstep_exp : Complex.exp ((arg2 : ℂ) * Complex.I) =
            u j * Complex.exp ((δ : ℂ) * Complex.I) := by
          simp only [u, j, δ, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hw_polar, hstep_exp, huj'_eq, Complex.real_smul, Complex.real_smul]
        have hkey : ((‖w‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) =
            (α : ℂ) + (β : ℂ) * Complex.exp ((step : ℂ) * Complex.I) := by
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
              Complex.add_re, zero_mul, sub_zero, α, β]
            have hsin_add : Real.sin (step - δ) + Real.sin δ * Real.cos step =
                Real.sin step * Real.cos δ := by
              rw [Real.sin_sub]; ring
            field_simp [hsin_pos.ne']
            nlinarith
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
              Complex.add_im, zero_mul, add_zero, α, β]
            field_simp [hsin_pos.ne']
            ring
        calc (‖w‖ : ℂ) * (u j * Complex.exp ((δ : ℂ) * Complex.I))
            = u j * ((‖w‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) := by ring
          _ = u j * ((α : ℂ) + (β : ℂ) * Complex.exp ((step : ℂ) * Complex.I)) := by rw [hkey]
          _ = (α : ℂ) * u j + (β : ℂ) * (u j * Complex.exp ((step : ℂ) * Complex.I)) := by ring
      have hαβ_le : α + β ≤ 1 := by
        have hj_in := hw_hp j
        have hre_u : (u j * star (edgeNormal k 0 j)).re = Real.cos (Real.pi / (k : ℝ)) := by
          simp only [u, edgeNormal, j]
          rw [re_mul_star_exp_I]
          have : 2 * Real.pi * (jNat : ℝ) / (k : ℝ) - (0 + (2 * (jNat : ℝ) + 1) * Real.pi / (k : ℝ)) =
              -(Real.pi / (k : ℝ)) := by ring
          rw [this, Real.cos_neg]
        have hre_u' : (u j' * star (edgeNormal k 0 j)).re = Real.cos (Real.pi / (k : ℝ)) := by
          rw [huj'_eq]
          simp only [u, edgeNormal, j, step]
          rw [← Complex.exp_add]
          have : ((2 * Real.pi * (jNat : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I +
              ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I =
              ((2 * Real.pi * (jNat : ℝ) / (k : ℝ) + 2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, re_mul_star_exp_I]
          have : (2 * Real.pi * (jNat : ℝ) / (k : ℝ) + 2 * Real.pi / (k : ℝ)) -
              (0 + (2 * (jNat : ℝ) + 1) * Real.pi / (k : ℝ)) = Real.pi / (k : ℝ) := by ring
          rw [this]
        have hre_w : (w * star (edgeNormal k 0 j)).re = (α + β) * Real.cos (Real.pi / (k : ℝ)) := by
          rw [hw_comb, add_mul, Complex.add_re, Complex.real_smul, Complex.real_smul,
            mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre_u, hre_u']
          ring
        rw [hre_w] at hj_in
        nlinarith
      have hmem_j : u j ∈ convexHull ℝ (Set.range u) := subset_convexHull ℝ _ (Set.mem_range_self j)
      have hmem_j' : u j' ∈ convexHull ℝ (Set.range u) := subset_convexHull ℝ _ (Set.mem_range_self j')
      have hconv_h := convex_convexHull ℝ (Set.range u)
      by_cases hsum0 : α + β = 0
      · have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        rw [hw_comb, hα0, hβ0, zero_smul, zero_smul, add_zero]
        exact h0_mem
      · have hspos : 0 < α + β := lt_of_le_of_ne (add_nonneg hα_nn hβ_nn) (Ne.symm hsum0)
        let mid : ℂ := (α / (α + β)) • u j + (β / (α + β)) • u j'
        have hmid : mid ∈ convexHull ℝ (Set.range u) :=
          hconv_h hmem_j hmem_j' (div_nonneg hα_nn hspos.le) (div_nonneg hβ_nn hspos.le)
            (by field_simp [hspos.ne'])
        have hw_mid : w = (α + β) • mid + (1 - (α + β)) • (0 : ℂ) := by
          simp only [mid, smul_add, smul_smul, smul_zero, add_zero]
          rw [mul_div_cancel₀ _ hspos.ne', mul_div_cancel₀ _ hspos.ne', hw_comb]
        rw [hw_mid]
        exact hconv_h hmid h0_mem hspos.le (by linarith) (by ring)
  let f : ℂ →ᵃ[ℝ] ℂ :=
    { toFun := fun x => c + (r : ℂ) * rot * x
      linear := LinearMap.mulLeft ℝ ((r : ℂ) * rot)
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, LinearMap.mulLeft_apply]
        ring }
  have hf_apply : ∀ x : ℂ, f x = c + (r : ℂ) * rot * x := fun _ => rfl
  have hf_u : ∀ m : Fin k, f (u m) = polyVertex k c r θ m := by
    intro m
    rw [hf_apply]
    simp only [polyVertex, u, rot]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hf_img : f '' Set.range u = Set.range (polyVertex k c r θ) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, (hf_u m).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨u m, ⟨m, rfl⟩, hf_u m⟩
  have hmem : f w ∈ convexHull ℝ (f '' Set.range u) := by
    rw [← AffineMap.image_convexHull]
    exact Set.mem_image_of_mem f hconv_u
  rw [hf_img, hf_apply, ← hzw] at hmem
  exact hmem

lemma mem_regularPolygon_iff (k : ℕ) (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ) (hr : 0 < r) (z : ℂ) :
    z ∈ regularPolygon k c r θ ↔
      ∀ j : Fin k, ((z - c) * star (edgeNormal k θ j)).re ≤ r * Real.cos (Real.pi / (k : ℝ)) :=
  ⟨mem_regularPolygon_imp_halfplanes k hk c r θ hr,
   halfplanes_imp_mem_regularPolygon k hk c r θ hr⟩

lemma norm_le_inradius_mem (k : ℕ) (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ) (hr : 0 < r)
    {z : ℂ} (hz : ‖z - c‖ ≤ r * Real.cos (Real.pi / (k : ℝ))) :
    z ∈ regularPolygon k c r θ := by
  rw [mem_regularPolygon_iff k hk c r θ hr]
  intro j
  calc ((z - c) * star (edgeNormal k θ j)).re
      ≤ ‖(z - c) * star (edgeNormal k θ j)‖ := Complex.re_le_norm _
    _ = ‖z - c‖ * ‖star (edgeNormal k θ j)‖ := norm_mul _ _
    _ = ‖z - c‖ := by simp [norm_edgeNormal]
    _ ≤ r * Real.cos (Real.pi / (k : ℝ)) := hz

lemma mem_regularPolygon_imp_norm_le (k : ℕ) (c : ℂ) (r θ : ℝ) (hr : 0 < r)
    {z : ℂ} (hz : z ∈ regularPolygon k c r θ) : ‖z - c‖ ≤ r := by
  have hconv : Convex ℝ (Metric.closedBall c r) := convex_closedBall c r
  have hsub : Set.range (polyVertex k c r θ) ⊆ Metric.closedBall c r := by
    rintro _ ⟨m, rfl⟩
    simp only [Metric.mem_closedBall, dist_eq_norm, polyVertex, add_sub_cancel_left,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have hmem := convexHull_min hsub hconv hz
  simpa [Metric.mem_closedBall, dist_eq_norm] using hmem

lemma re_mul_star_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (a * star b).re = 1 - ‖a - b‖ ^ 2 / 2 := by
  have ha2 : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a; rw [ha, one_pow, Complex.normSq_apply] at this; linarith
  have hb2 : b.re ^ 2 + b.im ^ 2 = 1 := by
    have := Complex.sq_norm b; rw [hb, one_pow, Complex.normSq_apply] at this; linarith
  have hab2 : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hre : (a * star b).re = a.re * b.re + a.im * b.im := by
    change (a * starRingEnd ℂ b).re = _; simp [Complex.mul_re]
  linarith

lemma edge_auto_satisfied (k : ℕ) (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ)
    {z : ℂ} (hzc : z ≠ c) (hnorm : ‖z - c‖ ≤ r) (j : Fin k)
    (hfar : Real.pi / (k : ℝ) ≤ ‖(z - c) / (‖z - c‖ : ℂ) - edgeNormal k θ j‖) :
    ((z - c) * star (edgeNormal k θ j)).re ≤ r * Real.cos (Real.pi / (k : ℝ)) := by
  have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
  let a : ℂ := (z - c) / (‖z - c‖ : ℂ)
  have ha : ‖a‖ = 1 := by
    simp [a, Complex.norm_real, div_self hpos.ne']
  have hrew : ((z - c) * star (edgeNormal k θ j)).re = ‖z - c‖ * (a * star (edgeNormal k θ j)).re := by
    have hz : z - c = (‖z - c‖ : ℂ) * a := by
      simp [a, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    conv_lhs => rw [hz, mul_assoc, Complex.re_ofReal_mul]
  rw [hrew, re_mul_star_unit ha (norm_edgeNormal k θ j)]
  have hpi_nn : 0 ≤ Real.pi / (k : ℝ) := by positivity
  have hsq : (Real.pi / (k : ℝ)) ^ 2 ≤ ‖a - edgeNormal k θ j‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a - edgeNormal k θ j)]) hfar
  have hcos : 1 - ‖a - edgeNormal k θ j‖ ^ 2 / 2 ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (k : ℝ))
    linarith
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (k : ℝ)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos]
    · have hkpos : (0 : ℝ) < k := by positivity
      rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      nlinarith [Real.pi_pos]
  calc ‖z - c‖ * (1 - ‖a - edgeNormal k θ j‖ ^ 2 / 2)
      ≤ ‖z - c‖ * Real.cos (Real.pi / (k : ℝ)) := mul_le_mul_of_nonneg_left hcos hpos.le
    _ ≤ r * Real.cos (Real.pi / (k : ℝ)) := mul_le_mul_of_nonneg_right hnorm hcos_nn

lemma regularPolygon_shift_step (k : ℕ) (hk : 0 < k) (c : ℂ) (r θ : ℝ) (m : ℤ) :
    regularPolygon k c r (θ + 2 * Real.pi * (m : ℝ) / (k : ℝ)) = regularPolygon k c r θ := by
  simp only [regularPolygon]
  congr 1
  ext y
  simp only [Set.mem_range]
  have hkpos : (0 : ℝ) < k := by positivity
  constructor
  · rintro ⟨j, rfl⟩
    let j' : Fin k := ⟨Int.toNat (((j : ℤ) + m) % (k : ℤ)), by
      have h1 : 0 ≤ ((j : ℤ) + m) % (k : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : ((j : ℤ) + m) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
    refine ⟨j', ?_⟩
    congr 2
    have hmod : (((j' : ℕ) : ℤ) : ℤ) = ((j : ℤ) + m) % (k : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    let q : ℤ := ((j : ℤ) + m) / (k : ℤ)
    have hdiv : (j : ℤ) + m = ((j' : ℕ) : ℤ) + (k : ℤ) * q := by
      have := Int.mul_ediv_add_emod ((j : ℤ) + m) (k : ℤ)
      linarith
    have hcast : ((j : ℕ) : ℝ) + (m : ℝ) = ((j' : ℕ) : ℝ) + (k : ℝ) * (q : ℝ) := by
      exact_mod_cast hdiv
    have harg : (θ + 2 * Real.pi * (m : ℝ) / (k : ℝ)) + 2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ) =
        (θ + 2 * Real.pi * ((j' : ℕ) : ℝ) / (k : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
      field_simp [hkpos.ne']
      linear_combination 2 * Real.pi * hcast
    rw [harg]
    have h2 : (((θ + 2 * Real.pi * ((j' : ℕ) : ℝ) / (k : ℝ) + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        (((θ + 2 * Real.pi * ((j' : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rintro ⟨j, rfl⟩
    let j' : Fin k := ⟨Int.toNat (((j : ℤ) - m) % (k : ℤ)), by
      have h1 : 0 ≤ ((j : ℤ) - m) % (k : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : ((j : ℤ) - m) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
    refine ⟨j', ?_⟩
    congr 2
    have hmod : (((j' : ℕ) : ℤ) : ℤ) = ((j : ℤ) - m) % (k : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    let q : ℤ := ((j : ℤ) - m) / (k : ℤ)
    have hdiv : (j : ℤ) - m = ((j' : ℕ) : ℤ) + (k : ℤ) * q := by
      have := Int.mul_ediv_add_emod ((j : ℤ) - m) (k : ℤ)
      linarith
    have hcast : ((j : ℕ) : ℝ) - (m : ℝ) = ((j' : ℕ) : ℝ) + (k : ℝ) * (q : ℝ) := by
      exact_mod_cast hdiv
    have harg : (θ + 2 * Real.pi * (m : ℝ) / (k : ℝ)) + 2 * Real.pi * ((j' : ℕ) : ℝ) / (k : ℝ) =
        (θ + 2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ)) + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hkpos.ne']
      linear_combination -2 * Real.pi * hcast
    rw [harg]
    have h2 : (((θ + 2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ) + ((-q : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        (((θ + 2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I) + ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exists_aligned_theta (k : ℕ) (hk : 3 ≤ k) (c : ℂ) (r θ : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    ∃ θ' : ℝ, regularPolygon k c r θ' = regularPolygon k c r θ ∧
      ‖edgeNormal k θ' ⟨0, by omega⟩ - a‖ ≤ 2 * Real.pi / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  let j0 : Fin k := ⟨0, by omega⟩
  let φ : ℝ := a.arg
  have ha_eq : a = Complex.exp ((φ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I a
    rw [ha, Complex.ofReal_one, one_mul] at this
    exact this.symm
  let t : ℝ := (φ - (θ + Real.pi / (k : ℝ))) * (k : ℝ) / (2 * Real.pi)
  let m : ℤ := Int.floor t
  let θ' : ℝ := θ + 2 * Real.pi * (m : ℝ) / (k : ℝ)
  refine ⟨θ', regularPolygon_shift_step k (by omega) c r θ m, ?_⟩
  have hm_le : (m : ℝ) ≤ t := Int.floor_le t
  have hm_gt : t - 1 < (m : ℝ) := by linarith [Int.lt_floor_add_one t]
  let α : ℝ := θ' + Real.pi / (k : ℝ)
  have hdiff_le : 0 ≤ φ - α := by
    have : 2 * Real.pi * (m : ℝ) / (k : ℝ) ≤ φ - (θ + Real.pi / (k : ℝ)) := by
      have h1 : (m : ℝ) * (2 * Real.pi) ≤ (φ - (θ + Real.pi / (k : ℝ))) * (k : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hm_le
        linarith
      rw [div_le_iff₀ hkpos]; linarith
    simp only [α, θ']; linarith
  have hdiff_hi : φ - α ≤ 2 * Real.pi / (k : ℝ) := by
    have h1 : (φ - (θ + Real.pi / (k : ℝ))) * (k : ℝ) - 2 * Real.pi < (m : ℝ) * (2 * Real.pi) := by
      have h2 : (t - 1) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right hm_gt (by positivity)
      have h3 : (t - 1) * (2 * Real.pi) = (φ - (θ + Real.pi / (k : ℝ))) * (k : ℝ) - 2 * Real.pi := by
        simp only [t]; field_simp [Real.pi_pos.ne']
      linarith
    have h4 : φ - (θ + Real.pi / (k : ℝ)) - 2 * Real.pi / (k : ℝ) < 2 * Real.pi * (m : ℝ) / (k : ℝ) := by
      rw [lt_div_iff₀ hkpos]; nlinarith [div_mul_cancel₀ (2 * Real.pi) hkpos.ne']
    simp only [α, θ']; linarith
  have hnorm_sq : ‖edgeNormal k θ' j0 - a‖ ^ 2 = 2 * (1 - Real.cos (φ - α)) := by
    have h1 := re_mul_star_unit (norm_edgeNormal k θ' j0) ha
    have h2 : (edgeNormal k θ' j0 * star a).re = Real.cos (φ - α) := by
      rw [ha_eq]
      change (Complex.exp (((θ' + (2 * (0 : ℕ) + 1) * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
        star (Complex.exp ((φ : ℂ) * Complex.I))).re = _
      rw [re_mul_star_exp_I, ← Real.cos_neg]
      congr 1; simp only [α, Nat.cast_zero]; ring
    linarith
  have hcos : 1 - (φ - α) ^ 2 / 2 ≤ Real.cos (φ - α) := Real.one_sub_sq_div_two_le_cos
  have hsq : ‖edgeNormal k θ' j0 - a‖ ^ 2 ≤ (2 * Real.pi / (k : ℝ)) ^ 2 := by
    have hle : (φ - α) ^ 2 ≤ (2 * Real.pi / (k : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) hdiff_hi
    linarith
  nlinarith [norm_nonneg (edgeNormal k θ' j0 - a), show (0 : ℝ) ≤ 2 * Real.pi / (k : ℝ) by positivity]

end PolygonGeometry

section LinearEmbeddingAndDisks

def vDisk (z : ℂ) : Fin 3 → ℝ :=
  ![z.re, z.im, z.re ^ 2 + z.im ^ 2]

lemma disk_le_iff_affine (c : ℂ) (R : ℝ) (hR : 0 ≤ R) (z : ℂ) :
    ‖z - c‖ ≤ R ↔
      (∑ i : Fin 3, (![-2 * c.re, -2 * c.im, (1 : ℝ)] : Fin 3 → ℝ) i * vDisk z i) +
        (c.re ^ 2 + c.im ^ 2 - R ^ 2) ≤ 0 := by
  have hsum : (∑ i : Fin 3, (![-2 * c.re, -2 * c.im, (1 : ℝ)] : Fin 3 → ℝ) i * vDisk z i) +
      (c.re ^ 2 + c.im ^ 2 - R ^ 2) = ‖z - c‖ ^ 2 - R ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [vDisk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hn : ‖z - c‖ ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    linarith
  rw [hsum, sub_nonpos]
  constructor
  · intro h; exact sq_le_sq' (by linarith [norm_nonneg (z - c)]) h
  · intro h; nlinarith [norm_nonneg (z - c)]

lemma disk_lt_iff_affine (c : ℂ) (R : ℝ) (hR : 0 ≤ R) (z : ℂ) :
    ‖z - c‖ < R ↔
      (∑ i : Fin 3, (![-2 * c.re, -2 * c.im, (1 : ℝ)] : Fin 3 → ℝ) i * vDisk z i) +
        (c.re ^ 2 + c.im ^ 2 - R ^ 2) < 0 := by
  have hsum : (∑ i : Fin 3, (![-2 * c.re, -2 * c.im, (1 : ℝ)] : Fin 3 → ℝ) i * vDisk z i) +
      (c.re ^ 2 + c.im ^ 2 - R ^ 2) = ‖z - c‖ ^ 2 - R ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [vDisk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hn : ‖z - c‖ ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    linarith
  rw [hsum, sub_neg]
  constructor
  · intro h; nlinarith [norm_nonneg (z - c)]
  · intro h; nlinarith [norm_nonneg (z - c)]

noncomputable def vEdge (k : ℕ) (e : ℂ × Fin k) : Fin 5 → ℝ :=
  let ψ : ℝ := (2 * ((e.2 : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ)
  ![e.1.re * Real.cos ψ + e.1.im * Real.sin ψ,
    e.1.im * Real.cos ψ - e.1.re * Real.sin ψ,
    Real.cos ψ,
    Real.sin ψ,
    1]

noncomputable def wEdge (k : ℕ) (c : ℂ) (r θ : ℝ) : Fin 5 → ℝ :=
  let rc : ℂ := c * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  ![Real.cos θ, Real.sin θ, -rc.re, -rc.im, -(r * Real.cos (Real.pi / (k : ℝ)))]

lemma edge_hp_iff_affine (k : ℕ) (c : ℂ) (r θ : ℝ) (e : ℂ × Fin k) :
    ((e.1 - c) * star (edgeNormal k θ e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ)) ↔
      (∑ i : Fin 5, wEdge k c r θ i * vEdge k e i) + 0 ≤ 0 := by
  have hsum : (∑ i : Fin 5, wEdge k c r θ i * vEdge k e i) + 0 =
      ((e.1 - c) * star (edgeNormal k θ e.2)).re - r * Real.cos (Real.pi / (k : ℝ)) := by
    rw [Fin.sum_univ_five, add_zero]
    simp only [wEdge, vEdge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hed : star (edgeNormal k θ e.2) =
        Complex.exp (((-(θ + (2 * ((e.2 : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      simp only [edgeNormal, star_exp_ofReal_mul_I]
    rw [hed]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add]
    ring
  rw [hsum, sub_nonpos]

lemma card_edge_patterns_le (k : ℕ) (E : Finset (ℂ × Fin k))
    (𝒜 : Finset (Finset (ℂ × Fin k)))
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ E ∧ ∃ (c : ℂ) (r θ : ℝ),
        ∀ e ∈ E, (((e.1 - c) * star (edgeNormal k θ e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ))) ↔ e ∈ A) :
    𝒜.card ≤ (E.card + 1) ^ 6 := by
  refine card_affine_halfspace_le_cuts 5 E (vEdge k) 𝒜 ?_
  intro A hA
  obtain ⟨hAE, c, r, θ, hcrt⟩ := h𝒜 A hA
  refine ⟨hAE, wEdge k c r θ, 0, fun e he => ?_⟩
  rw [← edge_hp_iff_affine k c r θ e]
  exact hcrt e he

open Classical in
lemma card_cuts_le_small_k (k : ℕ) (hk : 3 ≤ k) (C : Finset ℂ) :
    (C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D)).card ≤
      (k * C.card + 1) ^ 6 := by
  let E : Finset (ℂ × Fin k) := C ×ˢ (Finset.univ : Finset (Fin k))
  let 𝒯 : Finset (Finset (ℂ × Fin k)) :=
    E.powerset.filter (fun T => ∃ (c : ℂ) (r θ : ℝ),
      ∀ e ∈ E, (((e.1 - c) * star (edgeNormal k θ e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ))) ↔ e ∈ T)
  have h𝒯 : 𝒯.card ≤ (E.card + 1) ^ 6 := by
    refine card_edge_patterns_le k E 𝒯 ?_
    intro T hT
    have hm := Finset.mem_filter.mp hT
    exact ⟨Finset.mem_powerset.mp hm.1, hm.2⟩
  let f : Finset (ℂ × Fin k) → Finset ℂ := fun T => C.filter (fun z => ∀ j : Fin k, (z, j) ∈ T)
  have hsub : C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D) ⊆ 𝒯.image f := by
    intro D hD
    obtain ⟨hDC, P, ⟨c, r, θ, hr, rfl⟩, hP⟩ := Finset.mem_filter.mp hD
    let T : Finset (ℂ × Fin k) :=
      E.filter (fun e => ((e.1 - c) * star (edgeNormal k θ e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ)))
    refine Finset.mem_image.mpr ⟨T, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c, r, θ, ?_⟩
      intro e he
      simp [T, he]
    · ext z
      simp only [f, Finset.mem_filter]
      constructor
      · intro ⟨hzC, hall⟩
        have hzP : z ∈ regularPolygon k c r θ := by
          rw [mem_regularPolygon_iff k hk c r θ hr]
          intro j
          exact (Finset.mem_filter.mp (hall j)).2
        exact (hP z hzC).mp hzP
      · intro hzD
        have hzC : z ∈ C := (Finset.mem_powerset.mp hDC) hzD
        refine ⟨hzC, fun j => ?_⟩
        have hzP : z ∈ regularPolygon k c r θ := (hP z hzC).mpr hzD
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzC, Finset.mem_univ j⟩,
          (mem_regularPolygon_iff k hk c r θ hr z).mp hzP j⟩
  have hE : E.card = k * C.card := by
    simp [E, Finset.card_product, mul_comm]
  calc (C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D)).card
      ≤ (𝒯.image f).card := Finset.card_le_card hsub
    _ ≤ 𝒯.card := Finset.card_image_le
    _ ≤ (E.card + 1) ^ 6 := h𝒯
    _ = (k * C.card + 1) ^ 6 := by rw [hE]

end LinearEmbeddingAndDisks

section GeometricRigidity

lemma one_sub_cos_pi_div_le (k : ℕ) (hk : 3 ≤ k) :
    1 - Real.cos (Real.pi / (k : ℝ)) ≤ 5 / ((k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (k : ℝ))
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : (Real.pi / (k : ℝ)) ^ 2 / 2 ≤ 5 / ((k : ℝ) ^ 2) := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg (k : ℝ)]
  linarith

lemma card_near_edges (k : ℕ) (hk : 3 ≤ k) (w0 : ℂ) (R : ℕ) :
    (Finset.univ.filter (fun j : Fin k => ‖edgeNormal k 0 j - w0‖ ≤ (R : ℝ) / (k : ℝ))).card ≤
      2 * R + 1 := by
  classical
  let J := Finset.univ.filter (fun j : Fin k => ‖edgeNormal k 0 j - w0‖ ≤ (R : ℝ) / (k : ℝ))
  change J.card ≤ 2 * R + 1
  by_cases hne : J.Nonempty
  · obtain ⟨j0, hj0⟩ := hne
    have hj0_le : ‖edgeNormal k 0 j0 - w0‖ ≤ (R : ℝ) / (k : ℝ) := (Finset.mem_filter.mp hj0).2
    let shift : ℤ → Fin k := fun t => ⟨Int.toNat (((j0 : ℤ) + t) % (k : ℤ)), by
      have h1 : 0 ≤ ((j0 : ℤ) + t) % (k : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : ((j0 : ℤ) + t) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
    have hsub : J ⊆ (Finset.Icc (-(R : ℤ)) (R : ℤ)).image shift := by
      intro j hj
      have hj_le : ‖edgeNormal k 0 j - w0‖ ≤ (R : ℝ) / (k : ℝ) := (Finset.mem_filter.mp hj).2
      have htri : ‖edgeNormal k 0 j - edgeNormal k 0 j0‖ ≤ 2 * (R : ℝ) / (k : ℝ) := by
        have h1 := norm_sub_le (edgeNormal k 0 j - w0) (edgeNormal k 0 j0 - w0)
        have hrew : (edgeNormal k 0 j - w0) - (edgeNormal k 0 j0 - w0) =
            edgeNormal k 0 j - edgeNormal k 0 j0 := by ring
        rw [hrew] at h1
        linarith [show 2 * (R : ℝ) / (k : ℝ) = (R : ℝ) / (k : ℝ) + (R : ℝ) / (k : ℝ) by ring]
      let diff : ℕ := ((j : ℕ) + k - (j0 : ℕ)) % k
      have hdiff_lt : diff < k := Nat.mod_lt _ (by omega)
      let d : ℕ := min diff (k - diff)
      have hd_le_half : 2 * d ≤ k := by omega
      have hnorm_eq : ‖edgeNormal k 0 j - edgeNormal k 0 j0‖ =
          2 * Real.sin (Real.pi * (d : ℝ) / (k : ℝ)) := by
        have hkpos : (0 : ℝ) < k := by positivity
        have hsq : ‖edgeNormal k 0 j - edgeNormal k 0 j0‖ ^ 2 =
            2 * (1 - Real.cos (2 * Real.pi * (d : ℝ) / (k : ℝ))) := by
          have h1 := re_mul_star_unit (norm_edgeNormal k 0 j) (norm_edgeNormal k 0 j0)
          have hre : (edgeNormal k 0 j * star (edgeNormal k 0 j0)).re =
              Real.cos (2 * Real.pi * (d : ℝ) / (k : ℝ)) := by
            simp only [edgeNormal]
            rw [re_mul_star_exp_I]
            have hdiff_int : ∃ q : ℤ, ((j : ℕ) : ℤ) - (j0 : ℕ) = (diff : ℤ) + (k : ℤ) * q := by
              have hdm : k * (((j : ℕ) + k - (j0 : ℕ)) / k) + diff = (j : ℕ) + k - (j0 : ℕ) :=
                Nat.div_add_mod ((j : ℕ) + k - (j0 : ℕ)) k
              have hmod : (((j : ℕ) + k - (j0 : ℕ) : ℕ) : ℤ) =
                  (diff : ℤ) + (k : ℤ) * ((((j : ℕ) + k - (j0 : ℕ)) / k : ℕ) : ℤ) := by
                exact_mod_cast (by omega : (j : ℕ) + k - (j0 : ℕ) = diff + k * (((j : ℕ) + k - (j0 : ℕ)) / k))
              refine ⟨((((j : ℕ) + k - (j0 : ℕ)) / k : ℕ) : ℤ) - 1, ?_⟩
              have hsubZ : (((j : ℕ) + k - (j0 : ℕ) : ℕ) : ℤ) = (j : ℕ) + (k : ℤ) - (j0 : ℕ) := by omega
              linarith
            obtain ⟨q, hq⟩ := hdiff_int
            have hqR : ((j : ℕ) : ℝ) - (j0 : ℕ) = (diff : ℝ) + (k : ℝ) * (q : ℝ) := by exact_mod_cast hq
            have harg1 : (0 + (2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ)) -
                (0 + (2 * ((j0 : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ)) =
                2 * Real.pi * (diff : ℝ) / (k : ℝ) + (q : ℝ) * (2 * Real.pi) := by
              field_simp [hkpos.ne']
              linear_combination 2 * Real.pi * hqR
            rw [harg1, Real.cos_add_int_mul_two_pi]
            by_cases hd : diff ≤ k - diff
            · have hdeq : d = diff := Nat.min_eq_left hd
              rw [hdeq]
            · have hdeq : d = k - diff := Nat.min_eq_right (le_of_not_ge hd)
              rw [hdeq, ← Real.cos_two_pi_sub]
              congr 1
              have hcast : ((k - diff : ℕ) : ℝ) = (k : ℝ) - (diff : ℝ) := Nat.cast_sub hdiff_lt.le
              rw [hcast]
              field_simp [hkpos.ne']
          linarith
        have hsin_sq : (2 * Real.sin (Real.pi * (d : ℝ) / (k : ℝ))) ^ 2 =
            2 * (1 - Real.cos (2 * Real.pi * (d : ℝ) / (k : ℝ))) := by
          have hdouble : 2 * Real.pi * (d : ℝ) / (k : ℝ) = 2 * (Real.pi * (d : ℝ) / (k : ℝ)) := by ring
          rw [hdouble, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (Real.pi * (d : ℝ) / (k : ℝ))]
        have hsin_nn : 0 ≤ Real.sin (Real.pi * (d : ℝ) / (k : ℝ)) := by
          apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          rw [div_le_iff₀ hkpos]
          have hdR : (d : ℝ) ≤ k := by exact_mod_cast (by omega : d ≤ k)
          nlinarith [Real.pi_pos]
        nlinarith [norm_nonneg (edgeNormal k 0 j - edgeNormal k 0 j0)]
      have hd_le_R : d ≤ R := by
        have hkpos : (0 : ℝ) < k := by positivity
        have harg_le : Real.pi * (d : ℝ) / (k : ℝ) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
          have : (2 : ℝ) * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd_le_half
          nlinarith [Real.pi_pos]
        have hsin_lb : 2 / Real.pi * (Real.pi * (d : ℝ) / (k : ℝ)) ≤
            Real.sin (Real.pi * (d : ℝ) / (k : ℝ)) :=
          Real.mul_le_sin (by positivity) harg_le
        have h4 : 4 * (d : ℝ) / (k : ℝ) ≤ 2 * (R : ℝ) / (k : ℝ) := by
          have hsimp : 2 * (2 / Real.pi * (Real.pi * (d : ℝ) / (k : ℝ))) = 4 * (d : ℝ) / (k : ℝ) := by
            field_simp [Real.pi_pos.ne', hkpos.ne']; ring
          linarith
        have hdR : (4 : ℝ) * (d : ℝ) ≤ 2 * (R : ℝ) := by
          have := (div_le_div_iff_of_pos_right hkpos).mp h4
          linarith
        have : (d : ℝ) ≤ (R : ℝ) := by linarith
        exact_mod_cast this
      by_cases hcase : diff ≤ k - diff
      · have hdeq : d = diff := Nat.min_eq_left hcase
        refine Finset.mem_image.mpr ⟨(diff : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        apply Fin.ext
        change Int.toNat (((j0 : ℤ) + (diff : ℤ)) % (k : ℤ)) = (j : ℕ)
        have hmod : (((j0 : ℤ) + (diff : ℤ)) % (k : ℤ)) = (j : ℤ) := by
          have h1 : (((j0 : ℕ) + diff) % k) = (j : ℕ) := by
            have h2 : ((j0 : ℕ) + ((j : ℕ) + k - (j0 : ℕ))) % k = (j : ℕ) := by
              have : (j0 : ℕ) + ((j : ℕ) + k - (j0 : ℕ)) = (j : ℕ) + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
            simpa [diff, Nat.add_mod] using h2
          exact_mod_cast h1
        rw [hmod]
        exact Int.toNat_natCast (j : ℕ)
      · have hdeq : d = k - diff := Nat.min_eq_right (le_of_not_ge hcase)
        refine Finset.mem_image.mpr ⟨-((k - diff : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        apply Fin.ext
        change Int.toNat (((j0 : ℤ) + -((k - diff : ℕ) : ℤ)) % (k : ℤ)) = (j : ℕ)
        have hmod : (((j0 : ℤ) + -((k - diff : ℕ) : ℤ)) % (k : ℤ)) = (j : ℤ) := by
          have h1 : ((j0 : ℤ) + (diff : ℤ)) % (k : ℤ) = (j : ℤ) := by
            have h2 : (((j0 : ℕ) + diff) % k) = (j : ℕ) := by
              have h3 : ((j0 : ℕ) + ((j : ℕ) + k - (j0 : ℕ))) % k = (j : ℕ) := by
                have : (j0 : ℕ) + ((j : ℕ) + k - (j0 : ℕ)) = (j : ℕ) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
              simpa [diff, Nat.add_mod] using h3
            exact_mod_cast h2
          have h2 : (j0 : ℤ) + -((k - diff : ℕ) : ℤ) = (j0 : ℤ) + (diff : ℤ) + (k : ℤ) * (-1) := by
            have hcast : ((k - diff : ℕ) : ℤ) = (k : ℤ) - (diff : ℤ) := by omega
            linarith
          rw [h2, Int.add_mul_emod_self_left, h1]
        rw [hmod]
        exact Int.toNat_natCast (j : ℕ)
    calc J.card ≤ ((Finset.Icc (-(R : ℤ)) (R : ℤ)).image shift).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_image_le
      _ = 2 * R + 1 := by
          rw [Int.card_Icc]
          omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma three_unit_im_eq_prod {a b q : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hq : ‖q‖ = 1) :
    2 * |((b - a) * star (q - a)).im| = ‖b - a‖ * ‖q - a‖ * ‖q - b‖ := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hst : ∀ z : ℂ, ‖z‖ = 1 → star z = z⁻¹ := by
    intro z hz
    have hmul : z * star z = 1 := by
      change z * starRingEnd ℂ z = 1
      rw [Complex.mul_conj]
      have : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
      simp [this]
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    exact mul_left_cancel₀ hz0 (hmul.trans (mul_inv_cancel₀ hz0).symm)
  let X : ℂ := (b - a) * star (q - a)
  have hX_sub : X - star X = (b - q) * (b - a) * (a - q) / (a * b * q) := by
    have h1 : star X = (q - a) * star (b - a) := by
      simp only [X, star_mul, star_star]
    rw [h1]
    simp only [X, star_sub, hst a ha, hst b hb, hst q hq]
    field_simp [ha0, hb0, hq0]
    ring
  have hnorm_lhs : ‖X - star X‖ = 2 * |X.im| := by
    have hrew : X - star X = ((2 * X.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · change (X - starRingEnd ℂ X).re = _; simp
      · change (X - starRingEnd ℂ X).im = _; simp; ring
    rw [hrew, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnorm_rhs : ‖(b - q) * (b - a) * (a - q) / (a * b * q)‖ = ‖b - a‖ * ‖q - a‖ * ‖q - b‖ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, ha, hb, hq, mul_one, mul_one, div_one]
    rw [norm_sub_rev b q, norm_sub_rev a q]
    ring
  rw [← hnorm_lhs, hX_sub, hnorm_rhs]

/-- Radial projection onto circle of radius `r` around `c` moves a point in the width-`ε` annulus by `≤ 5r/k^2`. -/
lemma annulus_radial_proj_dist (k : ℕ) (hk : 20000 < k) (c : ℂ) (r : ℝ) (hr : 0 < r)
    {p : ℂ} (hp : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖p - c‖ ∧ ‖p - c‖ ≤ r) :
    ‖(c + (r : ℂ) * ((p - c) / (‖p - c‖ : ℂ))) - p‖ ≤ 5 * r / ((k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hε : 1 - Real.cos (Real.pi / (k : ℝ)) ≤ 5 / ((k : ℝ) ^ 2) := one_sub_cos_pi_div_le k (by omega)
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have : 5 / ((k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith
    linarith
  have hppos : 0 < ‖p - c‖ := by nlinarith [hp.1]
  have hrew : (c + (r : ℂ) * ((p - c) / (‖p - c‖ : ℂ))) - p =
      ((r - ‖p - c‖ : ℝ) : ℂ) * ((p - c) / (‖p - c‖ : ℂ)) := by
    have hpne : (‖p - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hppos.ne'
    push_cast; field_simp [hpne]; ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hp.2])]
  have hunit : ‖(p - c) / (‖p - c‖ : ℂ)‖ = 1 := by
    simp [Complex.norm_real, div_self hppos.ne']
  rw [hunit, mul_one]
  have h1 : r - ‖p - c‖ ≤ r * (1 - Real.cos (Real.pi / (k : ℝ))) := by linarith [hp.1]
  have h2 : r * (1 - Real.cos (Real.pi / (k : ℝ))) ≤ r * (5 / ((k : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hε hr.le
  linarith [show r * (5 / ((k : ℝ) ^ 2)) = 5 * r / ((k : ℝ) ^ 2) by ring]

/-- Two-sided area identity for three points in an annulus `r * cos(π/k) ≤ ‖p - c‖ ≤ r`. -/
lemma annulus_area_bounds (k : ℕ) (hk : 20000 < k) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (u v w : ℂ)
    (hu : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖u - c‖ ∧ ‖u - c‖ ≤ r)
    (hv : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖v - c‖ ∧ ‖v - c‖ ≤ r)
    (hw : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r)
    (hD_vu : ‖v - u‖ ≤ ‖u - w‖)
    (hs_vu : 500 * r / (k : ℝ) ≤ ‖v - u‖) (hs_vw : 500 * r / (k : ℝ) ≤ ‖v - w‖) :
    (9 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) ≤ 2 * |((v - u) * star (w - u)).im| ∧
    2 * |((v - u) * star (w - u)).im| ≤ (11 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hε : 1 - Real.cos (Real.pi / (k : ℝ)) ≤ 5 / ((k : ℝ) ^ 2) := one_sub_cos_pi_div_le k (by omega)
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have : 5 / ((k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith
    linarith
  have huc_pos : 0 < ‖u - c‖ := by nlinarith [hu.1]
  have hvc_pos : 0 < ‖v - c‖ := by nlinarith [hv.1]
  have hwc_pos : 0 < ‖w - c‖ := by nlinarith [hw.1]
  let a : ℂ := (u - c) / (‖u - c‖ : ℂ)
  let b : ℂ := (v - c) / (‖v - c‖ : ℂ)
  let q : ℂ := (w - c) / (‖w - c‖ : ℂ)
  have ha : ‖a‖ = 1 := by simp [a, Complex.norm_real, div_self huc_pos.ne']
  have hb : ‖b‖ = 1 := by simp [b, Complex.norm_real, div_self hvc_pos.ne']
  have hq : ‖q‖ = 1 := by simp [q, Complex.norm_real, div_self hwc_pos.ne']
  let u' : ℂ := c + (r : ℂ) * a
  let v' : ℂ := c + (r : ℂ) * b
  let w' : ℂ := c + (r : ℂ) * q
  have hdu : ‖u' - u‖ ≤ 5 * r / ((k : ℝ) ^ 2) := annulus_radial_proj_dist k hk c r hr hu
  have hdv : ‖v' - v‖ ≤ 5 * r / ((k : ℝ) ^ 2) := annulus_radial_proj_dist k hk c r hr hv
  have hdw : ‖w' - w‖ ≤ 5 * r / ((k : ℝ) ^ 2) := annulus_radial_proj_dist k hk c r hr hw
  have h10 : 5 * r / ((k : ℝ) ^ 2) + 5 * r / ((k : ℝ) ^ 2) = 10 * r / ((k : ℝ) ^ 2) := by ring
  have hshift_le : 10 * r / ((k : ℝ) ^ 2) ≤ (1 / 1000 : ℝ) * (500 * r / (k : ℝ)) := by
    have h1 : 10 * r / ((k : ℝ) ^ 2) * (k : ℝ) = 10 * r / (k : ℝ) := by field_simp [hkpos.ne']
    have h2 : (1 / 1000 : ℝ) * (500 * r / (k : ℝ)) * (k : ℝ) = r / 2 := by field_simp [hkpos.ne']; ring
    have h3 : 10 * r / (k : ℝ) ≤ r / 2 := by
      rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]; nlinarith
    nlinarith
  have hD_lb : 500 * r / (k : ℝ) ≤ ‖w - u‖ := by rw [norm_sub_rev]; linarith
  have hvu_diff : ‖(v' - u') - (v - u)‖ ≤ 10 * r / ((k : ℝ) ^ 2) := by
    have h1 := norm_sub_le (v' - v) (u' - u)
    rw [show (v' - u') - (v - u) = (v' - v) - (u' - u) by ring]; linarith
  have hwu_diff : ‖(w' - u') - (w - u)‖ ≤ 10 * r / ((k : ℝ) ^ 2) := by
    have h1 := norm_sub_le (w' - w) (u' - u)
    rw [show (w' - u') - (w - u) = (w' - w) - (u' - u) by ring]; linarith
  have hwv_diff : ‖(w' - v') - (w - v)‖ ≤ 10 * r / ((k : ℝ) ^ 2) := by
    have h1 := norm_sub_le (w' - w) (v' - v)
    rw [show (w' - v') - (w - v) = (w' - w) - (v' - v) by ring]; linarith
  have hvu_b : (99 / 100 : ℝ) * ‖v - u‖ ≤ ‖v' - u'‖ ∧ ‖v' - u'‖ ≤ (101 / 100 : ℝ) * ‖v - u‖ := by
    have h1 := abs_norm_sub_norm_le (v' - u') (v - u)
    have h2 : |‖v' - u'‖ - ‖v - u‖| ≤ (1 / 1000 : ℝ) * ‖v - u‖ := by linarith [h1.trans hvu_diff]
    rw [abs_le] at h2; constructor <;> linarith
  have hwu_b : (99 / 100 : ℝ) * ‖w - u‖ ≤ ‖w' - u'‖ ∧ ‖w' - u'‖ ≤ (101 / 100 : ℝ) * ‖w - u‖ := by
    have h1 := abs_norm_sub_norm_le (w' - u') (w - u)
    have h2 : |‖w' - u'‖ - ‖w - u‖| ≤ (1 / 1000 : ℝ) * ‖w - u‖ := by linarith [h1.trans hwu_diff]
    rw [abs_le] at h2; constructor <;> linarith
  have hwv_b : (99 / 100 : ℝ) * ‖w - v‖ ≤ ‖w' - v'‖ ∧ ‖w' - v'‖ ≤ (101 / 100 : ℝ) * ‖w - v‖ := by
    have h1 := abs_norm_sub_norm_le (w' - v') (w - v)
    have hswv : 500 * r / (k : ℝ) ≤ ‖w - v‖ := by rw [norm_sub_rev]; exact hs_vw
    have h2 : |‖w' - v'‖ - ‖w - v‖| ≤ (1 / 1000 : ℝ) * ‖w - v‖ := by linarith [h1.trans hwv_diff]
    rw [abs_le] at h2; constructor <;> linarith
  have hexact : 2 * |((v' - u') * star (w' - u')).im| = ‖v' - u'‖ * ‖w' - u'‖ * ‖w' - v'‖ / r := by
    have h1 : v' - u' = (r : ℂ) * (b - a) := by simp [u', v']; ring
    have h2 : w' - u' = (r : ℂ) * (q - a) := by simp [u', w']; ring
    have h3 : w' - v' = (r : ℂ) * (q - b) := by simp [v', w']; ring
    have him : ((v' - u') * star (w' - u')).im = r ^ 2 * ((b - a) * star (q - a)).im := by
      rw [h1, h2]
      have hrew : (r : ℂ) * (b - a) * star ((r : ℂ) * (q - a)) =
          ((r ^ 2 : ℝ) : ℂ) * ((b - a) * star (q - a)) := by
        rw [star_mul]
        have hsr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
        rw [hsr]; push_cast; ring
      rw [hrew, Complex.im_ofReal_mul]
    rw [him, abs_mul, abs_of_pos (sq_pos_of_pos hr), h1, h2, h3,
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hunit := three_unit_im_eq_prod ha hb hq
    have hgoal : 2 * (r ^ 2 * |((b - a) * star (q - a)).im|) =
        r ^ 2 * (2 * |((b - a) * star (q - a)).im|) := by ring
    rw [hgoal, hunit]
    field_simp [hr.ne']
  have him_diff : |((v' - u') * star (w' - u')).im - ((v - u) * star (w - u)).im| ≤
      21 * r / ((k : ℝ) ^ 2) * ‖w - u‖ := by
    have hsub : ((v' - u') * star (w' - u')).im - ((v - u) * star (w - u)).im =
        (((v' - u') - (v - u)) * star (w' - u') + (v - u) * star ((w' - u') - (w - u))).im := by
      have : (v' - u') * star (w' - u') - (v - u) * star (w - u) =
          ((v' - u') - (v - u)) * star (w' - u') + (v - u) * star ((w' - u') - (w - u)) := by
        simp only [star_sub]; ring
      rw [← Complex.sub_im, this]
    rw [hsub]
    calc |(((v' - u') - (v - u)) * star (w' - u') + (v - u) * star ((w' - u') - (w - u))).im|
        ≤ ‖((v' - u') - (v - u)) * star (w' - u') + (v - u) * star ((w' - u') - (w - u))‖ :=
          Complex.abs_im_le_norm _
      _ ≤ ‖((v' - u') - (v - u)) * star (w' - u')‖ + ‖(v - u) * star ((w' - u') - (w - u))‖ :=
          norm_add_le _ _
      _ = ‖(v' - u') - (v - u)‖ * ‖w' - u'‖ + ‖v - u‖ * ‖(w' - u') - (w - u)‖ := by
          rw [norm_mul, norm_mul, norm_star, norm_star]
      _ ≤ (10 * r / ((k : ℝ) ^ 2)) * ((101 / 100 : ℝ) * ‖w - u‖) +
          ‖w - u‖ * (10 * r / ((k : ℝ) ^ 2)) := by
          have hvu_le_wu : ‖v - u‖ ≤ ‖w - u‖ := by rw [norm_sub_rev w u]; exact hD_vu
          refine add_le_add (mul_le_mul hvu_diff hwu_b.2 (norm_nonneg _) (by positivity))
            (mul_le_mul hvu_le_wu hwu_diff (norm_nonneg _) (norm_nonneg _))
      _ ≤ 21 * r / ((k : ℝ) ^ 2) * ‖w - u‖ := by
          have hrk : 0 ≤ r / ((k : ℝ) ^ 2) * ‖w - u‖ := by positivity
          linarith [show (10 * r / ((k : ℝ) ^ 2)) * ((101 / 100 : ℝ) * ‖w - u‖) +
            ‖w - u‖ * (10 * r / ((k : ℝ) ^ 2)) = (201 / 10 : ℝ) * (r / ((k : ℝ) ^ 2) * ‖w - u‖) by ring,
            show 21 * r / ((k : ℝ) ^ 2) * ‖w - u‖ = 21 * (r / ((k : ℝ) ^ 2) * ‖w - u‖) by ring]
  have hprod_lb : 42 * r / ((k : ℝ) ^ 2) * ‖w - u‖ ≤
      (1 / 100 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) := by
    have hswv : 500 * r / (k : ℝ) ≤ ‖w - v‖ := by rw [norm_sub_rev]; exact hs_vw
    have hmul : (500 * r / (k : ℝ)) * (500 * r / (k : ℝ)) ≤ ‖v - u‖ * ‖w - v‖ :=
      mul_le_mul hs_vu hswv (by positivity) (norm_nonneg _)
    have hkey : 42 * r / ((k : ℝ) ^ 2) ≤ (1 / 100 : ℝ) * ((500 * r / (k : ℝ)) * (500 * r / (k : ℝ)) / r) := by
      have hrhs : (1 / 100 : ℝ) * ((500 * r / (k : ℝ)) * (500 * r / (k : ℝ)) / r) = 2500 * r / ((k : ℝ) ^ 2) := by
        field_simp [hr.ne', hkpos.ne']; ring
      rw [hrhs]
      have : (0 : ℝ) ≤ r / ((k : ℝ) ^ 2) := by positivity
      linarith [show 42 * r / ((k : ℝ) ^ 2) = 42 * (r / ((k : ℝ) ^ 2)) by ring,
                show 2500 * r / ((k : ℝ) ^ 2) = 2500 * (r / ((k : ℝ) ^ 2)) by ring]
    have hkey2 : 42 * r / ((k : ℝ) ^ 2) ≤ (1 / 100 : ℝ) * (‖v - u‖ * ‖w - v‖ / r) :=
      hkey.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul hr.le) (by norm_num))
    have hkey3 := mul_le_mul_of_nonneg_right hkey2 (norm_nonneg (w - u))
    linarith [show (1 / 100 : ℝ) * (‖v - u‖ * ‖w - v‖ / r) * ‖w - u‖ =
        (1 / 100 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) by ring]
  have hprod_b : (97 / 100 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) ≤
      ‖v' - u'‖ * ‖w' - u'‖ * ‖w' - v'‖ / r ∧
      ‖v' - u'‖ * ‖w' - u'‖ * ‖w' - v'‖ / r ≤
      (104 / 100 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) := by
    have hlo : (99 / 100 : ℝ) ^ 3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) ≤ ‖v' - u'‖ * ‖w' - u'‖ * ‖w' - v'‖ := by
      have h12 := mul_le_mul hvu_b.1 hwu_b.1 (by positivity) (by positivity)
      have h123 := mul_le_mul h12 hwv_b.1 (by positivity) (by positivity)
      linarith
    have hhi : ‖v' - u'‖ * ‖w' - u'‖ * ‖w' - v'‖ ≤ (101 / 100 : ℝ) ^ 3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by
      have h12 := mul_le_mul hvu_b.2 hwu_b.2 (norm_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hwv_b.2 (norm_nonneg _) (by positivity)
      linarith
    have hP_nn : 0 ≤ ‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r := by positivity
    constructor
    · have h1 : (97 / 100 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) ≤
          (99 / 100 : ℝ) ^ 3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) :=
        mul_le_mul_of_nonneg_right (by norm_num) hP_nn
      have h2 : (99 / 100 : ℝ) ^ 3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) ≤
          ‖v' - u'‖ * ‖w' - u'‖ * ‖w' - v'‖ / r := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlo hr.le
      exact h1.trans h2
    · have h1 : ‖v' - u'‖ * ‖w' - u'‖ * ‖w' - v'‖ / r ≤
          (101 / 100 : ℝ) ^ 3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hhi hr.le
      have h2 : (101 / 100 : ℝ) ^ 3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) ≤
          (104 / 100 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) :=
        mul_le_mul_of_nonneg_right (by norm_num) hP_nn
      exact h1.trans h2
  have habs : |(2 * |((v' - u') * star (w' - u')).im|) - (2 * |((v - u) * star (w - u)).im|)| ≤
      42 * r / ((k : ℝ) ^ 2) * ‖w - u‖ := by
    have h1 := abs_abs_sub_abs_le_abs_sub ((v' - u') * star (w' - u')).im ((v - u) * star (w - u)).im
    have h2 : (2 * |((v' - u') * star (w' - u')).im|) - (2 * |((v - u) * star (w - u)).im|) =
        2 * (|((v' - u') * star (w' - u')).im| - |((v - u) * star (w - u)).im|) := by ring
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [h1.trans him_diff,
      show 2 * (21 * r / ((k : ℝ) ^ 2) * ‖w - u‖) = 42 * r / ((k : ℝ) ^ 2) * ‖w - u‖ by ring]
  rw [hexact, abs_le] at habs
  constructor <;> linarith

/-- Helper: inner product bound between two points in the intersection of two width-`ε` annuli. -/
lemma annulus_dot_bound (k : ℕ) (hk : 20000 < k)
    (c0 c : ℂ) (r0 r : ℝ) (hr0 : 0 < r0) (hr : 0 < r) (hr_le : r ≤ 2 * r0)
    {p q : ℂ}
    (hp0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖p - c0‖ ∧ ‖p - c0‖ ≤ r0)
    (hq0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖q - c0‖ ∧ ‖q - c0‖ ≤ r0)
    (hp : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖p - c‖ ∧ ‖p - c‖ ≤ r)
    (hq : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖q - c‖ ∧ ‖q - c‖ ≤ r) :
    |((p - q) * star (c - c0)).re| ≤ 25 * r0 ^ 2 / ((k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hε : 1 - Real.cos (Real.pi / (k : ℝ)) ≤ 5 / ((k : ℝ) ^ 2) := one_sub_cos_pi_div_le k (by omega)
  have hcos_lb : (99 / 100 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have : 5 / ((k : ℝ) ^ 2) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]; nlinarith
    linarith
  have hdiff_id : (‖q - c‖ ^ 2 - ‖q - c0‖ ^ 2) - (‖p - c‖ ^ 2 - ‖p - c0‖ ^ 2) =
      2 * ((p - q) * star (c - c0)).re := by
    have hsq : ∀ x y : ℂ, ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := fun x y => by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hsq q c, hsq q c0, hsq p c, hsq p c0]
    change _ = 2 * ((p - q) * starRingEnd ℂ (c - c0)).re
    simp [Complex.mul_re]; ring
  have hcos_sq : 1 - Real.cos (Real.pi / (k : ℝ)) ^ 2 ≤ 10 / ((k : ℝ) ^ 2) := by
    have hcos_le1 : Real.cos (Real.pi / (k : ℝ)) ≤ 1 := Real.cos_le_one _
    have h1 : (1 - Real.cos (Real.pi / (k : ℝ))) * (1 + Real.cos (Real.pi / (k : ℝ))) ≤
        (5 / ((k : ℝ) ^ 2)) * 2 :=
      mul_le_mul hε (by linarith) (by linarith) (by positivity)
    linarith [show 1 - Real.cos (Real.pi / (k : ℝ)) ^ 2 =
      (1 - Real.cos (Real.pi / (k : ℝ))) * (1 + Real.cos (Real.pi / (k : ℝ))) by ring,
      show (5 / ((k : ℝ) ^ 2)) * 2 = 10 / ((k : ℝ) ^ 2) by ring]
  have hband : ∀ (ctr : ℂ) (R : ℝ) (_hR : 0 < R) (x : ℂ),
      (R * Real.cos (Real.pi / (k : ℝ)) ≤ ‖x - ctr‖ ∧ ‖x - ctr‖ ≤ R) →
      R ^ 2 - 10 * R ^ 2 / ((k : ℝ) ^ 2) ≤ ‖x - ctr‖ ^ 2 ∧ ‖x - ctr‖ ^ 2 ≤ R ^ 2 := by
    intro ctr R _hR x hx
    constructor
    · have hsq : (R * Real.cos (Real.pi / (k : ℝ))) ^ 2 ≤ ‖x - ctr‖ ^ 2 :=
        sq_le_sq' (by nlinarith [norm_nonneg (x - ctr)]) hx.1
      have : R ^ 2 - 10 * R ^ 2 / ((k : ℝ) ^ 2) ≤ R ^ 2 * Real.cos (Real.pi / (k : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcos_sq (sq_nonneg R)
        linarith [show R ^ 2 * (10 / ((k : ℝ) ^ 2)) = 10 * R ^ 2 / ((k : ℝ) ^ 2) by ring]
      linarith [show (R * Real.cos (Real.pi / (k : ℝ))) ^ 2 = R ^ 2 * Real.cos (Real.pi / (k : ℝ)) ^ 2 by ring]
    · exact sq_le_sq' (by linarith [norm_nonneg (x - ctr)]) hx.2
  have hp0b := hband c0 r0 hr0 p hp0
  have hq0b := hband c0 r0 hr0 q hq0
  have hpb := hband c r hr p hp
  have hqb := hband c r hr q hq
  have hr2_le : r ^ 2 ≤ 4 * r0 ^ 2 := by nlinarith
  have hdiv_le : 10 * r ^ 2 / ((k : ℝ) ^ 2) ≤ 40 * r0 ^ 2 / ((k : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h50 : 10 * r0 ^ 2 / ((k : ℝ) ^ 2) + 40 * r0 ^ 2 / ((k : ℝ) ^ 2) =
      2 * (25 * r0 ^ 2 / ((k : ℝ) ^ 2)) := by ring
  rw [abs_le]
  constructor <;> linarith [hdiff_id, hp0b.1, hp0b.2, hq0b.1, hq0b.2, hpb.1, hpb.2, hqb.1, hqb.2, hdiv_le, h50]

/-- Helper: normalizing a ratio of two points in the same annulus changes it by at most `1 / k`. -/
lemma annulus_unit_ratio_err (k : ℕ) (hk : 20000 < k) (R : ℝ) (hR : 0 < R) {p q : ℂ}
    (hp : R * Real.cos (Real.pi / (k : ℝ)) ≤ ‖p‖ ∧ ‖p‖ ≤ R)
    (hq : R * Real.cos (Real.pi / (k : ℝ)) ≤ ‖q‖ ∧ ‖q‖ ≤ R) :
    ‖(p / (‖p‖ : ℂ)) / (q / (‖q‖ : ℂ)) - p / q‖ ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hε : 1 - Real.cos (Real.pi / (k : ℝ)) ≤ 5 / ((k : ℝ) ^ 2) := one_sub_cos_pi_div_le k (by omega)
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have : 5 / ((k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith
    linarith
  have hp_pos : 0 < ‖p‖ := by nlinarith [hp.1]
  have hq_pos : 0 < ‖q‖ := by nlinarith [hq.1]
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hrew : (p / (‖p‖ : ℂ)) / (q / (‖q‖ : ℂ)) - p / q =
      ((‖q‖ / ‖p‖ - 1 : ℝ) : ℂ) * (p / q) := by
    have hpC : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    have hqC : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    push_cast; field_simp [hpC, hqC, hq_ne]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div]
  have hsimp : |‖q‖ / ‖p‖ - 1| * (‖p‖ / ‖q‖) = |‖q‖ - ‖p‖| / ‖q‖ := by
    have h1 : ‖q‖ / ‖p‖ - 1 = (‖q‖ - ‖p‖) / ‖p‖ := by field_simp [hp_pos.ne']
    rw [h1, abs_div, abs_of_pos hp_pos]
    field_simp [hp_pos.ne', hq_pos.ne']
  rw [hsimp]
  have hdiff_pq : |‖q‖ - ‖p‖| ≤ 5 * R / ((k : ℝ) ^ 2) := by
    rw [abs_le]
    have hRε : R * (1 - Real.cos (Real.pi / (k : ℝ))) ≤ 5 * R / ((k : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hε hR.le
      linarith [show R * (5 / ((k : ℝ) ^ 2)) = 5 * R / ((k : ℝ) ^ 2) by ring]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have hq_lb' : R / 2 ≤ ‖q‖ := by nlinarith [hq.1]
  calc |‖q‖ - ‖p‖| / ‖q‖
      ≤ (5 * R / ((k : ℝ) ^ 2)) / (R / 2) :=
        div_le_div₀ (by positivity) hdiff_pq (by positivity) hq_lb'
    _ = 10 / ((k : ℝ) ^ 2) := by field_simp [hR.ne', hkpos.ne']; ring
    _ ≤ 1 / (k : ℝ) := by rw [div_le_div_iff₀ (by positivity) hkpos]; nlinarith

/-- Center-displacement bound `‖c - c0‖ * ‖w - u‖ ≤ (6/10) * r0^2 / k` in Case 2. -/
lemma rigidity_center_bound (k : ℕ) (hk : 20000 < k)
    (c0 c : ℂ) (r0 r : ℝ) (hr0 : 0 < r0) (hr : 0 < r) (hr_le : r ≤ 2 * r0)
    (u v w : ℂ)
    (hu0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖u - c0‖ ∧ ‖u - c0‖ ≤ r0)
    (hv0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖v - c0‖ ∧ ‖v - c0‖ ≤ r0)
    (hw0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖w - c0‖ ∧ ‖w - c0‖ ≤ r0)
    (hu : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖u - c‖ ∧ ‖u - c‖ ≤ r)
    (hv : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖v - c‖ ∧ ‖v - c‖ ≤ r)
    (hw : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r)
    (hD_vu : ‖v - u‖ ≤ ‖u - w‖)
    (hs0_vu : 500 * r0 / (k : ℝ) ≤ ‖v - u‖) (hs0_vw : 500 * r0 / (k : ℝ) ≤ ‖v - w‖) :
    ‖c - c0‖ * ‖w - u‖ ≤ (6 / 10 : ℝ) * r0 ^ 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hA0 := annulus_area_bounds k hk c0 r0 hr0 u v w hu0 hv0 hw0 hD_vu hs0_vu hs0_vw
  let D : ℝ := ‖w - u‖
  have hD_eq : D = ‖u - w‖ := norm_sub_rev w u
  have hDpos : 0 < D := by
    have : 0 < 500 * r0 / (k : ℝ) := by positivity
    linarith
  let e1 : ℂ := (w - u) / (D : ℂ)
  have he1 : ‖e1‖ = 1 := by
    rw [show e1 = (w - u) / (D : ℂ) from rfl, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hDpos.le, div_self hDpos.ne']
  let δc : ℂ := (c - c0) * star e1
  have hδc_norm : ‖c - c0‖ = ‖δc‖ := by simp [δc, he1]
  have hα_le : |δc.re| ≤ 25 * r0 ^ 2 / (((k : ℝ) ^ 2) * D) := by
    have h1 := annulus_dot_bound k hk c0 c r0 r hr0 hr hr_le hw0 hu0 hw hu
    have hrew : ((w - u) * star (c - c0)).re = D * δc.re := by
      have hwue : w - u = (D : ℂ) * e1 := by
        dsimp only [e1]
        exact (mul_div_cancel₀ (w - u) (Complex.ofReal_ne_zero.mpr hDpos.ne')).symm
      rw [hwue, mul_assoc, Complex.re_ofReal_mul]
      change D * (e1 * starRingEnd ℂ (c - c0)).re = D * ((c - c0) * starRingEnd ℂ e1).re
      congr 1; simp [Complex.mul_re]; ring
    rw [hrew, abs_mul, abs_of_pos hDpos] at h1
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)).mp h1
    linarith
  let vuRot : ℂ := (v - u) * star e1
  have hvu_re_le : |vuRot.re| ≤ D := by
    calc |vuRot.re| ≤ ‖vuRot‖ := Complex.abs_re_le_norm _
      _ = ‖v - u‖ := by simp [vuRot, he1]
      _ ≤ D := by linarith
  have hvu_im_lb : (225 / 2 : ℝ) * D / (k : ℝ) ≤ |vuRot.im| := by
    have him_eq : vuRot.im = ((v - u) * star (w - u)).im / D := by
      have he1s : star e1 = star (w - u) / (D : ℂ) := by simp [e1, star_div₀]
      rw [show vuRot = (v - u) * star (w - u) / (D : ℂ) by simp [vuRot, he1s, mul_div_assoc]]
      rw [div_eq_mul_inv, show ((D : ℂ))⁻¹ = ((D⁻¹ : ℝ) : ℂ) by simp, mul_comm, Complex.im_ofReal_mul]
      ring
    rw [him_eq, abs_div, abs_of_pos hDpos]
    have htri : D ≤ ‖v - u‖ + ‖w - v‖ := by
      calc D = ‖w - u‖ := rfl
        _ = ‖(w - v) + (v - u)‖ := by congr 1; ring
        _ ≤ ‖w - v‖ + ‖v - u‖ := norm_add_le _ _
        _ = ‖v - u‖ + ‖w - v‖ := add_comm _ _
    have hs_prod : (500 * r0 / (k : ℝ)) * (D / 2) ≤ ‖v - u‖ * ‖w - v‖ := by
      have hswv : 500 * r0 / (k : ℝ) ≤ ‖w - v‖ := by rw [norm_sub_rev]; exact hs0_vw
      by_cases hbig : D / 2 ≤ ‖v - u‖
      · calc (500 * r0 / (k : ℝ)) * (D / 2) = (D / 2) * (500 * r0 / (k : ℝ)) := mul_comm _ _
          _ ≤ ‖v - u‖ * ‖w - v‖ := mul_le_mul hbig hswv (by positivity) (norm_nonneg _)
      · exact mul_le_mul hs0_vu (by linarith) (by positivity) (norm_nonneg _)
    have hA_lb : (9 / 10 : ℝ) * ((500 * r0 / (k : ℝ)) * (D / 2) * D / r0) ≤
        2 * |((v - u) * star (w - u)).im| := by
      have h1 : (500 * r0 / (k : ℝ)) * (D / 2) * D / r0 ≤ ‖v - u‖ * D * ‖w - v‖ / r0 := by
        apply div_le_div_of_nonneg_right _ hr0.le
        have := mul_le_mul_of_nonneg_right hs_prod hDpos.le
        linarith
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hA0.1
    rw [le_div_iff₀ hDpos]
    have hsimp : (9 / 10 : ℝ) * ((500 * r0 / (k : ℝ)) * (D / 2) * D / r0) =
        2 * ((225 / 2 : ℝ) * D / (k : ℝ) * D) := by
      field_simp [hr0.ne', hkpos.ne']; ring
    linarith
  have hβ_le : |δc.im| * |vuRot.im| ≤ 50 * r0 ^ 2 / ((k : ℝ) ^ 2) := by
    have h1 := annulus_dot_bound k hk c0 c r0 r hr0 hr hr_le hv0 hu0 hv hu
    have hrew : ((v - u) * star (c - c0)).re = vuRot.re * δc.re + vuRot.im * δc.im := by
      have hprod : (v - u) * star (c - c0) = vuRot * star δc := by
        simp only [vuRot, δc, star_mul, star_star]
        have he1_mul : star e1 * e1 = 1 := by
          change starRingEnd ℂ e1 * e1 = 1
          rw [mul_comm, Complex.mul_conj]
          have : Complex.normSq e1 = 1 := by rw [← Complex.sq_norm, he1, one_pow]
          simp [this]
        calc (v - u) * star (c - c0) = (v - u) * (star e1 * e1) * star (c - c0) := by rw [he1_mul, mul_one]
          _ = (v - u) * star e1 * (e1 * star (c - c0)) := by ring
      rw [hprod]
      change (vuRot * starRingEnd ℂ δc).re = _
      simp [Complex.mul_re]
    rw [hrew] at h1
    have htri : |vuRot.im * δc.im| ≤ |vuRot.re * δc.re + vuRot.im * δc.im| + |vuRot.re * δc.re| := by
      have := abs_sub (vuRot.re * δc.re + vuRot.im * δc.im) (vuRot.re * δc.re)
      simpa using this
    have hre_bd : |vuRot.re * δc.re| ≤ 25 * r0 ^ 2 / ((k : ℝ) ^ 2) := by
      rw [abs_mul]
      calc |vuRot.re| * |δc.re|
          ≤ D * (25 * r0 ^ 2 / (((k : ℝ) ^ 2) * D)) :=
            mul_le_mul hvu_re_le hα_le (abs_nonneg _) hDpos.le
        _ = 25 * r0 ^ 2 / ((k : ℝ) ^ 2) := by field_simp [hDpos.ne', hkpos.ne']
    rw [abs_mul, mul_comm] at htri
    linarith [show 25 * r0 ^ 2 / ((k : ℝ) ^ 2) + 25 * r0 ^ 2 / ((k : ℝ) ^ 2) =
      50 * r0 ^ 2 / ((k : ℝ) ^ 2) by ring]
  have hβD_le : |δc.im| * D ≤ (1 / 2 : ℝ) * r0 ^ 2 / (k : ℝ) := by
    have hmul : |δc.im| * ((225 / 2 : ℝ) * D / (k : ℝ)) ≤ 50 * r0 ^ 2 / ((k : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left hvu_im_lb (abs_nonneg _)).trans hβ_le
    have h2 : (225 / 2 : ℝ) * (|δc.im| * D) / (k : ℝ) ≤ 50 * r0 ^ 2 / ((k : ℝ) ^ 2) := by
      linarith [show |δc.im| * ((225 / 2 : ℝ) * D / (k : ℝ)) = (225 / 2 : ℝ) * (|δc.im| * D) / (k : ℝ) by ring]
    have h3 : (225 / 2 : ℝ) * (|δc.im| * D) ≤ 50 * r0 ^ 2 / (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2 hkpos.le
      have hl : (225 / 2 : ℝ) * (|δc.im| * D) / (k : ℝ) * (k : ℝ) = (225 / 2 : ℝ) * (|δc.im| * D) := by
        field_simp [hkpos.ne']
      have hr' : 50 * r0 ^ 2 / ((k : ℝ) ^ 2) * (k : ℝ) = 50 * r0 ^ 2 / (k : ℝ) := by
        field_simp [hkpos.ne']
      linarith
    have : 0 ≤ r0 ^ 2 / (k : ℝ) := by positivity
    linarith [show 50 * r0 ^ 2 / (k : ℝ) = 50 * (r0 ^ 2 / (k : ℝ)) by ring,
              show (1 / 2 : ℝ) * r0 ^ 2 / (k : ℝ) = (1 / 2 : ℝ) * (r0 ^ 2 / (k : ℝ)) by ring]
  have hαD_le : |δc.re| * D ≤ (1 / 10 : ℝ) * r0 ^ 2 / (k : ℝ) := by
    have h1 : |δc.re| * D ≤ 25 * r0 ^ 2 / ((k : ℝ) ^ 2) := by
      calc |δc.re| * D ≤ (25 * r0 ^ 2 / (((k : ℝ) ^ 2) * D)) * D :=
            mul_le_mul_of_nonneg_right hα_le hDpos.le
        _ = 25 * r0 ^ 2 / ((k : ℝ) ^ 2) := by field_simp [hDpos.ne', hkpos.ne']
    have h2 : 25 * r0 ^ 2 / ((k : ℝ) ^ 2) ≤ (1 / 10 : ℝ) * r0 ^ 2 / (k : ℝ) := by
      have hmul : (25 : ℝ) * (r0 ^ 2 * (k : ℝ)) ≤ (1 / 10 : ℝ) * (k : ℝ) * (r0 ^ 2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [div_le_div_iff₀ (by positivity) hkpos]
      linarith [show (1 / 10 : ℝ) * (k : ℝ) * (r0 ^ 2 * (k : ℝ)) = (1 / 10 : ℝ) * r0 ^ 2 * (k : ℝ) ^ 2 by ring,
                show (25 : ℝ) * (r0 ^ 2 * (k : ℝ)) = 25 * r0 ^ 2 * (k : ℝ) by ring]
    linarith
  have hδ_le : ‖δc‖ ≤ |δc.re| + |δc.im| := Complex.norm_le_abs_re_add_abs_im δc
  calc ‖c - c0‖ * D = ‖δc‖ * D := by rw [hδc_norm]
    _ ≤ (|δc.re| + |δc.im|) * D := mul_le_mul_of_nonneg_right hδ_le hDpos.le
    _ = |δc.re| * D + |δc.im| * D := add_mul _ _ _
    _ ≤ (6 / 10 : ℝ) * r0 ^ 2 / (k : ℝ) := by
        linarith [show (1 / 10 : ℝ) * r0 ^ 2 / (k : ℝ) + (1 / 2 : ℝ) * r0 ^ 2 / (k : ℝ) =
          (6 / 10 : ℝ) * r0 ^ 2 / (k : ℝ) by ring]

/-- Master Geometric Rigidity Lemma (Case 2). -/
lemma rigidity_ratio_bound (k : ℕ) (hk : 20000 < k)
    (c0 c : ℂ) (r0 r : ℝ) (hr0 : 0 < r0) (hr : 0 < r)
    (u v w z : ℂ)
    (hu0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖u - c0‖ ∧ ‖u - c0‖ ≤ r0)
    (hv0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖v - c0‖ ∧ ‖v - c0‖ ≤ r0)
    (hw0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖w - c0‖ ∧ ‖w - c0‖ ≤ r0)
    (hz0 : r0 * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c0‖ ∧ ‖z - c0‖ ≤ r0)
    (hu : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖u - c‖ ∧ ‖u - c‖ ≤ r)
    (hv : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖v - c‖ ∧ ‖v - c‖ ≤ r)
    (hw : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r)
    (hz : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r)
    (hD_vu : ‖v - u‖ ≤ ‖u - w‖) (hD_zu : ‖z - u‖ ≤ ‖u - w‖)
    (hs0_vu : 500 * r0 / (k : ℝ) ≤ ‖v - u‖) (hs0_vw : 500 * r0 / (k : ℝ) ≤ ‖v - w‖)
    (hs_vu : 500 * r / (k : ℝ) ≤ ‖v - u‖) (hs_vw : 500 * r / (k : ℝ) ≤ ‖v - w‖) :
    ‖((z - c) / (‖z - c‖ : ℂ)) / ((u - c) / (‖u - c‖ : ℂ)) -
      ((z - c0) / (‖z - c0‖ : ℂ)) / ((u - c0) / (‖u - c0‖ : ℂ))‖ ≤ 10 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hε : 1 - Real.cos (Real.pi / (k : ℝ)) ≤ 5 / ((k : ℝ) ^ 2) := one_sub_cos_pi_div_le k (by omega)
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have : 5 / ((k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith
    linarith
  have hA0 := annulus_area_bounds k hk c0 r0 hr0 u v w hu0 hv0 hw0 hD_vu hs0_vu hs0_vw
  have hA := annulus_area_bounds k hk c r hr u v w hu hv hw hD_vu hs_vu hs_vw
  have hP_pos : 0 < ‖v - u‖ * ‖w - u‖ * ‖w - v‖ := by
    have h1 : 0 < ‖v - u‖ := by linarith [show 0 < 500 * r0 / (k : ℝ) by positivity]
    have h2 : 0 < ‖w - u‖ := by rw [norm_sub_rev]; linarith
    have h3 : 0 < ‖w - v‖ := by rw [norm_sub_rev]; linarith [show 0 < 500 * r0 / (k : ℝ) by positivity]
    positivity
  have hr_le : r ≤ 2 * r0 := by
    have h1 : (9 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r0) ≤
        (11 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) := hA0.1.trans hA.2
    have h1' : ((9 / 10 : ℝ) / r0) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) ≤
        ((11 / 10 : ℝ) / r) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by
      linarith [show (9 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r0) =
        ((9 / 10 : ℝ) / r0) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) by ring,
        show (11 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) =
        ((11 / 10 : ℝ) / r) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) by ring]
    have h2 : (9 / 10 : ℝ) / r0 ≤ (11 / 10 : ℝ) / r := le_of_mul_le_mul_right h1' hP_pos
    rw [div_le_div_iff₀ hr0 hr] at h2; linarith
  have hr_ge : r0 / 2 ≤ r := by
    have h1 : (9 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) ≤
        (11 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r0) := hA.1.trans hA0.2
    have h1' : ((9 / 10 : ℝ) / r) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) ≤
        ((11 / 10 : ℝ) / r0) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by
      linarith [show (9 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r) =
        ((9 / 10 : ℝ) / r) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) by ring,
        show (11 / 10 : ℝ) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖ / r0) =
        ((11 / 10 : ℝ) / r0) * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) by ring]
    have h2 : (9 / 10 : ℝ) / r ≤ (11 / 10 : ℝ) / r0 := le_of_mul_le_mul_right h1' hP_pos
    rw [div_le_div_iff₀ hr hr0] at h2; linarith
  have hcD := rigidity_center_bound k hk c0 c r0 r hr0 hr hr_le u v w hu0 hv0 hw0 hu hv hw hD_vu hs0_vu hs0_vw
  have hcz : ‖c - c0‖ * ‖z - u‖ ≤ (6 / 10 : ℝ) * r0 ^ 2 / (k : ℝ) := by
    have hle : ‖z - u‖ ≤ ‖w - u‖ := by rw [norm_sub_rev w u]; exact hD_zu
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans hcD
  have hu0_lb : r0 / 2 ≤ ‖u - c0‖ := by
    have := mul_le_mul_of_nonneg_left hcos_lb hr0.le; linarith [hu0.1]
  have hu_lb : r0 / 4 ≤ ‖u - c‖ := by
    have h1 : r / 2 ≤ r * Real.cos (Real.pi / (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hcos_lb hr.le; linarith
    linarith [hu.1, hr_ge, h1]
  have hu0_ne : u - c0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu_ne : u - c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hquot_id : (z - c) / (u - c) - (z - c0) / (u - c0) =
      (c - c0) * (z - u) / ((u - c0) * (u - c)) := by
    field_simp [hu0_ne, hu_ne]; ring
  have hquot_bd : ‖(z - c) / (u - c) - (z - c0) / (u - c0)‖ ≤ 5 / (k : ℝ) := by
    rw [hquot_id, norm_div, norm_mul, norm_mul]
    have hden : r0 ^ 2 / 8 ≤ ‖u - c0‖ * ‖u - c‖ := by
      have := mul_le_mul hu0_lb hu_lb (by positivity) (by positivity); linarith
    calc ‖c - c0‖ * ‖z - u‖ / (‖u - c0‖ * ‖u - c‖)
        ≤ ((6 / 10 : ℝ) * r0 ^ 2 / (k : ℝ)) / (r0 ^ 2 / 8) :=
          div_le_div₀ (by positivity) hcz (by positivity) hden
      _ = (48 / 10 : ℝ) / (k : ℝ) := by field_simp [hr0.ne', hkpos.ne']; ring
      _ ≤ 5 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) hkpos.le
  have herr1 := annulus_unit_ratio_err k hk r hr hz hu
  have herr0 := annulus_unit_ratio_err k hk r0 hr0 hz0 hu0
  let A : ℂ := ((z - c) / (‖z - c‖ : ℂ)) / ((u - c) / (‖u - c‖ : ℂ))
  let B : ℂ := (z - c) / (u - c)
  let C1 : ℂ := (z - c0) / (u - c0)
  let D1 : ℂ := ((z - c0) / (‖z - c0‖ : ℂ)) / ((u - c0) / (‖u - c0‖ : ℂ))
  have htri : ‖A - D1‖ ≤ ‖A - B‖ + ‖B - C1‖ + ‖C1 - D1‖ := by
    have h1 : ‖A - D1‖ ≤ ‖(A - B) + (B - C1)‖ + ‖C1 - D1‖ := by
      rw [show A - D1 = (A - B) + (B - C1) + (C1 - D1) by ring]; exact norm_add_le _ _
    have h2 := norm_add_le (A - B) (B - C1)
    linarith
  have herr0' : ‖C1 - D1‖ ≤ 1 / (k : ℝ) := by rw [norm_sub_rev]; exact herr0
  change ‖A - D1‖ ≤ 10 / (k : ℝ)
  have h1 : ‖A - B‖ ≤ 1 / (k : ℝ) := herr1
  have h2 : ‖B - C1‖ ≤ 5 / (k : ℝ) := hquot_bd
  have h7 : 1 / (k : ℝ) + 5 / (k : ℝ) + 1 / (k : ℝ) ≤ 10 / (k : ℝ) := by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith [show 5 / (k : ℝ) = 5 * (1 / (k : ℝ)) by ring,
              show 10 / (k : ℝ) = 10 * (1 / (k : ℝ)) by ring]
  linarith

end GeometricRigidity

section MainBound

open Classical

/-- Case 1 single-cluster bound: points within `s ≤ 500 * r / k` of `p0` yield at most `(1100 * C.card + 1)^6` cuts. -/
lemma card_cuts_cluster (k : ℕ) (hk : 20000 < k) (C B S : Finset ℂ) (p0 : ℂ) (s : ℝ)
    (hBC : B ⊆ C) (hSB : S ⊆ B) (hp0B : p0 ∈ B) (hSclose : ∀ z ∈ S, ‖z - p0‖ ≤ s) :
    (S.powerset.filter (fun Ds => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
      s ≤ 500 * r / (k : ℝ) ∧
      (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
      (∀ z ∈ S, z ∈ regularPolygon k c r θ ↔ z ∈ Ds))).card ≤ (1100 * C.card + 1) ^ 6 := by
  have hk3 : 3 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hε : 1 - Real.cos (Real.pi / (k : ℝ)) ≤ 5 / ((k : ℝ) ^ 2) := one_sub_cos_pi_div_le k hk3
  have hcos_lb : (99 / 100 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have : 5 / ((k : ℝ) ^ 2) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]; nlinarith
    linarith
  let Jsmall : Finset (Fin k) :=
    Finset.univ.filter (fun j : Fin k => ‖edgeNormal k 0 j - edgeNormal k 0 ⟨0, by omega⟩‖ ≤ (520 : ℝ) / (k : ℝ))
  have hJsmall_card : Jsmall.card ≤ 1041 := by
    have := card_near_edges k hk3 (edgeNormal k 0 ⟨0, by omega⟩) 520
    simpa [Jsmall] using this
  let E : Finset (ℂ × Fin k) := S ×ˢ Jsmall
  let 𝒯 : Finset (Finset (ℂ × Fin k)) :=
    E.powerset.filter (fun T => ∃ (c : ℂ) (r θ : ℝ),
      ∀ e ∈ E, (((e.1 - c) * star (edgeNormal k θ e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ))) ↔ e ∈ T)
  have h𝒯 : 𝒯.card ≤ (E.card + 1) ^ 6 := by
    refine card_edge_patterns_le k E 𝒯 ?_
    intro T hT
    have hm := Finset.mem_filter.mp hT
    exact ⟨Finset.mem_powerset.mp hm.1, hm.2⟩
  let proj : Finset (ℂ × Fin k) → Finset ℂ := fun T => S.filter (fun z => ∀ j ∈ Jsmall, (z, j) ∈ T)
  have hsub : S.powerset.filter (fun Ds => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
      s ≤ 500 * r / (k : ℝ) ∧
      (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
      (∀ z ∈ S, z ∈ regularPolygon k c r θ ↔ z ∈ Ds)) ⊆ 𝒯.image proj := by
    intro Ds hDs
    obtain ⟨hDS, c, r, θ, hr, hs_le, hband, hiff⟩ := Finset.mem_filter.mp hDs
    have hp0_b := hband p0 hp0B
    have hp0_pos : 0 < ‖p0 - c‖ := by nlinarith [hp0_b.1]
    let a0 : ℂ := (p0 - c) / (‖p0 - c‖ : ℂ)
    have ha0 : ‖a0‖ = 1 := by simp [a0, Complex.norm_real, div_self hp0_pos.ne']
    obtain ⟨θ', hPeq, hθ'⟩ := exists_aligned_theta k hk3 c r θ ha0
    let T : Finset (ℂ × Fin k) :=
      E.filter (fun e => ((e.1 - c) * star (edgeNormal k θ' e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ)))
    refine Finset.mem_image.mpr ⟨T, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c, r, θ', ?_⟩
      intro e he; simp [T, he]
    · ext z
      simp only [proj, Finset.mem_filter]
      constructor
      · intro ⟨hzS, hall⟩
        have hzP : z ∈ regularPolygon k c r θ' := by
          rw [mem_regularPolygon_iff k hk3 c r θ' hr]
          intro j
          by_cases hj : j ∈ Jsmall
          · exact (Finset.mem_filter.mp (hall j hj)).2
          · have hzb := hband z (hSB hzS)
            have hzpos : 0 < ‖z - c‖ := by nlinarith [hzb.1]
            have hzc : z ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hzpos)
            apply edge_auto_satisfied k hk3 c r θ' hzc hzb.2 j
            by_contra hlt
            push Not at hlt
            apply hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
            have hrot_eq : ‖edgeNormal k 0 j - edgeNormal k 0 ⟨0, by omega⟩‖ =
                ‖edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩‖ := by
              have hm : ∀ i : Fin k, edgeNormal k θ' i = Complex.exp ((θ' : ℂ) * Complex.I) * edgeNormal k 0 i := by
                intro i; simp only [edgeNormal, ← Complex.exp_add]; congr 1; push_cast; ring
              rw [hm j, hm ⟨0, by omega⟩, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            rw [hrot_eq]
            let az : ℂ := (z - c) / (‖z - c‖ : ℂ)
            have haz_a0 : ‖az - a0‖ ≤ 506 / (k : ℝ) := by
              have h1 : ‖(z - c) - (p0 - c)‖ ≤ 500 * r / (k : ℝ) := by
                have : (z - c) - (p0 - c) = z - p0 := by ring
                rw [this]; exact (hSclose z hzS).trans hs_le
              have h2 : az - a0 = ((z - c) - (p0 - c)) / (‖z - c‖ : ℂ) +
                  ((‖p0 - c‖ - ‖z - c‖ : ℝ) : ℂ) / (‖z - c‖ : ℂ) * a0 := by
                have h1ne : (‖z - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzpos.ne'
                have h2ne : (‖p0 - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0_pos.ne'
                simp only [az, a0]; push_cast; field_simp [h1ne, h2ne]; ring
              rw [h2]
              have hdiff_r : |‖p0 - c‖ - ‖z - c‖| ≤ 5 * r / ((k : ℝ) ^ 2) := by
                rw [abs_le]
                have hRε : r * (1 - Real.cos (Real.pi / (k : ℝ))) ≤ 5 * r / ((k : ℝ) ^ 2) := by
                  have := mul_le_mul_of_nonneg_left hε hr.le
                  linarith [show r * (5 / ((k : ℝ) ^ 2)) = 5 * r / ((k : ℝ) ^ 2) by ring]
                constructor <;> linarith [hp0_b.1, hp0_b.2, hzb.1, hzb.2]
              have hzb_lb : (99 / 100 : ℝ) * r ≤ ‖z - c‖ := by nlinarith [hzb.1]
              have hterm2 : ‖((‖p0 - c‖ - ‖z - c‖ : ℝ) : ℂ) / (‖z - c‖ : ℂ) * a0‖ =
                  |‖p0 - c‖ - ‖z - c‖| / ‖z - c‖ := by
                rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                  Real.norm_of_nonneg hzpos.le, ha0, mul_one]
              have hterm1 : ‖((z - c) - (p0 - c)) / (‖z - c‖ : ℂ)‖ = ‖(z - c) - (p0 - c)‖ / ‖z - c‖ := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzpos.le]
              calc ‖((z - c) - (p0 - c)) / (‖z - c‖ : ℂ) +
                      ((‖p0 - c‖ - ‖z - c‖ : ℝ) : ℂ) / (‖z - c‖ : ℂ) * a0‖
                  ≤ ‖((z - c) - (p0 - c)) / (‖z - c‖ : ℂ)‖ +
                      ‖((‖p0 - c‖ - ‖z - c‖ : ℝ) : ℂ) / (‖z - c‖ : ℂ) * a0‖ := norm_add_le _ _
                _ = ‖(z - c) - (p0 - c)‖ / ‖z - c‖ + |‖p0 - c‖ - ‖z - c‖| / ‖z - c‖ := by
                    rw [hterm1, hterm2]
                _ ≤ (500 * r / (k : ℝ)) / ((99 / 100 : ℝ) * r) +
                    (5 * r / ((k : ℝ) ^ 2)) / ((99 / 100 : ℝ) * r) := by
                    refine add_le_add (div_le_div₀ (by positivity) h1 (by positivity) hzb_lb)
                      (div_le_div₀ (by positivity) hdiff_r (by positivity) hzb_lb)
                _ ≤ 506 / (k : ℝ) := by
                    have ht1 : (500 * r / (k : ℝ)) / ((99 / 100 : ℝ) * r) = (50000 / 99 : ℝ) / (k : ℝ) := by
                      field_simp [hr.ne', hkpos.ne']; ring
                    have ht2 : (5 * r / ((k : ℝ) ^ 2)) / ((99 / 100 : ℝ) * r) = (500 / 99 : ℝ) / ((k : ℝ) ^ 2) := by
                      field_simp [hr.ne', hkpos.ne']; ring
                    rw [ht1, ht2]
                    have ht3 : (500 / 99 : ℝ) / ((k : ℝ) ^ 2) ≤ (1 / 2 : ℝ) / (k : ℝ) := by
                      rw [div_le_div_iff₀ (by positivity) hkpos]; nlinarith
                    have ht4 : (50000 / 99 : ℝ) / (k : ℝ) ≤ (1011 / 2 : ℝ) / (k : ℝ) :=
                      div_le_div_of_nonneg_right (by norm_num) hkpos.le
                    linarith [show (1011 / 2 : ℝ) / (k : ℝ) + (1 / 2 : ℝ) / (k : ℝ) = 506 / (k : ℝ) by ring]
            have hpi : Real.pi < 3.15 := Real.pi_lt_d2
            have htri3 : ‖edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩‖ ≤
                ‖edgeNormal k θ' j - az‖ + ‖az - a0‖ + ‖a0 - edgeNormal k θ' ⟨0, by omega⟩‖ := by
              have h1 : ‖edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩‖ ≤
                  ‖(edgeNormal k θ' j - az) + (az - a0)‖ + ‖a0 - edgeNormal k θ' ⟨0, by omega⟩‖ := by
                rw [show edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩ =
                  (edgeNormal k θ' j - az) + (az - a0) + (a0 - edgeNormal k θ' ⟨0, by omega⟩) by ring]
                exact norm_add_le _ _
              have h2 := norm_add_le (edgeNormal k θ' j - az) (az - a0)
              linarith
            have hlt' : ‖edgeNormal k θ' j - az‖ < Real.pi / (k : ℝ) := by rw [norm_sub_rev]; exact hlt
            have hθ'' : ‖a0 - edgeNormal k θ' ⟨0, by omega⟩‖ ≤ 2 * Real.pi / (k : ℝ) := by
              rw [norm_sub_rev]; exact hθ'
            have h3pi : 3 * Real.pi / (k : ℝ) ≤ 10 / (k : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hkpos.le
            linarith [show Real.pi / (k : ℝ) + 2 * Real.pi / (k : ℝ) = 3 * Real.pi / (k : ℝ) by ring,
                      show 10 / (k : ℝ) + 506 / (k : ℝ) ≤ 520 / (k : ℝ) by
                        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hkpos.le]
        rw [hPeq] at hzP
        exact (hiff z hzS).mp hzP
      · intro hzDs
        have hzS : z ∈ S := (Finset.mem_powerset.mp hDS) hzDs
        refine ⟨hzS, fun j hj => ?_⟩
        have hzP : z ∈ regularPolygon k c r θ' := by rw [hPeq]; exact (hiff z hzS).mpr hzDs
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzS, hj⟩,
          (mem_regularPolygon_iff k hk3 c r θ' hr z).mp hzP j⟩
  have hE_le : E.card ≤ 1100 * C.card := by
    have hSC : S.card ≤ C.card := Finset.card_le_card (hSB.trans hBC)
    calc E.card = S.card * Jsmall.card := Finset.card_product _ _
      _ ≤ C.card * 1041 := Nat.mul_le_mul hSC hJsmall_card
      _ ≤ 1100 * C.card := by omega
  calc (S.powerset.filter _).card
      ≤ (𝒯.image proj).card := Finset.card_le_card hsub
    _ ≤ 𝒯.card := Finset.card_image_le
    _ ≤ (E.card + 1) ^ 6 := h𝒯
    _ ≤ (1100 * C.card + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6

/-- Case 2 rigid-band bound: at most `(50 * C.card + 1)^6` cuts when `500 * r / k < s`. -/
lemma card_cuts_case2 (k : ℕ) (hk : 20000 < k) (C B : Finset ℂ) (u v w : ℂ)
    (hBC : B ⊆ C) (huB : u ∈ B) (hvB : v ∈ B) (hwB : w ∈ B)
    (huw_max : ∀ p ∈ B ×ˢ B, ‖p.1 - p.2‖ ≤ ‖u - w‖) :
    (B.powerset.filter (fun Db => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
      500 * r / (k : ℝ) < min ‖v - u‖ ‖v - w‖ ∧
      (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
      (∀ z ∈ B, z ∈ regularPolygon k c r θ ↔ z ∈ Db))).card ≤ (50 * C.card + 1) ^ 6 := by
  have hk3 : 3 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (k : ℝ)) := by
    have hε := one_sub_cos_pi_div_le k hk3
    have : 5 / ((k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith
    linarith
  let ℱ2 := B.powerset.filter (fun Db => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
    500 * r / (k : ℝ) < min ‖v - u‖ ‖v - w‖ ∧
    (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
    (∀ z ∈ B, z ∈ regularPolygon k c r θ ↔ z ∈ Db))
  change ℱ2.card ≤ (50 * C.card + 1) ^ 6
  by_cases h2ne : ℱ2.Nonempty
  · obtain ⟨Db0, hDb0⟩ := h2ne
    obtain ⟨_, c0, r0, _, hr0, hs0, hband0, _⟩ := Finset.mem_filter.mp hDb0
    have hu0_b := hband0 u huB
    have hu0_pos : 0 < ‖u - c0‖ := by nlinarith [hu0_b.1]
    let uhat0 : ℂ → ℂ := fun z => ((z - c0) / (‖z - c0‖ : ℂ)) / ((u - c0) / (‖u - c0‖ : ℂ))
    let J0 : ℂ → Finset (Fin k) := fun z =>
      Finset.univ.filter (fun j : Fin k => ‖edgeNormal k 0 j - edgeNormal k 0 ⟨0, by omega⟩ * uhat0 z‖ ≤ (22 : ℝ) / (k : ℝ))
    have hJ0_card : ∀ z : ℂ, (J0 z).card ≤ 45 := fun z => by
      have := card_near_edges k hk3 (edgeNormal k 0 ⟨0, by omega⟩ * uhat0 z) 22
      simpa [J0] using this
    let E2 : Finset (ℂ × Fin k) := B.biUnion (fun z => (J0 z).image (fun j => (z, j)))
    have hE2_card : E2.card ≤ 50 * C.card := by
      calc E2.card ≤ ∑ z ∈ B, ((J0 z).image (fun j => (z, j))).card := Finset.card_biUnion_le
        _ ≤ ∑ z ∈ B, (J0 z).card := Finset.sum_le_sum (fun z _ => Finset.card_image_le)
        _ ≤ ∑ _z ∈ B, 45 := Finset.sum_le_sum (fun z _ => hJ0_card z)
        _ = B.card * 45 := by simp
        _ ≤ C.card * 45 := Nat.mul_le_mul_right 45 (Finset.card_le_card hBC)
        _ ≤ 50 * C.card := by omega
    let 𝒯2 : Finset (Finset (ℂ × Fin k)) :=
      E2.powerset.filter (fun T => ∃ (c : ℂ) (r θ : ℝ),
        ∀ e ∈ E2, (((e.1 - c) * star (edgeNormal k θ e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ))) ↔ e ∈ T)
    have h𝒯2 : 𝒯2.card ≤ (E2.card + 1) ^ 6 := by
      refine card_edge_patterns_le k E2 𝒯2 ?_
      intro T hT
      have hm := Finset.mem_filter.mp hT
      exact ⟨Finset.mem_powerset.mp hm.1, hm.2⟩
    let proj2 : Finset (ℂ × Fin k) → Finset ℂ := fun T => B.filter (fun z => ∀ j ∈ J0 z, (z, j) ∈ T)
    have hsub2 : ℱ2 ⊆ 𝒯2.image proj2 := by
      intro Db hDb
      obtain ⟨hDB, c, r, θ, hr, hs_gt, hband, hiff⟩ := Finset.mem_filter.mp hDb
      have hub := hband u huB
      have hu_pos : 0 < ‖u - c‖ := by nlinarith [hub.1]
      let au : ℂ := (u - c) / (‖u - c‖ : ℂ)
      have hau : ‖au‖ = 1 := by simp [au, Complex.norm_real, div_self hu_pos.ne']
      obtain ⟨θ', hPeq, hθ'⟩ := exists_aligned_theta k hk3 c r θ hau
      let T : Finset (ℂ × Fin k) :=
        E2.filter (fun e => ((e.1 - c) * star (edgeNormal k θ' e.2)).re ≤ r * Real.cos (Real.pi / (k : ℝ)))
      refine Finset.mem_image.mpr ⟨T, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c, r, θ', ?_⟩
        intro e he; simp [T, he]
      · ext z
        simp only [proj2, Finset.mem_filter]
        constructor
        · intro ⟨hzB, hall⟩
          have hzP : z ∈ regularPolygon k c r θ' := by
            rw [mem_regularPolygon_iff k hk3 c r θ' hr]
            intro j
            by_cases hj : j ∈ J0 z
            · exact (Finset.mem_filter.mp (hall j hj)).2
            · have hzb := hband z hzB
              have hzpos : 0 < ‖z - c‖ := by nlinarith [hzb.1]
              have hzc : z ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hzpos)
              apply edge_auto_satisfied k hk3 c r θ' hzc hzb.2 j
              by_contra hlt
              push Not at hlt
              apply hj
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
              have hD_vu : ‖v - u‖ ≤ ‖u - w‖ := huw_max (v, u) (Finset.mem_product.mpr ⟨hvB, huB⟩)
              have hD_zu : ‖z - u‖ ≤ ‖u - w‖ := huw_max (z, u) (Finset.mem_product.mpr ⟨hzB, huB⟩)
              have hs0_vu : 500 * r0 / (k : ℝ) ≤ ‖v - u‖ := le_trans hs0.le (min_le_left _ _)
              have hs0_vw : 500 * r0 / (k : ℝ) ≤ ‖v - w‖ := le_trans hs0.le (min_le_right _ _)
              have hs_vu : 500 * r / (k : ℝ) ≤ ‖v - u‖ := le_trans hs_gt.le (min_le_left _ _)
              have hs_vw : 500 * r / (k : ℝ) ≤ ‖v - w‖ := le_trans hs_gt.le (min_le_right _ _)
              have hrig := rigidity_ratio_bound k hk c0 c r0 r hr0 hr u v w z
                hu0_b (hband0 v hvB) (hband0 w hwB) (hband0 z hzB)
                hub (hband v hvB) (hband w hwB) hzb
                hD_vu hD_zu hs0_vu hs0_vw hs_vu hs_vw
              let az : ℂ := (z - c) / (‖z - c‖ : ℂ)
              have hrot_eq : ‖edgeNormal k 0 j - edgeNormal k 0 ⟨0, by omega⟩ * uhat0 z‖ =
                  ‖edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z‖ := by
                have hm : ∀ i : Fin k, edgeNormal k θ' i = Complex.exp ((θ' : ℂ) * Complex.I) * edgeNormal k 0 i := by
                  intro i; simp only [edgeNormal, ← Complex.exp_add]; congr 1; push_cast; ring
                rw [hm j, hm ⟨0, by omega⟩, mul_assoc, ← mul_sub, norm_mul,
                  Complex.norm_exp_ofReal_mul_I, one_mul]
              rw [hrot_eq]
              have huhat0_norm : ‖uhat0 z‖ = 1 := by
                have hz0_b := hband0 z hzB
                have hz0_pos : 0 < ‖z - c0‖ := by nlinarith [hz0_b.1]
                simp [uhat0, Complex.norm_real, div_self hz0_pos.ne', div_self hu0_pos.ne']
              have h1 : ‖edgeNormal k θ' j - az‖ < Real.pi / (k : ℝ) := by rw [norm_sub_rev]; exact hlt
              have h2 : ‖az - au * uhat0 z‖ ≤ 10 / (k : ℝ) := by
                have hau_ne : au ≠ 0 := norm_pos_iff.mp (by linarith)
                have hrew : az - au * uhat0 z = au * (az / au - uhat0 z) := by field_simp [hau_ne]
                rw [hrew, norm_mul, hau, one_mul]
                exact hrig
              have h3 : ‖au * uhat0 z - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z‖ ≤ 2 * Real.pi / (k : ℝ) := by
                rw [← sub_mul, norm_mul, huhat0_norm, mul_one, norm_sub_rev]; exact hθ'
              have htri3 : ‖edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z‖ ≤
                  ‖edgeNormal k θ' j - az‖ + ‖az - au * uhat0 z‖ +
                    ‖au * uhat0 z - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z‖ := by
                have ha1 : ‖edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z‖ ≤
                    ‖(edgeNormal k θ' j - az) + (az - au * uhat0 z)‖ +
                      ‖au * uhat0 z - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z‖ := by
                  rw [show edgeNormal k θ' j - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z =
                    (edgeNormal k θ' j - az) + (az - au * uhat0 z) +
                      (au * uhat0 z - edgeNormal k θ' ⟨0, by omega⟩ * uhat0 z) by ring]
                  exact norm_add_le _ _
                have ha2 := norm_add_le (edgeNormal k θ' j - az) (az - au * uhat0 z)
                linarith
              have hpi : Real.pi < 3.15 := Real.pi_lt_d2
              have h3pi : 3 * Real.pi / (k : ℝ) ≤ 10 / (k : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hkpos.le
              linarith [show Real.pi / (k : ℝ) + 2 * Real.pi / (k : ℝ) = 3 * Real.pi / (k : ℝ) by ring,
                        show 10 / (k : ℝ) + 10 / (k : ℝ) ≤ 22 / (k : ℝ) by
                          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hkpos.le]
          rw [hPeq] at hzP
          exact (hiff z hzB).mp hzP
        · intro hzDb
          have hzB : z ∈ B := (Finset.mem_powerset.mp hDB) hzDb
          refine ⟨hzB, fun j hj => ?_⟩
          have hzP : z ∈ regularPolygon k c r θ' := by rw [hPeq]; exact (hiff z hzB).mpr hzDb
          have he2 : (z, j) ∈ E2 :=
            Finset.mem_biUnion.mpr ⟨z, hzB, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨he2, (mem_regularPolygon_iff k hk3 c r θ' hr z).mp hzP j⟩
    calc ℱ2.card ≤ (𝒯2.image proj2).card := Finset.card_le_card hsub2
      _ ≤ 𝒯2.card := Finset.card_image_le
      _ ≤ (E2.card + 1) ^ 6 := h𝒯2
      _ ≤ (50 * C.card + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  · rw [Finset.not_nonempty_iff_eq_empty.mp h2ne]
    simp

/-- Large `k > 20000` shatter-function bound. -/
lemma card_cuts_le_large_k (k : ℕ) (hk : 20000 < k) (C : Finset ℂ) :
    (C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D)).card ≤
      (C.card + 1) ^ 8 * (4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6) := by
  have hk3 : 3 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by positivity
  have hk20 : (20000 : ℝ) < k := by exact_mod_cast hk
  have hcos_pos : 0 < Real.cos (Real.pi / (k : ℝ)) := by
    have hε := one_sub_cos_pi_div_le k hk3
    have : 5 / ((k : ℝ) ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith
    linarith
  let 𝒟_in : Finset (Finset ℂ) :=
    C.powerset.filter (fun A => ∃ (c : ℂ) (r : ℝ), 0 < r ∧
      ∀ z ∈ C, ‖z - c‖ < r * Real.cos (Real.pi / (k : ℝ)) ↔ z ∈ A)
  let 𝒟_cov : Finset (Finset ℂ) :=
    C.powerset.filter (fun A => ∃ (c : ℂ) (r : ℝ), 0 < r ∧
      ∀ z ∈ C, ‖z - c‖ ≤ r ↔ z ∈ A)
  have h𝒟_in : 𝒟_in.card ≤ (C.card + 1) ^ 4 := by
    refine card_affine_halfspace_lt_cuts 3 C vDisk 𝒟_in ?_
    intro A hA
    obtain ⟨hAC, c, r, hr, hcr⟩ := Finset.mem_filter.mp hA
    refine ⟨Finset.mem_powerset.mp hAC, ![-2 * c.re, -2 * c.im, 1],
      c.re ^ 2 + c.im ^ 2 - (r * Real.cos (Real.pi / (k : ℝ))) ^ 2, fun z hz => ?_⟩
    rw [← disk_lt_iff_affine c (r * Real.cos (Real.pi / (k : ℝ))) (by positivity) z]
    exact hcr z hz
  have h𝒟_cov : 𝒟_cov.card ≤ (C.card + 1) ^ 4 := by
    refine card_affine_halfspace_le_cuts 3 C vDisk 𝒟_cov ?_
    intro A hA
    obtain ⟨hAC, c, r, hr, hcr⟩ := Finset.mem_filter.mp hA
    refine ⟨Finset.mem_powerset.mp hAC, ![-2 * c.re, -2 * c.im, 1],
      c.re ^ 2 + c.im ^ 2 - r ^ 2, fun z hz => ?_⟩
    rw [← disk_le_iff_affine c r hr.le z]
    exact hcr z hz
  have hband_bound : ∀ B : Finset ℂ, B ⊆ C →
      (B.powerset.filter (fun Db => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
        (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
        (∀ z ∈ B, z ∈ regularPolygon k c r θ ↔ z ∈ Db))).card ≤
      4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6 := by
    intro B hBC
    let ℱ_B := B.powerset.filter (fun Db => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
      (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
      (∀ z ∈ B, z ∈ regularPolygon k c r θ ↔ z ∈ Db))
    by_cases hB2 : B.card ≤ 2
    · calc ℱ_B.card ≤ B.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ B.card := Finset.card_powerset B
        _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hB2
        _ ≤ 4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6 := by omega
    · push Not at hB2
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      have hB2ne : (B ×ˢ B).Nonempty := Finset.Nonempty.product hBne hBne
      obtain ⟨⟨u, w⟩, huw_mem, huw_max⟩ :=
        Finset.exists_max_image (B ×ˢ B) (fun p => ‖p.1 - p.2‖) hB2ne
      have huB : u ∈ B := (Finset.mem_product.mp huw_mem).1
      have hwB : w ∈ B := (Finset.mem_product.mp huw_mem).2
      obtain ⟨v, hvB, hv_max⟩ :=
        Finset.exists_max_image B (fun x => min ‖x - u‖ ‖x - w‖) hBne
      let s : ℝ := min ‖v - u‖ ‖v - w‖
      let ℱ1 := B.powerset.filter (fun Db => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
        s ≤ 500 * r / (k : ℝ) ∧
        (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
        (∀ z ∈ B, z ∈ regularPolygon k c r θ ↔ z ∈ Db))
      let ℱ2 := B.powerset.filter (fun Db => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
        500 * r / (k : ℝ) < s ∧
        (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
        (∀ z ∈ B, z ∈ regularPolygon k c r θ ↔ z ∈ Db))
      have hℱ_sub : ℱ_B ⊆ ℱ1 ∪ ℱ2 := by
        intro Db hDb
        obtain ⟨hDB, c, r, θ, hr, hband, hiff⟩ := Finset.mem_filter.mp hDb
        by_cases hs : s ≤ 500 * r / (k : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hDB, c, r, θ, hr, hs, hband, hiff⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hDB, c, r, θ, hr, lt_of_not_ge hs, hband, hiff⟩)
      have hℱ1_le : ℱ1.card ≤ (1100 * C.card + 1) ^ 12 := by
        let Bu : Finset ℂ := B.filter (fun z => ‖z - u‖ ≤ ‖z - w‖)
        let Bw : Finset ℂ := B \ Bu
        have hBu_close : ∀ z ∈ Bu, ‖z - u‖ ≤ s := by
          intro z hz
          have hzB : z ∈ B := (Finset.mem_filter.mp hz).1
          have hle : ‖z - u‖ ≤ ‖z - w‖ := (Finset.mem_filter.mp hz).2
          simpa [s, min_eq_left hle] using hv_max z hzB
        have hBw_close : ∀ z ∈ Bw, ‖z - w‖ ≤ s := by
          intro z hz
          have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
          have hnot : ¬ (‖z - u‖ ≤ ‖z - w‖) := fun h =>
            (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzB, h⟩)
          simpa [s, min_eq_right (le_of_not_ge hnot)] using hv_max z hzB
        let 𝒢u := Bu.powerset.filter (fun Ds => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
          s ≤ 500 * r / (k : ℝ) ∧
          (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
          (∀ z ∈ Bu, z ∈ regularPolygon k c r θ ↔ z ∈ Ds))
        let 𝒢w := Bw.powerset.filter (fun Ds => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
          s ≤ 500 * r / (k : ℝ) ∧
          (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
          (∀ z ∈ Bw, z ∈ regularPolygon k c r θ ↔ z ∈ Ds))
        have h𝒢u := card_cuts_cluster k hk C B Bu u s hBC (Finset.filter_subset _ _) huB hBu_close
        have h𝒢w := card_cuts_cluster k hk C B Bw w s hBC Finset.sdiff_subset hwB hBw_close
        have hsub1 : ℱ1 ⊆ (𝒢u ×ˢ 𝒢w).image (fun p => p.1 ∪ p.2) := by
          intro Db hDb
          obtain ⟨hDB, c, r, θ, hr, hs_le, hband, hiff⟩ := Finset.mem_filter.mp hDb
          refine Finset.mem_image.mpr ⟨(Db ∩ Bu, Db ∩ Bw), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
              c, r, θ, hr, hs_le, hband, fun z hz => ?_⟩
            rw [Finset.mem_inter, ← hiff z (Finset.filter_subset _ _ hz)]; simp [hz]
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
              c, r, θ, hr, hs_le, hband, fun z hz => ?_⟩
            rw [Finset.mem_inter, ← hiff z (Finset.sdiff_subset hz)]; simp [hz]
          · ext z
            simp only [Finset.mem_union, Finset.mem_inter, Bu, Bw, Finset.mem_sdiff, Finset.mem_filter]
            constructor
            · rintro (⟨hzDb, _⟩ | ⟨hzDb, _⟩) <;> exact hzDb
            · intro hzDb
              have hzB : z ∈ B := (Finset.mem_powerset.mp hDB) hzDb
              by_cases hcmp : ‖z - u‖ ≤ ‖z - w‖
              · exact Or.inl ⟨hzDb, hzB, hcmp⟩
              · exact Or.inr ⟨hzDb, hzB, fun h => hcmp h.2⟩
        calc ℱ1.card ≤ ((𝒢u ×ˢ 𝒢w).image (fun p => p.1 ∪ p.2)).card := Finset.card_le_card hsub1
          _ ≤ (𝒢u ×ˢ 𝒢w).card := Finset.card_image_le
          _ = 𝒢u.card * 𝒢w.card := Finset.card_product _ _
          _ ≤ (1100 * C.card + 1) ^ 6 * (1100 * C.card + 1) ^ 6 := Nat.mul_le_mul h𝒢u h𝒢w
          _ = (1100 * C.card + 1) ^ 12 := by ring
      have hℱ2_le : ℱ2.card ≤ (50 * C.card + 1) ^ 6 :=
        card_cuts_case2 k hk C B u v w hBC huB hvB hwB huw_max
      calc ℱ_B.card ≤ (ℱ1 ∪ ℱ2).card := Finset.card_le_card hℱ_sub
        _ ≤ ℱ1.card + ℱ2.card := Finset.card_union_le _ _
        _ ≤ (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6 := Nat.add_le_add hℱ1_le hℱ2_le
        _ ≤ 4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6 := by omega
  let fiber : Finset ℂ × Finset ℂ → Finset (Finset ℂ) := fun p =>
    let B := p.2 \ p.1
    (B.powerset.filter (fun Db => ∃ (c : ℂ) (r θ : ℝ), 0 < r ∧
      (∀ z ∈ B, r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r) ∧
      (∀ z ∈ B, z ∈ regularPolygon k c r θ ↔ z ∈ Db))).image (fun Db => p.1 ∪ Db)
  have hsub_all : C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D) ⊆
      (𝒟_in ×ˢ 𝒟_cov).biUnion fiber := by
    intro D hD
    obtain ⟨hDC, P, ⟨c, r, θ, hr, rfl⟩, hP⟩ := Finset.mem_filter.mp hD
    let Ain : Finset ℂ := C.filter (fun z => ‖z - c‖ < r * Real.cos (Real.pi / (k : ℝ)))
    let Acov : Finset ℂ := C.filter (fun z => ‖z - c‖ ≤ r)
    have hAin : Ain ∈ 𝒟_in :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c, r, hr, fun z hz => by simp [Ain, hz]⟩
    have hAcov : Acov ∈ 𝒟_cov :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c, r, hr, fun z hz => by simp [Acov, hz]⟩
    refine Finset.mem_biUnion.mpr ⟨(Ain, Acov), Finset.mem_product.mpr ⟨hAin, hAcov⟩, ?_⟩
    let B := Acov \ Ain
    refine Finset.mem_image.mpr ⟨D ∩ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      c, r, θ, hr, ?_, ?_⟩, ?_⟩
    · intro z hz
      have h1 := (Finset.mem_sdiff.mp hz).1
      have h2 := (Finset.mem_sdiff.mp hz).2
      have hcov : ‖z - c‖ ≤ r := (Finset.mem_filter.mp h1).2
      have hzC : z ∈ C := (Finset.mem_filter.mp h1).1
      have hin : r * Real.cos (Real.pi / (k : ℝ)) ≤ ‖z - c‖ := by
        by_contra hlt
        push Not at hlt
        exact h2 (Finset.mem_filter.mpr ⟨hzC, hlt⟩)
      exact ⟨hin, hcov⟩
    · intro z hz
      have hzB : z ∈ B := hz
      have hzC : z ∈ C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzB).1).1
      rw [Finset.mem_inter, ← hP z hzC]
      exact ⟨fun h => ⟨h, hzB⟩, fun h => h.1⟩
    · ext z
      simp only [Finset.mem_union, Finset.mem_inter, B, Ain, Acov, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro (⟨hzC, hlt⟩ | ⟨hzD, _⟩)
        · exact (hP z hzC).mp (norm_le_inradius_mem k hk3 c r θ hr hlt.le)
        · exact hzD
      · intro hzD
        have hzC : z ∈ C := (Finset.mem_powerset.mp hDC) hzD
        have hzP : z ∈ regularPolygon k c r θ := (hP z hzC).mpr hzD
        have hle : ‖z - c‖ ≤ r := mem_regularPolygon_imp_norm_le k c r θ hr hzP
        by_cases hlt : ‖z - c‖ < r * Real.cos (Real.pi / (k : ℝ))
        · exact Or.inl ⟨hzC, hlt⟩
        · exact Or.inr ⟨hzD, ⟨hzC, hle⟩, fun h => hlt h.2⟩
  calc (C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D)).card
      ≤ ((𝒟_in ×ˢ 𝒟_cov).biUnion fiber).card := Finset.card_le_card hsub_all
    _ ≤ ∑ p ∈ 𝒟_in ×ˢ 𝒟_cov, (fiber p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ 𝒟_in ×ˢ 𝒟_cov, (4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp2 : p.2 ∈ 𝒟_cov := (Finset.mem_product.mp hp).2
        have hBsub : p.2 \ p.1 ⊆ C :=
          Finset.sdiff_subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1)
        exact Finset.card_image_le.trans (hband_bound (p.2 \ p.1) hBsub)
    _ = (𝒟_in ×ˢ 𝒟_cov).card * (4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6) := by simp
    _ = 𝒟_in.card * 𝒟_cov.card * (4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6) := by
        rw [Finset.card_product]
    _ ≤ ((C.card + 1) ^ 4 * (C.card + 1) ^ 4) *
          (4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h𝒟_in h𝒟_cov)
    _ = (C.card + 1) ^ 8 * (4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6) := by ring

lemma poly_lt_two_pow : ∀ n : ℕ, 1000 ≤ n → (20000 * n + 1) ^ 22 < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : 20000 * 1000 + 1 ≤ 2 ^ 25 := by norm_num
    have h2 : (20000 * 1000 + 1) ^ 22 ≤ (2 ^ 25) ^ 22 := Nat.pow_le_pow_left h1 22
    have h3 : (2 ^ 25) ^ 22 = 2 ^ (25 * 22) := (pow_mul 2 25 22).symm
    have h12 : (1 : ℕ) < 2 := by decide
    have hexp : 25 * 22 < 1000 := by decide
    have h4 : 2 ^ (25 * 22) < 2 ^ 1000 := Nat.pow_lt_pow_right h12 hexp
    exact lt_of_le_of_lt (h2.trans_eq h3) h4
  | succ m hm ih =>
    have hstep : (20000 * (m + 1) + 1) ^ 22 ≤ 2 * (20000 * m + 1) ^ 22 := by
      have hbase : (20000 * (m + 1) + 1) * 1000 ≤ 1001 * (20000 * m + 1) := by nlinarith
      have hpow : ((20000 * (m + 1) + 1) * 1000) ^ 22 ≤ (1001 * (20000 * m + 1)) ^ 22 :=
        Nat.pow_le_pow_left hbase 22
      rw [mul_pow, mul_pow] at hpow
      have hnum : (1001 : ℕ) ^ 22 ≤ 2 * (1000 : ℕ) ^ 22 := by
        have hstep1 : (1001 : ℕ) ^ 2 ≤ 1003 * 1000 := by norm_num
        have h11 : (1001 : ℕ) ^ 22 = ((1001 : ℕ) ^ 2) ^ 11 := by ring
        have h1000 : (1000 : ℕ) ^ 22 = (1000 ^ 11) * (1000 ^ 11) := by ring
        have h1003 : (1003 : ℕ) ^ 11 ≤ 2 * (1000 : ℕ) ^ 11 := by norm_num
        calc (1001 : ℕ) ^ 22 = ((1001 : ℕ) ^ 2) ^ 11 := h11
          _ ≤ (1003 * 1000) ^ 11 := Nat.pow_le_pow_left hstep1 11
          _ = 1003 ^ 11 * 1000 ^ 11 := mul_pow _ _ _
          _ ≤ (2 * 1000 ^ 11) * 1000 ^ 11 := Nat.mul_le_mul_right _ h1003
          _ = 2 * 1000 ^ 22 := by ring
      have h2 : (1001 : ℕ) ^ 22 * (20000 * m + 1) ^ 22 ≤
          2 * (1000 : ℕ) ^ 22 * (20000 * m + 1) ^ 22 := Nat.mul_le_mul_right _ hnum
      have h3 : (20000 * (m + 1) + 1) ^ 22 * (1000 : ℕ) ^ 22 ≤
          (2 * (20000 * m + 1) ^ 22) * (1000 : ℕ) ^ 22 := by
        calc (20000 * (m + 1) + 1) ^ 22 * (1000 : ℕ) ^ 22
            ≤ 2 * (1000 : ℕ) ^ 22 * (20000 * m + 1) ^ 22 := hpow.trans h2
          _ = (2 * (20000 * m + 1) ^ 22) * (1000 : ℕ) ^ 22 := by ring
      exact Nat.le_of_mul_le_mul_right h3 (by positivity)
    calc (20000 * (m + 1) + 1) ^ 22 ≤ 2 * (20000 * m + 1) ^ 22 := hstep
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (m + 1) := by ring

end MainBound

end MO419047Proof

open MO419047Proof OMA.S_mo_419047

theorem OMA.solution : type_of% @OMA.S_mo_419047.main := by
  classical
  refine ⟨999, fun k hk C hshat => ?_⟩
  by_contra hgt
  push Not at hgt
  have hn : 1000 ≤ C.card := by omega
  have hall : C.powerset = C.powerset.filter
      (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hDC => ⟨hDC, hshat D hDC⟩, fun h => h.1⟩
  have h2pow : 2 ^ C.card =
      (C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D)).card := by
    rw [← hall, Finset.card_powerset]
  have hub : (C.powerset.filter (fun D => ∃ P ∈ regularPolygons k, ∀ x ∈ C, x ∈ P ↔ x ∈ D)).card ≤
      (20000 * C.card + 1) ^ 22 := by
    by_cases hk20 : k ≤ 20000
    · calc _ ≤ (k * C.card + 1) ^ 6 := card_cuts_le_small_k k hk C
        _ ≤ (20000 * C.card + 1) ^ 6 := Nat.pow_le_pow_left (by nlinarith) 6
        _ ≤ (20000 * C.card + 1) ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
    · push Not at hk20
      have hbig := card_cuts_le_large_k k hk20 C
      let M := 20000 * C.card + 1
      have hM1 : 1 ≤ M := by omega
      have hM2 : 2 ≤ M := by omega
      have h1 : (C.card + 1) ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left (by omega) 8
      have h2 : (1100 * C.card + 1) ^ 12 ≤ M ^ 12 := Nat.pow_le_pow_left (by omega) 12
      have h3 : (50 * C.card + 1) ^ 6 ≤ M ^ 12 := by
        calc (50 * C.card + 1) ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left (by omega) 6
          _ ≤ M ^ 12 := Nat.pow_le_pow_right hM1 (by omega)
      have h4 : 4 ≤ M ^ 12 := by
        have hM4 : 4 ≤ M := by omega
        calc 4 ≤ M := hM4
          _ = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ 12 := Nat.pow_le_pow_right hM1 (by omega)
      have hsum : 4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6 ≤ M ^ 14 := by
        have h3M : 3 * M ^ 12 ≤ M ^ 2 * M ^ 12 := by
          have : 3 ≤ M ^ 2 := by nlinarith
          exact Nat.mul_le_mul_right _ this
        calc 4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6
            ≤ M ^ 12 + M ^ 12 + M ^ 12 := by omega
          _ = 3 * M ^ 12 := by ring
          _ ≤ M ^ 2 * M ^ 12 := h3M
          _ = M ^ 14 := by ring
      calc _ ≤ (C.card + 1) ^ 8 * (4 + (1100 * C.card + 1) ^ 12 + (50 * C.card + 1) ^ 6) := hbig
        _ ≤ M ^ 8 * M ^ 14 := Nat.mul_le_mul h1 hsum
        _ = M ^ 22 := by ring
  have hlt := poly_lt_two_pow C.card hn
  omega
