import OMAStatements.S_mo_265564_c2

-- Problem: Dedekind's index criterion for Z[x]/(m(x)) to be a Dedekind domain
-- Source: https://lefttosolve.com/p/mo-265564-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Polynomial
open OMA.S_mo_265564_c2

namespace OMA.Mo265564C2

private lemma add_mul_modByMonic_left {R : Type*} [CommRing R] (a b : R[X]) {g : R[X]} (hg : g.Monic) :
    (a + g * b) %ₘ g = a %ₘ g := by
  rw [add_modByMonic, self_mul_modByMonic hg, add_zero]

private lemma C_mul_modByMonic {R : Type*} [CommRing R] [Nontrivial R] (c : R) (a : R[X]) {g : R[X]} (hg : g.Monic) :
    (C c * a) %ₘ g = C c * (a %ₘ g) := by
  have hsub : C c * a = C c * (a %ₘ g) + g * (C c * (a /ₘ g)) := by
    calc C c * a = C c * (a %ₘ g + g * (a /ₘ g)) := by rw [modByMonic_add_div a g]
      _ = _ := by ring
  rw [hsub, add_mul_modByMonic_left _ _ hg, modByMonic_eq_self_iff hg]
  by_cases hc : c = 0
  · subst hc; rw [map_zero, zero_mul, degree_zero, degree_eq_natDegree hg.ne_zero]; exact WithBot.bot_lt_coe _
  · have hle : (C c * (a %ₘ g)).degree ≤ (a %ₘ g).degree := by
      calc (C c * (a %ₘ g)).degree ≤ (C c).degree + (a %ₘ g).degree := degree_mul_le _ _
        _ ≤ 0 + (a %ₘ g).degree := add_le_add degree_C_le le_rfl
        _ = (a %ₘ g).degree := zero_add _
    exact lt_of_le_of_lt hle (degree_modByMonic_lt a hg)

private lemma isIntegral_aeval_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {x : S} (hx : IsIntegral R x) (f : R[X]) : IsIntegral R (aeval x f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial]
    exact isIntegral_algebraMap.mul (hx.pow n)

private lemma quotient_mk_eq_aeval {m : ℤ[X]} (f : ℤ[X]) :
    Ideal.Quotient.mk (Ideal.span {m}) f = aeval (Ideal.Quotient.mk (Ideal.span {m}) X) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, aeval_C, aeval_X]
    congr 1

private lemma C_p_dvd_of_map_eq_zero {p : ℕ} {f : ℤ[X]}
    (h : f.map (Int.castRingHom (ZMod p)) = 0) : C (p : ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]; intro i
  have hi : (f.coeff i : ZMod p) = 0 := by
    have := congrArg (fun g : (ZMod p)[X] => g.coeff i) h
    rwa [coeff_map, coeff_zero] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff i) p).mp hi

private lemma quotient_mk_C_nat {m : ℤ[X]} (p : ℕ) :
    Ideal.Quotient.mk (Ideal.span {m}) (C (p : ℤ)) = (p : ℤ[X] ⧸ Ideal.span {m}) := by
  rw [show (C (p : ℤ) : ℤ[X]) = (p : ℤ[X]) from (map_natCast C p).symm]; exact map_natCast _ p

private lemma isIntegral_ℤ_quotient {m : ℤ[X]} (hm : m.Monic) :
    Algebra.IsIntegral ℤ (ℤ[X] ⧸ Ideal.span {m}) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx : IsIntegral ℤ (Ideal.Quotient.mk (Ideal.span {m}) X) :=
    ⟨m, hm, by
      change aeval (Ideal.Quotient.mk (Ideal.span {m}) X) m = 0
      rw [← quotient_mk_eq_aeval, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton m)⟩
  rw [quotient_mk_eq_aeval]
  exact isIntegral_aeval_of_isIntegral hx f

private lemma discr_map_of_monic {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    φ f.discr = (f.map φ).discr := by
  have hdeg : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  by_cases h0 : f.natDegree = 0
  · obtain ⟨r, rfl⟩ := natDegree_eq_zero.mp h0
    have hr : r = 1 := by simpa [Monic] using hf
    subst hr; rw [map_C, discr_C, discr_C, map_one]
  · by_cases h1 : f.natDegree = 1
    · have hf_deg : f.degree = 1 := by rw [degree_eq_natDegree hf.ne_zero, h1]; rfl
      have hmf_deg : (f.map φ).degree = 1 := by rw [degree_eq_natDegree (hf.map φ).ne_zero, hdeg, h1]; rfl
      rw [discr_of_degree_eq_one hf_deg, discr_of_degree_eq_one hmf_deg, map_one]
    · have hSylv : ∀ (m n : ℕ) (hm : m = f.natDegree - 1) (hn : n = f.natDegree) (i j : Fin (m + n)),
          (Polynomial.sylvester (f.derivative.map φ) (f.map φ) m n) i j =
            φ ((Polynomial.sylvester f.derivative f (f.natDegree - 1) f.natDegree)
              ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
        rintro _ _ rfl rfl i j
        unfold Polynomial.sylvester
        simp only [Matrix.of_apply]
        induction j using Fin.addCases with
        | left j₁ =>
          change (Fin.addCases _ _ (Fin.castAdd f.natDegree j₁)) =
            φ (Fin.addCases _ _ (Fin.castAdd f.natDegree j₁))
          simp only [Fin.addCases_left, coeff_map]; split_ifs <;> simp
        | right j₁ =>
          change (Fin.addCases _ _ (Fin.natAdd (f.natDegree - 1) j₁)) =
            φ (Fin.addCases _ _ (Fin.natAdd (f.natDegree - 1) j₁))
          simp only [Fin.addCases_right, coeff_map, coeff_derivative, map_mul, map_natCast]
          split_ifs <;> simp [map_mul, map_natCast]
      have hM : ((f.map φ).sylvesterDeriv).reindex (finCongr (by rw [hdeg])) (finCongr (by rw [hdeg])) =
          φ.mapMatrix f.sylvesterDeriv := by
        ext i j
        have hi_val : (((finCongr (by rw [hdeg]) : Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃
            Fin (f.natDegree - 1 + f.natDegree)).symm i) : ℕ) = i.val := rfl
        have hj_val : (((finCongr (by rw [hdeg]) : Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃
            Fin (f.natDegree - 1 + f.natDegree)).symm j) : ℕ) = j.val := rfl
        unfold Polynomial.sylvesterDeriv
        simp only [hdeg, h0, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_apply, Fin.ext_iff, hi_val, hj_val]
        by_cases hi : i.val = 2 * f.natDegree - 2
        · simp only [hi, ↓reduceIte]; split_ifs <;> simp
        · simp only [hi, ↓reduceIte]
          rw [show (f.map φ).derivative = f.derivative.map φ from derivative_map f φ]
          exact hSylv ((f.map φ).natDegree - 1) (f.map φ).natDegree (by rw [hdeg]) hdeg
            ((finCongr (by rw [hdeg])).symm i) ((finCongr (by rw [hdeg])).symm j)
      have hdet : φ f.sylvesterDeriv.det = (f.map φ).sylvesterDeriv.det := by
        rw [RingHom.map_det, ← hM, Matrix.det_reindex_self]
      dsimp only [Polynomial.discr]
      rw [map_mul, map_pow, map_neg, map_one, hdet]; congr 2; rw [hdeg]

private lemma obstruction_div_props {m g : ℤ[X]} {p : ℕ}
    (hm : m.Monic) (hp : p.Prime) (hg : g.Monic) (hobs : IsObstruction m p g) :
    0 < g.natDegree ∧ 2 * g.natDegree ≤ m.natDegree ∧ (m /ₘ g).Monic ∧
      g.natDegree + (m /ₘ g).natDegree = m.natDegree ∧
      g.map (Int.castRingHom (ZMod p)) ∣ (m /ₘ g).map (Int.castRingHom (ZMod p)) := by
  obtain ⟨hgirr, hgdvd, hrdvd⟩ := hobs
  have : Fact p.Prime := ⟨hp⟩
  set q : ℤ[X] := m /ₘ g
  set r : ℤ[X] := m %ₘ g
  have hdiv : r + g * q = m := modByMonic_add_div m g
  have hgbar_deg : 0 < (g.map (Int.castRingHom (ZMod p))).natDegree := by
    by_contra h0; push Not at h0
    have hc : (g.map (Int.castRingHom (ZMod p))).natDegree = 0 := Nat.eq_zero_of_le_zero h0
    have hlc : (g.map (Int.castRingHom (ZMod p))).coeff 0 = 1 := by
      have := (hg.map (Int.castRingHom (ZMod p))).leadingCoeff
      rwa [leadingCoeff, hc] at this
    have h1 : g.map (Int.castRingHom (ZMod p)) = 1 := by
      rw [eq_C_of_natDegree_eq_zero hc, hlc, map_one]
    exact hgirr.not_isUnit (h1 ▸ isUnit_one)
  have hdg : 0 < g.natDegree := by rwa [hg.natDegree_map] at hgbar_deg
  have h2dg : 2 * g.natDegree ≤ m.natDegree := by
    have := natDegree_le_of_dvd hgdvd (hm.map _).ne_zero
    rwa [natDegree_pow, hg.natDegree_map, hm.natDegree_map] at this
  have hr_lt_m : r.degree < m.degree :=
    lt_of_lt_of_le (degree_modByMonic_lt m hg) (by
      rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast (by omega : g.natDegree ≤ m.natDegree))
  have hgq_deg : (g * q).degree = m.degree := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := degree_add_le r (g * q)
      rw [hdiv] at hle
      exact absurd (lt_of_le_of_lt hle (max_lt hr_lt_m hlt)) (lt_irrefl _)
    · have hr_lt_gq : r.degree < (g * q).degree := lt_trans hr_lt_m hgt
      have : (r + g * q).degree = (g * q).degree := degree_add_eq_right_of_degree_lt hr_lt_gq
      rw [hdiv] at this; exact absurd this.symm hne
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero, degree_zero, degree_eq_natDegree hm.ne_zero] at hgq_deg
    exact absurd hgq_deg (by simp)
  have hdeg_sum : g.natDegree + q.natDegree = m.natDegree := by
    rw [degree_mul, degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hq_ne,
      degree_eq_natDegree hm.ne_zero] at hgq_deg
    exact_mod_cast hgq_deg
  have hr_nd_lt : r.natDegree < m.natDegree := by
    by_cases hr0 : r = 0
    · rw [hr0, natDegree_zero]; omega
    · rw [degree_eq_natDegree hr0, degree_eq_natDegree hm.ne_zero] at hr_lt_m
      exact_mod_cast hr_lt_m
  have hq_mon : q.Monic := by
    have hlc := congrArg (fun f : ℤ[X] => f.coeff m.natDegree) hdiv
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt hr_nd_lt, zero_add, ← hdeg_sum,
      coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl] at hlc
    rw [hdeg_sum] at hlc
    rw [Monic, leadingCoeff]
    have hg1 : g.coeff g.natDegree = 1 := hg.leadingCoeff
    have hm1 : m.coeff m.natDegree = 1 := hm.leadingCoeff
    rw [hg1, hm1, one_mul] at hlc
    exact hlc
  have hgdvd_q : g.map (Int.castRingHom (ZMod p)) ∣ q.map (Int.castRingHom (ZMod p)) := by
    have hmbar : m.map (Int.castRingHom (ZMod p)) =
        g.map (Int.castRingHom (ZMod p)) * q.map (Int.castRingHom (ZMod p)) := by
      rw [← hdiv, Polynomial.map_add, Polynomial.map_mul]
      obtain ⟨s, hs⟩ := hrdvd
      rw [hs, Polynomial.map_mul, map_C]
      have : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ 2) = 0 := by simp
      simp [this]
    rw [hmbar, pow_two] at hgdvd
    exact (mul_dvd_mul_iff_left hgirr.ne_zero).mp hgdvd
  exact ⟨hdg, h2dg, hq_mon, hdeg_sum, hgdvd_q⟩

/-- If `m` is monic, `p` is prime, `g` is monic, and `IsObstruction m p g`, then `p^2 ∣ m.discr`. -/
private lemma sq_dvd_discr_of_isObstruction {m g : ℤ[X]} {p : ℕ}
    (hm : m.Monic) (hp : p.Prime) (hg : g.Monic) (hobs : IsObstruction m p g) :
    (p : ℤ) ^ 2 ∣ m.discr := by
  obtain ⟨hdg_pos, h2dg_le, hq_monic, hdq, hg_dvd_q⟩ := obstruction_div_props hm hp hg hobs
  obtain ⟨hgirr, _, hrdvd⟩ := hobs
  have : Fact p.Prime := ⟨hp⟩
  have hp2_gt1 : 1 < p ^ 2 := by have := hp.two_le; nlinarith
  have : NeZero (p ^ 2) := ⟨by omega⟩
  have : Fact (1 < p ^ 2) := ⟨hp2_gt1⟩
  let φ : ℤ →+* ZMod (p ^ 2) := Int.castRingHom (ZMod (p ^ 2))
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hπφ : π.comp φ = Int.castRingHom (ZMod p) := by ext; simp [π, φ]
  set q : ℤ[X] := m /ₘ g
  set r : ℤ[X] := m %ₘ g
  have hdiv : r + g * q = m := modByMonic_add_div m g
  have hq_pos : 0 < q.natDegree := by omega
  set gφ : (ZMod (p ^ 2))[X] := g.map φ
  set qφ : (ZMod (p ^ 2))[X] := q.map φ
  have hmφ_eq : m.map φ = gφ * qφ := by
    have hrφ : r.map φ = 0 := by
      obtain ⟨s, hs⟩ := hrdvd
      rw [hs, Polynomial.map_mul, map_C]
      have : φ ((p : ℤ) ^ 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) ^ 2) (p ^ 2)).mpr (by simp)
      simp [this]
    rw [← hdiv, Polynomial.map_add, hrφ, zero_add, Polynomial.map_mul]
  have hgφ_m : gφ.Monic := hg.map φ
  have hqφ_m : qφ.Monic := hq_monic.map φ
  have hmφ_m : (m.map φ).Monic := hm.map φ
  have hgφ_deg : gφ.natDegree = g.natDegree := hg.natDegree_map φ
  have hqφ_deg : qφ.natDegree = q.natDegree := hq_monic.natDegree_map φ
  have hmφ_deg : (m.map φ).natDegree = m.natDegree := hm.natDegree_map φ
  have hres_zero : resultant (m.map φ) (m.map φ).derivative (m.map φ).natDegree ((m.map φ).natDegree - 1) = 0 := by
    have hderiv_deg : (gφ * qφ).derivative.natDegree ≤ gφ.natDegree + qφ.natDegree - 1 := by
      have := natDegree_derivative_le (gφ * qφ)
      rwa [hgφ_m.natDegree_mul hqφ_m] at this
    rw [hmφ_deg, hmφ_eq, show m.natDegree = gφ.natDegree + qφ.natDegree by omega]
    rw [resultant_mul_left gφ qφ (gφ * qφ).derivative (gφ.natDegree + qφ.natDegree - 1) hderiv_deg]
    rw [derivative_mul]
    have hfac1 : resultant gφ (gφ.derivative * qφ + gφ * qφ.derivative) gφ.natDegree (gφ.natDegree + qφ.natDegree - 1) =
        resultant gφ gφ.derivative gφ.natDegree * resultant gφ qφ gφ.natDegree := by
      rw [resultant_add_mul_right gφ (gφ.derivative * qφ) qφ.derivative gφ.natDegree (gφ.natDegree + qφ.natDegree - 1)
        (by have := natDegree_derivative_le qφ; omega) le_rfl]
      have hdeg_prod : (gφ.derivative * qφ).natDegree ≤ gφ.derivative.natDegree + qφ.natDegree := natDegree_mul_le
      have hdeg_le : gφ.derivative.natDegree + qφ.natDegree ≤ gφ.natDegree + qφ.natDegree - 1 := by
        have := natDegree_derivative_le gφ; omega
      rw [← Nat.add_sub_cancel' hdeg_le,
        resultant_add_right_deg gφ (gφ.derivative * qφ) gφ.natDegree (gφ.derivative.natDegree + qφ.natDegree) _ hdeg_prod]
      simp only [coeff_natDegree, hgφ_m.leadingCoeff, one_pow, one_mul]
      rw [resultant_mul_right gφ gφ.derivative qφ gφ.natDegree le_rfl]
    have hfac2 : resultant qφ (gφ.derivative * qφ + gφ * qφ.derivative) qφ.natDegree (gφ.natDegree + qφ.natDegree - 1) =
        resultant qφ gφ qφ.natDegree * resultant qφ qφ.derivative qφ.natDegree := by
      rw [show gφ.derivative * qφ + gφ * qφ.derivative = gφ * qφ.derivative + qφ * gφ.derivative by ring,
        resultant_add_mul_right qφ (gφ * qφ.derivative) gφ.derivative qφ.natDegree (gφ.natDegree + qφ.natDegree - 1)
          (by have := natDegree_derivative_le gφ; omega) le_rfl]
      have hdeg_prod : (gφ * qφ.derivative).natDegree ≤ gφ.natDegree + qφ.derivative.natDegree := natDegree_mul_le
      have hdeg_le : gφ.natDegree + qφ.derivative.natDegree ≤ gφ.natDegree + qφ.natDegree - 1 := by
        have := natDegree_derivative_le qφ; omega
      rw [← Nat.add_sub_cancel' hdeg_le,
        resultant_add_right_deg qφ (gφ * qφ.derivative) qφ.natDegree (gφ.natDegree + qφ.derivative.natDegree) _ hdeg_prod]
      simp only [coeff_natDegree, hqφ_m.leadingCoeff, one_pow, one_mul]
      rw [resultant_mul_right qφ gφ qφ.derivative qφ.natDegree le_rfl]
    rw [hfac1, hfac2]
    have hnot_cop : ¬ IsCoprime (g.map (Int.castRingHom (ZMod p))) (q.map (Int.castRingHom (ZMod p))) := by
      intro hc
      exact hgirr.not_isUnit (isUnit_of_dvd_one (by
        obtain ⟨a, b, hab⟩ := hc; rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right dvd_rfl a) (dvd_mul_of_dvd_right hg_dvd_q b)))
    have hπ_zero_dvd : ∀ z : ZMod (p ^ 2), π z = 0 → (p : ZMod (p ^ 2)) ∣ z := by
      intro z hz
      have hval : ((z.val : ℤ) : ZMod p) = 0 := by
        have : π ((z.val : ℤ) : ZMod (p ^ 2)) = 0 := by simpa [ZMod.natCast_zmod_val] using hz
        simpa [π] using this
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.val : ℤ) p).mp hval
      refine ⟨(k : ZMod (p ^ 2)), ?_⟩
      have := congrArg (fun a : ℤ => (a : ZMod (p ^ 2))) hk
      simpa [ZMod.natCast_zmod_val] using this
    have hres_gq_modp : π (resultant gφ qφ gφ.natDegree qφ.natDegree) = 0 := by
      rw [← resultant_map_map, show gφ.map π = g.map (Int.castRingHom (ZMod p)) by rw [map_map, hπφ],
        show qφ.map π = q.map (Int.castRingHom (ZMod p)) by rw [map_map, hπφ],
        hgφ_deg, hqφ_deg, ← (hg.natDegree_map (Int.castRingHom (ZMod p))),
        ← (hq_monic.natDegree_map (Int.castRingHom (ZMod p)))]
      exact resultant_eq_zero_iff.mpr ⟨Or.inl hgirr.ne_zero, hnot_cop⟩
    have hres_qg_modp : π (resultant qφ gφ qφ.natDegree gφ.natDegree) = 0 := by
      rw [← resultant_map_map, show gφ.map π = g.map (Int.castRingHom (ZMod p)) by rw [map_map, hπφ],
        show qφ.map π = q.map (Int.castRingHom (ZMod p)) by rw [map_map, hπφ],
        hgφ_deg, hqφ_deg, ← (hg.natDegree_map (Int.castRingHom (ZMod p))),
        ← (hq_monic.natDegree_map (Int.castRingHom (ZMod p)))]
      exact resultant_eq_zero_iff.mpr ⟨Or.inr hgirr.ne_zero, fun h => hnot_cop h.symm⟩
    obtain ⟨u, hu⟩ := hπ_zero_dvd _ hres_gq_modp
    obtain ⟨v, hv⟩ := hπ_zero_dvd _ hres_qg_modp
    rw [hu, hv]
    have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← pow_two, ← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 2)
    calc resultant gφ gφ.derivative gφ.natDegree * ((p : ZMod (p ^ 2)) * u) *
          ((p : ZMod (p ^ 2)) * v * resultant qφ qφ.derivative qφ.natDegree)
        = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          (resultant gφ gφ.derivative gφ.natDegree * u * v * resultant qφ qφ.derivative qφ.natDegree) := by ring
      _ = 0 := by rw [hp2_zero, zero_mul]
  have hdeg_pos : 0 < (m.map φ).degree := by
    rw [degree_eq_natDegree hmφ_m.ne_zero, hmφ_deg]; exact_mod_cast (by omega : 0 < m.natDegree)
  have hrel := resultant_deriv hdeg_pos
  rw [hres_zero, hmφ_m.leadingCoeff, mul_one] at hrel
  have hdiscr_zero : (m.map φ).discr = 0 := by
    have hsign : ((-1 : ZMod (p ^ 2)) ^ ((m.map φ).natDegree * ((m.map φ).natDegree - 1) / 2)) *
        ((-1 : ZMod (p ^ 2)) ^ ((m.map φ).natDegree * ((m.map φ).natDegree - 1) / 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (m.map φ).discr
        = ((-1 : ZMod (p ^ 2)) ^ ((m.map φ).natDegree * ((m.map φ).natDegree - 1) / 2)) *
          (((-1 : ZMod (p ^ 2)) ^ ((m.map φ).natDegree * ((m.map φ).natDegree - 1) / 2)) * (m.map φ).discr) := by
          rw [← mul_assoc, hsign, one_mul]
      _ = 0 := by rw [← hrel, mul_zero]
  rw [← discr_map_of_monic φ hm] at hdiscr_zero
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m.discr (p ^ 2)).mp hdiscr_zero |> fun h => by
    simpa [Nat.cast_pow] using h

/-- Reducing coefficients of a monic `g : ℤ[X]` into `{0, ..., p - 1}` preserves `IsObstruction`. -/
private lemma reduce_obstruction {m g : ℤ[X]} {p : ℕ}
    (hm : m.Monic) (hp : p.Prime) (hg : g.Monic) (hobs : IsObstruction m p g) :
    ∃ g' : ℤ[X], g'.Monic ∧ (∀ i, 0 ≤ g'.coeff i ∧ g'.coeff i < p) ∧ IsObstruction m p g' := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  let g' : ℤ[X] := ∑ i ∈ Finset.range (g.natDegree + 1), monomial i (g.coeff i % p)
  have hg'_coeff : ∀ i, g'.coeff i = g.coeff i % p := by
    intro i; dsimp only [g']; rw [finsetSum_coeff]
    by_cases hi : i < g.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [coeff_monomial, hji]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h
    · rw [Finset.sum_eq_zero fun j hj => by
        have : j ≠ i := by have := Finset.mem_range.mp hj; omega
        simp [coeff_monomial, this]]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i), Int.zero_emod]
  have hg'_monic : g'.Monic := by
    have hdeg_le : g'.natDegree ≤ g.natDegree :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
        rw [hg'_coeff, coeff_eq_zero_of_natDegree_lt hi, Int.zero_emod]
    have htop : g'.coeff g.natDegree = 1 := by
      rw [hg'_coeff, coeff_natDegree, hg.leadingCoeff, Int.emod_eq_of_lt zero_le_one hp_gt1]
    have hdeg_eq : g'.natDegree = g.natDegree :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
    rw [Monic, leadingCoeff, hdeg_eq, htop]
  have hrange : ∀ i, 0 ≤ g'.coeff i ∧ g'.coeff i < p := fun i => by
    rw [hg'_coeff]
    exact ⟨Int.emod_nonneg _ (ne_of_gt hp_pos), Int.emod_lt_of_pos _ hp_pos⟩
  have hmap_eq : g'.map (Int.castRingHom (ZMod p)) = g.map (Int.castRingHom (ZMod p)) := by
    ext i
    simp only [coeff_map, hg'_coeff, Int.coe_castRingHom]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨g.coeff i / p, by
      have := Int.emod_add_mul_ediv (g.coeff i) p; linear_combination -this⟩
  have hdvd_diff : C (p : ℤ) ∣ g - g' := by
    rw [C_dvd_iff_dvd_coeff]; intro i; rw [coeff_sub, hg'_coeff]
    exact ⟨g.coeff i / p, by have := Int.emod_add_mul_ediv (g.coeff i) p; linear_combination -this⟩
  obtain ⟨h, hh⟩ := hdvd_diff
  obtain ⟨_, _, _, _, hgdvd_q⟩ := obstruction_div_props hm hp hg hobs
  obtain ⟨hgirr, hgdvd, hrdvd⟩ := hobs
  have hC_dvd_r' : C ((p : ℤ) ^ 2) ∣ m %ₘ g' := by
    set q := m /ₘ g
    set r := m %ₘ g
    have hdiv : r + g * q = m := modByMonic_add_div m g
    obtain ⟨s, hs⟩ := hrdvd
    rw [← hmap_eq] at hgdvd_q
    have hrem_zero : (q %ₘ g').map (Int.castRingHom (ZMod p)) = 0 := by
      rw [map_modByMonic (Int.castRingHom (ZMod p)) hg'_monic]
      exact (modByMonic_eq_zero_iff_dvd (hg'_monic.map _)).mpr hgdvd_q
    have hp_dvd_qrem : C (p : ℤ) ∣ q %ₘ g' := by
      rw [C_dvd_iff_dvd_coeff]; intro i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        have := congrArg (fun f : (ZMod p)[X] => f.coeff i) hrem_zero
        simpa [coeff_map] using this)
    obtain ⟨w, hw⟩ := hp_dvd_qrem
    set t := q /ₘ g'
    have hqdiv : q %ₘ g' + g' * t = q := modByMonic_add_div q g'
    have hg_eq : g = g' + C (p : ℤ) * h := eq_add_of_sub_eq' hh
    have hq_eq : q = g' * t + C (p : ℤ) * w := by rw [← hqdiv, hw, add_comm]
    have hm_eq : m = C ((p : ℤ) ^ 2) * (s + h * w) + g' * (q + C (p : ℤ) * h * t) := by
      rw [← hdiv, hs, hg_eq]
      calc C ((p : ℤ) ^ 2) * s + (g' + C (p : ℤ) * h) * q
          = g' * q + C (p : ℤ) * h * q + C ((p : ℤ) ^ 2) * s := by ring
        _ = g' * q + C (p : ℤ) * h * (g' * t + C (p : ℤ) * w) + C ((p : ℤ) ^ 2) * s := by
            congr 2; exact congrArg (C (p : ℤ) * h * ·) hq_eq
        _ = C ((p : ℤ) ^ 2) * (s + h * w) + g' * (q + C (p : ℤ) * h * t) := by
            rw [pow_two, map_mul]; ring
    rw [hm_eq, add_mul_modByMonic_left _ _ hg'_monic, C_mul_modByMonic _ _ hg'_monic]
    exact dvd_mul_right _ _
  exact ⟨g', hg'_monic, hrange, by rwa [hmap_eq], by rwa [hmap_eq], hC_dvd_r'⟩

/-- Helper: `R = ℤ[X] / (m)` is a domain of Krull dimension ≤ 1 and Noetherian. -/
private lemma quotient_props {m : ℤ[X]} (hm : m.Monic) (hirr : Irreducible m) :
    let R := ℤ[X] ⧸ Ideal.span {m}
    IsDomain R ∧ IsNoetherianRing R ∧ Ring.DimensionLEOne R := by
  intro R
  have hprime : (Ideal.span {m} : Ideal ℤ[X]).IsPrime := by
    rw [Ideal.span_singleton_prime hirr.ne_zero]
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdom : IsDomain R := Ideal.Quotient.isDomain (Ideal.span {m})
  have hnoeth : IsNoetherianRing R := inferInstance
  have hint : Algebra.IsIntegral ℤ R := isIntegral_ℤ_quotient hm
  have hdim : Ring.DimensionLEOne R := by
    constructor; intro P hP_ne hP_prime
    let p : Ideal ℤ := P.comap (algebraMap ℤ R)
    have hp_prime : p.IsPrime := hP_prime.comap (algebraMap ℤ R)
    have hp_ne : p ≠ ⊥ := by
      obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
      obtain ⟨q, hq_monic, hq_eval⟩ := hint.isIntegral x
      classical
      have hex : ∃ n : ℕ, ∃ f : ℤ[X], f.Monic ∧ f.eval₂ (algebraMap ℤ R) x = 0 ∧ f.natDegree = n :=
        ⟨q.natDegree, q, hq_monic, hq_eval, rfl⟩
      obtain ⟨fm, hfm_mon, hfm_ev, hfm_deg⟩ := Nat.find_spec hex
      have hc0_ne : fm.coeff 0 ≠ 0 := by
        intro hc0
        obtain ⟨g, hg⟩ := X_dvd_iff.mpr hc0
        have hg_mon : g.Monic := monic_X.of_mul_monic_left (hg ▸ hfm_mon)
        have hdeg_pos : 0 < fm.natDegree := by
          by_contra h0; push Not at h0
          have hc := Nat.eq_zero_of_le_zero h0
          have h1 : fm.coeff 0 = 1 := by
            have := hfm_mon.leadingCoeff; rwa [leadingCoeff, hc] at this
          exact one_ne_zero (h1.symm.trans hc0)
        have hg_deg : g.natDegree < fm.natDegree := by
          have : fm.natDegree = 1 + g.natDegree := by rw [hg, monic_X.natDegree_mul hg_mon, natDegree_X]
          omega
        have hmul0 : x * g.eval₂ (algebraMap ℤ R) x = 0 := by
          have := hfm_ev; rw [hg, eval₂_mul, eval₂_X] at this; exact this
        have hg_ev : g.eval₂ (algebraMap ℤ R) x = 0 := (mul_eq_zero.mp hmul0).resolve_left hx0
        exact Nat.find_min hex (hfm_deg ▸ hg_deg) ⟨g, hg_mon, hg_ev, rfl⟩
      have hc0_mem : fm.coeff 0 ∈ p := by
        change algebraMap ℤ R (fm.coeff 0) ∈ P
        have hsplit : fm = C (fm.coeff 0) + X * fm.divX := by
          rw [add_comm]; exact (X_mul_divX_add fm).symm
        have h0 : algebraMap ℤ R (fm.coeff 0) + x * fm.divX.eval₂ (algebraMap ℤ R) x = 0 := by
          have := hfm_ev; rw [hsplit, eval₂_add, eval₂_C, eval₂_mul, eval₂_X] at this; exact this
        rw [eq_neg_of_add_eq_zero_left h0]
        exact P.neg_mem (P.mul_mem_right _ hxP)
      intro hbot; rw [hbot] at hc0_mem; exact hc0_ne hc0_mem
    have hp_max : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp_ne hp_prime
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P hp_max
  exact ⟨hdom, hnoeth, hdim⟩

/-- Helper: `L = AdjoinRoot (m.map (Int.castRingHom ℚ))` is a field and fraction ring of `R = ℤ[X]/(m)`,
with `ι : R →+* L` having range `Algebra.adjoin ℤ {root}`. -/
private lemma adjoinRoot_fraction_setup {m : ℤ[X]} (hm : m.Monic) (hirr : Irreducible m) :
    let R := ℤ[X] ⧸ Ideal.span {m}
    let mQ := m.map (Int.castRingHom ℚ)
    haveI : Fact (Irreducible mQ) := ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr⟩
    let L := AdjoinRoot mQ
    ∃ (ι : R →+* L) (_ : Algebra R L),
      algebraMap R L = ι ∧
      IsFractionRing R L ∧
      (∀ z : L, (∃ y : R, ι y = z) ↔ z ∈ Algebra.adjoin ℤ ({AdjoinRoot.root mQ} : Set L)) ∧
      (∃ d : ℤ, d ≠ 0 ∧ ∀ z : L, IsIntegral ℤ z → (d : L) * z ∈ Algebra.adjoin ℤ ({AdjoinRoot.root mQ} : Set L)) := by
  intro R mQ L
  have hmQ_irr : Fact (Irreducible mQ) := ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr⟩
  have : Fact (Irreducible mQ) := hmQ_irr
  have hmQ_mon : mQ.Monic := hm.map _
  have hmQ_ne : mQ ≠ 0 := hmQ_mon.ne_zero
  let φ : ℤ[X] →+* L := (AdjoinRoot.mk mQ).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hker : Ideal.span {m} ≤ RingHom.ker φ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change AdjoinRoot.mk mQ mQ = 0
    exact AdjoinRoot.mk_self
  let ι : R →+* L := Ideal.Quotient.lift (Ideal.span {m}) φ hker
  have hι_mk : ∀ f : ℤ[X], ι (Ideal.Quotient.mk (Ideal.span {m}) f) =
      AdjoinRoot.mk mQ (f.map (Int.castRingHom ℚ)) := fun _ => rfl
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hι_mk, AdjoinRoot.mk_eq_zero] at hx
    have hmod_zero : (f %ₘ m).map (Int.castRingHom ℚ) = 0 := by
      rw [map_modByMonic (Int.castRingHom ℚ) hm]
      exact (modByMonic_eq_zero_iff_dvd hmQ_mon).mpr hx
    have hf_mod : f %ₘ m = 0 :=
      Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmod_zero)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((modByMonic_eq_zero_iff_dvd hm).mp hf_mod))
  have hrange_iff : ∀ z : L, (∃ y : R, ι y = z) ↔ z ∈ Algebra.adjoin ℤ ({AdjoinRoot.root mQ} : Set L) := by
    intro z; constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hι_mk]
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [Polynomial.map_add, map_add]; exact Subalgebra.add_mem _ hp hq
      | monomial k a =>
        rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
          map_mul, map_pow, AdjoinRoot.mk_C, show AdjoinRoot.mk mQ X = AdjoinRoot.root mQ from rfl]
        exact Subalgebra.mul_mem _ (by
          change algebraMap ℚ L (a : ℚ) ∈ _
          rw [map_intCast]; exact Subalgebra.intCast_mem _ a)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) k)
    · intro hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨Ideal.Quotient.mk (Ideal.span {m}) X, by rw [hι_mk, map_X]; rfl⟩
      | algebraMap a =>
        exact ⟨Ideal.Quotient.mk (Ideal.span {m}) (C a), by simp [hι_mk, map_intCast]⟩
      | add x y _ _ hx hy =>
        obtain ⟨rx, rfl⟩ := hx; obtain ⟨ry, rfl⟩ := hy; exact ⟨rx + ry, map_add ι rx ry⟩
      | mul x y _ _ hx hy =>
        obtain ⟨rx, rfl⟩ := hx; obtain ⟨ry, rfl⟩ := hy; exact ⟨rx * ry, map_mul ι rx ry⟩
  letI : Algebra R L := ι.toAlgebra
  have halg_eq : algebraMap R L = ι := rfl
  have hfrac : IsFractionRing R L := by
    have : IsDomain R := (quotient_props hm hirr).1
    refine ⟨?_, ?_, ?_⟩
    · intro s
      have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
      exact isUnit_iff_ne_zero.mpr fun h => hs0 (hι_inj (by simpa [halg_eq] using h))
    · intro z
      obtain ⟨pQ, rfl⟩ := AdjoinRoot.mk_surjective z
      let den : ℕ := pQ.support.prod fun i => (pQ.coeff i).den
      have hden_pos : 0 < den := Finset.prod_pos fun i _ => (pQ.coeff i).den_pos
      have hden_ne : (den : ℤ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      let pZ : ℤ[X] := ∑ i ∈ pQ.support, monomial i ((den : ℚ) * pQ.coeff i).num
      have hmap : pZ.map (Int.castRingHom ℚ) = C (den : ℚ) * pQ := by
        ext i
        simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul]
        dsimp only [pZ]; rw [finsetSum_coeff]
        by_cases hi : i ∈ pQ.support
        · rw [Finset.sum_eq_single i]
          · simp only [coeff_monomial, ↓reduceIte]
            obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (pQ.coeff j).den) hi
            have heq : (den : ℚ) * pQ.coeff i = ((k : ℤ) * (pQ.coeff i).num : ℤ) := by
              change ((∏ j ∈ pQ.support, (pQ.coeff j).den : ℕ) : ℚ) * pQ.coeff i = _
              rw [hk]; push_cast
              calc ((pQ.coeff i).den : ℚ) * k * pQ.coeff i
                  = k * (((pQ.coeff i).den : ℚ) * pQ.coeff i) := by ring
                _ = k * (pQ.coeff i).num := by rw [Rat.den_mul_eq_num]
            rw [heq, Rat.num_intCast]
          · intro j _ hji; simp [coeff_monomial, hji]
          · intro h; exact absurd hi h
        · rw [Finset.sum_eq_zero fun j hj => by
            have : j ≠ i := fun h => hi (h ▸ hj)
            simp [coeff_monomial, this]]
          rw [notMem_support_iff.mp hi, mul_zero]; simp
      refine ⟨(Ideal.Quotient.mk (Ideal.span {m}) pZ,
        ⟨Ideal.Quotient.mk (Ideal.span {m}) (C (den : ℤ)), ?_⟩), ?_⟩
      · rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        have := congrArg ι h0
        rw [hι_mk, map_zero, map_C, AdjoinRoot.mk_C,
          show (AdjoinRoot.of mQ) ((Int.castRingHom ℚ) (den : ℤ)) = ((den : ℤ) : L) by
            rw [Int.coe_castRingHom, map_intCast],
          Int.cast_eq_zero] at this
        exact hden_ne this
      · dsimp only
        rw [halg_eq, hι_mk, hι_mk, hmap, map_mul]
        simp [map_intCast, mul_comm]
    · intro x y hxy; exact ⟨1, by simpa using hι_inj hxy⟩
  let pb := AdjoinRoot.powerBasis hmQ_ne
  have hgen_int : IsIntegral ℤ pb.gen := ⟨m, hm, by
    change eval₂ (Int.castRingHom L) (AdjoinRoot.root mQ) m = 0
    have hcomp : (AdjoinRoot.of mQ).comp (Int.castRingHom ℚ) = Int.castRingHom L := RingHom.ext_int _ _
    have := AdjoinRoot.eval₂_root mQ
    rwa [show mQ = m.map (Int.castRingHom ℚ) from rfl, eval₂_map, hcomp] at this⟩
  have hdiscr_ne : Algebra.discr ℚ pb.basis ≠ 0 :=
    (Algebra.discr_isUnit_of_basis ℚ pb.basis).ne_zero
  let qd : ℚ := Algebra.discr ℚ pb.basis
  have hnum_ne : qd.num ≠ 0 := Rat.num_ne_zero.mpr hdiscr_ne
  refine ⟨ι, inferInstance, halg_eq, hfrac, hrange_iff, qd.num, hnum_ne, fun z hz => ?_⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) (L := L) hgen_int hz
  have hmul : (qd.num : L) * z = (qd.den : ℤ) • (qd • z) := by
    change (qd.num : L) * z = (qd.den : ℤ) • ((qd : ℚ) • z)
    rw [zsmul_eq_mul, Algebra.smul_def, ← mul_assoc]
    have hq : ((qd.den : ℕ) : ℚ) * qd = (qd.num : ℚ) := Rat.den_mul_eq_num qd
    have hqL : ((qd.den : ℤ) : L) * algebraMap ℚ L qd = (qd.num : L) := by
      have := congrArg (algebraMap ℚ L) hq
      rw [map_mul, map_natCast, map_intCast] at this
      rw [Int.cast_natCast]; exact this
    change (qd.num : L) * z = (((qd.den : ℤ) : L) * algebraMap ℚ L qd) * z
    rw [hqL]
  rw [hmul]
  exact Subalgebra.zsmul_mem _ hmem qd.den

end OMA.Mo265564C2

open OMA.S_mo_265564_c2 OMA.Mo265564C2

theorem OMA.solution : type_of% @OMA.S_mo_265564_c2.main := by
  intro m hm hirr
  let R := ℤ[X] ⧸ Ideal.span {m}
  obtain ⟨hdom, hnoeth, hdim⟩ := quotient_props hm hirr
  haveI := hdom; haveI := hnoeth; haveI := hdim
  obtain ⟨ι, hAlg, halg_eq, hfrac, hrange_iff, d, hd_ne, hd_mem⟩ := adjoinRoot_fraction_setup hm hirr
  letI := hAlg; haveI := hfrac
  let mQ := m.map (Int.castRingHom ℚ)
  haveI : Fact (Irreducible mQ) := ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr⟩
  let L := AdjoinRoot mQ
  have hint_R_Z : Algebra.IsIntegral ℤ R := isIntegral_ℤ_quotient hm
  haveI : IsScalarTower ℤ R L := IsScalarTower.of_algebraMap_eq fun n => by
    change (algebraMap ℤ L) n = (algebraMap R L) ((algebraMap ℤ R) n)
    rw [halg_eq]; simp [map_intCast]
  -- 1 → 2
  have h12 : IsDedekindDomain R → ∀ p : ℕ, p.Prime → ∀ g : ℤ[X], g.Monic → ¬ IsObstruction m p g := by
    intro hDD p hp g hg hobs
    obtain ⟨hdg, h2dg, hq_mon, hdeg_sum, hgdvd_q⟩ := obstruction_div_props hm hp hg hobs
    obtain ⟨hgirr, _, hrdvd⟩ := hobs
    have : Fact p.Prime := ⟨hp⟩
    set q : ℤ[X] := m /ₘ g
    set r : ℤ[X] := m %ₘ g
    have hdiv : r + g * q = m := modByMonic_add_div m g
    obtain ⟨s, hs⟩ := hrdvd
    have hq_deg_lt : q.natDegree < m.natDegree := by omega
    have hq_decomp : ∃ t w : ℤ[X], q = g * t + C (p : ℤ) * w := by
      have hr0 : (q %ₘ g).map (Int.castRingHom (ZMod p)) = 0 := by
        rw [map_modByMonic (Int.castRingHom (ZMod p)) hg]
        exact (modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hgdvd_q
      obtain ⟨w, hw⟩ := C_p_dvd_of_map_eq_zero hr0
      exact ⟨q /ₘ g, w, by rw [add_comm, ← hw]; exact (modByMonic_add_div q g).symm⟩
    obtain ⟨t, w, hq_eq⟩ := hq_decomp
    let qR : R := Ideal.Quotient.mk (Ideal.span {m}) q
    let gR : R := Ideal.Quotient.mk (Ideal.span {m}) g
    let sR : R := Ideal.Quotient.mk (Ideal.span {m}) s
    let tR : R := Ideal.Quotient.mk (Ideal.span {m}) t
    let wR : R := Ideal.Quotient.mk (Ideal.span {m}) w
    let γ : L := ι qR / (p : L)
    have hpL_ne : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
    let N : Submodule R L := Submodule.span R {(p : L), ι gR}
    have hN_ne : N ≠ ⊥ := by
      intro hbot
      have hp_mem : (p : L) ∈ N := Submodule.subset_span (by simp)
      rw [hbot] at hp_mem
      exact hpL_ne hp_mem
    have hN_fg : N.FG := ⟨{(p : L), ι gR}, by simp [N]⟩
    have hγ_pres : ∀ x ∈ N, γ • x ∈ N := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [smul_add]; exact N.add_mem ha hb)
        (fun r a _ ha => by rw [smul_comm]; exact N.smul_mem r ha) hx
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy2
      · change γ * (p : L) ∈ N
        rw [show γ * (p : L) = ι qR from div_mul_cancel₀ _ hpL_ne]
        have hqR_eq : qR = gR * tR + (p : R) * wR := by
          dsimp [qR, gR, tR, wR]
          have := congrArg (Ideal.Quotient.mk (Ideal.span {m})) hq_eq
          rwa [map_add, map_mul, map_mul, quotient_mk_C_nat] at this
        rw [hqR_eq, map_add, map_mul, map_mul, map_natCast]
        refine N.add_mem ?_ ?_
        · rw [mul_comm, ← halg_eq, ← Algebra.smul_def]
          exact N.smul_mem tR (Submodule.subset_span (by rw [halg_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · rw [mul_comm, ← halg_eq, ← Algebra.smul_def]
          exact N.smul_mem wR (Submodule.subset_span (Set.mem_insert _ _))
      · rw [Set.mem_singleton_iff.mp hy2]
        change γ * ι gR ∈ N
        have hgq : gR * qR = -((p : R) * ((p : R) * sR)) := by
          have hm0 : Ideal.Quotient.mk (Ideal.span {m}) m = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton m))
          have hrel := congrArg (Ideal.Quotient.mk (Ideal.span {m})) hdiv
          rw [hm0, hs, show C ((p : ℤ) ^ 2) = C (p : ℤ) * C (p : ℤ) by rw [pow_two, map_mul],
            map_add, map_mul, map_mul, map_mul, quotient_mk_C_nat] at hrel
          change (p : R) * (p : R) * sR + gR * qR = 0 at hrel
          linear_combination hrel
        have hprod : γ * ι gR = -(sR • (p : L)) := by
          have h1 : γ * ι gR * (p : L) = ι (gR * qR) := by
            dsimp [γ]; rw [mul_right_comm, div_mul_cancel₀ _ hpL_ne, map_mul, mul_comm]
          rw [hgq, map_neg, map_mul, map_mul, map_natCast] at h1
          have h2 : γ * ι gR = -((p : L) * ι sR) :=
            mul_right_cancel₀ hpL_ne (by linear_combination h1)
          rw [h2, Algebra.smul_def, halg_eq, mul_comm]
        rw [hprod]
        exact N.neg_mem (N.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
    have hγ_int : IsIntegral R γ :=
      isIntegral_of_smul_mem_submodule N hN_ne hN_fg γ hγ_pres
    obtain ⟨y, hy⟩ := ((isDedekindDomain_iff (A := R) L).mp hDD).2.2.2 hγ_int
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    have heq_R : (p : R) * Ideal.Quotient.mk (Ideal.span {m}) h = qR := by
      have h1 : algebraMap R L ((p : R) * Ideal.Quotient.mk (Ideal.span {m}) h) = algebraMap R L qR := by
        rw [map_mul, map_natCast, hy]; dsimp [γ]; rw [halg_eq]; exact mul_div_cancel₀ _ hpL_ne
      exact IsFractionRing.injective R L h1
    have hdvd_m : m ∣ C (p : ℤ) * h - q := by
      have h0 : Ideal.Quotient.mk (Ideal.span {m}) (C (p : ℤ) * h - q) = 0 := by
        simp only [map_sub, map_mul, map_intCast]
        exact sub_eq_zero.mpr (by simpa [qR] using heq_R)
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hmod_eq : (C (p : ℤ) * h) %ₘ m = q %ₘ m := by
      obtain ⟨k, hk⟩ := hdvd_m
      have h2 : C (p : ℤ) * h = q + m * k := by linear_combination hk
      rw [h2, add_mul_modByMonic_left _ _ hm]
    have hq_self : q %ₘ m = q := by
      rw [modByMonic_eq_self_iff hm, degree_eq_natDegree hq_mon.ne_zero, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hq_deg_lt
    have hC_dvd_q : C (p : ℤ) ∣ q := by
      rw [← hq_self, ← hmod_eq, C_mul_modByMonic _ _ hm]
      exact dvd_mul_right _ _
    have hp_dvd_1 : (p : ℤ) ∣ 1 := by
      have := (C_dvd_iff_dvd_coeff (p : ℤ) q).mp hC_dvd_q q.natDegree
      simpa [coeff_natDegree, hq_mon.leadingCoeff] using this
    exact hp.not_dvd_one (by exact_mod_cast hp_dvd_1)
  -- 2 → 3
  have h23 : (∀ p : ℕ, p.Prime → ∀ g : ℤ[X], g.Monic → ¬ IsObstruction m p g) →
      ∀ p : ℕ, p.Prime → (p : ℤ) ^ 2 ∣ m.discr →
        ∀ g : ℤ[X], g.Monic → (∀ i, 0 ≤ g.coeff i ∧ g.coeff i < p) → ¬ IsObstruction m p g :=
    fun h2 p hp _ g hg _ => h2 p hp g hg
  -- 3 → 2
  have h32 : (∀ p : ℕ, p.Prime → (p : ℤ) ^ 2 ∣ m.discr →
        ∀ g : ℤ[X], g.Monic → (∀ i, 0 ≤ g.coeff i ∧ g.coeff i < p) → ¬ IsObstruction m p g) →
      ∀ p : ℕ, p.Prime → ∀ g : ℤ[X], g.Monic → ¬ IsObstruction m p g := by
    intro h3 p hp g hg hobs
    have hdvd := sq_dvd_discr_of_isObstruction hm hp hg hobs
    obtain ⟨g', hg'_mon, hrange, hobs'⟩ := reduce_obstruction hm hp hg hobs
    exact h3 p hp hdvd g' hg'_mon hrange hobs'
  -- 2 → 1 (Uchida / Dedekind criterion)
  have h21 : (∀ p : ℕ, p.Prime → ∀ g : ℤ[X], g.Monic → ¬ IsObstruction m p g) →
      IsDedekindDomain R := by
    intro h2
    rw [isDedekindDomain_iff (A := R) L]
    refine ⟨hdom, hnoeth, hdim, ?_⟩
    intro z hz
    have hzZ : IsIntegral ℤ z := isIntegral_trans _ hz
    by_contra hnot
    have hex_n : ∃ n : ℕ, 0 < n ∧ ∃ x : L, IsIntegral ℤ x ∧ ¬ (∃ y : R, ι y = x) ∧ ∃ y : R, ι y = (n : L) * x :=
      ⟨d.natAbs, Int.natAbs_pos.mpr hd_ne, z, hzZ, by rwa [← halg_eq], by
        have hmem := hd_mem z hzZ
        have hmem' : ((d.natAbs : ℤ) : L) * z ∈ Algebra.adjoin ℤ ({AdjoinRoot.root mQ} : Set L) := by
          rcases Int.natAbs_eq d with hpos | hneg
          · rwa [← hpos]
          · have : ((d.natAbs : ℤ) : L) * z = -((d : L) * z) := by
              have : (d.natAbs : ℤ) = -d := by omega
              rw [this]; push_cast; ring
            rw [this]; exact Subalgebra.neg_mem _ hmem
        obtain ⟨y, hy⟩ := (hrange_iff _).mpr hmem'
        exact ⟨y, by simpa using hy⟩⟩
    classical
    let n₀ := Nat.find hex_n
    obtain ⟨hn₀_pos, x, hx_int, hx_not, y, hy⟩ := Nat.find_spec hex_n
    have hn₀_gt1 : 1 < n₀ := by
      by_contra hle; push Not at hle
      have h1 : n₀ = 1 := by omega
      exact hx_not ⟨y, by rw [hy, show Nat.find hex_n = 1 from h1]; simp⟩
    let p : ℕ := n₀.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n₀
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0; rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hk; omega
    let β : L := (k : L) * x
    have hβ_int : IsIntegral ℤ β := (isIntegral_natCast (R := ℤ) k).mul hx_int
    have hβ_not : ¬ (∃ r : R, ι r = β) := by
      intro hmem
      have hlt : k < n₀ := by nlinarith [hp.one_lt]
      exact Nat.find_min hex_n hlt ⟨hk_pos, x, hx_int, hx_not, hmem⟩
    have hpβ_mem : ∃ r : R, ι r = (p : L) * β := by
      refine ⟨y, ?_⟩
      rw [hy, show Nat.find hex_n = p * k from hk]; dsimp [β]; rw [Nat.cast_mul, mul_assoc]
    have hpL_ne : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
    let S : Ideal (ZMod p)[X] :=
      { carrier := {f | ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod p)) = f ∧
          IsIntegral ℤ (ι (Ideal.Quotient.mk (Ideal.span {m}) F) / (p : L))}
        add_mem' := fun {a b} ⟨F, hF, hiF⟩ ⟨G, hG, hiG⟩ =>
          ⟨F + G, by rw [Polynomial.map_add, hF, hG], by
            rw [map_add, map_add, add_div]; exact hiF.add hiG⟩
        zero_mem' := ⟨0, by simp, by simp [isIntegral_zero]⟩
        smul_mem' := fun c {a} ⟨F, hF, hiF⟩ => by
          obtain ⟨C0, hC0⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective c
          refine ⟨C0 * F, by rw [Polynomial.map_mul, hC0, hF, smul_eq_mul], ?_⟩
          rw [map_mul, map_mul, mul_div_assoc]
          have hC0_int : IsIntegral ℤ (ι (Ideal.Quotient.mk (Ideal.span {m}) C0)) := by
            rw [← halg_eq]
            exact (hint_R_Z.isIntegral _).map (IsScalarTower.toAlgHom ℤ R L)
          exact hC0_int.mul hiF }
    have hm_mem_S : m.map (Int.castRingHom (ZMod p)) ∈ S :=
      ⟨m, rfl, by
        have : Ideal.Quotient.mk (Ideal.span {m}) m = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton m))
        rw [this, map_zero, zero_div]; exact isIntegral_zero⟩
    have h1_not_S : (1 : (ZMod p)[X]) ∉ S := by
      rintro ⟨F, hF, hF_int⟩
      have hdiff : C (p : ℤ) ∣ F - 1 := C_p_dvd_of_map_eq_zero (by rw [Polynomial.map_sub, hF, Polynomial.map_one, sub_self])
      obtain ⟨T, hT⟩ := hdiff
      have hF_eq : F = 1 + C (p : ℤ) * T := eq_add_of_sub_eq' hT
      have hinv_int : IsIntegral ℤ ((p : L)⁻¹) := by
        have hp_mk : ι (Ideal.Quotient.mk (Ideal.span {m}) (C (p : ℤ))) = (p : L) := by
          rw [quotient_mk_C_nat, map_natCast]
        have heq : (p : L)⁻¹ = ι (Ideal.Quotient.mk (Ideal.span {m}) F) / (p : L) -
            ι (Ideal.Quotient.mk (Ideal.span {m}) T) := by
          rw [hF_eq, map_add, map_one, map_mul, map_add, map_one, map_mul, hp_mk,
            add_div, one_div, mul_div_cancel_left₀ _ hpL_ne, add_sub_cancel_right]
        rw [heq]
        exact hF_int.sub (by
          rw [← halg_eq]
          exact (hint_R_Z.isIntegral (Ideal.Quotient.mk (Ideal.span {m}) T)).map (IsScalarTower.toAlgHom ℤ R L))
      have hinv_intQ : IsIntegral ℤ ((p : ℚ)⁻¹) := by
        have hinj : Function.Injective (algebraMap ℚ L) := RingHom.injective _
        exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ L) hinj).mp (by simpa using hinv_int)
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ)).mp hinv_intQ
      have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨a, by
        have : (p : ℚ) * (a : ℚ) = 1 := by
          have := congrArg (fun q : ℚ => (p : ℚ) * q) ha
          simpa [mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0)] using this
        exact_mod_cast this.symm⟩
      exact hp.not_dvd_one (by exact_mod_cast hp_dvd1)
    have hS_ne : S ≠ ⊥ := by
      intro hbot
      obtain ⟨r, hr⟩ := hpβ_mem
      obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hH_mem : H.map (Int.castRingHom (ZMod p)) ∈ S :=
        ⟨H, rfl, by rw [hr, mul_div_cancel_left₀ _ hpL_ne]; exact hβ_int⟩
      rw [hbot, Ideal.mem_bot] at hH_mem
      obtain ⟨H0, hH0⟩ := C_p_dvd_of_map_eq_zero hH_mem
      refine hβ_not ⟨Ideal.Quotient.mk (Ideal.span {m}) H0, ?_⟩
      have hp_mk : ι (Ideal.Quotient.mk (Ideal.span {m}) (C (p : ℤ))) = (p : L) := by
        rw [quotient_mk_C_nat, map_natCast]
      have : (p : L) * ι (Ideal.Quotient.mk (Ideal.span {m}) H0) = (p : L) * β := by
        rw [← hr, hH0, map_mul, map_mul, hp_mk]
      exact mul_left_cancel₀ hpL_ne this
    let ubar := Submodule.IsPrincipal.generator S
    have hS_eq : S = Ideal.span {ubar} := (Submodule.IsPrincipal.span_singleton_generator S).symm
    have hubar_mem : ubar ∈ S := hS_eq ▸ Ideal.subset_span (Set.mem_singleton ubar)
    have hubar_dvd : ubar ∣ m.map (Int.castRingHom (ZMod p)) :=
      Ideal.mem_span_singleton.mp (hS_eq ▸ hm_mem_S)
    obtain ⟨vbar, hvbar⟩ := hubar_dvd
    have hvbar_nu : ¬ IsUnit vbar := by
      intro hv
      obtain ⟨r, hr⟩ := hpβ_mem
      obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hH_mem : H.map (Int.castRingHom (ZMod p)) ∈ S :=
        ⟨H, rfl, by rw [hr, mul_div_cancel_left₀ _ hpL_ne]; exact hβ_int⟩
      have hm_dvd_H : m.map (Int.castRingHom (ZMod p)) ∣ H.map (Int.castRingHom (ZMod p)) := by
        have hu_dvd_H : ubar ∣ H.map (Int.castRingHom (ZMod p)) :=
          Ideal.mem_span_singleton.mp (hS_eq ▸ hH_mem)
        obtain ⟨w, hw⟩ := hv
        have hm_dvd_u : m.map (Int.castRingHom (ZMod p)) ∣ ubar :=
          ⟨↑w⁻¹, by rw [hvbar, ← hw, mul_assoc, Units.mul_inv, mul_one]⟩
        exact dvd_trans hm_dvd_u hu_dvd_H
      have hH_mod0 : (H %ₘ m).map (Int.castRingHom (ZMod p)) = 0 := by
        rw [map_modByMonic (Int.castRingHom (ZMod p)) hm]
        exact (modByMonic_eq_zero_iff_dvd (hm.map _)).mpr hm_dvd_H
      obtain ⟨H0, hH0⟩ := C_p_dvd_of_map_eq_zero hH_mod0
      refine hβ_not ⟨Ideal.Quotient.mk (Ideal.span {m}) H0, ?_⟩
      have hmk_eq : Ideal.Quotient.mk (Ideal.span {m}) H = Ideal.Quotient.mk (Ideal.span {m}) (H %ₘ m) := by
        have hm0 : Ideal.Quotient.mk (Ideal.span {m}) m = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton m))
        conv_lhs => rw [← modByMonic_add_div H m]
        rw [map_add, map_mul, hm0, zero_mul, add_zero]
      have : (p : L) * ι (Ideal.Quotient.mk (Ideal.span {m}) H0) = (p : L) * β := by
        rw [← hr, hmk_eq, hH0, map_mul, map_mul, quotient_mk_C_nat, map_natCast]
      exact mul_left_cancel₀ hpL_ne this
    have hvbar_ne : vbar ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hvbar; exact (hm.map _).ne_zero hvbar
    obtain ⟨gbar', hg_irr', hg_dvd'⟩ := WfDvdMonoid.exists_irreducible_factor hvbar_nu hvbar_ne
    let gbar := C (gbar'.leadingCoeff)⁻¹ * gbar'
    have hgbar_mon : gbar.Monic := by
      rw [Monic, ← coeff_natDegree, natDegree_C_mul (by simp [hg_irr'.ne_zero]), coeff_C_mul]
      simp [hg_irr'.ne_zero]
    have hgbar_irr : Irreducible gbar :=
      (associated_unit_mul_left gbar' (C (gbar'.leadingCoeff)⁻¹)
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simp [hg_irr'.ne_zero])))).symm.irreducible hg_irr'
    have hgbar_dvd_v : gbar ∣ vbar :=
      dvd_trans ⟨C gbar'.leadingCoeff, by dsimp [gbar]; rw [mul_right_comm, ← map_mul]; simp [hg_irr'.ne_zero]⟩ hg_dvd'
    obtain ⟨u, hu_map, hu_int⟩ := hubar_mem
    obtain ⟨v, hv_map⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective vbar
    have lift_monic : ∀ fbar : (ZMod p)[X], fbar.Monic →
        ∃ f : ℤ[X], f.Monic ∧ f.map (Int.castRingHom (ZMod p)) = fbar := by
      intro fbar hfbar
      let f : ℤ[X] := X ^ fbar.natDegree +
        ∑ i ∈ Finset.range fbar.natDegree, monomial i ((fbar.coeff i).val : ℤ)
      have hf_mon : f.Monic := by
        have hlt : (∑ i ∈ Finset.range fbar.natDegree, monomial i ((fbar.coeff i).val : ℤ) : ℤ[X]).degree <
            (X ^ fbar.natDegree : ℤ[X]).degree := by
          rw [degree_X_pow]
          refine lt_of_le_of_lt (degree_sum_le _ _) ?_
          rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
          intro i hi
          exact lt_of_le_of_lt (degree_monomial_le i ((fbar.coeff i).val : ℤ)) (by exact_mod_cast Finset.mem_range.mp hi)
        exact (monic_X_pow fbar.natDegree).add_of_left hlt
      have hf_map : f.map (Int.castRingHom (ZMod p)) = fbar := by
        ext i; dsimp only [f]
        rw [Polynomial.map_add, coeff_add, Polynomial.map_pow, map_X, coeff_X_pow,
          Polynomial.map_sum, finsetSum_coeff]
        by_cases hi : i < fbar.natDegree
        · rw [if_neg (ne_of_lt hi), zero_add, Finset.sum_eq_single i]
          · simp [map_monomial]
          · intro j _ hji; simp [map_monomial, coeff_monomial, hji]
          · intro h; exact absurd (Finset.mem_range.mpr hi) h
        · rw [Finset.sum_eq_zero fun j hj => by
            have : j ≠ i := by have := Finset.mem_range.mp hj; omega
            simp [map_monomial, coeff_monomial, this], add_zero]
          by_cases heq : i = fbar.natDegree
          · subst heq; simp [hfbar.leadingCoeff]
          · rw [if_neg heq, coeff_eq_zero_of_natDegree_lt (by omega)]
      exact ⟨f, hf_mon, hf_map⟩
    obtain ⟨g, hg_mon, hg_map⟩ := lift_monic gbar hgbar_mon
    have hr_exists : ∃ r : ℤ[X], m = u * v + C (p : ℤ) * r := by
      obtain ⟨r, hr⟩ := C_p_dvd_of_map_eq_zero (p := p) (f := m - u * v) (by
        rw [Polynomial.map_sub, Polynomial.map_mul, hu_map, hv_map, ← hvbar, sub_self])
      exact ⟨r, eq_add_of_sub_eq' hr⟩
    obtain ⟨r, hr_eq⟩ := hr_exists
    let 𝔭 : Ideal R := Ideal.span {(p : R), Ideal.Quotient.mk (Ideal.span {m}) g}
    let ψ : ℤ[X] →+* ((ZMod p)[X] ⧸ Ideal.span {gbar}) :=
      (Ideal.Quotient.mk (Ideal.span {gbar})).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
    have hψ_ker : Ideal.span {m} ≤ RingHom.ker ψ := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {gbar}) (m.map (Int.castRingHom (ZMod p))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hvbar]
      exact dvd_mul_of_dvd_right hgbar_dvd_v ubar
    let ψR : R →+* ((ZMod p)[X] ⧸ Ideal.span {gbar}) := Ideal.Quotient.lift _ ψ hψ_ker
    have h𝔭_le_ker : 𝔭 ≤ RingHom.ker ψR := by
      rw [Ideal.span_le]; intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha2
      · change ψR (p : R) = 0; rw [map_natCast]
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {gbar})) p,
          show (p : (ZMod p)[X]) = 0 by simp, map_zero]
      · rw [Set.mem_singleton_iff.mp ha2]
        change Ideal.Quotient.mk (Ideal.span {gbar}) (g.map (Int.castRingHom (ZMod p))) = 0
        rw [hg_map, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton gbar)
    have hker_eq : RingHom.ker ψR = 𝔭 := by
      refine le_antisymm ?_ h𝔭_le_ker
      intro a hmem
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hgbar_dvd_F : gbar ∣ F.map (Int.castRingHom (ZMod p)) :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
      rw [← hg_map] at hgbar_dvd_F
      obtain ⟨qbar, hqbar⟩ := hgbar_dvd_F
      obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective qbar
      obtain ⟨T, hT⟩ := C_p_dvd_of_map_eq_zero (p := p) (f := F - g * Q) (by
        rw [Polynomial.map_sub, Polynomial.map_mul, hQ, ← hqbar, sub_self])
      have hF_eq : F = g * Q + C (p : ℤ) * T := eq_add_of_sub_eq' hT
      have : Ideal.Quotient.mk (Ideal.span {m}) F =
          Ideal.Quotient.mk (Ideal.span {m}) g * Ideal.Quotient.mk (Ideal.span {m}) Q +
          (p : R) * Ideal.Quotient.mk (Ideal.span {m}) T := by
        rw [hF_eq, map_add, map_mul, map_mul, quotient_mk_C_nat]
      rw [this]
      exact 𝔭.add_mem (𝔭.mul_mem_right _ (Ideal.subset_span (by simp)))
        (𝔭.mul_mem_right _ (Ideal.subset_span (by simp)))
    have : (Ideal.span {gbar} : Ideal (ZMod p)[X]).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hgbar_irr
    have : Field ((ZMod p)[X] ⧸ Ideal.span {gbar}) := Ideal.Quotient.field _
    have h𝔭_ne_top : 𝔭 ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ RingHom.ker ψR := h𝔭_le_ker (htop ▸ Submodule.mem_top)
      exact one_ne_zero (by simpa using h1 : (1 : (ZMod p)[X] ⧸ Ideal.span {gbar}) = 0)
    have : 𝔭.IsPrime := hker_eq ▸ RingHom.ker_isPrime ψR
    let O := integralClosure R L
    obtain ⟨𝔓, _, h𝔓_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔭 (S := O) (by
        have hinj : Function.Injective (algebraMap R O) := fun x y hxy =>
          IsFractionRing.injective R L (congrArg Subtype.val hxy)
        rw [(RingHom.injective_iff_ker_eq_bot (algebraMap R O)).mp hinj]; exact bot_le)
    have hmem_𝔓_imp_dvd : ∀ F : ℤ[X],
        algebraMap R O (Ideal.Quotient.mk (Ideal.span {m}) F) ∈ 𝔓 →
        gbar ∣ F.map (Int.castRingHom (ZMod p)) := by
      intro F hF
      have hF_in_𝔭 : Ideal.Quotient.mk (Ideal.span {m}) F ∈ 𝔭 := by rw [← h𝔓_over]; exact hF
      have : Ideal.Quotient.mk (Ideal.span {m}) F ∈ RingHom.ker ψR := h𝔭_le_ker hF_in_𝔭
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
    have hp_in_𝔓 : algebraMap R O (p : R) ∈ 𝔓 := by
      have : (p : R) ∈ 𝔭 := Ideal.subset_span (by simp)
      rw [← h𝔓_over] at this; exact this
    let cO : O := ⟨algebraMap R L (Ideal.Quotient.mk (Ideal.span {m}) u) / (p : L),
      IsIntegral.tower_top (R := ℤ) (A := R) (by rwa [halg_eq])⟩
    have hgbar_dvd_u : gbar ∣ ubar := by
      rw [← hu_map]
      refine hmem_𝔓_imp_dvd u ?_
      have heq : algebraMap R O (Ideal.Quotient.mk (Ideal.span {m}) u) = algebraMap R O (p : R) * cO := by
        ext; change algebraMap R L _ = algebraMap R L (p : R) * (_ / (p : L))
        rw [map_natCast, mul_div_cancel₀ _ hpL_ne]
      rw [heq]; exact 𝔓.mul_mem_right cO hp_in_𝔓
    have hgbar_dvd_r : gbar ∣ r.map (Int.castRingHom (ZMod p)) := by
      have hv_in_𝔓 : algebraMap R O (Ideal.Quotient.mk (Ideal.span {m}) v) ∈ 𝔓 := by
        have hv_ker : Ideal.Quotient.mk (Ideal.span {m}) v ∈ RingHom.ker ψR := by
          change Ideal.Quotient.mk (Ideal.span {gbar}) (v.map (Int.castRingHom (ZMod p))) = 0
          rw [hv_map, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hgbar_dvd_v
        rw [hker_eq] at hv_ker
        rw [← h𝔓_over] at hv_ker; exact hv_ker
      refine hmem_𝔓_imp_dvd r ?_
      have heq : algebraMap R O (Ideal.Quotient.mk (Ideal.span {m}) r) =
          -(cO * algebraMap R O (Ideal.Quotient.mk (Ideal.span {m}) v)) := by
        ext
        have hm0 : Ideal.Quotient.mk (Ideal.span {m}) m = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton m))
        have hrel := congrArg (fun f : ℤ[X] => algebraMap R L (Ideal.Quotient.mk (Ideal.span {m}) f)) hr_eq
        simp only [hm0, map_zero, map_add, map_mul, quotient_mk_C_nat, map_natCast] at hrel
        change algebraMap R L _ = -(algebraMap R L _ / (p : L) * algebraMap R L _)
        exact mul_left_cancel₀ hpL_ne (by
          rw [mul_neg, ← mul_assoc, mul_div_cancel₀ _ hpL_ne]; linear_combination -hrel)
      rw [heq]; exact neg_mem (𝔓.mul_mem_left cO hv_in_𝔓)
    have hgbar2_dvd_m : gbar ^ 2 ∣ m.map (Int.castRingHom (ZMod p)) := by
      rw [hvbar, pow_two]; exact mul_dvd_mul hgbar_dvd_u hgbar_dvd_v
    have hp2_dvd_mmod : C ((p : ℤ) ^ 2) ∣ m %ₘ g := by
      have lift_div : ∀ f : ℤ[X], gbar ∣ f.map (Int.castRingHom (ZMod p)) →
          ∃ f₁ f₂ : ℤ[X], f = g * f₁ + C (p : ℤ) * f₂ := by
        intro f hf; rw [← hg_map] at hf
        obtain ⟨qbar, hqbar⟩ := hf
        obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective qbar
        obtain ⟨T, hT⟩ := C_p_dvd_of_map_eq_zero (p := p) (f := f - g * Q) (by
          rw [Polynomial.map_sub, Polynomial.map_mul, hQ, ← hqbar, sub_self])
        exact ⟨Q, T, eq_add_of_sub_eq' hT⟩
      obtain ⟨u₁, u₂, hu_eq⟩ := lift_div u (by rwa [hu_map])
      obtain ⟨v₁, v₂, hv_eq⟩ := lift_div v (by rwa [hv_map])
      obtain ⟨r₁, r₂, hr_eq'⟩ := lift_div r hgbar_dvd_r
      have hm_exp : m = C ((p : ℤ) ^ 2) * (u₂ * v₂ + r₂) +
          g * (g * u₁ * v₁ + C (p : ℤ) * (u₁ * v₂ + u₂ * v₁ + r₁)) := by
        rw [hr_eq, hu_eq, hv_eq, hr_eq', pow_two, map_mul]; ring
      rw [hm_exp, add_mul_modByMonic_left _ _ hg_mon, C_mul_modByMonic _ _ hg_mon]
      exact dvd_mul_right _ _
    exact h2 p hp g hg_mon ⟨by rwa [hg_map], by rwa [hg_map], hp2_dvd_mmod⟩
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_finish
