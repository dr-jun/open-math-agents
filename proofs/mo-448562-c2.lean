import OMAStatements.S_mo_448562_c2

namespace OMA.P_mo_448562_c2

open Polynomial NumberField

private lemma mem_range_zmodCastHom_iff {k : Type*} [Field k] {p : ℕ} (hp : p.Prime)
    [CharP k p] (y : k) :
    y ^ p = y ↔ ∃ x : ZMod p, ZMod.castHom (dvd_refl p) k x = y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let ι : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  constructor
  · intro hy
    let g : k[X] := X ^ p - X
    have hp_gt : 1 < p := hp.one_lt
    have hdeg_pow : (X ^ p : k[X]).natDegree = p := natDegree_X_pow p
    have hdeg_X : (X : k[X]).natDegree = 1 := natDegree_X
    have hg_deg : g.natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg_X, hdeg_pow]; exact hp_gt), hdeg_pow]
    have hg_ne : g ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hg_deg
      omega
    let S : Finset k := Finset.univ.image ι
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, ZMod.card]
    have hS_sub : S ⊆ g.roots.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨x, -, rfl⟩ := hz
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      simp [g, ← map_pow, ZMod.pow_card]
    have hcard_le : g.roots.toFinset.card ≤ S.card := by
      calc g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := card_roots' g
        _ = p := hg_deg
        _ = S.card := hS_card.symm
    have hEq : g.roots.toFinset = S := (Finset.eq_of_subset_of_card_le hS_sub hcard_le).symm
    have hy_mem : y ∈ g.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      simp [g, hy]
    rw [hEq, Finset.mem_image] at hy_mem
    obtain ⟨x, -, hx⟩ := hy_mem
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rw [← map_pow, ZMod.pow_card]

private lemma artinSymbol_nonempty
    (f : ℤ[X])
    (K : Type) [Field K] [NumberField K]
    [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))]
    (p : ℕ) (hp : p.Prime) :
    (OMA.S_mo_448562_c2.artinSymbol K p).Nonempty := by
  have : Normal ℚ K := Normal.of_isSplittingField (f.map (Int.castRingHom ℚ))
  have : IsGalois ℚ K := ⟨⟩
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : I.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr hp_int
  obtain ⟨P, -, hP_prime, hP_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal (𝓞 K))
    (by
      intro x hx
      rw [Ideal.mem_comap] at hx
      change algebraMap ℤ (𝓞 K) x = 0 at hx
      have : x = 0 := (FaithfulSMul.algebraMap_injective ℤ (𝓞 K)) (by simpa using hx)
      simp [this])
  have : P.IsPrime := hP_prime
  have hP_over : P.LiesOver I := ⟨hP_under.symm⟩
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 K)) := by
      rw [hP_under]
      exact Ideal.mem_span_singleton_self (p : ℤ)
    rw [hbot, Ideal.mem_comap] at hp_mem
    have hpz : (p : ℤ) = 0 := (FaithfulSMul.algebraMap_injective ℤ (𝓞 K)) (by simpa using hp_mem)
    exact hp.ne_zero (by exact_mod_cast hpz)
  have : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP_ne_bot
  have : Algebra.IsInvariant ℤ (𝓞 K) (K ≃ₐ[ℚ] K) := by
    refine ⟨fun b hb => ?_⟩
    have hinv := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
    refine hinv.isInvariant b (fun g => ?_)
    have hg : algebraMap (𝓞 K) K (galRestrict ℤ ℚ K (𝓞 K) g b) = algebraMap (𝓞 K) K b := by
      rw [algebraMap_galRestrict_apply]
      have hfix : algebraMap (𝓞 K) K (g • b) = algebraMap (𝓞 K) K b := congrArg _ (hb g)
      exact hfix
    exact FaithfulSMul.algebraMap_injective (𝓞 K) K hg
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) P
  exact ⟨σ, P, hP_prime, hP_over, hσ⟩

private lemma root_mod_p_iff_fixed_root
    (f : ℤ[X]) (hf_monic : f.Monic)
    (K : Type) [Field K] [NumberField K]
    [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))]
    (p : ℕ) (hp : p.Prime)
    (hsep : (f.map (Int.castRingHom (ZMod p))).Separable)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ∈ OMA.S_mo_448562_c2.artinSymbol K p) :
    (∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
      ∃ β : K, aeval β f = 0 ∧ σ β = β := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP_prime, hP_over, hFrob⟩ := hσ
  have : P.IsPrime := hP_prime
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_under : P.under ℤ = I := hP_over.over.symm
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : ℤ) ∈ P.under ℤ := by
      rw [hP_under]; exact Ideal.mem_span_singleton_self (p : ℤ)
    rw [hbot, Ideal.under_def, Ideal.mem_comap] at hp_mem
    have hpz : (p : ℤ) = 0 := (FaithfulSMul.algebraMap_injective ℤ (𝓞 K)) (by simpa using hp_mem)
    exact hp.ne_zero (by exact_mod_cast hpz)
  have : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let π : 𝓞 K →+* (𝓞 K ⧸ P) := Ideal.Quotient.mk P
  have hp_zero : (p : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast π p, Ideal.Quotient.eq_zero_iff_mem]
    have hp_mem : (p : ℤ) ∈ P.under ℤ := by
      rw [hP_under]; exact Ideal.mem_span_singleton_self (p : ℤ)
    rw [Ideal.under_def, Ideal.mem_comap] at hp_mem
    simpa using hp_mem
  have : CharP (𝓞 K ⧸ P) p := by
    obtain ⟨q, hq⟩ := CharP.exists (𝓞 K ⧸ P)
    have hq_dvd : q ∣ p := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) q p).mp hp_zero
    have hq_ne_one : q ≠ 1 := fun h1 => by
      have h01 : ((1 : ℕ) : 𝓞 K ⧸ P) = 0 := h1 ▸ CharP.cast_eq_zero (𝓞 K ⧸ P) q
      simp at h01
    rcases hp.eq_one_or_self_of_dvd q hq_dvd with rfl | rfl
    · exact absurd rfl hq_ne_one
    · exact hq
  let ι : ZMod p →+* (𝓞 K ⧸ P) := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [hP_under]
    calc Nat.card (ℤ ⧸ I) = Nat.card (ZMod p) := Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv
      _ = p := Nat.card_zmod p
  have hFrob_eq : ∀ a : 𝓞 K, π (σ • a) = (π a) ^ p := by
    intro a
    simpa [π, hcard] using hFrob.mk_apply a
  let fO : (𝓞 K)[X] := f.map (algebraMap ℤ (𝓞 K))
  let fK : K[X] := f.map (algebraMap ℤ K)
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  let fk : (𝓞 K ⧸ P)[X] := fp.map ι
  have hcomp_fk : fk = fO.map π := by
    simp only [fk, fp, fO, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hcomp_fK : fK = fO.map (algebraMap (𝓞 K) K) := by
    simp only [fK, fO, Polynomial.map_map]
    congr 1
  have hcomp_fQ : fK = fQ.map (algebraMap ℚ K) := by
    simp only [fK, fQ, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hfK_monic : fK.Monic := hf_monic.map _
  have hsplits : fK.Splits := by
    rw [hcomp_fQ]
    exact IsSplittingField.splits K fQ
  have hroot_int : ∀ r : K, r ∈ fK.roots → ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = r := by
    intro r hr
    have h0 : aeval r f = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hfK_monic.ne_zero).mp hr
    have hint : IsIntegral ℤ r := ⟨f, hf_monic, h0⟩
    exact ⟨⟨r, hint⟩, rfl⟩
  have hfK_prod : fK = (fK.roots.map fun r => X - C r).prod := by
    have := hsplits.eq_prod_roots
    rw [hfK_monic.leadingCoeff, map_one, one_mul] at this
    exact this
  let liftRoot : K → 𝓞 K := fun r =>
    if hr : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = r then hr.choose else 0
  have hlift_spec : ∀ r ∈ fK.roots, algebraMap (𝓞 K) K (liftRoot r) = r := by
    intro r hr
    have hex := hroot_int r hr
    dsimp only [liftRoot]
    rw [dif_pos hex]
    exact hex.choose_spec
  let s : Multiset (𝓞 K) := fK.roots.map liftRoot
  have hs_map : s.map (algebraMap (𝓞 K) K) = fK.roots := by
    simp only [s, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id fK.roots]
    apply Multiset.map_congr rfl
    intro r hr
    exact hlift_spec r hr
  have hfO_prod : fO = (s.map fun a => X - C a).prod := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [← hcomp_fK, hfK_prod, Polynomial.map_multiset_prod, ← hs_map]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.map_sub, map_X, map_C]
  have hfk_prod : fk = ((s.map π).map fun y => X - C y).prod := by
    rw [hcomp_fk, hfO_prod, Polynomial.map_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.map_sub, map_X, map_C]
  have hfk_roots : fk.roots = s.map π := by
    rw [hfk_prod, Polynomial.roots_multiset_prod_X_sub_C]
  have hfk_sep : fk.Separable := hsep.map
  have hs_nodup_map : (s.map π).Nodup := by
    rw [← hfk_roots]
    exact Polynomial.nodup_roots hfk_sep
  have hs_mem_iff : ∀ a : 𝓞 K, a ∈ s ↔ aeval (algebraMap (𝓞 K) K a) f = 0 := by
    intro a
    constructor
    · intro ha
      have hmem : algebraMap (𝓞 K) K a ∈ fK.roots := by
        rw [← hs_map]
        exact Multiset.mem_map_of_mem _ ha
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hfK_monic.ne_zero).mp hmem
    · intro h0
      have hmem : algebraMap (𝓞 K) K a ∈ fK.roots := by
        rw [mem_roots hfK_monic.ne_zero]
        simpa [fK, aeval_def, eval₂_eq_eval_map] using h0
      rw [← hs_map, Multiset.mem_map] at hmem
      obtain ⟨b, hb, hab⟩ := hmem
      have : b = a := FaithfulSMul.algebraMap_injective (𝓞 K) K hab
      rwa [← this]
  have hπ_inj : ∀ a ∈ s, ∀ b ∈ s, π a = π b → a = b := by
    intro a ha b hb hab
    exact (Multiset.nodup_map_iff_inj_on (Multiset.Nodup.of_map π hs_nodup_map)).mp
      hs_nodup_map a ha b hb hab
  have hσ_coe : ∀ a : 𝓞 K, algebraMap (𝓞 K) K (σ • a) = σ (algebraMap (𝓞 K) K a) := fun _ => rfl
  constructor
  · rintro ⟨x, hx⟩
    have hfk_root : ι x ∈ fk.roots := by
      rw [mem_roots hfk_sep.ne_zero, IsRoot.def, eval_map, eval₂_at_apply, hx, map_zero]
    rw [hfk_roots, Multiset.mem_map] at hfk_root
    obtain ⟨a, ha, hπa⟩ := hfk_root
    have ha0 : aeval (algebraMap (𝓞 K) K a) f = 0 := (hs_mem_iff a).mp ha
    refine ⟨algebraMap (𝓞 K) K a, ha0, ?_⟩
    have hσa_mem : σ • a ∈ s := by
      rw [hs_mem_iff, hσ_coe]
      have h1 : aeval (σ (algebraMap (𝓞 K) K a)) fQ = σ (aeval (algebraMap (𝓞 K) K a) fQ) :=
        aeval_algHom_apply σ.toAlgHom _ _
      have h2 : ∀ z : K, aeval z fQ = aeval z f := fun z => by
        change aeval z (f.map (algebraMap ℤ ℚ)) = aeval z f
        exact aeval_map_algebraMap ℚ z f
      rw [← h2, h1, h2, ha0, map_zero]
    have hπ_eq : π (σ • a) = π a := by
      rw [hFrob_eq, hπa, ← map_pow, ZMod.pow_card]
    have hfix : σ • a = a := hπ_inj (σ • a) hσa_mem a ha hπ_eq
    rw [← hσ_coe, hfix]
  · rintro ⟨β, hβ0, hβfix⟩
    have hint : IsIntegral ℤ β := ⟨f, hf_monic, hβ0⟩
    let a : 𝓞 K := ⟨β, hint⟩
    have ha_coe : algebraMap (𝓞 K) K a = β := rfl
    have ha_mem : a ∈ s := (hs_mem_iff a).mpr (by simpa [ha_coe] using hβ0)
    have hfix : σ • a = a := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [hσ_coe, ha_coe, hβfix]
    have hpow : (π a) ^ p = π a := by
      rw [← hFrob_eq, hfix]
    obtain ⟨x, hx⟩ := (mem_range_zmodCastHom_iff hp (π a)).mp hpow
    refine ⟨x, ?_⟩
    have hfk_eval : fk.eval (π a) = 0 := by
      have : π a ∈ fk.roots := by
        rw [hfk_roots]; exact Multiset.mem_map_of_mem π ha_mem
      exact (mem_roots hfk_sep.ne_zero).mp this
    rw [← hx, eval_map, eval₂_at_apply] at hfk_eval
    exact ι.injective (by simpa using hfk_eval)

private theorem main_proof :
    ∀ f : ℤ[X], f.Monic → Irreducible f → 1 < f.natDegree →
      ∀ (K : Type) [Field K] [NumberField K] [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))],
        ∀ p : ℕ, p.Prime → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) →
          (f.map (Int.castRingHom (ZMod p))).Separable →
            ((∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
              ∀ σ ∈ OMA.S_mo_448562_c2.artinSymbol K p, ∃ β : K, aeval β f = 0 ∧ σ β = β) ∧
            ((∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
              ∃ σ ∈ OMA.S_mo_448562_c2.artinSymbol K p, ∃ β : K, aeval β f = 0 ∧ σ β = β) := by
  intro f hf_monic _ _ K _ _ _ p hp _ hsep
  have hne : (OMA.S_mo_448562_c2.artinSymbol K p).Nonempty := artinSymbol_nonempty f K p hp
  constructor
  · constructor
    · intro hx σ hσ
      exact (root_mod_p_iff_fixed_root f hf_monic K p hp hsep hσ).mp hx
    · intro hall
      obtain ⟨σ, hσ⟩ := hne
      exact (root_mod_p_iff_fixed_root f hf_monic K p hp hsep hσ).mpr (hall σ hσ)
  · constructor
    · intro hx
      obtain ⟨σ, hσ⟩ := hne
      exact ⟨σ, hσ, (root_mod_p_iff_fixed_root f hf_monic K p hp hsep hσ).mp hx⟩
    · rintro ⟨σ, hσ, hβ⟩
      exact (root_mod_p_iff_fixed_root f hf_monic K p hp hsep hσ).mpr hβ

end OMA.P_mo_448562_c2

theorem OMA.solution : type_of% @OMA.S_mo_448562_c2.main := by
  exact OMA.P_mo_448562_c2.main_proof
