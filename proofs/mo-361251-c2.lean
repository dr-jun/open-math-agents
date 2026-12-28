import OMAStatements.S_mo_361251_c2

namespace OMA.P_mo_361251_c2

open Polynomial Finset

private lemma discr_map_eq {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {f : R[X]} (hf : f.Monic) (hn : 0 < f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  have hd : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  have h1 := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp hn)
  have h2 := resultant_deriv (f := f.map φ) (natDegree_pos_iff_degree_pos.mp (hd.symm ▸ hn))
  rw [hf.leadingCoeff, mul_one] at h1
  rw [(hf.map φ).leadingCoeff, mul_one, hd, derivative_map, resultant_map_map, h1] at h2
  have hinv : ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) = 1 := by
    rw [← mul_pow]; norm_num
  have := congr_arg (fun x => (-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2) * x) h2
  simpa [map_mul, map_pow, map_neg, map_one, ← mul_assoc, hinv] using this.symm

private lemma prod_erase_eq_sign_mul_sq {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ univ.erase i, (v i - v j) =
      (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Ioi i, (v j - v i)) ^ 2 := by
  have hsplit : ∀ i : Fin n,
      ∏ j ∈ univ.erase i, (v i - v j) =
        (∏ j ∈ Iio i, (v i - v j)) * (∏ j ∈ Ioi i, (v i - v j)) := by
    intro i
    rw [← prod_union]
    · congr 1; ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    · rw [disjoint_left]; intro j hj1 hj2
      exact lt_asymm (mem_Iio.mp hj1) (mem_Ioi.mp hj2)
  simp_rw [hsplit, prod_mul_distrib]
  have hswap : ∏ i : Fin n, ∏ j ∈ Iio i, (v i - v j) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (v j - v i) := by
    rw [prod_sigma', prod_sigma']
    refine prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp; simpa using hp
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
    · rintro ⟨j, i⟩ hp; exact ⟨⟨i, j⟩, by simpa using hp, rfl⟩
    · rintro ⟨i, j⟩ _; rfl
  have hneg : ∏ i : Fin n, ∏ j ∈ Ioi i, (v i - v j) =
      ∏ i : Fin n, ((-1 : R) ^ #(Ioi i) * ∏ j ∈ Ioi i, (v j - v i)) := by
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  rw [hswap, hneg, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hcard : ∑ i : Fin n, #(Ioi i) = n * (n - 1) / 2 := by
    have : ∀ i : Fin n, #(Ioi i) = n - 1 - i.val := fun i => by simp [Fin.card_Ioi]
    simp_rw [this]
    have hsum : ∑ i : Fin n, (n - 1 - i.val) = ∑ i ∈ range n, i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_bij (fun i _ => ⟨n - 1 - i.val, by omega⟩) (by simp) ?_ ?_ (by simp)
      · intro a _ b _ h; ext; have := congr_arg Fin.val h; dsimp at this; omega
      · intro b _; exact ⟨⟨n - 1 - b.val, by omega⟩, by simp, by ext; dsimp; omega⟩
    rw [hsum, sum_range_id]
  rw [hcard]; ring

private lemma discr_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (v : Fin n → R) :
    (∏ i : Fin n, (X - C (v i))).discr = (Matrix.det (Matrix.vandermonde v)) ^ 2 := by
  nontriviality R
  let F : R[X] := ∏ i : Fin n, (X - C (v i))
  have hmon : F.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (v i)
  have hdeg : F.natDegree = n := by
    simp [F, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (v i)]
  have hder_deg : F.derivative.natDegree ≤ n - 1 := by
    have := natDegree_derivative_le F; omega
  have hres := resultant_deriv (f := F) (natDegree_pos_iff_degree_pos.mp (hdeg.symm ▸ hn))
  rw [hmon.leadingCoeff, mul_one, hdeg] at hres
  have hres2 : resultant F F.derivative n (n - 1) =
      ∏ i : Fin n, eval (v i) F.derivative := by
    have := fun i : Fin n => resultant_X_sub_C_pow_left (v i) F.derivative 1 (n - 1) hder_deg
    have hprod := resultant_prod_left univ (fun i : Fin n => X - C (v i)) F.derivative (n - 1)
      (by simp [monic_X_sub_C]) hder_deg
    have hres_eq : F.resultant F.derivative n (n - 1) =
        ∏ i : Fin n, (X - C (v i)).resultant F.derivative (X - C (v i)).natDegree (n - 1) := by
      have : F.resultant F.derivative F.natDegree (n - 1) = _ := hprod
      rwa [hdeg] at this
    rw [hres_eq]
    exact prod_congr rfl fun i _ => by simpa [natDegree_X_sub_C] using (pow_one (X - C (v i)) ▸ pow_one (eval (v i) F.derivative) ▸ this i)
  have heval : ∀ i : Fin n, eval (v i) F.derivative = ∏ j ∈ univ.erase i, (v i - v j) := by
    intro i
    change eval (v i) (derivative (∏ j : Fin n, (X - C (v j)))) = _
    rw [← Finset.mul_prod_erase univ (fun j : Fin n => X - C (v j)) (mem_univ i), derivative_mul]
    simp [eval_prod]
  simp_rw [heval] at hres2
  rw [prod_erase_eq_sign_mul_sq, ← Matrix.det_vandermonde] at hres2
  have hinv : ((-1 : R) ^ (n * (n - 1) / 2)) * ((-1 : R) ^ (n * (n - 1) / 2)) = 1 := by
    rw [← mul_pow]; norm_num
  have := congr_arg (fun x => (-1 : R) ^ (n * (n - 1) / 2) * x) (hres.symm.trans hres2)
  simpa [← mul_assoc, hinv] using this

private noncomputable def evenPart (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1),
    ∏ i : Fin n, MvPolynomial.X i ^ (σ i : ℕ)

private noncomputable def oddPart (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1),
    ∏ i : Fin n, MvPolynomial.X i ^ (σ i : ℕ)

private lemma evenPart_sub_oddPart (n : ℕ) :
    evenPart n - oddPart n =
      Matrix.det (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, Matrix.transpose
          (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)) (σ i) i =
        ∏ i : Fin n, MvPolynomial.X i ^ (σ i : ℕ) := fun _ => rfl
  simp_rw [hprod]
  rw [evenPart, oddPart,
    ← sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1)]
  have hfilt : univ.filter (fun σ : Equiv.Perm (Fin n) => ¬Equiv.Perm.sign σ = 1) =
      univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1) := by
    ext σ; simp only [mem_filter, mem_univ, true_and]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hfilt, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun σ hσ => by simp [(mem_filter.mp hσ).2]
  · exact sum_congr rfl fun σ hσ => by simp [(mem_filter.mp hσ).2]

private lemma rename_even_odd {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign τ = 1 →
      MvPolynomial.rename τ (evenPart n) = evenPart n ∧
      MvPolynomial.rename τ (oddPart n) = oddPart n) ∧
    (Equiv.Perm.sign τ = -1 →
      MvPolynomial.rename τ (evenPart n) = oddPart n ∧
      MvPolynomial.rename τ (oddPart n) = evenPart n) := by
  have hterm : ∀ (s : ℤˣ),
      MvPolynomial.rename τ
        (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = s),
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (σ i : ℕ)) =
      ∑ σ ∈ univ.filter
          (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = s * Equiv.Perm.sign τ),
        ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (σ i : ℕ) := by
    intro s
    rw [map_sum]
    refine sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => σ * τ⁻¹) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, map_mul, map_inv] at hσ ⊢
      rw [hσ]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
    · intro ρ hρ
      refine ⟨ρ * τ, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, map_mul] at hρ ⊢
      rw [hρ, mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    · intro σ _
      rw [map_prod]
      simp_rw [map_pow, MvPolynomial.rename_X]
      exact prod_bij (fun i _ => τ i) (by simp) (fun _ _ _ _ h => τ.injective h)
        (fun j _ => ⟨τ⁻¹ j, by simp, by simp⟩) (fun i _ => by simp)
  constructor
  · intro h; exact ⟨by simpa [evenPart, h] using hterm 1, by simpa [oddPart, h] using hterm (-1)⟩
  · intro h; exact ⟨by simpa [evenPart, oddPart, h] using hterm 1,
      by simpa [evenPart, oddPart, h] using hterm (-1)⟩

private lemma isSym_sum_prod (n : ℕ) :
    (evenPart n + oddPart n).IsSymmetric ∧ (evenPart n * oddPart n).IsSymmetric := by
  constructor <;> intro τ <;> rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · obtain ⟨h1, h2⟩ := (rename_even_odd τ).1 h; simp [map_add, h1, h2]
  · obtain ⟨h1, h2⟩ := (rename_even_odd τ).2 h; simp [map_add, h1, h2, add_comm]
  · obtain ⟨h1, h2⟩ := (rename_even_odd τ).1 h; simp [map_mul, h1, h2]
  · obtain ⟨h1, h2⟩ := (rename_even_odd τ).2 h; simp [map_mul, h1, h2, mul_comm]

private lemma exists_discr_eq_sq_sub_four_mul (n : ℕ) (hn : 0 < n) :
    ∃ P Q : MvPolynomial (Fin n) ℤ, ∀ (f : ℤ[X]), f.Monic → f.natDegree = n →
      f.discr =
        (MvPolynomial.eval (fun i : Fin n => (-1) ^ (i.val + 1) * f.coeff (n - 1 - i.val)) P) ^ 2 -
        4 * MvPolynomial.eval (fun i : Fin n => (-1) ^ (i.val + 1) * f.coeff (n - 1 - i.val)) Q := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)
  let P : MvPolynomial (Fin n) ℤ := e.symm ⟨evenPart n + oddPart n, (isSym_sum_prod n).1⟩
  let Q : MvPolynomial (Fin n) ℤ := e.symm ⟨evenPart n * oddPart n, (isSym_sum_prod n).2⟩
  refine ⟨P, Q, fun f hf hdeg => ?_⟩
  have hP : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) P =
      evenPart n + oddPart n := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congr_arg Subtype.val (e.apply_symm_apply ⟨evenPart n + oddPart n, (isSym_sum_prod n).1⟩)
  have hQ : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Q =
      evenPart n * oddPart n := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congr_arg Subtype.val (e.apply_symm_apply ⟨evenPart n * oddPart n, (isSym_sum_prod n).2⟩)
  let F : (MvPolynomial (Fin n) ℤ)[X] := ∏ i : Fin n, (X - C (MvPolynomial.X i))
  have hcoeff : ∀ i : Fin n, (-1) ^ (i.val + 1) * F.coeff (n - 1 - i.val) =
      MvPolynomial.esymm (Fin n) ℤ (i.val + 1) := by
    intro i
    have hle : n - 1 - i.val ≤
        Multiset.card (univ.val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)) := by
      simp; omega
    have hF : F = ((univ.val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)).map
        fun t => X - C t).prod := by
      simp [F, Finset.prod]; rfl
    rw [hF, Multiset.prod_X_sub_C_coeff _ hle]
    have hsub : Multiset.card (univ.val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)) -
        (n - 1 - i.val) = i.val + 1 := by simp; omega
    have hone : (-1 : MvPolynomial (Fin n) ℤ) ^ (i.val + 1) *
        (-1 : MvPolynomial (Fin n) ℤ) ^ (i.val + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsub, ← mul_assoc, hone, one_mul, Finset.esymm_map_val, MvPolynomial.esymm]
  have hid : F.discr =
      (MvPolynomial.aeval (fun i : Fin n => (-1) ^ (i.val + 1) * F.coeff (n - 1 - i.val)) P) ^ 2 -
      4 * MvPolynomial.aeval (fun i : Fin n => (-1) ^ (i.val + 1) * F.coeff (n - 1 - i.val)) Q := by
    simp_rw [hcoeff, hP, hQ]
    rw [discr_prod_X_sub_C hn, ← evenPart_sub_oddPart]
    ring
  let fq : ℚ[X] := f.map (Int.castRingHom ℚ)
  let K := fq.SplittingField
  let ι : ℤ →+* K := (algebraMap ℚ K).comp (Int.castRingHom ℚ)
  have hι_inj : Function.Injective ι :=
    (RingHom.injective (algebraMap ℚ K)).comp Int.cast_injective
  have hfK_map : f.map ι = fq.map (algebraMap ℚ K) := by rw [Polynomial.map_map]
  have hsplit : (f.map ι).Splits := by rw [hfK_map]; exact SplittingField.splits fq
  have hcard : Multiset.card (f.map ι).roots = n := by
    rw [← hsplit.natDegree_eq_card_roots, hf.natDegree_map ι, hdeg]
  let l := (f.map ι).roots.toList
  have hlen : l.length = n := by simp [l, hcard]
  let r : Fin n → K := fun i => l[i.val]'(by omega)
  have hprod_r : F.map (MvPolynomial.eval₂Hom ι r) = f.map ι := by
    have hr : univ.val.map r = (f.map ι).roots := by
      have hlist : (List.finRange n).map r = l :=
        List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp [r]
      calc univ.val.map r
          = Multiset.ofList ((List.finRange n).map r) := by
            show Multiset.map r (Multiset.ofList (List.finRange n)) = _; rfl
        _ = Multiset.ofList l := by rw [hlist]
        _ = (f.map ι).roots := by simp [l]
    calc F.map (MvPolynomial.eval₂Hom ι r)
        = ∏ i : Fin n, (X - C (r i)) := by simp [F, Polynomial.map_prod]
      _ = ((univ.val.map r).map fun t => X - C t).prod := by simp [Finset.prod]; rfl
      _ = ((f.map ι).roots.map fun t => X - C t).prod := by rw [hr]
      _ = f.map ι := by
        have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f.map ι)
          (by rw [hcard, hf.natDegree_map ι, hdeg])
        simpa [(hf.map ι).leadingCoeff] using this
  have hF_mon : F.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hF_deg : 0 < F.natDegree := by
    have hd : F.natDegree = n := by
      have h1 := natDegree_prod_of_monic univ
        (fun i : Fin n => (X - C (MvPolynomial.X i) : (MvPolynomial (Fin n) ℤ)[X]))
        (fun i _ => monic_X_sub_C _)
      change (∏ i : Fin n, (X - C (MvPolynomial.X i) : (MvPolynomial (Fin n) ℤ)[X])).natDegree = n
      rw [h1]; simp
    omega
  have heval_comm : ∀ R : MvPolynomial (Fin n) ℤ,
      MvPolynomial.eval₂Hom ι r
        (MvPolynomial.aeval (fun i : Fin n => (-1) ^ (i.val + 1) * F.coeff (n - 1 - i.val)) R) =
      ι (MvPolynomial.eval (fun i : Fin n => (-1) ^ (i.val + 1) * f.coeff (n - 1 - i.val)) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
      congr 1
      have hci : MvPolynomial.eval₂Hom ι r (F.coeff (n - 1 - i.val)) = ι (f.coeff (n - 1 - i.val)) := by
        rw [← Polynomial.coeff_map, hprod_r, Polynomial.coeff_map]
      simp [map_pow, map_neg, map_one, hci]
  apply hι_inj
  have hlhs : MvPolynomial.eval₂Hom ι r F.discr = ι f.discr := by
    rw [← discr_map_eq (MvPolynomial.eval₂Hom ι r) hF_mon hF_deg, hprod_r,
      discr_map_eq ι hf (hdeg.symm ▸ hn)]
  have := congr_arg (MvPolynomial.eval₂Hom ι r) hid
  simp only [hlhs, map_sub, map_pow, map_mul, map_ofNat, heval_comm] at this
  simpa [map_sub, map_pow, map_mul, map_ofNat] using this

private lemma eval_modEq_two {n : ℕ} (P : MvPolynomial (Fin n) ℤ) {a b : Fin n → ℤ}
    (h : ∀ i, a i ≡ b i [ZMOD 2]) :
    MvPolynomial.eval a P ≡ MvPolynomial.eval b P [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  have hcast : ∀ (v : Fin n → ℤ),
      (MvPolynomial.eval v P : ZMod 2) =
        MvPolynomial.eval₂ (Int.castRingHom (ZMod 2)) (fun i => (v i : ZMod 2)) P := by
    intro v
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval_C, MvPolynomial.eval₂_C]; rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp]
  rw [hcast a, hcast b]
  congr 1; funext i; exact (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (h i)

private lemma main_proof : ∀ (n : ℕ) (f g : ℤ[X]), f.Monic → g.Monic → f.natDegree = n → g.natDegree = n →
    f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)) →
    Odd f.discr → f.discr ≡ g.discr [ZMOD 8] := by
  intro n f g hf hg hfd hgd hfg hodd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hf.natDegree_eq_zero.mp hfd, hg.natDegree_eq_zero.mp hgd]
  obtain ⟨P, Q, hPQ⟩ := exists_discr_eq_sq_sub_four_mul n hn
  let cf : Fin n → ℤ := fun i => (-1) ^ (i.val + 1) * f.coeff (n - 1 - i.val)
  let cg : Fin n → ℤ := fun i => (-1) ^ (i.val + 1) * g.coeff (n - 1 - i.val)
  have hcfg : ∀ i : Fin n, cf i ≡ cg i [ZMOD 2] := fun i => by
    have hk : (f.coeff (n - 1 - i.val) : ZMod 2) = (g.coeff (n - 1 - i.val) : ZMod 2) := by
      simpa [Polynomial.coeff_map] using congr_arg (fun p => p.coeff (n - 1 - i.val)) hfg
    exact Int.ModEq.mul_left _ ((ZMod.intCast_eq_intCast_iff _ _ 2).mp hk)
  have hP := eval_modEq_two P hcfg
  have hQ := eval_modEq_two Q hcfg
  rw [hPQ f hf hfd, hPQ g hg hgd]
  rw [hPQ f hf hfd] at hodd
  set a := MvPolynomial.eval cf P
  set b := MvPolynomial.eval cg P
  set c := MvPolynomial.eval cf Q
  set d := MvPolynomial.eval cg Q
  rw [Int.modEq_iff_dvd] at hP hQ ⊢
  obtain ⟨x, hx⟩ := hP
  obtain ⟨y, hy⟩ := hQ
  obtain ⟨k, hk⟩ := hodd
  have hb : b = a + 2 * x := by linarith
  have hd : d = c + 2 * y := by linarith
  rcases Int.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2 : 2 * (2 * m ^ 2 - 2 * c) = 2 * k + 1 := by rw [← hk, hm]; ring
    omega
  · obtain ⟨z, hz⟩ := Int.even_mul_succ_self x
    refine ⟨z + x * m - y, ?_⟩
    rw [hb, hd, hm]; linarith [show x * (x + 1) = x ^ 2 + x by ring]

end OMA.P_mo_361251_c2

theorem OMA.solution : type_of% @OMA.S_mo_361251_c2.main :=
  OMA.P_mo_361251_c2.main_proof
