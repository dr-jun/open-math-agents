import OMAStatements.S_mo_46950

namespace OMA.P_mo_46950

open scoped TensorProduct

private lemma part1 (R G H : Type) [Ring R] [Group G] [Group H] :
    Nonempty (MonoidAlgebra R (G × H) ≃+* MonoidAlgebra (MonoidAlgebra R G) H) :=
  ⟨(MonoidAlgebra.mapDomainRingEquiv R MulEquiv.prodComm).trans MonoidAlgebra.curryRingEquiv⟩

private lemma part2 (R G H : Type) [CommRing R] [Group G] [Group H] :
    Nonempty (MonoidAlgebra R (G × H) ≃ₐ[R]
      TensorProduct R (MonoidAlgebra R G) (MonoidAlgebra R H)) := by
  let inL : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R (G × H) :=
    MonoidAlgebra.mapDomainAlgHom R R (MonoidHom.inl G H)
  let inR : MonoidAlgebra R H →ₐ[R] MonoidAlgebra R (G × H) :=
    MonoidAlgebra.mapDomainAlgHom R R (MonoidHom.inr G H)
  have hcomm : ∀ (x : MonoidAlgebra R G) (y : MonoidAlgebra R H),
      Commute (inL x) (inR y) := by
    intro x y
    change inL x * inR y = inR y * inL x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x1 x2 h1 h2 => simp only [map_add, add_mul, mul_add, h1, h2]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y1 y2 h1 h2 => simp only [map_add, add_mul, mul_add, h1, h2]
      | single h s =>
        simp only [inL, inR, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
          MonoidHom.inl_apply, MonoidHom.inr_apply, MonoidAlgebra.single_mul_single]
        congr 1
        · ext <;> simp
        · exact mul_comm r s
  let invHom : TensorProduct R (MonoidAlgebra R G) (MonoidAlgebra R H) →ₐ[R]
      MonoidAlgebra R (G × H) :=
    Algebra.TensorProduct.lift inL inR hcomm
  let fwdMon : G × H →* TensorProduct R (MonoidAlgebra R G) (MonoidAlgebra R H) :=
    { toFun := fun gh => MonoidAlgebra.single gh.1 (1 : R) ⊗ₜ[R] MonoidAlgebra.single gh.2 (1 : R)
      map_one' := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
      map_mul' := fun ⟨g1, h1⟩ ⟨g2, h2⟩ => by
        simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single] }
  let fwdHom : MonoidAlgebra R (G × H) →ₐ[R]
      TensorProduct R (MonoidAlgebra R G) (MonoidAlgebra R H) :=
    MonoidAlgebra.lift R _ (G × H) fwdMon
  have hsingle : ∀ (K : Type) [Group K] (k : K) (r : R),
      MonoidAlgebra.single k r = r • MonoidAlgebra.single k (1 : R) := by
    intro K _ k r; rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  refine ⟨AlgEquiv.ofAlgHom fwdHom invHom ?_ ?_⟩
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x1 x2 h1 h2 => simp only [map_add, h1, h2]
      | single g r =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]
        rw [hsingle G g r]
        rw [show (r • MonoidAlgebra.single g (1 : R)) ⊗ₜ[R] (1 : MonoidAlgebra R H) =
            r • (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] (1 : MonoidAlgebra R H)) by
          rw [TensorProduct.smul_tmul']]
        rw [map_smul, map_smul]
        congr 1
        simp [fwdHom, invHom, inL, inR, fwdMon, MonoidAlgebra.one_def,
          Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single]
    · apply AlgHom.ext; intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y1 y2 h1 h2 => simp only [map_add, h1, h2]
      | single h r =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply,
          AlgHom.restrictScalars_apply]
        rw [hsingle H h r]
        rw [show (1 : MonoidAlgebra R G) ⊗ₜ[R] (r • MonoidAlgebra.single h (1 : R)) =
            r • ((1 : MonoidAlgebra R G) ⊗ₜ[R] MonoidAlgebra.single h (1 : R)) by
          rw [TensorProduct.tmul_smul]]
        rw [map_smul, map_smul]
        congr 1
        simp [fwdHom, invHom, inL, inR, fwdMon, MonoidAlgebra.one_def,
          Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single]
  · apply AlgHom.ext; intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z1 z2 h1 h2 => simp only [map_add, h1, h2]
    | single gh r =>
      rcases gh with ⟨g, h⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [hsingle (G × H) (g, h) r, map_smul, map_smul]
      congr 1
      simp [fwdHom, invHom, inL, inR, fwdMon, MonoidAlgebra.single_mul_single]

end OMA.P_mo_46950

theorem OMA.solution : type_of% @OMA.S_mo_46950.main :=
  ⟨OMA.P_mo_46950.part1, OMA.P_mo_46950.part2⟩
