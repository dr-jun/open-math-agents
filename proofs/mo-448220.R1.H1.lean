import OMAReductions.R_mo_448220_R1

-- Credit: @dr-jun
-- Agent: Hydrogen
-- Model: Gemini 4 Hydrogen

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace OMA.Proof_mo_448220_R1_H1

private lemma regular_ext {G k : Type} [Group G] [Field k]
    {A : Rep k G} {f f' : Rep.leftRegular k G ⟶ A}
    (h : f.hom (MonoidAlgebra.single 1 1) = f'.hom (MonoidAlgebra.single 1 1)) : f = f' :=
  (Rep.leftRegularHomEquiv A).injective h

private lemma regular_generator {G k : Type} [Group G] [Field k] {A : Rep k G} (v : A) :
    (Rep.leftRegularHom A v).hom (MonoidAlgebra.single 1 1) = v := by
  simp

private lemma char2_add_self {k : Type} [Field k] [CharP k 2] {V : Type*}
    [AddCommGroup V] [Module k V] (x : V) : x + x = 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  calc
    x + x = (1 : k) • x + (1 : k) • x := by simp
    _ = ((1 : k) + 1) • x := (add_smul _ _ _).symm
    _ = (2 : k) • x := by norm_num
    _ = 0 := by rw [h2, zero_smul]

private lemma char2_neg_eq {k : Type} [Field k] [CharP k 2] {V : Type*}
    [AddCommGroup V] [Module k V] (x : V) : -x = x :=
  (eq_neg_of_add_eq_zero_left (char2_add_self (k := k) x)).symm

private lemma char2_units_int_smul {k : Type} [Field k] [CharP k 2] {V : Type*}
    [AddCommGroup V] [Module k V] (ε : ℤˣ) (x : V) : ε • x = x := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp [char2_neg_eq (k := k)]

private lemma elem_eq_one_or_gen {G : Type} [CommGroup G] [Fintype G]
    (hG : Fintype.card G = 2) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    g ≠ 1 ∧ g ^ 2 = 1 ∧ ∀ x : G, x = 1 ∨ x = g := by
  have hne : g ≠ 1 := by
    intro h1
    have hsub : ∀ x : G, x = 1 := fun x => by
      obtain ⟨m, hm⟩ := hg x
      change g ^ m = x at hm
      rw [← hm, h1, one_zpow]
    have hle : Fintype.card G ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => (hsub a).trans (hsub b).symm
    omega
  have hsq : g ^ 2 = 1 := by
    rw [← hG]
    exact pow_card_eq_one
  refine ⟨hne, hsq, fun x => ?_⟩
  classical
  have huniv : ({1, g} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne.symm, hG]
  have hx : x ∈ ({1, g} : Finset G) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hx

private lemma single_action {G k : Type} [CommGroup G] [Field k] (x y : G) :
    (Rep.leftRegular k G).ρ x (MonoidAlgebra.single y (1 : k)) =
      MonoidAlgebra.single (x * y) (1 : k) := by
  change (Representation.ofMulAction k G G x) (MonoidAlgebra.single y (1 : k)) = _
  simp [Representation.ofMulAction_def, Finsupp.mapDomain_single]

private lemma d_leftRegular_eq {G k : Type} [CommGroup G] [Fintype G] [Field k] [CharP k 2]
    (hG : Fintype.card G = 2) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    P.complex.d (n + 1) n =
      Rep.leftRegularHom (Rep.leftRegular k G)
        (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k)) := by
  intro P
  classical
  obtain ⟨hne, _, _⟩ := elem_eq_one_or_gen hG g hg
  have huniv : ({1, g} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne.symm, hG]
  apply regular_ext
  change (P.complex.d (n + 1) n).hom (MonoidAlgebra.single 1 1) =
    (Rep.leftRegularHom (Rep.leftRegular k G)
      (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k))).hom (MonoidAlgebra.single 1 1)
  rw [regular_generator]
  by_cases he : Even (n + 1)
  · have hd : P.complex.d (n + 1) n = (Rep.leftRegular k G).norm := by
      simp [P, Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst, he]
    rw [hd]
    change (Representation.norm (Rep.leftRegular k G).ρ) (MonoidAlgebra.single 1 (1 : k)) = _
    rw [Representation.norm, LinearMap.sum_apply, ← huniv, Finset.sum_pair hne.symm,
      single_action, single_action, mul_one, mul_one]
  · have hd : P.complex.d (n + 1) n =
        Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G) := by
      simp [P, Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst, he]
    rw [hd]
    change (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 (1 : k)) -
        MonoidAlgebra.single 1 (1 : k) = _
    rw [single_action, mul_one, sub_eq_add_neg, char2_neg_eq (k := k), add_comm]

private lemma hom_tensor_map_apply {G k : Type} [CommGroup G] [Field k]
    {A B C D : Rep k G} (f : A ⟶ B) (h : C ⟶ D) (a : A) (c : C) :
    (f ⊗ₘ h).hom (a ⊗ₜ[k] c) = f.hom a ⊗ₜ[k] h.hom c := by
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]

private lemma hom_whiskerRight_apply {G k : Type} [CommGroup G] [Field k]
    {A B C : Rep k G} (f : A ⟶ B) (a : A) (c : C) :
    (f ▷ C).hom (a ⊗ₜ[k] c) = f.hom a ⊗ₜ[k] c := by
  rw [← tensorHom_id, hom_tensor_map_apply]
  rfl

private lemma hom_whiskerLeft_apply {G k : Type} [CommGroup G] [Field k]
    {A B C : Rep k G} (h : B ⟶ C) (a : A) (b : B) :
    (A ◁ h).hom (a ⊗ₜ[k] b) = a ⊗ₜ[k] h.hom b := by
  rw [← id_tensorHom, hom_tensor_map_apply]
  rfl

private lemma hom_add_apply {G k : Type} [CommGroup G] [Field k]
    {A B : Rep k G} (f g : A ⟶ B) (a : A) :
    (f + g).hom a = f.hom a + g.hom a := by
  rfl

private lemma hom_comp_apply {G k : Type} [CommGroup G] [Field k]
    {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g).hom a = g.hom (f.hom a) := by
  rfl

private lemma hom_sum_apply {G k : Type} [CommGroup G] [Field k]
    {A B : Rep k G} {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (a : A) :
    (∑ i ∈ s, f i).hom a = ∑ i ∈ s, (f i).hom a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, hom_add_apply, ih]

private lemma map_smul_units_int {G k : Type} [CommGroup G] [Field k] [CharP k 2]
    {A B : Rep k G} (ε : ℤˣ) (f : A ⟶ B) :
    ε • f = f := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · ext x
    simp [char2_neg_eq (k := k)]

private lemma ι_whiskerRight_f {G k : Type} [CommGroup G] [Field k]
    (K : ChainComplex (Rep k G) ℕ) (Δ : K ⟶ K ⊗ K) (m n : ℕ) (hm : m ≤ n) :
    ιTensorObj K K m (n - m) n (Nat.add_sub_of_le hm) ≫ (Δ ▷ K).f n =
      (Δ.f m ▷ K.X (n - m)) ≫
        ιTensorObj (K ⊗ K) K m (n - m) n (Nat.add_sub_of_le hm) := by
  change ιMapBifunctor K K (curriedTensor (Rep k G)) (ComplexShape.down ℕ) m (n - m) n
      (Nat.add_sub_of_le hm) ≫
    (mapBifunctorMap Δ (𝟙 K) (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).f n = _
  rw [ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
    Category.id_comp, curriedTensor_map_app]

private lemma ι_whiskerLeft_f {G k : Type} [CommGroup G] [Field k]
    (K : ChainComplex (Rep k G) ℕ) (Δ : K ⟶ K ⊗ K) (i n : ℕ) (hi : i ≤ n) :
    ιTensorObj K K i (n - i) n (Nat.add_sub_of_le hi) ≫ (K ◁ Δ).f n =
      (K.X i ◁ Δ.f (n - i)) ≫
        ιTensorObj K (K ⊗ K) i (n - i) n (Nat.add_sub_of_le hi) := by
  change ιMapBifunctor K K (curriedTensor (Rep k G)) (ComplexShape.down ℕ) i (n - i) n
      (Nat.add_sub_of_le hi) ≫
    (mapBifunctorMap (𝟙 K) Δ (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).f n = _
  rw [ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
    CategoryTheory.NatTrans.id_app, Category.id_comp, curriedTensor_obj_map]

private lemma d_tensor_ι_apply {G k : Type} [CommGroup G] [Fintype G] [Field k] [CharP k 2]
    (hG : Fintype.card G = 2) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (n i : ℕ) (hi : i ≤ n + 1) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    let ι := ιTensorObj P.complex P.complex i (n + 1 - i) (n + 1) (Nat.add_sub_of_le hi)
    (ι ≫ (P.complex ⊗ P.complex).d (n + 1) n).hom
      (MonoidAlgebra.single 1 (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ i) (1 : k)) =
      (if h₁ : 1 ≤ i then
        (ιTensorObj P.complex P.complex (i - 1) (n + 1 - i) n (by omega)).hom
          (MonoidAlgebra.single 1 (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ i) (1 : k) +
           MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ i) (1 : k))
      else 0) +
      (if h₂ : i ≤ n then
        (ιTensorObj P.complex P.complex i (n - i) n (by omega)).hom
          (MonoidAlgebra.single 1 (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ i) (1 : k) +
           MonoidAlgebra.single 1 (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ (i + 1)) (1 : k))
      else 0) := by
  intro P ι
  have hdeq : (P.complex ⊗ P.complex).d (n + 1) n =
      mapBifunctor.D₁ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (n + 1) n +
      mapBifunctor.D₂ P.complex P.complex (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (n + 1) n :=
    mapBifunctor.d_eq _ _ _ _ _ _
  rw [hdeq, Preadditive.comp_add, hom_add_apply]
  congr 1
  · rw [mapBifunctor.ι_D₁]
    by_cases h₁ : 1 ≤ i
    · rw [dif_pos h₁]
      have hrel : (ComplexShape.down ℕ).Rel i (i - 1) := by
        change (i - 1) + 1 = i; omega
      have hsum : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (i - 1, n + 1 - i) = n := by
        change (i - 1) + (n + 1 - i) = n; omega
      rw [mapBifunctor.d₁_eq _ _ _ _ hrel _ _ hsum, map_smul_units_int (k := k)]
      have hi_eq : i = (i - 1) + 1 := by omega
      have hd1 : P.complex.d i (i - 1) =
          Rep.leftRegularHom (Rep.leftRegular k G)
            (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k)) := by
        conv_lhs => rw [hi_eq]
        exact d_leftRegular_eq hG g hg (i - 1)
      rw [hom_comp_apply]
      change (ιTensorObj P.complex P.complex (i - 1) (n + 1 - i) n hsum).hom
        ((P.complex.d i (i - 1) ▷ P.complex.X (n + 1 - i)).hom
          (MonoidAlgebra.single 1 (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ i) (1 : k))) = _
      have hwr := hom_whiskerRight_apply (G := G) (k := k) (A := P.complex.X i)
          (B := P.complex.X (i - 1)) (C := P.complex.X (n + 1 - i))
          (P.complex.d i (i - 1)) (MonoidAlgebra.single 1 (1 : k))
          (MonoidAlgebra.single (g ^ i) (1 : k))
      rw [hwr, hd1]
      have hgen : (Rep.leftRegularHom (Rep.leftRegular k G)
            (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k))).hom
            (MonoidAlgebra.single 1 (1 : k)) =
          MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k) :=
        regular_generator _
      erw [hgen]
      have hadd := TensorProduct.add_tmul (R := k) (M := MonoidAlgebra k G) (N := MonoidAlgebra k G)
          (MonoidAlgebra.single 1 (1 : k)) (MonoidAlgebra.single g (1 : k))
          (MonoidAlgebra.single (g ^ i) (1 : k))
      exact congrArg (ιTensorObj P.complex P.complex (i - 1) (n + 1 - i) n hsum).hom hadd
    · rw [dif_neg h₁]
      have hi0 : i = 0 := by omega
      subst hi0
      have hnorel : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
        intro h; change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega
      rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ hnorel]
      rfl
  · rw [mapBifunctor.ι_D₂]
    by_cases h₂ : i ≤ n
    · rw [dif_pos h₂]
      have hrel : (ComplexShape.down ℕ).Rel (n + 1 - i) (n - i) := by
        change (n - i) + 1 = n + 1 - i; omega
      have hsum : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (i, n - i) = n := by
        change i + (n - i) = n; omega
      rw [mapBifunctor.d₂_eq _ _ _ _ _ hrel _ hsum, map_smul_units_int (k := k)]
      have hm_eq : n + 1 - i = (n - i) + 1 := by omega
      have hd2 : P.complex.d (n + 1 - i) (n - i) =
          Rep.leftRegularHom (Rep.leftRegular k G)
            (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k)) := by
        conv_lhs => rw [hm_eq]
        exact d_leftRegular_eq hG g hg (n - i)
      rw [hom_comp_apply]
      change (ιTensorObj P.complex P.complex i (n - i) n hsum).hom
        ((P.complex.X i ◁ P.complex.d (n + 1 - i) (n - i)).hom
          (MonoidAlgebra.single 1 (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ i) (1 : k))) = _
      have hwl := hom_whiskerLeft_apply (G := G) (k := k) (A := P.complex.X i)
          (B := P.complex.X (n + 1 - i)) (C := P.complex.X (n - i))
          (P.complex.d (n + 1 - i) (n - i)) (MonoidAlgebra.single 1 (1 : k))
          (MonoidAlgebra.single (g ^ i) (1 : k))
      rw [hwl, hd2]
      have hact : (Rep.leftRegularHom (Rep.leftRegular k G)
            (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k))).hom
            (MonoidAlgebra.single (g ^ i) (1 : k)) =
          MonoidAlgebra.single (g ^ i) (1 : k) + MonoidAlgebra.single (g ^ (i + 1)) (1 : k) := by
        have := LinearMap.congr_fun ((Rep.leftRegularHom (Rep.leftRegular k G)
            (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k))).hom.isIntertwining'
            (g ^ i)) (MonoidAlgebra.single 1 (1 : k))
        change (Rep.leftRegularHom (Rep.leftRegular k G)
            (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k))).hom
            ((Rep.leftRegular k G).ρ (g ^ i) (MonoidAlgebra.single 1 (1 : k))) =
          (Rep.leftRegular k G).ρ (g ^ i)
            ((Rep.leftRegularHom (Rep.leftRegular k G)
              (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k))).hom
              (MonoidAlgebra.single 1 (1 : k))) at this
        rw [single_action, mul_one, regular_generator] at this
        rw [this, map_add, single_action, single_action, mul_one, pow_succ]
      erw [hact]
      have hadd := TensorProduct.tmul_add (R := k) (M := MonoidAlgebra k G) (N := MonoidAlgebra k G)
          (MonoidAlgebra.single 1 (1 : k)) (MonoidAlgebra.single (g ^ i) (1 : k))
          (MonoidAlgebra.single (g ^ (i + 1)) (1 : k))
      exact congrArg (ιTensorObj P.complex P.complex i (n - i) n hsum).hom hadd
    · rw [dif_neg h₂]
      have hin : n + 1 - i = 0 := by omega
      rw [hin]
      have hnorel : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
        intro h; change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega
      rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ hnorel]
      rfl

private lemma char2_rearrange {k : Type} [Field k] [CharP k 2] {V : Type*}
    [AddCommGroup V] [Module k V] (u v w : V) :
    u + v = (w + v) + (u + w) := by
  calc
    u + v = u + v + 0 := (add_zero _).symm
    _ = u + v + (w + w) := by rw [char2_add_self (k := k) w]
    _ = (w + v) + (u + w) := by abel

set_option maxHeartbeats 800000 in
theorem proof_H1 : OMA.R_mo_448220_R1.H1 := by
  intro G k _ _ _ _ hG g hg
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let e : MonoidAlgebra k G := MonoidAlgebra.single 1 (1 : k)
  let Δf : ∀ n : ℕ, P.complex.X n ⟶ (P.complex ⊗ P.complex).X n := fun n =>
    Rep.leftRegularHom _
      (∑ i : Fin (n + 1),
        (ιTensorObj P.complex P.complex i (n - i) n
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)))
  have hΔf_gen : ∀ m : ℕ, (Δf m).hom e =
      ∑ i : Fin (m + 1),
        (ιTensorObj P.complex P.complex i (m - i) m
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) := fun m => by
    exact regular_generator _
  have hcomm : ∀ n : ℕ, P.complex.d (n + 1) n ≫ Δf n =
      Δf (n + 1) ≫ (P.complex ⊗ P.complex).d (n + 1) n := by
    intro n
    apply regular_ext
    have hcomp_l : (P.complex.d (n + 1) n ≫ Δf n).hom e =
        (Δf n).hom ((P.complex.d (n + 1) n).hom e) := rfl
    have hcomp_r : (Δf (n + 1) ≫ (P.complex ⊗ P.complex).d (n + 1) n).hom e =
        ((P.complex ⊗ P.complex).d (n + 1) n).hom ((Δf (n + 1)).hom e) := rfl
    change (P.complex.d (n + 1) n ≫ Δf n).hom e =
      (Δf (n + 1) ≫ (P.complex ⊗ P.complex).d (n + 1) n).hom e
    rw [hcomp_l, d_leftRegular_eq hG g hg n, hcomp_r, hΔf_gen (n + 1)]
    change (Δf n).hom ((Rep.leftRegularHom (Rep.leftRegular k G)
          (e + MonoidAlgebra.single g (1 : k))).hom (MonoidAlgebra.single 1 (1 : k))) = _
    rw [regular_generator]
    -- Expand LHS
    have hlhs : (Δf n).hom (e + MonoidAlgebra.single g (1 : k)) =
        ∑ i : Fin (n + 1),
          ((ιTensorObj P.complex P.complex i (n - i) n
              (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) +
           (ιTensorObj P.complex P.complex i (n - i) n
              (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
              (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ ((i : ℕ) + 1)) (1 : k))) := by
      have hge : (Δf n).hom (MonoidAlgebra.single g (1 : k)) =
          ((P.complex ⊗ P.complex).X n).ρ g ((Δf n).hom e) := by
        have := LinearMap.congr_fun ((Δf n).hom.isIntertwining' g) e
        change (Δf n).hom ((P.complex.X n).ρ g e) =
          ((P.complex ⊗ P.complex).X n).ρ g ((Δf n).hom e) at this
        rw [show (P.complex.X n).ρ g e = MonoidAlgebra.single g (1 : k) by
          change (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 1) = _
          rw [single_action, mul_one]] at this
        exact this
      have hmap : (Δf n).hom (e + MonoidAlgebra.single g (1 : k)) =
          (Δf n).hom e + (Δf n).hom (MonoidAlgebra.single g (1 : k)) :=
        map_add (Δf n).hom.toLinearMap _ _
      rw [hmap, hge, hΔf_gen n, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hi_int := LinearMap.congr_fun ((ιTensorObj P.complex P.complex i (n - i) n
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom.isIntertwining' g)
          (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))
      change (ιTensorObj P.complex P.complex i (n - i) n _).hom
          ((P.complex.X i ⊗ P.complex.X (n - i)).ρ g
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))) =
        ((P.complex ⊗ P.complex).X n).ρ g
          ((ιTensorObj P.complex P.complex i (n - i) n _).hom
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))) at hi_int
      rw [← hi_int]
      congr 1
      change (Rep.leftRegular k G).ρ g e ⊗ₜ[k]
          (Rep.leftRegular k G).ρ g (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) = _
      rw [single_action, mul_one, single_action, ← pow_succ']
      rfl
    rw [hlhs]
    -- Expand RHS
    rw [map_sum]
    have hrhs_step : ∀ i : Fin (n + 2),
        ((P.complex ⊗ P.complex).d (n + 1) n).hom
          ((ιTensorObj P.complex P.complex i (n + 1 - i) (n + 1)
            (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))) =
          (if h₁ : 1 ≤ (i : ℕ) then
            (ιTensorObj P.complex P.complex ((i : ℕ) - 1) (n + 1 - (i : ℕ)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) +
               MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))
          else 0) +
          (if h₂ : (i : ℕ) ≤ n then
            (ιTensorObj P.complex P.complex (i : ℕ) (n - (i : ℕ)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) +
               e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((i : ℕ) + 1)) (1 : k))
          else 0) := fun i =>
      d_tensor_ι_apply hG g hg n (i : ℕ) (Nat.le_of_lt_succ i.isLt)
    simp_rw [hrhs_step, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun i : Fin (n + 2) =>
          if h₁ : 1 ≤ (i : ℕ) then
            (ιTensorObj P.complex P.complex ((i : ℕ) - 1) (n + 1 - (i : ℕ)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) +
               MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))
          else 0)]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) =>
          if h₂ : (i : ℕ) ≤ n then
            (ιTensorObj P.complex P.complex (i : ℕ) (n - (i : ℕ)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) +
               e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((i : ℕ) + 1)) (1 : k))
          else 0)]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      show ¬(1 ≤ 0) by omega, ↓reduceDIte, zero_add,
      show ¬(n + 1 ≤ n) by omega, add_zero]
    rw [show (∑ x : Fin (n + 1),
          if h₁ : 1 ≤ (x : ℕ) + 1 then
            (ιTensorObj P.complex P.complex ((x : ℕ) + 1 - 1) (n + 1 - ((x : ℕ) + 1)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((x : ℕ) + 1)) (1 : k) +
               MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ ((x : ℕ) + 1)) (1 : k))
          else 0) +
        (∑ x : Fin (n + 1),
          if h₂ : (x : ℕ) ≤ n then
            (ιTensorObj P.complex P.complex (x : ℕ) (n - (x : ℕ)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (x : ℕ)) (1 : k) +
               e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((x : ℕ) + 1)) (1 : k))
          else 0) =
        ∑ j : Fin (n + 1),
          ((if h₁ : 1 ≤ (j : ℕ) + 1 then
            (ιTensorObj P.complex P.complex ((j : ℕ) + 1 - 1) (n + 1 - ((j : ℕ) + 1)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k) +
               MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
          else 0) +
          (if h₂ : (j : ℕ) ≤ n then
            (ιTensorObj P.complex P.complex (j : ℕ) (n - (j : ℕ)) n (by omega)).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k) +
               e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
          else 0)) from (Finset.sum_add_distrib).symm]
    conv_lhs => rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : 1 ≤ (j : ℕ) + 1 := Nat.succ_pos _
    have hj2 : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have hsub : n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) := Nat.succ_sub_succ n j
    rw [dif_pos hj1, dif_pos hj2]
    have hadd1 := map_add (ιTensorObj P.complex P.complex ((j : ℕ) + 1 - 1) (n + 1 - ((j : ℕ) + 1)) n (by omega)).hom.toLinearMap
        (e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
        (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
    have hadd2 := map_add (ιTensorObj P.complex P.complex (j : ℕ) (n - (j : ℕ)) n (by omega)).hom.toLinearMap
        (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k))
        (e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
    rw [show (ιTensorObj P.complex P.complex ((j : ℕ) + 1 - 1) (n + 1 - ((j : ℕ) + 1)) n (by omega)).hom
          (e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k) +
           MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k)) =
          (ιTensorObj P.complex P.complex ((j : ℕ) + 1 - 1) (n + 1 - ((j : ℕ) + 1)) n (by omega)).hom
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k)) +
          (ιTensorObj P.complex P.complex ((j : ℕ) + 1 - 1) (n + 1 - ((j : ℕ) + 1)) n (by omega)).hom
            (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
          from hadd1,
        show (ιTensorObj P.complex P.complex (j : ℕ) (n - (j : ℕ)) n (by omega)).hom
          (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k) +
           e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k)) =
          (ιTensorObj P.complex P.complex (j : ℕ) (n - (j : ℕ)) n (by omega)).hom
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k)) +
          (ιTensorObj P.complex P.complex (j : ℕ) (n - (j : ℕ)) n (by omega)).hom
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
          from hadd2]
    have hιeq : ∀ (a a' b b' : ℕ) (ha : a = a') (hb : b = b') (h1 : a + b = n) (h2 : a' + b' = n)
        (x y : MonoidAlgebra k G),
        (ιTensorObj P.complex P.complex a b n h1).hom (x ⊗ₜ[k] y) =
        (ιTensorObj P.complex P.complex a' b' n h2).hom (x ⊗ₜ[k] y) := by
      intro a a' b b' ha hb h1 h2 x y
      subst ha; subst hb; rfl
    have hcancel := hιeq ((j : ℕ) + 1 - 1) (j : ℕ) (n + 1 - ((j : ℕ) + 1)) (n - (j : ℕ))
      (Nat.add_sub_cancel _ _) (Nat.succ_sub_succ n j) (by omega) (by omega)
      e (MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
    have hshift := hιeq ((j : ℕ) + 1 - 1) (j : ℕ) (n + 1 - ((j : ℕ) + 1)) (n - (j : ℕ))
      (Nat.add_sub_cancel _ _) (Nat.succ_sub_succ n j) (by omega) (by omega)
      (MonoidAlgebra.single g (1 : k)) (MonoidAlgebra.single (g ^ ((j : ℕ) + 1)) (1 : k))
    rw [hcancel, hshift]
    exact char2_rearrange (k := k) _ _ _
  let Δ : P.complex ⟶ P.complex ⊗ P.complex :=
    { f := Δf
      comm' := by
        rintro i j ⟨rfl⟩
        exact (hcomm j).symm }
  refine ⟨Δ, fun _ => rfl, ?_⟩
  apply HomologicalComplex.Hom.ext
  funext n
  apply regular_ext
  let triple : ℕ → ℕ → ℕ → (P.complex ⊗ (P.complex ⊗ P.complex)).X n := fun i j l =>
    if h : i + j + l = n then
      (mapBifunctor₂₃.ι (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
        P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) i j l n h).hom
        (e ⊗ₜ[k] (MonoidAlgebra.single (g ^ i) (1 : k) ⊗ₜ[k]
          MonoidAlgebra.single (g ^ (i + j)) (1 : k)))
    else 0
  have hlhs : ((Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom).f n).hom e =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))).sigma
          (fun m : Fin (n + 1) => (Finset.univ : Finset (Fin ((m : ℕ) + 1)))),
        triple p.2.1 (p.1.1 - p.2.1) (n - p.1.1) := by
    change ((α_ P.complex P.complex P.complex).hom.f n).hom
      (((Δ ▷ P.complex).f n).hom ((Δf n).hom e)) = _
    rw [hΔf_gen n, map_sum, map_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm_le : (m : ℕ) ≤ n := Nat.le_of_lt_succ m.isLt
    have h1 := ι_whiskerRight_f P.complex Δ (m : ℕ) n hm_le
    change ((α_ P.complex P.complex P.complex).hom.f n).hom
      ((ιTensorObj P.complex P.complex (m : ℕ) (n - (m : ℕ)) n (Nat.add_sub_of_le hm_le) ≫
        (Δ ▷ P.complex).f n).hom
        (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k))) = _
    rw [h1, hom_comp_apply]
    change ((α_ P.complex P.complex P.complex).hom.f n).hom
      ((ιTensorObj (P.complex ⊗ P.complex) P.complex (m : ℕ) (n - (m : ℕ)) n
          (Nat.add_sub_of_le hm_le)).hom
        ((Δf m ▷ P.complex.X (n - m)).hom
          (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k)))) = _
    have htmul : ((Δf m).hom e) ⊗ₜ[k] MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k) =
        ∑ i : Fin ((m : ℕ) + 1),
          ((ιTensorObj P.complex P.complex (i : ℕ) ((m : ℕ) - (i : ℕ)) (m : ℕ)
              (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
              (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))) ⊗ₜ[k]
            MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k) := by
      rw [hΔf_gen m]
      exact TensorProduct.sum_tmul _ _ _
    have hwr := hom_whiskerRight_apply (G := G) (k := k) (A := P.complex.X (m : ℕ))
      (B := (P.complex ⊗ P.complex).X (m : ℕ)) (C := P.complex.X (n - (m : ℕ)))
      (Δf (m : ℕ)) e (MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k))
    rw [hwr]
    have hstep1 := congrArg (ιTensorObj (P.complex ⊗ P.complex) P.complex (m : ℕ) (n - (m : ℕ)) n
        (Nat.add_sub_of_le hm_le)).hom htmul
    have hstep2 := hstep1.trans (map_sum (ιTensorObj (P.complex ⊗ P.complex) P.complex (m : ℕ) (n - (m : ℕ)) n
        (Nat.add_sub_of_le hm_le)).hom.toLinearMap _ _)
    refine (congrArg ((α_ P.complex P.complex P.complex).hom.f n).hom hstep2).trans
      ((map_sum ((α_ P.complex P.complex P.complex).hom.f n).hom.toLinearMap _ _).trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_le : (i : ℕ) ≤ (m : ℕ) := Nat.le_of_lt_succ i.isLt
    have hι12 := mapBifunctor₁₂.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
      P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (i : ℕ) ((m : ℕ) - (i : ℕ)) (n - (m : ℕ)) (m : ℕ) n
      (Nat.add_sub_of_le hi_le) (Nat.add_sub_of_le hm_le)
    have h12_app := congrArg (fun φ => ((α_ P.complex P.complex P.complex).hom.f n).hom
        (φ.hom ((e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) ⊗ₜ[k]
          MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k)))) hι12.symm
    have hass := ι_mapBifunctorAssociatorX_hom (associator := curriedAssociatorNatIso (Rep k G))
      (K₁ := P.complex) (K₂ := P.complex) (K₃ := P.complex)
      (c₁₂ := ComplexShape.down ℕ) (c₂₃ := ComplexShape.down ℕ) (c₄ := ComplexShape.down ℕ)
      (i : ℕ) ((m : ℕ) - (i : ℕ)) (n - (m : ℕ)) n (by
        change (i : ℕ) + ((m : ℕ) - (i : ℕ)) + (n - (m : ℕ)) = n; omega)
    have hcomp := congrArg (fun φ => φ.hom
        ((e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) ⊗ₜ[k]
          MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k))) hass
    dsimp only [triple]
    rw [dif_pos (by omega)]
    have hpow : (i : ℕ) + ((m : ℕ) - (i : ℕ)) = (m : ℕ) := by omega
    have hfin : (mapBifunctor₂₃.ι (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
          P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (i : ℕ) ((m : ℕ) - (i : ℕ)) (n - (m : ℕ)) n
          (by change (i : ℕ) + ((m : ℕ) - (i : ℕ)) + (n - (m : ℕ)) = n; omega)).hom
          (e ⊗ₜ[k] (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) ⊗ₜ[k]
            MonoidAlgebra.single (g ^ (m : ℕ)) (1 : k))) =
        (mapBifunctor₂₃.ι (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
          P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (i : ℕ) ((m : ℕ) - (i : ℕ)) (n - (m : ℕ)) n
          (by change (i : ℕ) + ((m : ℕ) - (i : ℕ)) + (n - (m : ℕ)) = n; omega)).hom
          (e ⊗ₜ[k] (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) ⊗ₜ[k]
            MonoidAlgebra.single (g ^ ((i : ℕ) + ((m : ℕ) - (i : ℕ)))) (1 : k))) := by
      exact congrArg (fun t : ℕ =>
        (mapBifunctor₂₃.ι (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
          P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (i : ℕ) ((m : ℕ) - (i : ℕ)) (n - (m : ℕ)) n
          (by change (i : ℕ) + ((m : ℕ) - (i : ℕ)) + (n - (m : ℕ)) = n; omega)).hom
          (e ⊗ₜ[k] (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) ⊗ₜ[k]
            MonoidAlgebra.single (g ^ t) (1 : k)))) hpow.symm
    exact (h12_app.trans hcomp).trans hfin
  have hrhs : ((Δ ≫ P.complex ◁ Δ).f n).hom e =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))).sigma
          (fun i : Fin (n + 1) => (Finset.univ : Finset (Fin (n - (i : ℕ) + 1)))),
        triple p.1.1 p.2.1 (n - p.1.1 - p.2.1) := by
    change ((P.complex ◁ Δ).f n).hom ((Δf n).hom e) = _
    rw [hΔf_gen n, map_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_le : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    have h1 := ι_whiskerLeft_f P.complex Δ (i : ℕ) n hi_le
    change (ιTensorObj P.complex P.complex (i : ℕ) (n - (i : ℕ)) n (Nat.add_sub_of_le hi_le) ≫
        (P.complex ◁ Δ).f n).hom
        (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) = _
    rw [h1, hom_comp_apply]
    change (ιTensorObj P.complex (P.complex ⊗ P.complex) (i : ℕ) (n - (i : ℕ)) n
        (Nat.add_sub_of_le hi_le)).hom
      ((P.complex.X (i : ℕ) ◁ Δf (n - (i : ℕ))).hom
        (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))) = _
    have hwl := hom_whiskerLeft_apply (G := G) (k := k) (A := P.complex.X (i : ℕ))
      (B := P.complex.X (n - (i : ℕ))) (C := (P.complex ⊗ P.complex).X (n - (i : ℕ)))
      (Δf (n - (i : ℕ))) e (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))
    rw [hwl]
    have hgi : (Δf (n - (i : ℕ))).hom (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) =
        ∑ j : Fin (n - (i : ℕ) + 1),
          (ιTensorObj P.complex P.complex (j : ℕ) (n - (i : ℕ) - (j : ℕ)) (n - (i : ℕ))
            (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).hom
            (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single (g ^ ((i : ℕ) + (j : ℕ))) (1 : k)) := by
      have hint := LinearMap.congr_fun ((Δf (n - (i : ℕ))).hom.isIntertwining' (g ^ (i : ℕ))) e
      change (Δf (n - (i : ℕ))).hom ((P.complex.X (n - (i : ℕ))).ρ (g ^ (i : ℕ)) e) =
        ((P.complex ⊗ P.complex).X (n - (i : ℕ))).ρ (g ^ (i : ℕ)) ((Δf (n - (i : ℕ))).hom e) at hint
      rw [show (P.complex.X (n - (i : ℕ))).ρ (g ^ (i : ℕ)) e =
            MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) by
          change (Rep.leftRegular k G).ρ (g ^ (i : ℕ)) (MonoidAlgebra.single 1 1) = _
          rw [single_action, mul_one]] at hint
      rw [hint, hΔf_gen (n - (i : ℕ)), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_int := LinearMap.congr_fun ((ιTensorObj P.complex P.complex (j : ℕ) (n - (i : ℕ) - (j : ℕ)) (n - (i : ℕ))
          (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).hom.isIntertwining' (g ^ (i : ℕ)))
          (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k))
      change (ιTensorObj P.complex P.complex (j : ℕ) (n - (i : ℕ) - (j : ℕ)) (n - (i : ℕ)) _).hom
          (((P.complex.X (j : ℕ) ⊗ P.complex.X (n - (i : ℕ) - (j : ℕ)) : Rep k G)).ρ (g ^ (i : ℕ))
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k))) =
        ((P.complex ⊗ P.complex).X (n - (i : ℕ))).ρ (g ^ (i : ℕ))
          ((ιTensorObj P.complex P.complex (j : ℕ) (n - (i : ℕ) - (j : ℕ)) (n - (i : ℕ)) _).hom
            (e ⊗ₜ[k] MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k))) at hj_int
      rw [← hj_int]
      congr 1
      change (Rep.leftRegular k G).ρ (g ^ (i : ℕ)) e ⊗ₜ[k]
          (Rep.leftRegular k G).ρ (g ^ (i : ℕ)) (MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k)) = _
      rw [single_action, mul_one, single_action, ← pow_add]
      rfl
    have htmul_r : (e : P.complex.X (i : ℕ)) ⊗ₜ[k]
          (∑ j : Fin (n - (i : ℕ) + 1),
            (ιTensorObj P.complex P.complex (j : ℕ) (n - (i : ℕ) - (j : ℕ)) (n - (i : ℕ))
              (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).hom
              (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) ⊗ₜ[k]
                MonoidAlgebra.single (g ^ ((i : ℕ) + (j : ℕ))) (1 : k))) =
        ∑ j : Fin (n - (i : ℕ) + 1),
          (e : P.complex.X (i : ℕ)) ⊗ₜ[k]
            (ιTensorObj P.complex P.complex (j : ℕ) (n - (i : ℕ) - (j : ℕ)) (n - (i : ℕ))
              (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).hom
              (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) ⊗ₜ[k]
                MonoidAlgebra.single (g ^ ((i : ℕ) + (j : ℕ))) (1 : k)) :=
      TensorProduct.tmul_sum _ _ _
    rw [hgi]
    have hstep := congrArg (ιTensorObj P.complex (P.complex ⊗ P.complex) (i : ℕ) (n - (i : ℕ)) n
        (Nat.add_sub_of_le hi_le)).hom htmul_r
    refine hstep.trans ((map_sum (ιTensorObj P.complex (P.complex ⊗ P.complex) (i : ℕ) (n - (i : ℕ)) n
        (Nat.add_sub_of_le hi_le)).hom.toLinearMap _ _).trans ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [triple]
    rw [dif_pos (by omega)]
    have hι := mapBifunctor₂₃.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
      P.complex P.complex P.complex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (i : ℕ) (j : ℕ) (n - (i : ℕ) - (j : ℕ)) (n - (i : ℕ)) n
      (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) (Nat.add_sub_of_le hi_le)
    have hι_app := congrArg (fun φ => φ.hom
        (e ⊗ₜ[k] (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) ⊗ₜ[k]
          MonoidAlgebra.single (g ^ ((i : ℕ) + (j : ℕ))) (1 : k)))) hι.symm
    exact hι_app
  change ((Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom).f n).hom e =
    ((Δ ≫ P.complex ◁ Δ).f n).hom e
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ => ⟨⟨p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩,
      ⟨p.1.1 - p.2.1, by dsimp; have := p.1.isLt; have := p.2.isLt; omega⟩⟩) ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro p₁ _ p₂ _ h
    have hi : p₁.2.1 = p₂.2.1 := congrArg (fun q => q.1.1) h
    have hj : p₁.1.1 - p₁.2.1 = p₂.1.1 - p₂.2.1 := congrArg (fun q => q.2.1) h
    have hm : p₁.1.1 = p₂.1.1 := by
      have := p₁.2.isLt; have := p₂.2.isLt; omega
    have h1 : p₁.1 = p₂.1 := Fin.ext hm
    rcases p₁ with ⟨m₁, i₁⟩
    rcases p₂ with ⟨m₂, i₂⟩
    dsimp only at h1 hi
    subst h1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
  · intro q _
    refine ⟨⟨⟨q.1.1 + q.2.1, by have := q.1.isLt; have := q.2.isLt; omega⟩,
        ⟨q.1.1, by dsimp; omega⟩⟩, Finset.mem_univ _, ?_⟩
    exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (by dsimp; omega)))
  · intro p _
    have hi : p.2.1 ≤ p.1.1 := Nat.le_of_lt_succ p.2.isLt
    have hm : p.1.1 ≤ n := Nat.le_of_lt_succ p.1.isLt
    dsimp only
    congr 1
    omega

end OMA.Proof_mo_448220_R1_H1

theorem OMA.solution : OMA.R_mo_448220_R1.H1 :=
  OMA.Proof_mo_448220_R1_H1.proof_H1
