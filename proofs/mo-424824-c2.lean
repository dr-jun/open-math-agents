import OMAStatements.S_mo_424824_c2

namespace OMA.P_mo_424824_c2

open OMA.S_mo_424824_c2

lemma exists_sq (z : ℂ) : ∃ s : ℂ, s ^ 2 = z :=
  IsAlgClosed.exists_pow_nat_eq z (by norm_num)

lemma cast_mem {α : Type*} {d : α → ℂ} {P : (lam : ℂ) → {k : α // d k = lam} → Prop}
    {l1 l2 : ℂ} (h : l1 = l2) {a : α} (h1 : d a = l1) (h2 : d a = l2)
    (hp : P l1 ⟨a, h1⟩) : P l2 ⟨a, h2⟩ := by
  subst h; exact hp

lemma cast_eq {α β : Type*} {d : α → ℂ} {F : (lam : ℂ) → {k : α // d k = lam} → β}
    {l1 l2 : ℂ} (h : l1 = l2) {a : α} (h1 : d a = l1) (h2 : d a = l2) :
    F l1 ⟨a, h1⟩ = F l2 ⟨a, h2⟩ := by
  subst h; rfl

lemma cast_b {n : ℕ} {d : ZMod n → ℂ}
    (b : (lam : ℂ) → Module.Basis {k : ZMod n // d k = lam} ℂ ({k : ZMod n // d k = lam} → ℂ))
    {l1 l2 : ℂ} (h : l1 = l2) {a c : ZMod n} (ha1 : d a = l1) (ha2 : d a = l2)
    (hc1 : d c = l1) (hc2 : d c = l2) :
    b l1 ⟨a, ha1⟩ ⟨c, hc1⟩ = b l2 ⟨a, ha2⟩ ⟨c, hc2⟩ := by
  subst h; rfl

lemma cast_repr {n : ℕ} {d : ZMod n → ℂ}
    (b : (lam : ℂ) → Module.Basis {k : ZMod n // d k = lam} ℂ ({k : ZMod n // d k = lam} → ℂ))
    {l1 l2 : ℂ} (h : l1 = l2) {a c : ZMod n} (ha1 : d a = l1) (ha2 : d a = l2)
    (hc1 : d c = l1) (hc2 : d c = l2) :
    (b l1).repr (Pi.single ⟨a, ha1⟩ 1) ⟨c, hc1⟩ =
    (b l2).repr (Pi.single ⟨a, ha2⟩ 1) ⟨c, hc2⟩ := by
  subst h; rfl

lemma dft_convOp {n : ℕ} [NeZero n] (x a : ZMod n → ℂ) :
    ZMod.dft (convOp x a) = (Matrix.diagonal (ZMod.dft x)).mulVec (ZMod.dft a) := by
  ext k
  simp only [ZMod.dft_apply, smul_eq_mul, convOp, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVec_diagonal]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hreindex :
      ∑ m : ZMod n, ZMod.stdAddChar (-(m * k)) * (a j * x (m - j)) =
      ∑ l : ZMod n, ZMod.stdAddChar (-((l + j) * k)) * (a j * x l) := by
    refine (Fintype.sum_equiv (Equiv.addRight j) _ _ fun l => ?_).symm
    simp [Equiv.addRight]
  rw [hreindex, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hchar : ZMod.stdAddChar (-((l + j) * k)) =
      ZMod.stdAddChar (-(l * k)) * ZMod.stdAddChar (-(j * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hchar]
  ring

noncomputable def toMat {n : ℕ} [NeZero n] (T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ)) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  LinearMap.toMatrix' (ZMod.dft.toLinearMap ∘ₗ T ∘ₗ ZMod.dft.symm.toLinearMap)

lemma toMat_mulVecLin {n : ℕ} [NeZero n] (T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ)) :
    (toMat T).mulVecLin = ZMod.dft.toLinearMap ∘ₗ T ∘ₗ ZMod.dft.symm.toLinearMap := by
  unfold toMat
  exact Matrix.toLin'_toMatrix' _

lemma eq_conj_iff {n : ℕ} [NeZero n] (T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ))
    (M : Matrix (ZMod n) (ZMod n) ℂ) :
    T = ZMod.dft.symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ ZMod.dft.toLinearMap ↔ toMat T = M := by
  constructor
  · intro h
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have h1 := congr_arg (fun L : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) => L v) (toMat_mulVecLin T)
    change (toMat T).mulVecLin v = M.mulVecLin v
    rw [h1, h]
    simp
  · intro h
    apply LinearMap.ext
    intro v
    have h1 := congr_arg (fun L : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) => L (ZMod.dft v))
      (toMat_mulVecLin T)
    rw [h] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1 ⊢
    exact (ZMod.dft.symm_apply_eq.mpr h1).symm

lemma toMat_convOp {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    toMat (convOp x) = Matrix.diagonal (ZMod.dft x) := by
  rw [← eq_conj_iff]
  apply LinearMap.ext
  intro a
  apply ZMod.dft.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Matrix.mulVecLin_apply]
  exact dft_convOp x a

lemma toMat_comp {n : ℕ} [NeZero n] (S T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ)) :
    toMat (S ∘ₗ T) = toMat S * toMat T := by
  rw [toMat, toMat, toMat, ← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro v
  simp

lemma toMat_sq_eq_iff {n : ℕ} [NeZero n] (x : ZMod n → ℂ)
    (T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ)) :
    T ∘ₗ T = convOp x ↔ toMat T * toMat T = Matrix.diagonal (ZMod.dft x) := by
  rw [← toMat_convOp x, ← toMat_comp T T]
  constructor
  · intro h; rw [h]
  · intro h
    have h1 := (eq_conj_iff (T ∘ₗ T) (toMat (convOp x))).mpr h
    have h2 := (eq_conj_iff (convOp x) (toMat (convOp x))).mpr rfl
    rw [h1, ← h2]

lemma rootForm_sq {n : ℕ} [NeZero n] (d r : ZMod n → ℂ) (A : Finset (ZMod n)) (f : ZMod n → ZMod n)
    (hr : ∀ k, r k ^ 2 = d k)
    (hA : ∀ k ∈ A, d k = 0 ∧ d (f k) = 0 ∧ f k ∉ A) :
    rootForm r A f * rootForm r A f = Matrix.diagonal d := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, rootForm]
  by_cases hk : k ∈ A
  · rcases hA k hk with ⟨hdk, hdfk, hfk_not⟩
    rw [Finset.sum_eq_single (f k)]
    · have hrfk : r (f k) = 0 := by
        have := hr (f k)
        rw [hdfk] at this
        exact sq_eq_zero_iff.mp this
      by_cases hjk : j = k
      · subst hjk; simp [hk, hfk_not, hrfk, hdk]
      · simp [hk, hfk_not, hrfk, hjk]
    · intro l _ hl
      simp [hk, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single k]
    · by_cases hjk : j = k
      · subst hjk
        simp only [if_neg hk, if_true]
        rw [← sq, hr]
      · simp [hk, hjk]
    · intro l _ hl
      simp [hk, hl]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma comm_diagonal_iff {n : ℕ} [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℂ) (d : ZMod n → ℂ) :
    M * Matrix.diagonal d = Matrix.diagonal d * M ↔ ∀ j k, d j ≠ d k → M j k = 0 := by
  constructor
  · intro h j k hjk
    have hent := congr_fun (congr_fun h j) k
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have hmul : (d k - d j) * M j k = 0 := by linear_combination hent
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm hjk
    · exact h2
  · intro h
    ext j k
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hjk : d j = d k
    · rw [hjk, mul_comm]
    · rw [h j k hjk, zero_mul, mul_zero]

lemma exists_block_form_zero_aux {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hM : M * M = 0)
    (Q : Submodule ℂ (α → ℂ))
    (hQK : Q ≤ LinearMap.ker M.mulVecLin)
    (hinf : LinearMap.range M.mulVecLin ⊓ Q = ⊥)
    (hsup : LinearMap.range M.mulVecLin ⊔ Q = LinearMap.ker M.mulVecLin)
    {p q : ℕ}
    (bu : Module.Basis (Fin p) ℂ (LinearMap.range M.mulVecLin))
    (bz : Module.Basis (Fin q) ℂ Q) :
    ∃ (b : Module.Basis α ℂ (α → ℂ)) (r : α → ℂ) (A : Finset α) (f : α → α),
      (∀ k, r k ^ 2 = 0) ∧
      (∀ k ∈ A, f k ∉ A) ∧
      Set.InjOn f A ∧
      (∀ k, M.mulVec (b k) = if k ∈ A then b (f k) else r k • b k) := by
  let T : (α → ℂ) →ₗ[ℂ] (α → ℂ) := M.mulVecLin
  have hTzero : ∀ x, T (T x) = 0 := by
    intro x
    have h1 := congr_arg (fun N : Matrix α α ℂ => N.mulVec x) hM
    simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using h1
  let R : Submodule ℂ (α → ℂ) := LinearMap.range T
  let K : Submodule ℂ (α → ℂ) := LinearMap.ker T
  have hRK : R ≤ K := by
    rintro _ ⟨x, rfl⟩
    exact hTzero x
  have hw_ex : ∀ i : Fin p, ∃ w : α → ℂ, T w = (bu i).1 := fun i => (bu i).2
  choose w hw using hw_ex
  let v : Fin p ⊕ Fin p ⊕ Fin q → (α → ℂ) :=
    Sum.elim w (Sum.elim (fun i => (bu i).1) (fun j => (bz j).1))
  have hTu : ∀ i : Fin p, T (bu i).1 = 0 := fun i => hRK (bu i).2
  have hTz : ∀ j : Fin q, T (bz j).1 = 0 := fun j => hQK (bz j).2
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : (∑ i : Fin p, c (Sum.inl i) • w i) +
        (∑ i : Fin p, c (Sum.inr (Sum.inl i)) • (bu i).1) +
        (∑ j : Fin q, c (Sum.inr (Sum.inr j)) • (bz j).1) = 0 := by
      have hsplit := hc
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsplit
      rw [add_assoc]
      exact hsplit
    have hTc := congr_arg T hc'
    simp only [map_add, map_sum, map_smul, map_zero, hw, hTu, hTz, smul_zero,
      Finset.sum_const_zero, add_zero] at hTc
    have ha : ∀ i : Fin p, c (Sum.inl i) = 0 := by
      refine Fintype.linearIndependent_iff.mp bu.linearIndependent (fun i => c (Sum.inl i)) ?_
      apply R.subtype_injective
      rw [map_sum, map_zero]
      simp_rw [map_smul]
      exact hTc
    have hc'' : (∑ i : Fin p, c (Sum.inr (Sum.inl i)) • (bu i).1) +
        (∑ j : Fin q, c (Sum.inr (Sum.inr j)) • (bz j).1) = 0 := by
      have hz0 : ∑ i : Fin p, c (Sum.inl i) • w i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [ha i, zero_smul]
      rw [hz0, zero_add] at hc'
      exact hc'
    let rV : α → ℂ := ∑ i : Fin p, c (Sum.inr (Sum.inl i)) • (bu i).1
    let qV : α → ℂ := ∑ j : Fin q, c (Sum.inr (Sum.inr j)) • (bz j).1
    have hrV_mem : rV ∈ R := Submodule.sum_mem R fun i _ => Submodule.smul_mem R _ (bu i).2
    have hqV_mem : qV ∈ Q := Submodule.sum_mem Q fun j _ => Submodule.smul_mem Q _ (bz j).2
    have hrV_eq : rV = -qV := eq_neg_of_add_eq_zero_left hc''
    have hrV_zero : rV = 0 := by
      have hmem : rV ∈ R ⊓ Q := ⟨hrV_mem, by rw [hrV_eq]; exact Submodule.neg_mem Q hqV_mem⟩
      rw [hinf] at hmem
      exact hmem
    have hqV_zero : qV = 0 := by
      rw [hrV_zero] at hrV_eq
      exact neg_eq_zero.mp hrV_eq.symm
    have hb : ∀ i : Fin p, c (Sum.inr (Sum.inl i)) = 0 := by
      refine Fintype.linearIndependent_iff.mp bu.linearIndependent
        (fun i => c (Sum.inr (Sum.inl i))) ?_
      apply R.subtype_injective
      rw [map_sum, map_zero]
      simp_rw [map_smul]
      exact hrV_zero
    have hz : ∀ j : Fin q, c (Sum.inr (Sum.inr j)) = 0 := by
      refine Fintype.linearIndependent_iff.mp bz.linearIndependent
        (fun j => c (Sum.inr (Sum.inr j))) ?_
      apply Q.subtype_injective
      rw [map_sum, map_zero]
      simp_rw [map_smul]
      exact hqV_zero
    intro idx
    rcases idx with i | (i | j)
    · exact ha i
    · exact hb i
    · exact hz j
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    let a := bu.repr ⟨T x, ⟨x, rfl⟩⟩
    have hTx_eq : T x = ∑ i : Fin p, a i • (bu i).1 := by
      have h := congr_arg R.subtype (bu.sum_repr ⟨T x, ⟨x, rfl⟩⟩)
      rw [map_sum] at h
      simp_rw [map_smul] at h
      exact h.symm
    let x' : α → ℂ := x - ∑ i : Fin p, a i • w i
    have hx'_ker : x' ∈ K := by
      show T x' = 0
      simp only [x', map_sub, map_sum, map_smul, hw, hTx_eq, sub_self]
    have hx'_sup : x' ∈ R ⊔ Q := by
      rw [hsup]; exact hx'_ker
    obtain ⟨rV, hrV, qV, hqV, hrq⟩ := Submodule.mem_sup.mp hx'_sup
    let bcoef := bu.repr ⟨rV, hrV⟩
    let ccoef := bz.repr ⟨qV, hqV⟩
    have hrV_val : rV = ∑ i : Fin p, bcoef i • (bu i).1 := by
      have h := congr_arg R.subtype (bu.sum_repr ⟨rV, hrV⟩)
      rw [map_sum] at h
      simp_rw [map_smul] at h
      exact h.symm
    have hqV_val : qV = ∑ j : Fin q, ccoef j • (bz j).1 := by
      have h := congr_arg Q.subtype (bz.sum_repr ⟨qV, hqV⟩)
      rw [map_sum] at h
      simp_rw [map_smul] at h
      exact h.symm
    have hx_eq : x = (∑ i : Fin p, a i • v (Sum.inl i)) +
        (∑ i : Fin p, bcoef i • v (Sum.inr (Sum.inl i))) +
        (∑ j : Fin q, ccoef j • v (Sum.inr (Sum.inr j))) := by
      have h2 : x = (∑ i : Fin p, a i • w i) + x' := (add_sub_cancel _ _).symm
      rw [h2, ← hrq, hrV_val, hqV_val, ← add_assoc]
      rfl
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)
    · exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr j), rfl⟩)
  let bsum : Module.Basis (Fin p ⊕ Fin p ⊕ Fin q) ℂ (α → ℂ) := Module.Basis.mk hli hsp
  have hcard : Fintype.card α = Fintype.card (Fin p ⊕ Fin p ⊕ Fin q) := by
    have h1 := Module.finrank_eq_card_basis bsum
    have h2 : Module.finrank ℂ (α → ℂ) = Fintype.card α := Module.finrank_pi ℂ
    omega
  let e : α ≃ Fin p ⊕ Fin p ⊕ Fin q := Fintype.equivOfCardEq hcard
  let b : Module.Basis α ℂ (α → ℂ) := bsum.reindex e.symm
  let A : Finset α := Finset.univ.filter fun k => (e k).isLeft
  let f : α → α := fun k => match e k with
    | Sum.inl i => e.symm (Sum.inr (Sum.inl i))
    | Sum.inr _ => k
  have hbk : ∀ k, b k = v (e k) := fun k => by
    change (bsum.reindex e.symm) k = v (e k)
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
  refine ⟨b, fun _ => 0, A, f, fun _ => by norm_num, ?_, ?_, ?_⟩
  · intro k hk
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    cases hek : e k with
    | inl i => simp [f, hek]
    | inr x => simp [hek] at hk
  · intro k1 hk1 k2 hk2 hfk
    simp only [A] at hk1 hk2
    cases he1 : e k1 with
    | inl i1 =>
      cases he2 : e k2 with
      | inl i2 =>
        simp only [f, he1, he2] at hfk
        have hi : i1 = i2 := by
          have := congr_arg e hfk
          simpa only [Equiv.apply_symm_apply, Sum.inr.injEq, Sum.inl.injEq] using this
        apply e.injective
        rw [he1, he2, hi]
      | inr x => simp [he2] at hk2
    | inr x => simp [he1] at hk1
  · intro k
    change T (b k) = _
    rw [hbk k]
    by_cases hk : k ∈ A
    · rw [if_pos hk]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      cases hek : e k with
      | inl i =>
        rw [hbk (f k)]
        simp only [f, hek, Equiv.apply_symm_apply, v, Sum.elim_inl, Sum.elim_inr]
        exact hw i
      | inr x => simp [hek] at hk
    · rw [if_neg hk, zero_smul]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      cases hek : e k with
      | inl i => simp [hek] at hk
      | inr x =>
        cases x with
        | inl i => exact hTu i
        | inr j => exact hTz j

lemma exists_block_form_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hM : M * M = 0) :
    ∃ (b : Module.Basis α ℂ (α → ℂ)) (r : α → ℂ) (A : Finset α) (f : α → α),
      (∀ k, r k ^ 2 = 0) ∧
      (∀ k ∈ A, f k ∉ A) ∧
      Set.InjOn f A ∧
      (∀ k, M.mulVec (b k) = if k ∈ A then b (f k) else r k • b k) := by
  let R := LinearMap.range M.mulVecLin
  let K := LinearMap.ker M.mulVecLin
  have hRK : R ≤ K := by
    rintro _ ⟨x, rfl⟩
    show M.mulVec (M.mulVec x) = 0
    have h1 := congr_arg (fun N : Matrix α α ℂ => N.mulVec x) hM
    simpa [Matrix.mulVec_mulVec] using h1
  let R' : Submodule ℂ K := Submodule.comap K.subtype R
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl R'
  let Q : Submodule ℂ (α → ℂ) := Submodule.map K.subtype Q'
  have hQK : Q ≤ K := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have hinf : R ⊓ Q = ⊥ := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hxR, ⟨y, hyQ, rfl⟩⟩
      have hmem : y ∈ R' ⊓ Q' := ⟨hxR, hyQ⟩
      rw [hQ'.inf_eq_bot] at hmem
      simp [show y = 0 from hmem]
    · rintro rfl; simp
  have hsup : R ⊔ Q = K := by
    apply le_antisymm (sup_le hRK hQK)
    intro x hxK
    have hmem : (⟨x, hxK⟩ : K) ∈ R' ⊔ Q' := by rw [hQ'.sup_eq_top]; trivial
    obtain ⟨rK, hrK, qK, hqK, hrq⟩ := Submodule.mem_sup.mp hmem
    have : x = rK.1 + qK.1 := (congr_arg K.subtype hrq).symm
    rw [this]
    exact Submodule.add_mem_sup hrK ⟨qK, hqK, rfl⟩
  exact exists_block_form_zero_aux M hM Q hQK hinf hsup (Module.finBasis ℂ R) (Module.finBasis ℂ Q)

lemma exists_block_form_nz {α : Type*} [Fintype α] [DecidableEq α] (lam : ℂ) (hlam : lam ≠ 0)
    (M : Matrix α α ℂ) (hM : M * M = lam • (1 : Matrix α α ℂ)) :
    ∃ (b : Module.Basis α ℂ (α → ℂ)) (r : α → ℂ) (A : Finset α) (f : α → α),
      (∀ k, r k ^ 2 = lam) ∧
      (∀ k ∈ A, lam = 0 ∧ f k ∉ A) ∧
      Set.InjOn f A ∧
      (∀ k, M.mulVec (b k) = if k ∈ A then b (f k) else r k • b k) := by
  let T : (α → ℂ) →ₗ[ℂ] (α → ℂ) := M.mulVecLin
  have hTsq : ∀ x, T (T x) = lam • x := by
    intro x
    have h1 := congr_arg (fun N : Matrix α α ℂ => N.mulVec x) hM
    simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.smul_mulVec] using h1
  obtain ⟨s, hs⟩ := exists_sq lam
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, sq, zero_mul] at hs; exact hlam hs.symm
  have h2s_ne : (2 : ℂ) * s ≠ 0 := mul_ne_zero (by norm_num) hs_ne
  let Epos : Submodule ℂ (α → ℂ) := LinearMap.ker (T - s • LinearMap.id)
  let Eneg : Submodule ℂ (α → ℂ) := LinearMap.ker (T + s • LinearMap.id)
  have hcompl : IsCompl Epos Eneg := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot, Epos, Eneg, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      constructor
      · rintro ⟨h1, h2⟩
        have e1 : T x = s • x := sub_eq_zero.mp h1
        have e2 : T x = -(s • x) := eq_neg_of_add_eq_zero_left h2
        rw [e1] at e2
        have hsum : ((2 : ℂ) * s) • x = 0 := by
          rw [← smul_smul, two_smul]
          exact eq_neg_iff_add_eq_zero.mp e2
        exact (smul_eq_zero.mp hsum).resolve_left h2s_ne
      · intro hx; subst hx; simp
    · ext x
      simp only [Submodule.mem_top, iff_true]
      let x1 : α → ℂ := (2 * s)⁻¹ • (T x + s • x)
      let x2 : α → ℂ := (2 * s)⁻¹ • (s • x - T x)
      have hx1 : x1 ∈ Epos := by
        show T x1 - s • x1 = 0
        simp only [x1, map_smul, map_add, hTsq]
        rw [← hs]
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
        field_simp [h2s_ne]
        ring
      have hx2 : x2 ∈ Eneg := by
        show T x2 + s • x2 = 0
        simp only [x2, map_smul, map_sub, hTsq]
        rw [← hs]
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
        field_simp [h2s_ne]
        ring
      have hsum : x1 + x2 = x := by
        ext i
        simp only [x1, x2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [h2s_ne]
        ring
      exact hsum ▸ Submodule.add_mem_sup hx1 hx2
  have : Module.Free ℂ Epos := Module.Free.of_divisionRing ℂ Epos
  have : Module.Free ℂ Eneg := Module.Free.of_divisionRing ℂ Eneg
  let p := Module.finrank ℂ Epos
  let q := Module.finrank ℂ Eneg
  let b1 : Module.Basis (Fin p) ℂ Epos := Module.finBasis ℂ Epos
  let b2 : Module.Basis (Fin q) ℂ Eneg := Module.finBasis ℂ Eneg
  let v : Fin p ⊕ Fin q → (α → ℂ) := Sum.elim (fun i => (b1 i).1) (fun j => (b2 j).1)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : (∑ i : Fin p, c (Sum.inl i) • (b1 i).1) +
        (∑ j : Fin q, c (Sum.inr j) • (b2 j).1) = 0 := by
      have hsplit := hc
      rw [Fintype.sum_sum_type] at hsplit
      exact hsplit
    let u1 : α → ℂ := ∑ i : Fin p, c (Sum.inl i) • (b1 i).1
    let u2 : α → ℂ := ∑ j : Fin q, c (Sum.inr j) • (b2 j).1
    have hu1_mem : u1 ∈ Epos :=
      Submodule.sum_mem Epos fun i _ => Submodule.smul_mem Epos _ (b1 i).2
    have hu2_mem : u2 ∈ Eneg :=
      Submodule.sum_mem Eneg fun j _ => Submodule.smul_mem Eneg _ (b2 j).2
    have hu1_zero : u1 = 0 := by
      have hmem : u1 ∈ Epos ⊓ Eneg := ⟨hu1_mem, by
        have : u1 = -u2 := eq_neg_of_add_eq_zero_left hc'
        rw [this]; exact Submodule.neg_mem Eneg hu2_mem⟩
      rw [hcompl.inf_eq_bot] at hmem
      exact hmem
    have hu2_zero : u2 = 0 := by
      change u1 + u2 = 0 at hc'
      rw [hu1_zero, zero_add] at hc'
      exact hc'
    have h1 : ∀ i : Fin p, c (Sum.inl i) = 0 := by
      refine Fintype.linearIndependent_iff.mp b1.linearIndependent (fun i => c (Sum.inl i)) ?_
      apply Epos.subtype_injective
      rw [map_sum, map_zero]
      simp_rw [map_smul]
      exact hu1_zero
    have h2 : ∀ j : Fin q, c (Sum.inr j) = 0 := by
      refine Fintype.linearIndependent_iff.mp b2.linearIndependent (fun j => c (Sum.inr j)) ?_
      apply Eneg.subtype_injective
      rw [map_sum, map_zero]
      simp_rw [map_smul]
      exact hu2_zero
    intro idx
    rcases idx with i | j
    · exact h1 i
    · exact h2 j
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    have hx : x ∈ Epos ⊔ Eneg := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : u1 = ∑ i : Fin p, b1.repr ⟨u1, hu1⟩ i • (b1 i).1 := by
      have h := congr_arg Epos.subtype (b1.sum_repr ⟨u1, hu1⟩)
      rw [map_sum] at h
      simp_rw [map_smul] at h
      exact h.symm
    have h2 : u2 = ∑ j : Fin q, b2.repr ⟨u2, hu2⟩ j • (b2 j).1 := by
      have h := congr_arg Eneg.subtype (b2.sum_repr ⟨u2, hu2⟩)
      rw [map_sum] at h
      simp_rw [map_smul] at h
      exact h.symm
    rw [h1, h2]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let bsum : Module.Basis (Fin p ⊕ Fin q) ℂ (α → ℂ) := Module.Basis.mk hli hsp
  have hcard : Fintype.card α = Fintype.card (Fin p ⊕ Fin q) := by
    have h1 := Module.finrank_eq_card_basis bsum
    have h2 : Module.finrank ℂ (α → ℂ) = Fintype.card α := Module.finrank_pi ℂ
    omega
  let e : α ≃ Fin p ⊕ Fin q := Fintype.equivOfCardEq hcard
  let b : Module.Basis α ℂ (α → ℂ) := bsum.reindex e.symm
  let r : α → ℂ := fun k => match e k with | Sum.inl _ => s | Sum.inr _ => -s
  have hbk : ∀ k, b k = v (e k) := fun k => by
    change (bsum.reindex e.symm) k = v (e k)
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
  refine ⟨b, r, ∅, id, ?_, by simp, by simp, ?_⟩
  · intro k
    cases hek : e k <;> simp [r, hek, hs]
  · intro k
    rw [if_neg (Finset.notMem_empty k)]
    change T (b k) = _
    rw [hbk k]
    cases hek : e k with
    | inl i =>
      have hmem : T (b1 i).1 - s • (b1 i).1 = 0 := (b1 i).2
      simp only [v, r, hek, Sum.elim_inl]
      exact sub_eq_zero.mp hmem
    | inr j =>
      have hmem : T (b2 j).1 + s • (b2 j).1 = 0 := (b2 j).2
      simp only [v, r, hek, Sum.elim_inr, neg_smul]
      exact eq_neg_of_add_eq_zero_left hmem

lemma exists_block_form {α : Type*} [Fintype α] [DecidableEq α] (lam : ℂ)
    (M : Matrix α α ℂ) (hM : M * M = lam • (1 : Matrix α α ℂ)) :
    ∃ (b : Module.Basis α ℂ (α → ℂ)) (r : α → ℂ) (A : Finset α) (f : α → α),
      (∀ k, r k ^ 2 = lam) ∧
      (∀ k ∈ A, lam = 0 ∧ f k ∉ A) ∧
      Set.InjOn f A ∧
      (∀ k, M.mulVec (b k) = if k ∈ A then b (f k) else r k • b k) := by
  by_cases hlam : lam = 0
  · subst hlam
    obtain ⟨b, r, A, f, hr, hA, hf, hMb⟩ := exists_block_form_zero M (by simpa using hM)
    exact ⟨b, r, A, f, hr, fun k hk => ⟨rfl, hA k hk⟩, hf, hMb⟩
  · exact exists_block_form_nz lam hlam M hM

lemma exists_decomp {n : ℕ} [NeZero n] (d : ZMod n → ℂ) (M : Matrix (ZMod n) (ZMod n) ℂ)
    (hM : M * M = Matrix.diagonal d) :
    ∃ (S : Matrix (ZMod n) (ZMod n) ℂ) (r : ZMod n → ℂ) (A : Finset (ZMod n))
      (f : ZMod n → ZMod n),
      IsUnit S ∧ (∀ j k, d j ≠ d k → S j k = 0) ∧
      (∀ k, r k ^ 2 = d k) ∧
      (∀ k ∈ A, d k = 0 ∧ d (f k) = 0 ∧ f k ∉ A) ∧
      Set.InjOn f A ∧
      M = S * rootForm r A f * S⁻¹ := by
  classical
  have hcomm : ∀ j k, d j ≠ d k → M j k = 0 := by
    rw [← comm_diagonal_iff]
    rw [← hM, Matrix.mul_assoc]
  let I (lam : ℂ) := {k : ZMod n // d k = lam}
  have sum_fiber : ∀ (lam : ℂ) (g : ZMod n → ℂ),
      (∀ l, d l ≠ lam → g l = 0) →
      ∑ l : ZMod n, g l = ∑ l : I lam, g l.1 := by
    intro lam g hg
    have h1 : ∑ l : ZMod n, g l = ∑ l ∈ Finset.univ.filter (fun l => d l = lam), g l :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl =>
        hg l (by simpa using hl)).symm
    rw [h1]
    exact Finset.sum_subtype (Finset.univ.filter fun l => d l = lam) (fun l => by simp) g
  have hblock_sq : ∀ lam : ℂ,
      (Matrix.of fun i j : I lam => M i.1 j.1) *
      (Matrix.of fun i j : I lam => M i.1 j.1) = lam • (1 : Matrix (I lam) (I lam) ℂ) := by
    intro lam
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum := congr_fun (congr_fun hM i.1) j.1
    simp only [Matrix.mul_apply, Matrix.diagonal_apply] at hsum
    have hfilt := sum_fiber lam (fun k => M i.1 k * M k j.1) fun k hk => by
      rw [hcomm i.1 k (by rw [i.2]; exact Ne.symm hk), zero_mul]
    rw [← hfilt, hsum]
    by_cases hij : i = j
    · subst hij; simp [i.2]
    · have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, this]
  have hbf : ∀ lam : ℂ,
      ∃ (b : Module.Basis (I lam) ℂ (I lam → ℂ)) (r : I lam → ℂ)
        (A : Finset (I lam)) (f : I lam → I lam),
        (∀ k, r k ^ 2 = lam) ∧
        (∀ k ∈ A, lam = 0 ∧ f k ∉ A) ∧
        Set.InjOn f A ∧
        (∀ k, (Matrix.of fun i j : I lam => M i.1 j.1).mulVec (b k) =
          if k ∈ A then b (f k) else r k • b k) :=
    fun lam => exists_block_form lam (Matrix.of fun i j : I lam => M i.1 j.1) (hblock_sq lam)
  choose b rB AB fB hrB hAB hfB hMb using hbf
  let S : Matrix (ZMod n) (ZMod n) ℂ := fun j k =>
    if h : d j = d k then b (d k) ⟨k, rfl⟩ ⟨j, h⟩ else 0
  let Sinv : Matrix (ZMod n) (ZMod n) ℂ := fun j k =>
    if h : d j = d k then (b (d k)).repr (Pi.single ⟨k, rfl⟩ 1) ⟨j, h⟩ else 0
  have hSSinv : S * Sinv = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hjk : d j = d k
    · have hfilt := sum_fiber (d k) (fun l => S j l * Sinv l k) fun l hl => by
        simp [Sinv, hl]
      rw [hfilt]
      have hcongr : ∑ l : I (d k), S j l.1 * Sinv l.1 k =
          ∑ l : I (d k), b (d k) l ⟨j, hjk⟩ * (b (d k)).repr (Pi.single ⟨k, rfl⟩ 1) l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : S j l.1 = b (d k) l ⟨j, hjk⟩ := by
          dsimp only [S]
          rw [dif_pos (hjk.trans l.2.symm)]
          exact cast_b b l.2 rfl l.2 (hjk.trans l.2.symm) hjk
        have h2 : Sinv l.1 k = (b (d k)).repr (Pi.single ⟨k, rfl⟩ 1) l := by
          dsimp only [Sinv]; rw [dif_pos l.2]
        rw [h1, h2]
      rw [hcongr]
      have hrepr := congr_fun ((b (d k)).sum_repr (Pi.single ⟨k, rfl⟩ 1)) ⟨j, hjk⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hrepr
      rw [hrepr]
      by_cases heq : j = k
      · subst heq; simp
      · have : (⟨j, hjk⟩ : I (d k)) ≠ ⟨k, rfl⟩ := fun h => heq (congr_arg Subtype.val h)
        simp [heq, Pi.single_eq_of_ne this]
    · have hzero : ∀ l : ZMod n, S j l * Sinv l k = 0 := by
        intro l
        by_cases h1 : d j = d l
        · have h2 : d l ≠ d k := fun h => hjk (h1.trans h)
          simp [Sinv, h2]
        · simp [S, h1]
      simp [hzero, show j ≠ k from fun h => hjk (congr_arg d h)]
  have hSinvS : Sinv * S = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hjk : d j = d k
    · have hfilt := sum_fiber (d k) (fun l => Sinv j l * S l k) fun l hl => by
        simp [S, hl]
      rw [hfilt]
      have hcongr : ∑ l : I (d k), Sinv j l.1 * S l.1 k =
          ∑ l : I (d k), (b (d k)).repr (Pi.single l 1) ⟨j, hjk⟩ * b (d k) ⟨k, rfl⟩ l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : Sinv j l.1 = (b (d k)).repr (Pi.single l 1) ⟨j, hjk⟩ := by
          dsimp only [Sinv]
          rw [dif_pos (hjk.trans l.2.symm)]
          exact cast_repr b l.2 rfl l.2 (hjk.trans l.2.symm) hjk
        have h2 : S l.1 k = b (d k) ⟨k, rfl⟩ l := by
          dsimp only [S]; rw [dif_pos l.2]
        rw [h1, h2]
      rw [hcongr]
      have hdecomp : b (d k) ⟨k, rfl⟩ =
          ∑ l : I (d k), b (d k) ⟨k, rfl⟩ l • Pi.single l (1 : ℂ) := by
        ext m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single m]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne (Ne.symm hl)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrepr := congr_arg (fun v => (b (d k)).repr v ⟨j, hjk⟩) hdecomp
      simp only [Module.Basis.repr_self, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrepr
      have hrepr' : ∑ l : I (d k), (b (d k)).repr (Pi.single l 1) ⟨j, hjk⟩ * b (d k) ⟨k, rfl⟩ l =
          (Finsupp.single (⟨k, rfl⟩ : I (d k)) (1 : ℂ)) ⟨j, hjk⟩ := by
        rw [hrepr]
        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [hrepr']
      by_cases heq : j = k
      · subst heq; simp
      · have : (⟨k, rfl⟩ : I (d k)) ≠ ⟨j, hjk⟩ := fun h => heq (congr_arg Subtype.val h).symm
        simp [heq]
    · have hzero : ∀ l : ZMod n, Sinv j l * S l k = 0 := by
        intro l
        by_cases h1 : d j = d l
        · have h2 : d l ≠ d k := fun h => hjk (h1.trans h)
          simp [S, h2]
        · simp [Sinv, h1]
      simp [hzero, show j ≠ k from fun h => hjk (congr_arg d h)]
  have hS_unit : IsUnit S := ⟨⟨S, Sinv, hSSinv, hSinvS⟩, rfl⟩
  let r : ZMod n → ℂ := fun k => rB (d k) ⟨k, rfl⟩
  let A : Finset (ZMod n) := Finset.univ.filter fun k => (⟨k, rfl⟩ : I (d k)) ∈ AB (d k)
  let f : ZMod n → ZMod n := fun k => (fB (d k) ⟨k, rfl⟩).1
  have hMS : M * S = S * rootForm r A f := by
    ext j k
    by_cases hjk : d j = d k
    · have hLHS :
          (M * S) j k = (Matrix.of fun i l : I (d k) => M i.1 l.1).mulVec
            (b (d k) ⟨k, rfl⟩) ⟨j, hjk⟩ := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        have hfilt := sum_fiber (d k) (fun l => M j l * S l k) fun l hl => by simp [S, hl]
        rw [hfilt]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [S]; rw [dif_pos l.2]
      rw [hLHS, hMb (d k) ⟨k, rfl⟩]
      have hRHS : (S * rootForm r A f) j k =
          if k ∈ A then S j (f k) else S j k * r k := by
        simp only [Matrix.mul_apply, rootForm]
        by_cases hk : k ∈ A
        · rw [if_pos hk, Finset.sum_eq_single (f k)]
          · simp [hk]
          · intro l _ hl; simp [hk, hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hk, Finset.sum_eq_single k]
          · simp [hk]
          · intro l _ hl; simp [hk, hl]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hRHS]
      by_cases hk : k ∈ A
      · have hkB : (⟨k, rfl⟩ : I (d k)) ∈ AB (d k) := by simpa [A] using hk
        simp only [if_pos hk, if_pos hkB]
        have hdfk : d (f k) = d k := (fB (d k) ⟨k, rfl⟩).2
        dsimp only [S]
        rw [dif_pos (hjk.trans hdfk.symm)]
        exact cast_b b hdfk.symm (fB (d k) ⟨k, rfl⟩).2 rfl hjk (hjk.trans hdfk.symm)
      · have hkB : (⟨k, rfl⟩ : I (d k)) ∉ AB (d k) := by simpa [A] using hk
        simp only [if_neg hk, if_neg hkB, Pi.smul_apply, smul_eq_mul, S, dif_pos hjk, r, mul_comm]
    · have hLHS : (M * S) j k = 0 := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases h1 : d j = d l
        · have h2 : d l ≠ d k := fun h => hjk (h1.trans h)
          simp [S, h2]
        · rw [hcomm j l h1, zero_mul]
      have hRHS : (S * rootForm r A f) j k = 0 := by
        simp only [Matrix.mul_apply, rootForm]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hk : k ∈ A
        · rw [if_pos hk]
          by_cases hlf : l = f k
          · subst hlf
            have hdfk : d (f k) = d k := (fB (d k) ⟨k, rfl⟩).2
            simp [S, show d j ≠ d (f k) from by rw [hdfk]; exact hjk]
          · simp [hlf]
        · rw [if_neg hk]
          by_cases hlk : l = k
          · subst hlk; simp [S, hjk]
          · simp [hlk]
      rw [hLHS, hRHS]
  refine ⟨S, r, A, f, hS_unit, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k hjk; simp [S, hjk]
  · intro k; exact hrB (d k) ⟨k, rfl⟩
  · intro k hk
    have hkB : (⟨k, rfl⟩ : I (d k)) ∈ AB (d k) := by simpa [A] using hk
    rcases hAB (d k) ⟨k, rfl⟩ hkB with ⟨hdk0, hnot⟩
    have hdfk : d (f k) = d k := (fB (d k) ⟨k, rfl⟩).2
    refine ⟨hdk0, hdfk.trans hdk0, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cast_mem (P := fun lam x => x ∉ AB lam) hdfk.symm hdfk rfl hnot
  · intro k1 hk1 k2 hk2 hf12
    have hk1B : (⟨k1, rfl⟩ : I (d k1)) ∈ AB (d k1) := by simpa [A] using hk1
    have hk2B : (⟨k2, rfl⟩ : I (d k2)) ∈ AB (d k2) := by simpa [A] using hk2
    have h1 : d k1 = 0 := (hAB (d k1) ⟨k1, rfl⟩ hk1B).1
    have h2 : d k2 = 0 := (hAB (d k2) ⟨k2, rfl⟩ hk2B).1
    have heq_d : d k2 = d k1 := h2.trans h1.symm
    have hmem2 : (⟨k2, heq_d⟩ : I (d k1)) ∈ AB (d k1) :=
      cast_mem (P := fun lam x => x ∈ AB lam) heq_d rfl heq_d hk2B
    have hf_sub : fB (d k1) ⟨k1, rfl⟩ = fB (d k1) ⟨k2, heq_d⟩ := by
      apply Subtype.ext
      have hval : (fB (d k1) ⟨k2, heq_d⟩).1 = f k2 :=
        (cast_eq (F := fun lam x => (fB lam x).1) heq_d rfl heq_d).symm
      rw [hval]
      exact hf12
    exact congr_arg Subtype.val (hfB (d k1) hk1B hmem2 hf_sub)
  · have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
    calc M = M * 1 := (Matrix.mul_one _).symm
      _ = M * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv S hdet]
      _ = (M * S) * S⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = S * rootForm r A f * S⁻¹ := by rw [hMS]

lemma exists_nondiag_sq {n : ℕ} [NeZero n] (d : ZMod n → ℂ) (j k : ZMod n)
    (hjk : j ≠ k) (hd : d j = d k) :
    ∃ M : Matrix (ZMod n) (ZMod n) ℂ, M * M = Matrix.diagonal d ∧ ¬ ∃ g, M = Matrix.diagonal g := by
  choose r hr using fun l => exists_sq (d l)
  by_cases h0 : d j = 0
  · let M := rootForm r {j} (fun _ => k)
    refine ⟨M, ?_, ?_⟩
    · refine rootForm_sq d r {j} (fun _ => k) hr ?_
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact ⟨h0, hd.symm.trans h0, by simp [hjk.symm]⟩
    · rintro ⟨g, hg⟩
      have h1 := congr_fun (congr_fun hg k) j
      simp [M, rootForm, hjk.symm] at h1
  · obtain ⟨s, hs⟩ := exists_sq (d j)
    have hs_ne : s ≠ 0 := by intro h; rw [h, sq, zero_mul] at hs; exact h0 hs.symm
    let M : Matrix (ZMod n) (ZMod n) ℂ := fun a b =>
      if a = j ∧ b = k then s
      else if a = k ∧ b = j then s
      else if a = b ∧ a ≠ j ∧ a ≠ k then r a
      else 0
    refine ⟨M, ?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases ha_j : a = j
      · subst ha_j
        rw [Finset.sum_eq_single k]
        · by_cases hb_j : b = a
          · subst hb_j; simp [M, hjk, hjk.symm, ← sq, hs]
          · simp [M, hb_j, Ne.symm hb_j, hjk.symm]
        · intro l _ hl
          simp [M, hl, hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases ha_k : a = k
        · subst ha_k
          rw [Finset.sum_eq_single j]
          · by_cases hb_k : b = a
            · subst hb_k; simp [M, hjk, hjk.symm, ← sq, hs, hd]
            · simp [M, hb_k, Ne.symm hb_k, hjk, hjk.symm]
          · intro l _ hl
            simp [M, hl, hjk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single a]
          · by_cases hb_a : b = a
            · subst hb_a; simp [M, ha_j, ha_k, ← sq, hr]
            · simp [M, ha_j, ha_k, Ne.symm hb_a]
          · intro l _ hl
            simp [M, ha_j, ha_k, Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨g, hg⟩
      have h1 := congr_fun (congr_fun hg j) k
      simp [M, hjk] at h1
      exact hs_ne h1

end OMA.P_mo_424824_c2

theorem OMA.solution : type_of% @OMA.S_mo_424824_c2.main := by
  intro n _ x
  constructor
  · intro T
    rw [OMA.P_mo_424824_c2.toMat_sq_eq_iff]
    constructor
    · intro hM
      obtain ⟨S, r, A, f, hS, hS0, hr, hA, hf, hEq⟩ :=
        OMA.P_mo_424824_c2.exists_decomp (ZMod.dft x) (OMA.P_mo_424824_c2.toMat T) hM
      exact ⟨S, r, A, f, hS, hS0, hr, hA, hf,
        (OMA.P_mo_424824_c2.eq_conj_iff T _).mpr hEq⟩
    · rintro ⟨S, r, A, f, hS, hS0, hr, hA, _, hT⟩
      have hM : OMA.P_mo_424824_c2.toMat T =
          S * OMA.S_mo_424824_c2.rootForm r A f * S⁻¹ :=
        (OMA.P_mo_424824_c2.eq_conj_iff T _).mp hT
      rw [hM]
      have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
      have hcomm : S * Matrix.diagonal (ZMod.dft x) =
          Matrix.diagonal (ZMod.dft x) * S :=
        (OMA.P_mo_424824_c2.comm_diagonal_iff S (ZMod.dft x)).mpr hS0
      have hJsq : OMA.S_mo_424824_c2.rootForm r A f *
          OMA.S_mo_424824_c2.rootForm r A f = Matrix.diagonal (ZMod.dft x) :=
        OMA.P_mo_424824_c2.rootForm_sq (ZMod.dft x) r A f hr hA
      calc (S * OMA.S_mo_424824_c2.rootForm r A f * S⁻¹) *
            (S * OMA.S_mo_424824_c2.rootForm r A f * S⁻¹)
          = S * OMA.S_mo_424824_c2.rootForm r A f * (S⁻¹ * S) *
            OMA.S_mo_424824_c2.rootForm r A f * S⁻¹ := by simp [Matrix.mul_assoc]
        _ = S * (OMA.S_mo_424824_c2.rootForm r A f *
            OMA.S_mo_424824_c2.rootForm r A f) * S⁻¹ := by
              rw [Matrix.nonsing_inv_mul S hdet]; simp [Matrix.mul_assoc]
        _ = S * Matrix.diagonal (ZMod.dft x) * S⁻¹ := by rw [hJsq]
        _ = Matrix.diagonal (ZMod.dft x) * (S * S⁻¹) := by
              rw [hcomm, Matrix.mul_assoc]
        _ = Matrix.diagonal (ZMod.dft x) := by
              rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]
  · constructor
    · intro hall
      by_contra hnotinj
      have hdup : ∃ j k : ZMod n, j ≠ k ∧ ZMod.dft x j = ZMod.dft x k := by
        unfold Function.Injective at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨j, k, heq, hne⟩
        exact ⟨j, k, hne, heq⟩
      rcases hdup with ⟨j, k, hjk, hd⟩
      obtain ⟨M, hMsq, hMnd⟩ := OMA.P_mo_424824_c2.exists_nondiag_sq (ZMod.dft x) j k hjk hd
      let T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) :=
        ZMod.dft.symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ ZMod.dft.toLinearMap
      have htoM : OMA.P_mo_424824_c2.toMat T = M :=
        (OMA.P_mo_424824_c2.eq_conj_iff T M).mp rfl
      have hTsq : T ∘ₗ T = OMA.S_mo_424824_c2.convOp x := by
        rw [OMA.P_mo_424824_c2.toMat_sq_eq_iff, htoM]
        exact hMsq
      obtain ⟨y, hy⟩ := hall T hTsq
      refine hMnd ⟨ZMod.dft y, ?_⟩
      rw [← htoM, hy, OMA.P_mo_424824_c2.toMat_convOp]
    · intro hinj T hT
      have hMsq : OMA.P_mo_424824_c2.toMat T * OMA.P_mo_424824_c2.toMat T =
          Matrix.diagonal (ZMod.dft x) :=
        (OMA.P_mo_424824_c2.toMat_sq_eq_iff x T).mp hT
      obtain ⟨S, r, A, f, hS, hS0, _, hA, _, hEq⟩ :=
        OMA.P_mo_424824_c2.exists_decomp (ZMod.dft x) (OMA.P_mo_424824_c2.toMat T) hMsq
      have hA_empty : A = ∅ := by
        ext k
        simp only [Finset.notMem_empty, iff_false]
        intro hk
        rcases hA k hk with ⟨h1, h2, h3⟩
        have hfk : f k = k := hinj (h2.trans h1.symm)
        rw [hfk] at h3
        exact h3 hk
      subst hA_empty
      have hSdiag : ∀ j k, j ≠ k → S j k = 0 :=
        fun j k hjk => hS0 j k (fun hd => hjk (hinj hd))
      have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
      have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
      have hunit_d : ∀ k, S k k * S⁻¹ k k = 1 := by
        intro k
        have := congr_fun (congr_fun hSinv k) k
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at this
        rw [Finset.sum_eq_single k] at this
        · exact this
        · intro l _ hl; simp [hSdiag k l (Ne.symm hl)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hJ : OMA.S_mo_424824_c2.rootForm r ∅ f = Matrix.diagonal r := by
        ext j k
        by_cases h : j = k
        · subst h; simp [OMA.S_mo_424824_c2.rootForm]
        · simp [OMA.S_mo_424824_c2.rootForm, h]
      have hM_diag : OMA.P_mo_424824_c2.toMat T = Matrix.diagonal r := by
        rw [hEq, hJ]
        ext j k
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal]
        rw [Matrix.diagonal_apply, Finset.sum_eq_single j]
        · by_cases hjk : j = k
          · subst hjk
            simp only [if_true]
            linear_combination r j * hunit_d j
          · simp only [if_neg hjk]
            have hinv0 : S⁻¹ j k = 0 := by
              have h := congr_fun (congr_fun hSinv j) k
              simp only [Matrix.mul_apply, Matrix.one_apply, if_neg hjk] at h
              rw [Finset.sum_eq_single j] at h
              · have hne : S j j ≠ 0 := fun h0 => by
                  have := hunit_d j; rw [h0, zero_mul] at this; exact zero_ne_one this
                exact (mul_eq_zero.mp h).resolve_left hne
              · intro l _ hl; simp [hSdiag j l (Ne.symm hl)]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hinv0, mul_zero]
        · intro l _ hl
          rw [hSdiag j l (Ne.symm hl), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨ZMod.dft.symm r, ?_⟩
      have hto_y : OMA.P_mo_424824_c2.toMat (OMA.S_mo_424824_c2.convOp (ZMod.dft.symm r)) =
          Matrix.diagonal r := by
        rw [OMA.P_mo_424824_c2.toMat_convOp, LinearEquiv.apply_symm_apply]
      have h1 := (OMA.P_mo_424824_c2.eq_conj_iff T _).mpr hM_diag
      have h2 := (OMA.P_mo_424824_c2.eq_conj_iff _ _).mpr hto_y
      rw [h1, ← h2]
