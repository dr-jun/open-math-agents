import OMAStatements.S_mo_366523

namespace OMA.P_mo_366523

private lemma sc_cof : SecondCountableTopology (CofiniteTopology ℕ) := by
  refine ⟨⟨{U : Set (CofiniteTopology ℕ) | IsOpen U}, ?_, ?_⟩⟩
  · have hsub : {U : Set (CofiniteTopology ℕ) | IsOpen U} ⊆
        insert ∅ ((fun s : Finset ℕ => (CofiniteTopology.of '' (s : Set ℕ))ᶜ) '' Set.univ) := by
      intro U hU
      by_cases hne : U.Nonempty
      · right
        have hfin : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hU hne
        have hnat : (CofiniteTopology.of ⁻¹' Uᶜ).Finite :=
          hfin.preimage (fun _ _ _ _ heq => CofiniteTopology.of.injective heq)
        refine ⟨hnat.toFinset, trivial, ?_⟩
        ext x
        simp only [Set.mem_compl_iff, Set.mem_image, Set.Finite.mem_toFinset,
          Set.mem_preimage]
        have hx : CofiniteTopology.of (CofiniteTopology.of.symm x) = x :=
          CofiniteTopology.of.apply_symm_apply x
        constructor
        · intro h
          by_contra hxU
          exact h ⟨CofiniteTopology.of.symm x, by simpa [hx] using hxU, hx⟩
        · intro hxU h
          obtain ⟨n, hn, heq⟩ := h
          have hn' : CofiniteTopology.of n ∉ U := hnat.mem_toFinset.mp (Finset.mem_coe.mp hn)
          exact hn' (by rwa [heq])
      · exact Set.mem_insert_iff.mpr (Or.inl (Set.not_nonempty_iff_eq_empty.mp hne))
    have hcnt : (insert (∅ : Set (CofiniteTopology ℕ))
        ((fun s : Finset ℕ => (CofiniteTopology.of '' (s : Set ℕ))ᶜ) '' Set.univ)).Countable :=
      (Set.countable_univ.image _).insert _
    exact hcnt.mono hsub
  · apply TopologicalSpace.ext
    funext s
    apply propext
    constructor
    · exact fun hs => TopologicalSpace.GenerateOpen.basic s hs
    · intro hs
      induction hs with
      | basic _ ht => exact ht
      | univ => exact isOpen_univ
      | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
      | sUnion _ _ ih => exact isOpen_sUnion ih

private lemma comp_cof : CompactSpace (CofiniteTopology ℕ) := by
  constructor
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have hmem0 : CofiniteTopology.of 0 ∈ ⋃ i, U i := hcov (Set.mem_univ _)
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hmem0
  have hfin : (U i0)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp (hU i0) ⟨_, hi0⟩
  classical
  have hpick : ∀ x ∈ (U i0)ᶜ, ∃ i, x ∈ U i := fun x _ => Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  choose f hf using hpick
  refine ⟨insert i0 (hfin.toFinset.attach.image fun ⟨x, hx⟩ => f x (hfin.mem_toFinset.mp hx)), ?_⟩
  intro x _
  by_cases hx : x ∈ U i0
  · exact Set.mem_iUnion₂.mpr ⟨i0, Finset.mem_insert_self _ _, hx⟩
  · refine Set.mem_iUnion₂.mpr ⟨f x hx, Finset.mem_insert_of_mem ?_, hf x hx⟩
    exact Finset.mem_image.mpr ⟨⟨x, hfin.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩

private lemma conn_cof : ConnectedSpace (CofiniteTopology ℕ) := by
  refine { toNonempty := ⟨CofiniteTopology.of 0⟩, isPreconnected_univ := ?_ }
  intro U V hU hV _ ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
  have hUc : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hU ⟨x, hxU⟩
  have hVc : Vᶜ.Finite := CofiniteTopology.isOpen_iff.mp hV ⟨y, hyV⟩
  by_contra h
  have hdisj : U ∩ V = ∅ := by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]
    intro hz; exact h ⟨z, Set.mem_univ z, hz⟩
  have hfin : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
    have : (Set.univ : Set (CofiniteTopology ℕ)) = Uᶜ ∪ Vᶜ := by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_contra hnot
      push_neg at hnot
      have : z ∈ U ∩ V := ⟨hnot.1, hnot.2⟩
      simp [hdisj] at this
    rw [this]
    exact hUc.union hVc
  have hnat : (Set.univ : Set ℕ).Finite :=
    hfin.preimage (fun _ _ _ _ heq => CofiniteTopology.of.injective heq)
  exact Set.infinite_univ hnat

private lemma proof :
    (SecondCountableTopology (CofiniteTopology ℕ) ∧ CompactSpace (CofiniteTopology ℕ) ∧
        ConnectedSpace (CofiniteTopology ℕ)) ∧
      (SecondCountableTopology (ℕ → CofiniteTopology ℕ) ∧
        CompactSpace (ℕ → CofiniteTopology ℕ) ∧ ConnectedSpace (ℕ → CofiniteTopology ℕ)) := by
  haveI : SecondCountableTopology (CofiniteTopology ℕ) := sc_cof
  haveI : CompactSpace (CofiniteTopology ℕ) := comp_cof
  haveI : ConnectedSpace (CofiniteTopology ℕ) := conn_cof
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
         ⟨inferInstance, inferInstance, inferInstance⟩⟩

end OMA.P_mo_366523

theorem OMA.solution : type_of% @OMA.S_mo_366523.main :=
  OMA.P_mo_366523.proof
