import OMAStatements.S_arxiv_2208_02726

private lemma fits_indicator_iff {p n : ℕ} [Fact p.Prime]
    (V : Finset (Fin n → ZMod p)) (a : Fin n → ZMod p) (ha : a ∈ V)
    (S : Finset (Fin n)) :
    OMA.S_arxiv_2208_02726.Fits V (fun v => if v = a then 1 else 0) S ↔
      ∀ b ∈ V, b ≠ a → ∃ i ∈ S, a i ≠ b i := by
  constructor
  · rintro ⟨f, hdep, hagree⟩ b hb hba
    by_contra hnone
    push Not at hnone
    have hfab : f a = f b := hdep a b hnone
    have hfa : f a = 1 := by simpa using hagree a ha
    have hfb : f b = 0 := by simpa [hba] using hagree b hb
    have h10 : (1 : ZMod p) = 0 := by rw [← hfa, hfab, hfb]
    exact one_ne_zero h10
  · intro hhit
    refine ⟨fun x => if ∀ i ∈ S, x i = a i then 1 else 0, ?_, ?_⟩
    · intro x y hxy
      have heq : (∀ i ∈ S, x i = a i) ↔ (∀ i ∈ S, y i = a i) := by
        constructor
        · intro hx i hi; rw [← hxy i hi]; exact hx i hi
        · intro hy i hi; rw [hxy i hi]; exact hy i hi
      simp [heq]
    · intro v hv
      by_cases hva : v = a
      · subst hva; simp
      · obtain ⟨i, hiS, hne⟩ := hhit v hv hva
        have hnot : ¬ ∀ j ∈ S, v j = a j := fun hall => hne (hall i hiS).symm
        simp [hva, hnot]

private lemma exists_minset_subset {p n : ℕ}
    (V : Finset (Fin n → ZMod p)) (T : (Fin n → ZMod p) → ZMod p)
    (U : Finset (Fin n)) (hU : OMA.S_arxiv_2208_02726.Fits V T U) :
    ∃ S ⊆ U, OMA.S_arxiv_2208_02726.IsMinset V T S := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    by_cases hmin : ∀ S' : Finset (Fin n), S' ⊂ U → ¬ OMA.S_arxiv_2208_02726.Fits V T S'
    · exact ⟨U, Finset.Subset.rfl, hU, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨S', hS'ss, hS'fit⟩
      have hlt : S'.card < k := by rw [← hcard]; exact Finset.card_lt_card hS'ss
      rcases ih S'.card hlt S' hS'fit rfl with ⟨S, hSS', hSmin⟩
      exact ⟨S, Finset.Subset.trans hSS' hS'ss.subset, hSmin⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  intro p _ n V hcard hdiag
  rcases hdiag with ⟨a, haV, haDiag⟩
  let T : (Fin n → ZMod p) → ZMod p := fun v => if v = a then 1 else 0
  have huniv : OMA.S_arxiv_2208_02726.Fits V T Finset.univ := by
    rw [fits_indicator_iff V a haV]
    intro b _ hba
    have hne : a ≠ b := hba.symm
    rw [Function.ne_iff] at hne
    rcases hne with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, hi⟩
  rcases exists_minset_subset V T Finset.univ huniv with ⟨S₁, _, hS₁min⟩
  have hne_V : (V.erase a).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haV]; omega)
  rcases hne_V with ⟨b₀, hb₀⟩
  rcases Finset.mem_erase.mp hb₀ with ⟨hb₀ne, hb₀V⟩
  have hS₁hit := (fits_indicator_iff V a haV S₁).mp hS₁min.1
  rcases hS₁hit b₀ hb₀V hb₀ne with ⟨i₀, hi₀S₁, _⟩
  have herase : OMA.S_arxiv_2208_02726.Fits V T (Finset.univ.erase i₀) := by
    rw [fits_indicator_iff V a haV]
    intro b hbV hba
    let D : Finset (Fin n) := Finset.univ.filter (fun i => a i ≠ b i)
    have hD2 : 2 ≤ D.card := haDiag b hbV hba
    have hDe : 1 ≤ (D.erase i₀).card := by
      have hpred := Finset.pred_card_le_card_erase (s := D) (a := i₀)
      omega
    have hDne : (D.erase i₀).Nonempty := Finset.card_pos.mp (by omega)
    rcases hDne with ⟨j, hj⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hj
    exact ⟨j, Finset.mem_erase.mpr ⟨hj.1, Finset.mem_univ j⟩, hj.2.2⟩
  rcases exists_minset_subset V T (Finset.univ.erase i₀) herase with ⟨S₂, hS₂sub, hS₂min⟩
  have hne : S₁ ≠ S₂ := by
    intro heq
    have hi₀S₂ : i₀ ∈ S₂ := heq ▸ hi₀S₁
    exact (Finset.mem_erase.mp (hS₂sub hi₀S₂)).1 rfl
  exact ⟨T, S₁, S₂, hne, hS₁min, hS₂min⟩
