import OMAStatements.S_mo_229999

namespace OMA.P_mo_229999

private lemma proof {S : Type*} [DecidableEq S] (I R : Finset (Finset S)) (A B : Finset S)
    (hR : R ⊆ I) (hA : A ∈ R) (hB : B ∈ I) (hB' : B ∉ R) (hAB : A ⊆ B) :
    ∃ R' : Finset (Finset S), R' ⊆ I ∧ R'.card = R.card ∧
      A ∉ R' ∧ B ∈ R' ∧ R.biUnion id ⊆ R'.biUnion id := by
  let R' := insert B (R.erase A)
  have hABne : A ≠ B := fun h => hB' (h ▸ hA)
  have hBn : B ∉ R.erase A := fun h => hB' (Finset.mem_of_mem_erase h)
  refine ⟨R', ?_, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hX')
  · rw [Finset.card_insert_of_notMem hBn, Finset.card_erase_of_mem hA]
    have hpos : 0 < R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · intro hAm
    rcases Finset.mem_insert.mp hAm with h | h
    · exact hABne h
    · exact (Finset.notMem_erase A R) h
  · intro x hx
    obtain ⟨X, hXR, hxX⟩ := Finset.mem_biUnion.mp hx
    by_cases hXA : X = A
    · exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_insert_self _ _, hAB (hXA ▸ hxX)⟩
    · exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXA, hXR⟩), hxX⟩

end OMA.P_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main :=
  @OMA.P_mo_229999.proof
