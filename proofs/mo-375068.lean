import OMAStatements.S_mo_375068

namespace OMA.P_mo_375068

open OMA.S_mo_375068

private lemma proof : ∀ (C : ∀ α : Type, TopologicalSpace α → Prop) (X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'], IsStable C X → IsStable C X' →
    Nonempty (X ≃ₜ X') := by
  intro C X X' _ _ ⟨hXC, hXabs⟩ ⟨hX'C, hX'abs⟩
  obtain ⟨e1⟩ := hXabs X' _ hX'C
  obtain ⟨e2⟩ := hX'abs X _ hXC
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X').trans e2)⟩

end OMA.P_mo_375068

theorem OMA.solution : type_of% @OMA.S_mo_375068.main :=
  OMA.P_mo_375068.proof
