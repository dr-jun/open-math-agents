import OMAStatements.S_mo_446144

namespace OMA.P_mo_446144

private lemma proof (R : Type*) [Ring R] (f g : R → ℝ)
    (hf : OMA.S_mo_446144.IsRingNorm f) (hg : OMA.S_mo_446144.IsRingNorm g) :
    OMA.S_mo_446144.IsRingNorm (fun x => f x + g x) := by
  refine ⟨fun x => add_nonneg (hf.1 x) (hg.1 x), fun x => ?_,
    fun x y => by linarith [hf.2.2.1 x y, hg.2.2.1 x y],
    fun x y => by nlinarith [hf.1 x, hf.1 y, hg.1 x, hg.1 y, hf.2.2.2 x y, hg.2.2.2 x y]⟩
  constructor
  · intro h
    have hfx : f x = 0 := by linarith [hf.1 x, hg.1 x]
    exact (hf.2.1 x).mp hfx
  · rintro rfl
    dsimp; rw [(hf.2.1 0).mpr rfl, (hg.2.1 0).mpr rfl, add_zero]

end OMA.P_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main :=
  fun R _ f g hf hg => OMA.P_mo_446144.proof R f g hf hg
