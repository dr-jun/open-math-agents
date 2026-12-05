import Mathlib
namespace EnolaseLine
open Set

/-- If a continuous restriction of the energy is lower inside the sampled
interval than at either end, some interior point minimizes that restriction. -/
theorem interior_minimum {a b m : ℝ} {E : ℝ → ℝ}
    (hm : m ∈ Ioo a b) (hc : ContinuousOn E (Icc a b))
    (ha : E m < E a) (hb : E m < E b) :
    ∃ t ∈ Ioo a b, ∀ s ∈ Icc a b, E t ≤ E s := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a b).Nonempty from ⟨m,hm.1.le,hm.2.le⟩) hc
  have hle := hmin (show m ∈ Icc a b from ⟨hm.1.le,hm.2.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,fun s hs => hmin hs⟩
  · intro e
    rw [← e] at hle
    exact (not_lt_of_ge hle) ha
  · intro e
    rw [e] at hle
    exact (not_lt_of_ge hle) hb
end EnolaseLine
#print axioms EnolaseLine.interior_minimum
