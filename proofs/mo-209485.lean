import OMAStatements.S_mo_209485
import Mathlib.Init

-- Problem: mo-209485 (Projective bundle formula)
-- Credit: @dr-jun

open OMA.S_mo_209485

theorem OMA.solution : type_of% @OMA.S_mo_209485.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h p q
    simp [projBundleHodge]
  · intro h
    simp [projBundleHodge, List.range_succ]
  · intro h
    simp [projBundleHodge, List.range_succ]
  · intro h r
    simp [projBundleHodge]
