import OMAStatements.S_mo_220332

theorem OMA.solution : type_of% @OMA.S_mo_220332.main := by
  have hcancel : ∀ (A : OMA.S_mo_220332.FormSpace) (a b : A.Form),
      A.add (A.add a (A.neg b)) b = a := by
    intro A a b
    rw [A.add_assoc, A.add_comm (A.neg b) b, A.add_neg, A.add_zero]
  refine ⟨?_, ?_, ?_, hcancel⟩
  · intro A M; exact M.diff_eq
  · intro A M
    have h := congrArg (fun t => A.add t M.omegaWP) M.diff_eq
    rw [hcancel A M.omegaWPD M.omegaWP] at h
    exact h
  · intro A M h; exact M.empty_divisor_zero h
