import OMAStatements.S_mo_210144

namespace OMA.P_mo_210144

private lemma proof : {q : ℕ | q.Prime ∧ ∃ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ∧ q = 1 + d} =
    ({2, 3, 5, 7, 13} : Finset ℕ) := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide
  rw [hlcm]
  ext q
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    have hle : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d
    all_goals first | (norm_num; done) | (exfalso; norm_num at hd; done) | (exfalso; norm_num at hq; done) | (norm_num at hd; exact absurd hd (by decide)) | (norm_num at hq)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, 1, by norm_num, rfl⟩
    · exact ⟨by norm_num, 2, by norm_num, rfl⟩
    · exact ⟨by norm_num, 4, by norm_num, rfl⟩
    · exact ⟨by norm_num, 6, by norm_num, rfl⟩
    · exact ⟨by norm_num, 12, by norm_num, rfl⟩

end OMA.P_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main :=
  OMA.P_mo_210144.proof
