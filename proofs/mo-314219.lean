import OMAStatements.S_mo_314219

namespace OMA.P_mo_314219

open OMA.S_mo_314219

private lemma el0 : eulList 0 = [1] := rfl
private lemma el1 : eulList 1 = [1, -1] := by
  simp [eulList, Finset.sum_range_succ]
private lemma el2 : eulList 2 = [1, -1, 5] := by
  rw [eulList, el1]; simp [Finset.sum_range_succ]; norm_num [Nat.choose]
private lemma el3 : eulList 3 = [1, -1, 5, -61] := by
  rw [eulList, el2]; simp [Finset.sum_range_succ]; norm_num [Nat.choose]
private lemma el4 : eulList 4 = [1, -1, 5, -61, 1385] := by
  rw [eulList, el3]; simp [Finset.sum_range_succ]; norm_num [Nat.choose]
private lemma el5 : eulList 5 = [1, -1, 5, -61, 1385, -50521] := by
  rw [eulList, el4]; simp [Finset.sum_range_succ]; norm_num [Nat.choose]
private lemma el6 : eulList 6 = [1, -1, 5, -61, 1385, -50521, 2702765] := by
  rw [eulList, el5]; simp [Finset.sum_range_succ]; norm_num [Nat.choose]

private lemma e0 : euler2 0 = 1 := rfl
private lemma e1 : euler2 1 = -1 := by rw [euler2, el1]; rfl
private lemma e2 : euler2 2 = 5 := by rw [euler2, el2]; rfl
private lemma e3 : euler2 3 = -61 := by rw [euler2, el3]; rfl
private lemma e4 : euler2 4 = 1385 := by rw [euler2, el4]; rfl
private lemma e5 : euler2 5 = -50521 := by rw [euler2, el5]; rfl
private lemma e6 : euler2 6 = 2702765 := by rw [euler2, el6]; rfl

private lemma proof : ∀ m ∈ Finset.Icc 2 4, ∀ n ∈ Finset.range 8, Ident m n := by
  intro m hm n hn
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  have hn' := Finset.mem_range.mp hn
  interval_cases m <;> interval_cases n <;>
  · simp only [Ident, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      e0, e1, e2, e3, e4, e5, e6]
    have hI2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    have hI4 : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
    have hI8 : Finset.Icc (1 : ℕ) 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    norm_num [hI2, hI4, hI8, Finset.sum_insert, Finset.sum_singleton, Nat.choose]

end OMA.P_mo_314219

theorem OMA.solution : type_of% @OMA.S_mo_314219.main :=
  OMA.P_mo_314219.proof
