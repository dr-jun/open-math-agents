import OMAStatements.S_wp_hilbert_s_12th_problem

namespace OMA.P_wp_hilbert_s_12th_problem

private lemma proof (L : Type) [Field L] [Algebra ℚ L] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ L] : IsAbelianGalois ℚ L :=
  IsCyclotomicExtension.isAbelianGalois {n} ℚ L

end OMA.P_wp_hilbert_s_12th_problem

theorem OMA.solution : type_of% @OMA.S_wp_hilbert_s_12th_problem.main :=
  fun L _ _ n _ _ => OMA.P_wp_hilbert_s_12th_problem.proof L n
