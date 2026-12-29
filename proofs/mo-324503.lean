import OMAStatements.S_mo_324503

namespace OMA.P_mo_324503

open OMA.S_mo_324503

private lemma proof : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → SPP n = TSPP n * TSSCPP2 n := by
  intro n h1 h2
  interval_cases n
  all_goals
    simp only [SPP, TSPP, TSSCPP2]
    norm_num [Finset.prod_Icc_succ_top]

end OMA.P_mo_324503

theorem OMA.solution : type_of% @OMA.S_mo_324503.main :=
  OMA.P_mo_324503.proof
