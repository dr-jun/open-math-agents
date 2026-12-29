import OMAStatements.S_mo_315969

namespace OMA.P_mo_315969

open OMA.S_mo_315969

private lemma check_rat (a b c k : ℕ) (hd1 : b + c ≠ 0) (hd2 : a + c ≠ 0) (hd3 : a + b ≠ 0)
    (h : a * (a + c) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (a + c) =
      k * (b + c) * (a + c) * (a + b)) : f a b c = k := by
  unfold f
  have h1 : (b : ℚ) + c ≠ 0 := by exact_mod_cast hd1
  have h2 : (a : ℚ) + c ≠ 0 := by exact_mod_cast hd2
  have h3 : (a : ℚ) + b ≠ 0 := by exact_mod_cast hd3
  field_simp [h1, h2, h3]
  have hq : ((a * (a + c) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (a + c) : ℕ) : ℚ) =
      ((k * (b + c) * (a + c) * (a + b) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hq
  linarith [hq]

private lemma proof :
    f 154476802108746166441951315019919837485664325669565431700026634898253202035277999
      4373612677928697257861252602371390152816537558161613618621437993378423467772036
      36875131794129999827197811565225474825492979968971970996283137471637224634055579 = 4 ∧
    f 6383088000457968550863626020707964592827 86901761472912010754925122912564100123
      2743260400516683056616306684496286550899825 = 424 :=
  ⟨check_rat _ _ _ 4 (by decide) (by decide) (by decide) (by decide),
   check_rat _ _ _ 424 (by decide) (by decide) (by decide) (by decide)⟩

end OMA.P_mo_315969

theorem OMA.solution : type_of% @OMA.S_mo_315969.main :=
  OMA.P_mo_315969.proof
