import OMAStatements.S_mo_160530

namespace OMA.P_mo_160530

open OMA.S_mo_160530

private lemma xor_mul0 : ∀ a b c : Bool, sgn (xor (xor a b) c) * sgn a = sgn b * sgn c := by decide
private lemma xor_mul1 : ∀ a b c : Bool, sgn (xor (xor a b) c) * sgn b = sgn a * sgn c := by decide
private lemma xor_mul2 : ∀ a b c : Bool, sgn (xor (xor a b) c) * sgn c = sgn a * sgn b := by decide

private def dot4 (a b c d e f g k : Bool) : ℤ :=
  sgn a * sgn e + sgn b * sgn f + sgn c * sgn g + sgn d * sgn k

private lemma dot_eq_dot4 (u v : Fin 4 → Bool) :
    dot u v = dot4 (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3) := by
  simp [dot, dot4, Fin.sum_univ_four]

private lemma ext4 : ∀ a b c d e f g k : Bool,
    dot4 a b c d e f g k = 0 →
    ∃ x y z w : Bool, dot4 x y z w a b c d = 0 ∧ dot4 x y z w e f g k = 0 := by
  decide

private lemma extend_two (u v : Fin 4 → Bool) (h : dot u v = 0) :
    ∃ r : Fin 4 → Bool, dot r u = 0 ∧ dot r v = 0 := by
  rw [dot_eq_dot4] at h
  obtain ⟨x, y, z, w, hx, hy⟩ := ext4 (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3) h
  refine ⟨![x, y, z, w], ?_, ?_⟩
  · rwa [dot_eq_dot4]
  · rwa [dot_eq_dot4]

private def M4 : Fin 4 → Fin 4 → Bool :=
  ![![true, true, true, true],
    ![true, true, false, false],
    ![true, false, true, false],
    ![true, false, false, true]]

private lemma M4_ortho : Ortho M4 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals (simp [dot, M4, Fin.sum_univ_four, sgn])

private lemma sum_M4_ne_zero : ∀ a b c d : Bool,
    dot4 a b c d true true true true +
    dot4 a b c d true true false false +
    dot4 a b c d true false true false +
    dot4 a b c d true false false true ≠ 0 := by
  decide

private lemma proof : IsLeast {m : ℕ | ∃ M : Fin m → Fin 4 → Bool, Ortho M ∧
    ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0} 4 := by
  constructor
  · refine ⟨M4, M4_ortho, ?_⟩
    rintro ⟨r, hr⟩
    have hsum : dot r (M4 0) + dot r (M4 1) + dot r (M4 2) + dot r (M4 3) = 0 := by
      rw [hr 0, hr 1, hr 2, hr 3]; norm_num
    simp only [dot_eq_dot4, M4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
    exact sum_M4_ne_zero (r 0) (r 1) (r 2) (r 3) hsum
  · intro m hm
    by_contra hlt
    push Not at hlt
    obtain ⟨M, hO, hno⟩ := hm
    apply hno
    interval_cases m
    · exact ⟨fun _ => true, fun i => Fin.elim0 i⟩
    · refine ⟨fun i => if i = 0 ∨ i = 1 then M 0 i else !(M 0 i), fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [dot_eq_dot4]
      have h1 : ∀ a b c d : Bool, dot4 a b (!c) (!d) a b c d = 0 := by decide
      simpa using h1 (M 0 0) (M 0 1) (M 0 2) (M 0 3)
    · obtain ⟨r, hr0, hr1⟩ := extend_two (M 0) (M 1) (hO 0 1 (by decide))
      refine ⟨r, fun i => ?_⟩
      fin_cases i
      · exact hr0
      · exact hr1
    · refine ⟨fun i => xor (xor (M 0 i) (M 1 i)) (M 2 i), fun i => ?_⟩
      fin_cases i
      · have h12 := hO 1 2 (by decide)
        simp only [dot] at h12 ⊢
        rw [← h12]; exact Finset.sum_congr rfl fun k _ => xor_mul0 (M 0 k) (M 1 k) (M 2 k)
      · have h02 := hO 0 2 (by decide)
        simp only [dot] at h02 ⊢
        rw [← h02]; exact Finset.sum_congr rfl fun k _ => xor_mul1 (M 0 k) (M 1 k) (M 2 k)
      · have h01 := hO 0 1 (by decide)
        simp only [dot] at h01 ⊢
        rw [← h01]; exact Finset.sum_congr rfl fun k _ => xor_mul2 (M 0 k) (M 1 k) (M 2 k)

end OMA.P_mo_160530

theorem OMA.solution : type_of% @OMA.S_mo_160530.main :=
  OMA.P_mo_160530.proof
