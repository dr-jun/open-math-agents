import OMAStatements.S_mo_501721

theorem OMA.solution : type_of% @OMA.S_mo_501721.main := by
  open Topology OMA.S_mo_501721 in
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℂ => s ^ 2 - 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).sub_const 1
      have h2 : HasDerivAt (fun s : ℂ => s * (s ^ 2 - 1)) (3 * t ^ 2 - 1) t := by
        have hm := (hasDerivAt_id t).mul h1
        change HasDerivAt (fun s : ℂ => s * (s ^ 2 - 1)) (1 * (t ^ 2 - 1) + t * (2 * t)) t at hm
        rw [show (1 : ℂ) * (t ^ 2 - 1) + t * (2 * t) = 3 * t ^ 2 - 1 by ring] at hm
        exact hm
      exact h1.prodMk h2
    · intro h
      have h1 : 2 * t = 0 := congrArg Prod.fst h
      have h2 : 3 * t ^ 2 - 1 = 0 := congrArg Prod.snd h
      have ht : t = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
      rw [ht] at h2; norm_num at h2
  · ext ⟨x, y⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, F, Prod.mk.injEq]
    constructor
    · rintro ⟨t, rfl, rfl⟩; ring
    · intro heq
      by_cases hx : x = 0
      · subst hx
        have hy : y = 0 := by simpa using heq
        exact ⟨1, by norm_num, by simp [hy]⟩
      · have hsq : (y / x) ^ 2 - 1 = x := by
          field_simp [hx]; linear_combination heq
        refine ⟨y / x, hsq, ?_⟩
        rw [hsq]
        field_simp [hx]
  · intro s t
    simp only [F, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hst : (s - t) * (s + t) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hst with he | hneg
      · left; exact sub_eq_zero.mp he
      · have ht : t = -s := eq_neg_of_add_eq_zero_right hneg
        rw [ht] at h2
        have hs : s * (s ^ 2 - 1) = 0 := by linear_combination h2 / 2
        rcases mul_eq_zero.mp hs with rfl | hs2
        · left; rw [ht, neg_zero]
        · right
          have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hs2
          rcases mul_eq_zero.mp hfac with hs1 | hsm1
          · left; exact ⟨sub_eq_zero.mp hs1, by rw [ht, sub_eq_zero.mp hs1]⟩
          · right; exact ⟨eq_neg_of_add_eq_zero_left hsm1, by rw [ht, eq_neg_of_add_eq_zero_left hsm1]; norm_num⟩
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hc0 : c 0 = 0 := by
      have : 8 * c 0 = 0 := by linear_combination 2 * h1 + 2 * h2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hc1 : c 1 = 0 := by
      have : 8 * c 1 = 0 := by linear_combination -2 * h1 + 2 * h2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    intro i; fin_cases i <;> assumption
  · intro X Z _ _ G hG p hp U hU
    let V : Set X := interior U
    have hV_open : IsOpen V := isOpen_interior
    have hpV : p ∈ V := mem_interior_iff_mem_nhds.mpr hU
    have hcl : IsClosed (G '' Vᶜ) := hG Vᶜ hV_open.isClosed_compl
    refine ⟨(G '' Vᶜ)ᶜ, hcl.isOpen_compl.mem_nhds ?_, ?_⟩
    · rintro ⟨q, hq, hqp⟩
      exact hq ((hp q hqp) ▸ hpV)
    · rintro z ⟨hz, q, rfl⟩
      have hqV : q ∈ V := by
        by_contra hnot
        exact hz ⟨q, hnot, rfl⟩
      exact ⟨q, interior_subset hqV, rfl⟩
