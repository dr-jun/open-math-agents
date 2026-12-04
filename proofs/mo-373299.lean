import OMAStatements.S_mo_373299

open OMA.S_mo_373299

private def pm1 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

private def pm2 : Fin 6 → Fin 6
  | 0 => 2
  | 2 => 0
  | 1 => 4
  | 4 => 1
  | 3 => 5
  | 5 => 3

private def pm3 : Fin 6 → Fin 6
  | 0 => 3
  | 3 => 0
  | 1 => 5
  | 5 => 1
  | 2 => 4
  | 4 => 2

theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  constructor
  · intro m1 m2 m3 h1 h2 h3 h12 h13 h23
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx3
    set S1 := step m1 {0}
    set S2 := step m2 S1
    have h0_S1 : (0 : Fin 6) ∈ S1 := by
      simp [S1, step]
    have ha_S1 : m1 0 ∈ S1 := by
      simp [S1, step, (h1 0).1]
    have h0_S2 : (0 : Fin 6) ∈ S2 := by
      simp [S2, step, h0_S1]
    have ha_S2 : m1 0 ∈ S2 := by
      simp [S2, step, ha_S1]
    have hb_S2 : m2 0 ∈ S2 := by
      simp [S2, step, (h2 0).1, h0_S1]
    have hc_S2 : m2 (m1 0) ∈ S2 := by
      simp [S2, step, (h2 (m1 0)).1, ha_S1]
    have hx_not_S2 : x ∉ S2 := fun h => hx3 (by simp [step, h])
    have hm3x_not_S2 : m3 x ∉ S2 := fun h => hx3 (by simp [step, h])
    set a := m1 0
    set b := m2 0
    set c := m2 a
    have ha0 : a ≠ 0 := (h1 0).2
    have hb0 : b ≠ 0 := (h2 0).2
    have hba : b ≠ a := (h12 0).symm
    have hca : c ≠ a := (h2 a).2
    have hc0 : c ≠ 0 := fun hc => hba (by
      have h' : m2 c = m2 0 := congrArg m2 hc
      simpa [b, c, (h2 a).1] using h'.symm)
    have hcb : c ≠ b := fun hc => ha0 (by
      have h' : m2 c = m2 b := congrArg m2 hc
      rwa [(h2 a).1, (h2 0).1] at h')
    have hx0 : x ≠ 0 := fun h => hx_not_S2 (h ▸ h0_S2)
    have hxa : x ≠ a := fun h => hx_not_S2 (h ▸ ha_S2)
    have hxb : x ≠ b := fun h => hx_not_S2 (h ▸ hb_S2)
    have hxc : x ≠ c := fun h => hx_not_S2 (h ▸ hc_S2)
    have hm3x0 : m3 x ≠ 0 := fun h => hm3x_not_S2 (h ▸ h0_S2)
    have hm3xa : m3 x ≠ a := fun h => hm3x_not_S2 (h ▸ ha_S2)
    have hm3xb : m3 x ≠ b := fun h => hm3x_not_S2 (h ▸ hb_S2)
    have hm3xc : m3 x ≠ c := fun h => hm3x_not_S2 (h ▸ hc_S2)
    have hm2x0 : m2 x ≠ 0 := fun h => hxb (by
      have h' : m2 (m2 x) = m2 0 := congrArg m2 h
      simpa [b, (h2 x).1] using h')
    have hm2xa : m2 x ≠ a := fun h => hxc (by
      have h' : m2 (m2 x) = m2 a := congrArg m2 h
      simpa [c, (h2 x).1] using h')
    have hm2xb : m2 x ≠ b := fun h => hx0 (by
      have h' : m2 (m2 x) = m2 b := congrArg m2 h
      rwa [(h2 x).1, (h2 0).1] at h')
    have hm2xc : m2 x ≠ c := fun h => hxa (by
      have h' : m2 (m2 x) = m2 c := congrArg m2 h
      rwa [(h2 x).1, (h2 a).1] at h')
    have hm2xx : m2 x ≠ x := (h2 x).2
    have hm3xx : m3 x ≠ x := (h3 x).2
    have hm23x : m2 x ≠ m3 x := h23 x
    let T : Finset (Fin 6) := {0, a, b, c, x, m2 x, m3 x}
    have hcard : T.card = 7 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hm23x]
      · simp [hm2xx.symm, hm3xx.symm]
      · simp [hxc.symm, hm2xc.symm, hm3xc.symm]
      · simp [hcb.symm, hxb.symm, hm2xb.symm, hm3xb.symm]
      · simp [hba.symm, hca.symm, hxa.symm, hm2xa.symm, hm3xa.symm]
      · simp [ha0.symm, hb0.symm, hc0.symm, hx0.symm, hm2x0.symm, hm3x0.symm]
    have hle : T.card ≤ 6 := by
      simpa using Finset.card_le_univ T
    omega
  · refine ⟨pm1, pm2, pm3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; fin_cases v <;> decide
    · intro v; fin_cases v <;> decide
    · intro v; fin_cases v <;> decide
    · intro v; fin_cases v <;> decide
    · intro v; fin_cases v <;> decide
    · intro v; fin_cases v <;> decide
    · decide
    · decide
