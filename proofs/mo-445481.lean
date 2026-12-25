import OMAStatements.S_mo_445481

theorem OMA.solution : type_of% @OMA.S_mo_445481.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n Z _ _
    classical
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun i a => if a = x i then 1 else 0, ?_, ?_, ?_⟩
      · intro i a; by_cases h : a = x i <;> simp [h]
      · exact ⟨0, x 0, by simp⟩
      · intro i e
        have hL :
            (∑ a ∈ Finset.univ.filter (fun a => Z.f i a = e),
              if a = x i.castSucc then (1 : ℚ) else 0) =
            if Z.f i (x i.castSucc) = e then 1 else 0 := by
          simp [Finset.sum_ite_eq']
        have hR :
            (∑ b ∈ Finset.univ.filter (fun b => Z.g i b = e),
              if b = x i.succ then (1 : ℚ) else 0) =
            if Z.g i (x i.succ) = e then 1 else 0 := by
          simp [Finset.sum_ite_eq']
        rw [hL, hR, hx i]
    · rintro ⟨w, hnn, ⟨i0, a0, hne⟩, hsec⟩
      have hpos : ∀ i : Fin (n + 1), ∃ a : Z.V i, 0 < w i a := by
        have hstep_fwd : ∀ (i : Fin n), (∃ a, 0 < w i.castSucc a) → ∃ b, 0 < w i.succ b := by
          rintro i ⟨a, ha⟩
          let e := Z.f i a
          have hL : 0 < ∑ x ∈ Finset.univ.filter (fun x => Z.f i x = e), w i.castSucc x :=
            lt_of_lt_of_le ha (Finset.single_le_sum (fun x _ => hnn i.castSucc x)
              (by simp [e]))
          rw [hsec i e] at hL
          by_contra hall
          push Not at hall
          have h0 : ∑ b ∈ Finset.univ.filter (fun b => Z.g i b = e), w i.succ b ≤ 0 :=
            Finset.sum_nonpos (fun b _ => hall b)
          exact not_lt_of_ge h0 hL
        have hstep_bwd : ∀ (i : Fin n), (∃ b, 0 < w i.succ b) → ∃ a, 0 < w i.castSucc a := by
          rintro i ⟨b, hb⟩
          let e := Z.g i b
          have hR : 0 < ∑ x ∈ Finset.univ.filter (fun x => Z.g i x = e), w i.succ x :=
            lt_of_lt_of_le hb (Finset.single_le_sum (fun x _ => hnn i.succ x)
              (by simp [e]))
          rw [← hsec i e] at hR
          by_contra hall
          push Not at hall
          have h0 : ∑ a ∈ Finset.univ.filter (fun a => Z.f i a = e), w i.castSucc a ≤ 0 :=
            Finset.sum_nonpos (fun a _ => hall a)
          exact not_lt_of_ge h0 hR
        have h0_pos : ∃ a : Z.V 0, 0 < w 0 a := by
          have hdown : ∀ k : ℕ, (hk : k < n + 1) → (∃ a, 0 < w ⟨k, hk⟩ a) → ∃ a, 0 < w 0 a := by
            intro k
            induction k with
            | zero => intro _ h; exact h
            | succ k ih =>
              intro hk h
              exact ih (by omega) (hstep_bwd ⟨k, by omega⟩ h)
          exact hdown i0.val i0.isLt ⟨a0, lt_of_le_of_ne (hnn i0 a0) hne.symm⟩
        intro i
        have hup : ∀ k : ℕ, (hk : k < n + 1) → ∃ a, 0 < w ⟨k, hk⟩ a := by
          intro k
          induction k with
          | zero => intro _; exact h0_pos
          | succ k ih =>
            intro hk
            exact hstep_fwd ⟨k, by omega⟩ (ih (by omega))
        exact hup i.val i.isLt
      have hbuild : ∀ (k : ℕ) (hk : k < n + 1),
          ∃ x : (j : Fin (k + 1)) → Z.V ⟨j.val, by omega⟩,
            0 < w ⟨k, hk⟩ (x (Fin.last k)) ∧
            ∀ (j : Fin k),
              Z.f ⟨j.val, by omega⟩ (x j.castSucc) = Z.g ⟨j.val, by omega⟩ (x j.succ) := by
        intro k
        induction k with
        | zero =>
          intro hk
          obtain ⟨a, ha⟩ := hpos ⟨0, hk⟩
          refine ⟨fun j => ?_, ?_, fun j => Fin.elim0 j⟩
          · have hj0 : (⟨j.val, by omega⟩ : Fin (n + 1)) = ⟨0, hk⟩ :=
              Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt))
            exact hj0 ▸ a
          · simpa using ha
        | succ k ih =>
          intro hk
          obtain ⟨x, hxk, hcompat⟩ := ih (by omega)
          let i : Fin n := ⟨k, by omega⟩
          let e : Z.E i := Z.f i (x (Fin.last k))
          have hL : 0 < ∑ a ∈ Finset.univ.filter (fun a => Z.f i a = e), w i.castSucc a :=
            lt_of_lt_of_le hxk (Finset.single_le_sum (fun a _ => hnn i.castSucc a)
              (by simp [e, i]))
          rw [hsec i e] at hL
          have hnex : ∃ b : Z.V i.succ, Z.g i b = e ∧ 0 < w i.succ b := by
            by_contra hall
            push Not at hall
            have h0 : ∑ b ∈ Finset.univ.filter (fun b => Z.g i b = e), w i.succ b ≤ 0 :=
              Finset.sum_nonpos fun b hb => hall b (Finset.mem_filter.mp hb).2
            exact not_lt_of_ge h0 hL
          obtain ⟨b, hb_eq, hb_pos⟩ := hnex
          let x' : (j : Fin (k + 2)) → Z.V ⟨j.val, by omega⟩ := fun j =>
            if h : j.val < k + 1 then x ⟨j.val, h⟩
            else (Fin.ext (by change j.val = k + 1; omega) : (⟨j.val, by omega⟩ : Fin (n + 1)) = i.succ) ▸ b
          refine ⟨x', ?_, ?_⟩
          · have hlast : x' (Fin.last (k + 1)) = b := by
              dsimp only [x']
              rw [dif_neg (by simp)]
            change 0 < w ⟨k + 1, hk⟩ (x' (Fin.last (k + 1)))
            rw [hlast]
            exact hb_pos
          · intro j
            induction j using Fin.lastCases with
            | last =>
              have h1 : x' (Fin.last k).castSucc = x (Fin.last k) := by
                dsimp only [x']; rw [dif_pos (by simp)]; congr 1
              have h2 : x' (Fin.last (k + 1)) = b := by
                dsimp only [x']; rw [dif_neg (by simp)]
              change Z.f i (x' (Fin.last k).castSucc) = Z.g i (x' (Fin.last (k + 1)))
              rw [h1, h2]
              exact hb_eq.symm
            | cast j' =>
              have h1 : x' j'.castSucc.castSucc = x j'.castSucc := by
                dsimp only [x']; rw [dif_pos (by simp)]; congr 1
              have h2 : x' j'.castSucc.succ = x j'.succ := by
                dsimp only [x']; rw [dif_pos (by simp)]; congr 1
              exact (congrArg (Z.f ⟨j'.val, by omega⟩) h1).trans ((hcompat j').trans (congrArg (Z.g ⟨j'.val, by omega⟩) h2.symm))
      obtain ⟨x, _, hcompat⟩ := hbuild n (Nat.lt_succ_self n)
      exact ⟨fun i => x i, fun i => hcompat i⟩
  · rintro ⟨x, hx⟩
    exact (show ∀ b : Bool, (false && b) = true → False by decide) (x 0) (hx 0)
  · intro R _ _
    let w : Fin 2 → Bool → R := fun i b =>
      match i, b with
      | 0, false => 1
      | 0, true => -1
      | 1, _ => 0
    refine ⟨w, ⟨0, false, by simp [w]⟩, ?_⟩
    intro e
    cases e <;> simp [w]
