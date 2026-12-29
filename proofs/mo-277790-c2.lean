import OMAStatements.S_mo_277790_c2

namespace OMA.P_mo_277790_c2

lemma sub_iff_drop_take {A : Type*} {m : ℕ} {w s : List A} (hw : w.length = m) :
    w <:+: s ↔ ∃ i : ℕ, i + m ≤ s.length ∧ (s.drop i).take m = w := by
  constructor
  · rintro ⟨l₁, l₂, rfl⟩
    refine ⟨l₁.length, ?_, ?_⟩
    · simp [hw]
    · rw [List.append_assoc, List.drop_left, List.take_left' hw]
  · rintro ⟨i, hi, h⟩
    refine ⟨s.take i, s.drop (i + m), ?_⟩
    calc
      s.take i ++ w ++ s.drop (i + m)
          = s.take i ++ (s.drop i).take m ++ s.drop (i + m) := by rw [h]
      _ = s.take i ++ ((s.drop i).take m ++ (s.drop i).drop m) := by
          rw [List.append_assoc, List.drop_drop, Nat.add_comm]
      _ = s.take i ++ s.drop i := by rw [List.take_append_drop]
      _ = s := List.take_append_drop i s

lemma upper_bound {A : Type*} [Fintype A] [Nonempty A] {m : ℕ} {s : List A}
    (hs : OMA.S_mo_277790_c2.UniqueSubstrings m s) :
    s.length ≤ Fintype.card A ^ m + m - 1 := by
  let f : Fin (s.length + 1 - m) → (Fin m → A) :=
    fun i j => s[i.val + j.val]'(by omega)
  have hf : Function.Injective f := by
    intro i j hij
    have hsub : (s.drop i.val).take m = (s.drop j.val).take m := by
      apply List.ext_getElem
      · simp
        omega
      · intro k hk1 hk2
        have hkm : k < m := by simp at hk1; exact hk1.1
        have h := congrFun hij ⟨k, hkm⟩
        simpa [f] using h
    exact Fin.ext (hs i.val j.val (by omega) (by omega) hsub)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_fun] at hcard
  have hpow : 1 ≤ Fintype.card A ^ m := Nat.one_le_pow m _ Fintype.card_pos
  omega

lemma infix_cons_iff {A : Type*} {m : ℕ} {c : A} {w s : List A}
    (hw : w.length = m) (hs : m ≤ (c :: s).length) :
    w <:+: c :: s ↔ w = (c :: s).take m ∨ w <:+: s := by
  rw [sub_iff_drop_take hw, sub_iff_drop_take hw]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => exact Or.inl (by simpa using h.symm)
    | succ i' =>
      exact Or.inr ⟨i', by simp at hi; omega, by simpa using h⟩
  · rintro (rfl | ⟨i, hi, h⟩)
    · exact ⟨0, by simpa using hs, by simp⟩
    · exact ⟨i + 1, by simp; omega, by simpa using h⟩

lemma cons_take_eq {A : Type*} {m : ℕ} (hm : 1 ≤ m) (a : A) (s : List A) :
    (a :: s).take m = a :: s.take (m - 1) := by
  cases m with
  | zero => omega
  | succ m' => simp

lemma greedyStep_cases {n m : ℕ} (s : List (Fin n)) :
    (OMA.S_mo_277790_c2.greedyStep m s = s ∧ ∀ a : Fin n, (a :: s).take m <:+: s) ∨
    (∃ c : Fin n, OMA.S_mo_277790_c2.greedyStep m s = c :: s ∧
      ¬ (c :: s).take m <:+: s ∧ ∀ b : Fin n, c < b → (b :: s).take m <:+: s) := by
  unfold OMA.S_mo_277790_c2.greedyStep
  split
  · rename_i c hfind
    refine Or.inr ⟨c, rfl, ?_, ?_⟩
    · simpa using List.find?_some hfind
    · intro b hcb
      obtain ⟨_, as, bs, heq, has⟩ := List.find?_eq_some_iff_append.mp hfind
      have hb_mem : b ∈ (List.finRange n).reverse := by simp
      rw [heq] at hb_mem
      have hpw : (as ++ c :: bs).Pairwise (· > ·) := by
        rw [← heq, List.pairwise_reverse]
        exact List.pairwise_lt_finRange n
      simp only [List.mem_append, List.mem_cons] at hb_mem
      rcases hb_mem with hba | rfl | hbb
      · simpa using has b hba
      · exact absurd hcb (lt_irrefl _)
      · rw [List.pairwise_append] at hpw
        have hcb' : b < c := (List.pairwise_cons.mp hpw.2.1).1 b hbb
        exact absurd hcb' (not_lt_of_gt hcb)
  · rename_i hfind
    refine Or.inl ⟨rfl, ?_⟩
    intro a
    have h := List.find?_eq_none.mp hfind a (by simp)
    simpa using h

def iterGreedy (n m k : ℕ) [NeZero n] : List (Fin n) :=
  (OMA.S_mo_277790_c2.greedyStep m)^[k] (List.replicate (m - 1) 0)

lemma iterGreedy_inv (n m k : ℕ) [NeZero n] (hm : 1 ≤ m) :
    OMA.S_mo_277790_c2.UniqueSubstrings m (iterGreedy n m k) ∧
    m - 1 ≤ (iterGreedy n m k).length ∧
    (iterGreedy n m k).length ≤ k + m - 1 ∧
    List.replicate (m - 1) 0 <:+ iterGreedy n m k ∧
    (∀ u : List (Fin n), u.length = m - 1 → (0 :: u) <:+: iterGreedy n m k →
      ∀ b : Fin n, (b :: u) <:+: iterGreedy n m k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi _ _
      simp [iterGreedy] at hi
      omega
    · simp [iterGreedy]
    · simp [iterGreedy]
    · simp [iterGreedy]
    · intro u hu hsub
      have hle := hsub.length_le
      simp [iterGreedy, hu] at hle
  | succ k ih =>
    rcases ih with ⟨huniq, hlo, hhi, hsuf, hpref⟩
    set s := iterGreedy n m k with hs_def
    have hstep : iterGreedy n m (k + 1) = OMA.S_mo_277790_c2.greedyStep m s := by
      simp [iterGreedy, hs_def, Function.iterate_succ_apply']
    rw [hstep]
    rcases greedyStep_cases (m := m) s with ⟨heq_s, _⟩ | ⟨c, heq_c, hnot, hprev⟩
    · rw [heq_s]
      exact ⟨huniq, hlo, by omega, hsuf, hpref⟩
    · rw [heq_c]
      have hmlen : m ≤ (c :: s).length := by simp; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hi hj heq
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            exfalso
            apply hnot
            rw [sub_iff_drop_take (m := m) (by simp; omega)]
            exact ⟨j', by simp at hj; omega, by simpa using heq.symm⟩
        | succ i' =>
          cases j with
          | zero =>
            exfalso
            apply hnot
            rw [sub_iff_drop_take (m := m) (by simp; omega)]
            exact ⟨i', by simp at hi; omega, by simpa using heq⟩
          | succ j' =>
            congr 1
            exact huniq i' j' (by simp at hi; omega) (by simp at hj; omega) (by simpa using heq)
      · simp; omega
      · simp; omega
      · exact hsuf.trans (List.suffix_cons c s)
      · intro u hu hsub b
        have hlen0 : (0 :: u).length = m := by simp [hu]; omega
        rw [infix_cons_iff hlen0 hmlen] at hsub
        rcases hsub with heq0 | h0s
        · rw [cons_take_eq hm c s] at heq0
          injection heq0 with hc hu_eq
          subst hc
          by_cases hb0 : b = 0
          · subst hb0
            rw [infix_cons_iff hlen0 hmlen]
            exact Or.inl (by rw [cons_take_eq hm 0 s, hu_eq])
          · have hlt : (0 : Fin n) < b := Fin.pos_iff_ne_zero.mpr hb0
            have hbin : (b :: s).take m <:+: s := hprev b hlt
            rw [cons_take_eq hm b s, ← hu_eq] at hbin
            exact List.infix_cons hbin
        · exact List.infix_cons (hpref u hu h0s b)

lemma stuck_all_substrings {n m : ℕ} [NeZero n] (hm : 1 ≤ m) {s : List (Fin n)}
    (huniq : OMA.S_mo_277790_c2.UniqueSubstrings m s)
    (hsuf : List.replicate (m - 1) 0 <:+ s)
    (hpref : ∀ u : List (Fin n), u.length = m - 1 → (0 :: u) <:+: s →
      ∀ b : Fin n, (b :: u) <:+: s)
    (hstuck : ∀ a : Fin n, (a :: s).take m <:+: s) :
    ∀ w : List (Fin n), w.length = m → w <:+: s := by
  have hlo : m - 1 ≤ s.length := by simpa using hsuf.length_le
  have hmL : m ≤ s.length := by
    have h0 := (hstuck 0).length_le
    simp only [List.length_take, List.length_cons] at h0
    omega
  set K := s.length + 1 - m with hK_def
  let outSet (u : List (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (fun a : Fin n => (a :: u) <:+: s)
  let inSet (u : List (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (fun b : Fin n => (u ++ [b]) <:+: s)
  let g (u : List (Fin n)) (j : ℕ) : ℕ :=
    if (s.drop j).take (m - 1) = u then 1 else 0
  have hout_eq : ∀ u : List (Fin n), u.length = m - 1 →
      (outSet u).card = ∑ i ∈ Finset.range K, g u (i + 1) := by
    intro u hu
    have hsum : ∑ i ∈ Finset.range K, g u (i + 1) =
        ((Finset.range K).filter (fun i => (s.drop (i + 1)).take (m - 1) = u)).card := by
      rw [Finset.card_filter]
    rw [hsum]
    have hmem_ex : ∀ a ∈ outSet u,
        ∃ i : ℕ, i + m ≤ s.length ∧ (s.drop i).take m = a :: u := by
      intro a ha
      have hsub : (a :: u) <:+: s := (Finset.mem_filter.mp ha).2
      exact (sub_iff_drop_take (m := m) (by simp [hu]; omega)).mp hsub
    apply Finset.card_bij (fun a ha => Classical.choose (hmem_ex a ha))
    · intro a ha
      have hspec := Classical.choose_spec (hmem_ex a ha)
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have htail := congrArg List.tail hspec.2
      rw [← List.drop_one, List.drop_take, List.drop_drop] at htail
      simpa using htail
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Classical.choose_spec (hmem_ex a₁ ha₁)).2
      have h2 := (Classical.choose_spec (hmem_ex a₂ ha₂)).2
      rw [heq] at h1
      exact (List.cons.inj (h1.symm.trans h2)).1
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      let a : Fin n := s[i]'(by omega)
      have htake : (s.drop i).take m = a :: u := by
        have hi1 : i < s.length := by omega
        rw [List.drop_eq_getElem_cons hi1, cons_take_eq hm]
        exact congrArg (a :: ·) hi.2
      have ha : a ∈ outSet u := by
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [sub_iff_drop_take (m := m) (by simp [hu]; omega)]
        exact ⟨i, by omega, htake⟩
      refine ⟨a, ha, ?_⟩
      have hspec := Classical.choose_spec (hmem_ex a ha)
      exact huniq _ i hspec.1 (by omega) (hspec.2.trans htake.symm)
  have hin_eq : ∀ u : List (Fin n), u.length = m - 1 →
      (inSet u).card = ∑ i ∈ Finset.range K, g u i := by
    intro u hu
    have hsum : ∑ i ∈ Finset.range K, g u i =
        ((Finset.range K).filter (fun i => (s.drop i).take (m - 1) = u)).card := by
      rw [Finset.card_filter]
    rw [hsum]
    have hmem_ex : ∀ b ∈ inSet u,
        ∃ i : ℕ, i + m ≤ s.length ∧ (s.drop i).take m = u ++ [b] := by
      intro b hb
      have hsub : (u ++ [b]) <:+: s := (Finset.mem_filter.mp hb).2
      exact (sub_iff_drop_take (m := m) (by simp [hu]; omega)).mp hsub
    apply Finset.card_bij (fun b hb => Classical.choose (hmem_ex b hb))
    · intro b hb
      have hspec := Classical.choose_spec (hmem_ex b hb)
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have htake := congrArg (List.take (m - 1)) hspec.2
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' hu] at htake
      exact htake
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Classical.choose_spec (hmem_ex b₁ hb₁)).2
      have h2 := (Classical.choose_spec (hmem_ex b₂ hb₂)).2
      rw [heq] at h1
      have h := h1.symm.trans h2
      simpa using List.append_cancel_left h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      let b : Fin n := s[i + (m - 1)]'(by omega)
      have htake : (s.drop i).take m = u ++ [b] := by
        have hlen_drop : m - 1 < (s.drop i).length := by simp; omega
        have hsplit : (s.drop i).take ((m - 1) + 1) =
            (s.drop i).take (m - 1) ++ [(s.drop i)[m - 1]'hlen_drop] :=
          List.take_succ_eq_append_getElem hlen_drop
        rw [Nat.sub_add_cancel hm] at hsplit
        simpa [hi.2, b] using hsplit
      have hb : b ∈ inSet u := by
        simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [sub_iff_drop_take (m := m) (by simp [hu]; omega)]
        exact ⟨i, by omega, htake⟩
      refine ⟨b, hb, ?_⟩
      have hspec := Classical.choose_spec (hmem_ex b hb)
      exact huniq _ i hspec.1 (by omega) (hspec.2.trans htake.symm)
  have hbalance : ∀ u : List (Fin n), u.length = m - 1 →
      (inSet u).card + g u K = (outSet u).card + g u 0 := by
    intro u hu
    rw [hin_eq u hu, hout_eq u hu]
    have h1 := Finset.sum_range_succ (g u) K
    have h2 := Finset.sum_range_succ' (g u) K
    omega
  have hback : (s.drop K).take (m - 1) = List.replicate (m - 1) 0 := by
    rcases hsuf with ⟨p, hp⟩
    have hplen : p.length = K := by
      have := congrArg List.length hp
      simp at this
      omega
    rw [← hp, ← hplen, List.drop_left, List.take_of_length_le (by simp)]
  have hfront_full : (outSet (s.take (m - 1))).card = n := by
    have : outSet (s.take (m - 1)) = Finset.univ := by
      ext a
      simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      simpa [cons_take_eq hm a s] using hstuck a
    simp [this]
  have hfront_eq_back : s.take (m - 1) = List.replicate (m - 1) 0 := by
    have hbal := hbalance (s.take (m - 1)) (by simp; omega)
    have hle : (inSet (s.take (m - 1))).card ≤ n := by
      simpa using Finset.card_le_univ (inSet (s.take (m - 1)))
    have hg0 : g (s.take (m - 1)) 0 = 1 := by simp [g]
    rw [hg0] at hbal
    simp only [g, hback] at hbal
    split_ifs at hbal with h
    · exact h.symm
    · omega
  have hdeg_eq : ∀ u : List (Fin n), u.length = m - 1 → (inSet u).card = (outSet u).card := by
    intro u hu
    have hbal := hbalance u hu
    have h0K : g u K = g u 0 := by simp [g, hback, hfront_eq_back]
    omega
  have hfull_zero : ∀ a : Fin n, (a :: List.replicate (m - 1) 0) <:+: s := by
    intro a
    rw [← hfront_eq_back, ← cons_take_eq hm a s]
    exact hstuck a
  have hfull_step : ∀ t : ℕ, t ≤ m - 1 → ∀ w : List (Fin n), w.length = t →
      ∀ a : Fin n, (a :: (List.replicate (m - 1 - t) 0 ++ w)) <:+: s := by
    intro t
    induction t with
    | zero =>
      intro _ w hw
      have hw' : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hw'
      simpa using hfull_zero
    | succ t ih =>
      intro ht w hw
      induction w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton v b _ =>
        have hvlen : v.length = t := by simp at hw; omega
        let u := List.replicate (m - 1 - (t + 1)) 0 ++ v
        have hsub_eq : m - 1 - t = (m - 1 - (t + 1)) + 1 := by omega
        have hfull_0u : ∀ a : Fin n, (a :: (0 :: u)) <:+: s := by
          intro a
          have := ih (by omega) v hvlen a
          rw [hsub_eq, List.replicate_succ, List.cons_append] at this
          exact this
        have hulen : (0 :: u).length = m - 1 := by simp [u, hvlen]; omega
        have hout_n : (outSet (0 :: u)).card = n := by
          have : outSet (0 :: u) = Finset.univ := by
            ext a
            simp [outSet, hfull_0u a]
          simp [this]
        have hin_n : (inSet (0 :: u)).card = n := by
          rw [hdeg_eq (0 :: u) hulen, hout_n]
        have hin_univ : inSet (0 :: u) = Finset.univ := by
          apply Finset.eq_univ_of_card
          simpa using hin_n
        have hmem_b : b ∈ inSet (0 :: u) := by simp [hin_univ]
        have h0ub : (0 :: (u ++ [b])) <:+: s := by
          simpa [inSet, List.cons_append] using hmem_b
        have hfull_ub := hpref (u ++ [b]) (by simp [u, hvlen]; omega) h0ub
        simpa [u, List.append_assoc] using hfull_ub
  intro w hw
  cases w with
  | nil => simp at hw; omega
  | cons a u =>
    have hu : u.length = m - 1 := by simp at hw; omega
    simpa using hfull_step (m - 1) le_rfl u hu a

lemma stuck_length_eq {n m : ℕ} [NeZero n] (hm : 1 ≤ m) {s : List (Fin n)}
    (huniq : OMA.S_mo_277790_c2.UniqueSubstrings m s)
    (hsuf : List.replicate (m - 1) 0 <:+ s)
    (hpref : ∀ u : List (Fin n), u.length = m - 1 → (0 :: u) <:+: s →
      ∀ b : Fin n, (b :: u) <:+: s)
    (hstuck : ∀ a : Fin n, (a :: s).take m <:+: s) :
    s.length = n ^ m + m - 1 := by
  have hall := stuck_all_substrings hm huniq hsuf hpref hstuck
  have hup := upper_bound huniq
  simp only [Fintype.card_fin] at hup
  have hex : ∀ g : Fin m → Fin n, ∃ i : ℕ, i + m ≤ s.length ∧ (s.drop i).take m = List.ofFn g := by
    intro g
    exact (sub_iff_drop_take (by simp)).mp (hall (List.ofFn g) (by simp))
  let φ : (Fin m → Fin n) → Fin (s.length + 1 - m) := fun g =>
    ⟨Classical.choose (hex g), by have := (Classical.choose_spec (hex g)).1; omega⟩
  have hφ : Function.Injective φ := by
    intro g₁ g₂ h
    have hi : Classical.choose (hex g₁) = Classical.choose (hex g₂) := congrArg Fin.val h
    have h1 := (Classical.choose_spec (hex g₁)).2
    have h2 := (Classical.choose_spec (hex g₂)).2
    rw [hi] at h1
    exact List.ofFn_injective (h1.symm.trans h2)
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hmL : m ≤ s.length := by
    have := (Classical.choose_spec (hex (fun _ => 0))).1
    omega
  omega

lemma greedy_spec (n m : ℕ) [NeZero n] (hm : 1 ≤ m) :
    OMA.S_mo_277790_c2.UniqueSubstrings m (OMA.S_mo_277790_c2.greedy n m) ∧
    (OMA.S_mo_277790_c2.greedy n m).length = n ^ m + m - 1 := by
  have hiter : ∀ k : ℕ, (iterGreedy n m k).length = k + m - 1 ∨
      (iterGreedy n m k).length = n ^ m + m - 1 := by
    intro k
    induction k with
    | zero => exact Or.inl (by simp [iterGreedy])
    | succ k ih =>
      obtain ⟨huniq, _, _, hsuf, hpref⟩ := iterGreedy_inv n m k hm
      have hstep : iterGreedy n m (k + 1) = OMA.S_mo_277790_c2.greedyStep m (iterGreedy n m k) := by
        simp [iterGreedy, Function.iterate_succ_apply']
      rw [hstep]
      rcases greedyStep_cases (m := m) (iterGreedy n m k) with
        ⟨heq_s, hstuck⟩ | ⟨c, heq_c, _, _⟩
      · rw [heq_s]
        exact Or.inr (stuck_length_eq hm huniq hsuf hpref hstuck)
      · rw [heq_c]
        have huniq' : OMA.S_mo_277790_c2.UniqueSubstrings m (c :: iterGreedy n m k) := by
          have := (iterGreedy_inv n m (k + 1) hm).1
          rwa [hstep, heq_c] at this
        have hup := upper_bound huniq'
        simp only [Fintype.card_fin, List.length_cons] at hup
        rcases ih with h | h
        · rw [List.length_cons, h]
          exact Or.inl (by omega)
        · rw [List.length_cons] at *
          omega
  have huniq := (iterGreedy_inv n m (n ^ m) hm).1
  have hlen := hiter (n ^ m)
  refine ⟨huniq, ?_⟩
  rcases hlen with h | h <;> exact h

end OMA.P_mo_277790_c2

theorem OMA.solution : type_of% @OMA.S_mo_277790_c2.main := by
  refine ⟨?_, OMA.P_mo_277790_c2.greedy_spec⟩
  intro A _ _ m hm
  refine ⟨?_, ?_⟩
  · have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
    let e := Fintype.equivFin A
    obtain ⟨huniq, hlen⟩ := OMA.P_mo_277790_c2.greedy_spec (Fintype.card A) m hm
    refine ⟨(OMA.S_mo_277790_c2.greedy (Fintype.card A) m).map e.symm, ?_, ?_⟩
    · simp [hlen]
    · intro i j hi hj heq
      simp only [List.length_map] at hi hj
      rw [← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take] at heq
      exact huniq i j hi hj (List.map_injective_iff.mpr e.symm.injective heq)
  · rintro l ⟨s, rfl, hs⟩
    exact OMA.P_mo_277790_c2.upper_bound hs
