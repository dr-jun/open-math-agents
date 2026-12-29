import OMAStatements.S_mo_228220

namespace OMA.P_mo_228220

private lemma mono_card (n : ℕ) :
    ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
      (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)).card = (2 * n + 1).choose n := by
  let S := (Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
    (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)
  let T := (Finset.univ : Finset (Fin (2 * n + 1))).powersetCard (n + 1)
  have hbij : S.card = T.card := by
    apply Finset.card_bij (fun f _ => Finset.univ.image (fun i : Fin (n + 1) =>
      (⟨(f i).val + i.val, by omega⟩ : Fin (2 * n + 1))))
    · intro f hf
      have hmono := (Finset.mem_filter.mp hf).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have hv : (f i).val + i.val = (f j).val + j.val := congrArg Fin.val hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (f i).val ≤ (f j).val := hmono i j (le_of_lt hlt); omega
        · have : (f j).val ≤ (f i).val := hmono j i (le_of_lt hgt); omega
    · intro f1 hf1 f2 hf2 heq
      have hm1 := (Finset.mem_filter.mp hf1).2
      have hm2 := (Finset.mem_filter.mp hf2).2
      let g1 : Fin (n + 1) → Fin (2 * n + 1) := fun i => ⟨(f1 i).val + i.val, by omega⟩
      let g2 : Fin (n + 1) → Fin (2 * n + 1) := fun i => ⟨(f2 i).val + i.val, by omega⟩
      have hs1 : StrictMono g1 := fun i j hlt => by
        have : (f1 i).val ≤ (f1 j).val := hm1 i j (le_of_lt hlt)
        show (f1 i).val + i.val < (f1 j).val + j.val; omega
      have hs2 : StrictMono g2 := fun i j hlt => by
        have : (f2 i).val ≤ (f2 j).val := hm2 i j (le_of_lt hlt)
        show (f2 i).val + i.val < (f2 j).val + j.val; omega
      have hmem : ∀ i : Fin (n + 1), (∃ j, g2 j = g1 i) ∧ (∃ j, g1 j = g2 i) := fun i => by
        constructor
        · have h1 : g1 i ∈ Finset.univ.image g1 := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          rw [heq] at h1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1; exact ⟨j, hj⟩
        · have h2 : g2 i ∈ Finset.univ.image g2 := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          rw [← heq] at h2; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2; exact ⟨j, hj⟩
      have haux : ∀ k (hk : k < n + 1), g1 ⟨k, hk⟩ = g2 ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          obtain ⟨⟨j2, hj2⟩, ⟨j1, hj1⟩⟩ := hmem ⟨k, hk⟩
          have hk_le_j2 : k ≤ j2.val := by
            by_contra hlt
            have hih := ih j2.val (by omega) j2.isLt
            have hfin : (⟨j2.val, j2.isLt⟩ : Fin (n + 1)) = j2 := Fin.eta j2 j2.isLt
            rw [hfin] at hih
            have heqg : g1 j2 = g1 ⟨k, hk⟩ := hih.trans hj2
            have heqj : j2 = ⟨k, hk⟩ := hs1.injective heqg
            have hval : j2.val = k := congrArg Fin.val heqj
            omega
          have hk_le_j1 : k ≤ j1.val := by
            by_contra hlt
            have hih := ih j1.val (by omega) j1.isLt
            have hfin : (⟨j1.val, j1.isLt⟩ : Fin (n + 1)) = j1 := Fin.eta j1 j1.isLt
            rw [hfin] at hih
            have heqg : g2 j1 = g2 ⟨k, hk⟩ := hih.symm.trans hj1
            have heqj : j1 = ⟨k, hk⟩ := hs2.injective heqg
            have hval : j1.val = k := congrArg Fin.val heqj
            omega
          have h21 : g2 ⟨k, hk⟩ ≤ g1 ⟨k, hk⟩ := by
            rw [← hj2]; exact hs2.monotone (show (⟨k, hk⟩ : Fin (n + 1)) ≤ j2 from hk_le_j2)
          have h12 : g1 ⟨k, hk⟩ ≤ g2 ⟨k, hk⟩ := by
            rw [← hj1]; exact hs1.monotone (show (⟨k, hk⟩ : Fin (n + 1)) ≤ j1 from hk_le_j1)
          exact le_antisymm h12 h21
      funext i
      have hv : (g1 i).val = (g2 i).val := congrArg Fin.val (haux i.val i.isLt)
      exact Fin.ext (by dsimp [g1, g2] at hv; omega)
    · intro A hA
      have hcard : A.card = n + 1 := (Finset.mem_powersetCard.mp hA).2
      let e := A.orderEmbOfFin hcard
      have hlb : ∀ k (hk : k < n + 1), k ≤ (e ⟨k, hk⟩).val := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ m ih =>
          intro hm
          have hlt : (e ⟨m, by omega⟩).val < (e ⟨m + 1, hm⟩).val :=
            e.strictMono (show (⟨m, by omega⟩ : Fin (n + 1)) < ⟨m + 1, hm⟩ by show m < m + 1; omega)
          have := ih (by omega); omega
      have hlb' : ∀ i : Fin (n + 1), i.val ≤ (e i).val := fun i => by
        simpa only [Fin.eta] using hlb i.val i.isLt
      have hstep : ∀ i j : Fin (n + 1), i ≤ j → (e i).val + (j.val - i.val) ≤ (e j).val := by
        intro i j hij
        have hgo : ∀ k (hk : i.val + k < n + 1), (e i).val + k ≤ (e ⟨i.val + k, hk⟩).val := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ r ih =>
            intro hr
            have h1 := ih (by omega)
            have hlt : (e ⟨i.val + r, by omega⟩).val < (e ⟨i.val + (r + 1), hr⟩).val :=
              e.strictMono (show (⟨i.val + r, by omega⟩ : Fin (n + 1)) < ⟨i.val + (r + 1), hr⟩ by show i.val + r < i.val + (r + 1); omega)
            omega
        have hij' : i.val ≤ j.val := hij
        have hltj : i.val + (j.val - i.val) < n + 1 := by have := j.isLt; omega
        have hs := hgo (j.val - i.val) hltj
        have hje : (⟨i.val + (j.val - i.val), hltj⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
        rwa [hje] at hs
      let f : Fin (n + 1) → Fin (n + 1) := fun i =>
        ⟨(e i).val - i.val, by
          have h1 := hlb' i
          have h2 := hstep i ⟨n, by omega⟩ (show i.val ≤ n by have := i.isLt; omega)
          have h3 : (e ⟨n, by omega⟩).val < 2 * n + 1 := (e _).isLt
          dsimp at h2; omega⟩
      have hfmono : ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j := by
        intro i j hij
        have hij' : i.val ≤ j.val := hij
        show (e i).val - i.val ≤ (e j).val - j.val
        have hs := hstep i j hij
        have h1 := hlb' i
        omega
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfmono⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have h1 := hlb' i
        have hxeq : (⟨(f i).val + i.val, by omega⟩ : Fin (2 * n + 1)) = e i := by
          apply Fin.ext
          show ((e i).val - i.val) + i.val = (e i).val
          omega
        rw [hxeq]
        exact Finset.orderEmbOfFin_mem A hcard i
      · intro hx
        have hr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin A hcard]; exact hx
        obtain ⟨i, rfl⟩ := hr
        have h1 := hlb' i
        refine ⟨i, Fin.ext ?_⟩
        show ((e i).val - i.val) + i.val = (e i).val
        omega
  rw [hbij]
  simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsym := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
  rw [show 2 * n + 1 - n = n + 1 by omega] at hsym
  exact hsym

private lemma proof : ∀ n ∈ Finset.range 5,
    ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
      (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)).card = (2 * n + 1).choose n :=
  fun n _ => mono_card n

end OMA.P_mo_228220

theorem OMA.solution : type_of% @OMA.S_mo_228220.main :=
  OMA.P_mo_228220.proof
