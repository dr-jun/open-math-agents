import OMAStatements.S_mo_81798

-- Problem: Strict Paris-Harrington property for primes in coprime residue classes
-- Source: https://lefttosolve.com/p/mo-81798
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Filter Topology
open OMA.S_mo_81798

namespace OMA.Mo81798

private lemma infinite_ramsey :
    ∀ (d : ℕ) (r : ℕ) (hr : 0 < r) (S : Set ℕ) (hS : S.Infinite)
      (c : Finset ℕ → Fin r),
      ∃ (H : Set ℕ) (i : Fin r), H ⊆ S ∧ H.Infinite ∧
        ∀ s : Finset ℕ, s.card = d → (↑s : Set ℕ) ⊆ H → c s = i := by
  intro d
  induction d with
  | zero =>
    intro r _ S hS c
    refine ⟨S, c ∅, Set.Subset.rfl, hS, fun s hs _ => ?_⟩
    rw [Finset.card_eq_zero.mp hs]
  | succ d ih =>
    intro r hr S hS c
    -- Build an infinite decreasing sequence of infinite sets A_n and chosen elements a_n ∈ A_n
    -- such that c (insert a_n s) depends only on s for all s ⊆ A_{n+1} of card d.
    have hstep : ∀ (T : Set ℕ), T.Infinite →
        ∃ (a : ℕ) (T' : Set ℕ) (i : Fin r), a ∈ T ∧ T' ⊆ T ∧ a ∉ T' ∧ T'.Infinite ∧
          ∀ s : Finset ℕ, s.card = d → (↑s : Set ℕ) ⊆ T' → c (insert a s) = i := by
      intro T hT
      obtain ⟨a, ha⟩ := hT.nonempty
      have hT1 : (T \ {a}).Infinite := hT.sdiff (Set.finite_singleton a)
      obtain ⟨T', i, hT'sub, hT'inf, hT'hom⟩ := ih r hr (T \ {a}) hT1 (fun s => c (insert a s))
      refine ⟨a, T', i, ha, hT'sub.trans Set.sdiff_subset, fun h => (hT'sub h).2 rfl, hT'inf, hT'hom⟩
    choose nextA nextT nextI hnextA_mem hnextT_sub hnextA_nmem hnextT_inf hnext_hom using
      fun (x : {T : Set ℕ // T.Infinite}) => hstep x.1 x.2
    let seq : ℕ → {T : Set ℕ // T.Infinite} := fun n =>
      Nat.rec ⟨S, hS⟩ (fun _ x => ⟨nextT x, hnextT_inf x⟩) n
    have hsub : ∀ {m n : ℕ}, m ≤ n → (seq n).1 ⊆ (seq m).1 := by
      intro m n hmn
      induction hmn with
      | refl => exact Set.Subset.rfl
      | @step k _ ihk => exact (hnextT_sub (seq k)).trans ihk
    let a : ℕ → ℕ := fun n => nextA (seq n)
    let col : ℕ → Fin r := fun n => nextI (seq n)
    have ha_inj : Function.Injective a := by
      intro m n hmn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : a n ∈ (seq (m + 1)).1 := hsub (Nat.succ_le_of_lt hlt) (hnextA_mem (seq n))
        rw [← hmn] at hmem
        exact hnextA_nmem (seq m) hmem
      · have hmem : a m ∈ (seq (n + 1)).1 := hsub (Nat.succ_le_of_lt hgt) (hnextA_mem (seq m))
        rw [hmn] at hmem
        exact hnextA_nmem (seq n) hmem
    have ha_mem_S : ∀ n, a n ∈ S := fun n => hsub (Nat.zero_le n) (hnextA_mem (seq n))
    have hcol_inf : ∃ i : Fin r, {n : ℕ | col n = i}.Infinite := by
      by_contra hfin
      push Not at hfin
      have : (Set.univ : Set ℕ) = ⋃ i : Fin r, {n : ℕ | col n = i} := by ext n; simp
      exact Set.infinite_univ (this ▸ Set.finite_iUnion hfin)
    obtain ⟨i, hi_inf⟩ := hcol_inf
    refine ⟨a '' {n : ℕ | col n = i}, i, ?_, hi_inf.image (ha_inj.injOn), ?_⟩
    · rintro _ ⟨n, _, rfl⟩; exact ha_mem_S n
    · intro s hs hssub
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      -- Pull back s along injective a
      let pre : Finset ℕ := s.preimage a (ha_inj.injOn)
      have hpre_eq : pre.image a = s := by
        ext x
        simp only [Finset.mem_image, Finset.mem_preimage, pre]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact hn
        · intro hx
          obtain ⟨n, _, rfl⟩ := hssub hx
          exact ⟨n, hx, rfl⟩
      have hpre_card : pre.card = d + 1 := by
        rw [← Finset.card_image_of_injective pre ha_inj, hpre_eq, hs]
      have hpre_ne : pre.Nonempty := Finset.card_pos.mp (by omega)
      let m := pre.min' hpre_ne
      have hm_mem : m ∈ pre := Finset.min'_mem pre hpre_ne
      have hm_col : col m = i := by
        have ham : a m ∈ s := by rw [← hpre_eq]; exact Finset.mem_image_of_mem a hm_mem
        obtain ⟨n, hn, hna⟩ := hssub ham
        have : n = m := ha_inj hna
        subst this; exact hn
      let rest : Finset ℕ := (pre.erase m).image a
      have hrest_card : rest.card = d := by
        rw [Finset.card_image_of_injective _ ha_inj, Finset.card_erase_of_mem hm_mem, hpre_card]
        omega
      have hrest_sub : (↑rest : Set ℕ) ⊆ (seq (m + 1)).1 := by
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, rest] at hx
        obtain ⟨n, ⟨hne, hn⟩, rfl⟩ := hx
        have hlt : m < n := lt_of_le_of_ne (Finset.min'_le pre n hn) hne.symm
        exact hsub (Nat.succ_le_of_lt hlt) (hnextA_mem (seq n))
      have hs_eq : s = insert (a m) rest := by
        rw [← hpre_eq]
        ext x
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, rest]
        constructor
        · rintro ⟨n, hn, rfl⟩
          by_cases h : n = m
          · subst h; exact Or.inl rfl
          · exact Or.inr ⟨n, ⟨h, hn⟩, rfl⟩
        · rintro (rfl | ⟨n, ⟨_, hn⟩, rfl⟩)
          · exact ⟨m, hm_mem, rfl⟩
          · exact ⟨n, hn, rfl⟩
      rw [hs_eq, ← hm_col]
      exact hnext_hom (seq m) rest hrest_card hrest_sub

end OMA.Mo81798

open OMA.S_mo_81798 OMA.Mo81798

theorem OMA.solution : type_of% @OMA.S_mo_81798.main := by
  intro q a hq
  constructor
  · intro hcop d r m hr
    let S : Set ℕ := {p : ℕ | p.Prime ∧ p ≡ a [MOD q]}
    have hS_inf : S.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun n => ?_
      obtain ⟨p, hpgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n hq.ne' hcop
      exact ⟨p, ⟨hp, hmod⟩, hpgt⟩
    by_contra hno
    push Not at hno
    let T := {s : Finset ℕ // s.card = d}
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hbad : ∀ N : ℕ, ∃ C : T → Fin r,
        ∀ (H : Finset ℕ) (hH : H.Nonempty),
          H ⊆ Finset.Icc 1 N → (∀ p ∈ H, p ∈ S) → max d m ≤ H.card → H.min' hH < H.card →
          ∃ i_bad : Bool, ∀ i : Fin r, ∃ s : T, s.val ⊆ H ∧ C s ≠ i := by
      intro N
      obtain ⟨c, hc⟩ := hno N
      refine ⟨fun s => if hs : s.val ⊆ Finset.Icc 1 N then
          c ⟨s.val, Finset.mem_powersetCard.mpr ⟨hs, s.prop⟩⟩ else ⟨0, hr⟩, ?_⟩
      intro H hH hHsub hHS hcard hmin
      refine ⟨true, fun i => ?_⟩
      have := hc H hH hHsub hHS hcard hmin i
      obtain ⟨s, hsH, hsne⟩ := this
      refine ⟨⟨s.val, (Finset.mem_powersetCard.mp s.prop).2⟩, hsH, ?_⟩
      have hsIcc : s.val ⊆ Finset.Icc 1 N := hsH.trans hHsub
      simpa [dif_pos hsIcc] using hsne
    choose C hC using hbad
    have hcomp : IsCompact (Set.univ : Set (T → Fin r)) := isCompact_univ
    obtain ⟨f, _, hf_cl⟩ := hcomp.exists_clusterPt (f := atTop.map C) (by simp)
    obtain ⟨Hinf, i, hHinf_sub, hHinf_inf, hHinf_hom⟩ :=
      infinite_ramsey d r hr S hS_inf (fun s => if h : s.card = d then f ⟨s, h⟩ else ⟨0, hr⟩)
    obtain ⟨h0, hh0⟩ := hHinf_inf.nonempty
    let k := max (max d m) (h0 + 1)
    obtain ⟨H, hH_sub_inf, hH_card⟩ := hHinf_inf.exists_subset_card_eq (max k 1)
    -- Ensure h0 ∈ H so H.min' ≤ h0 < H.card!
    let H' := insert h0 H
    have hH'_sub_inf : (↑H' : Set ℕ) ⊆ Hinf := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hh0
      · exact hH_sub_inf hx
    have hH'_ne : H'.Nonempty := ⟨h0, Finset.mem_insert_self _ _⟩
    have hH'_card_ge : max d m ≤ H'.card := by
      calc max d m ≤ k := le_max_left _ _
        _ ≤ max k 1 := le_max_left _ _
        _ = H.card := hH_card.symm
        _ ≤ H'.card := Finset.card_le_card (Finset.subset_insert _ _)
    have hH'_min_lt : H'.min' hH'_ne < H'.card := by
      have h1 : H'.min' hH'_ne ≤ h0 := Finset.min'_le H' h0 (Finset.mem_insert_self _ _)
      have h2 : h0 + 1 ≤ H'.card := by
        calc h0 + 1 ≤ k := le_max_right _ _
          _ ≤ max k 1 := le_max_left _ _
          _ = H.card := hH_card.symm
          _ ≤ H'.card := Finset.card_le_card (Finset.subset_insert _ _)
      omega
    have hH'_S : ∀ p ∈ H', p ∈ S := fun p hp => hHinf_sub (hH'_sub_inf hp)
    let M : ℕ := H'.max' hH'_ne
    -- Open neighborhood of f agreeing with f on all d-element subsets of H'
    let U : Set (T → Fin r) :=
      ⋂ (s : T) (_ : s.val ⊆ H'), {g : T → Fin r | g s = f s}
    have hU_mem : U ∈ 𝓝 f := by
      have hfin : {s : T | s.val ⊆ H'}.Finite :=
        ((H'.powersetCard d).finite_toSet.preimage (f := Subtype.val)
          (fun s₁ _ s₂ _ h => Subtype.ext h)).subset
          (fun s hs => Finset.mem_powersetCard.mpr ⟨hs, s.prop⟩)
      have hU_eq : U = ⋂ s ∈ hfin.toFinset, {g : T → Fin r | g s = f s} := by
        ext g; simp [U]
      rw [hU_eq]
      exact (isOpen_biInter_finset fun s _ =>
        (isOpen_discrete ({f s} : Set (Fin r))).preimage (continuous_apply s : Continuous fun g : T → Fin r => g s)).mem_nhds
        (Set.mem_iInter₂.mpr fun _ _ => rfl)
    have hfreq : ∃ᶠ N in atTop, C N ∈ U := by
      rw [clusterPt_iff_frequently] at hf_cl
      have := hf_cl U hU_mem
      exact Filter.frequently_map.mp this
    obtain ⟨N, hCN, hNM⟩ := (hfreq.and_eventually (eventually_ge_atTop M)).exists
    have hH'_Icc : H' ⊆ Finset.Icc 1 N := by
      intro p hp
      have hp_pos : 1 ≤ p := (hH'_S p hp).1.one_lt.le
      have hp_le : p ≤ N := (Finset.le_max' H' p hp).trans hNM
      exact Finset.mem_Icc.mpr ⟨hp_pos, hp_le⟩
    obtain ⟨_, hbadN⟩ := hC N H' hH'_ne hH'_Icc hH'_S hH'_card_ge hH'_min_lt
    obtain ⟨s, hsH', hsne⟩ := hbadN i
    have h1 : C N s = f s := by
      have := Set.mem_iInter₂.mp hCN s hsH'
      exact this
    have h2 : f s = i := by
      have := hHinf_hom s.val s.prop (by
        intro x hx; exact hH'_sub_inf (hsH' hx))
      simpa [dif_pos s.prop] using this
    exact hsne (h1.trans h2)
  · intro hall
    by_contra hncop
    have hg_gt : 1 < Nat.gcd a q := by
      rw [Nat.Coprime] at hncop
      have hpos : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right a hq
      omega
    obtain ⟨N, hN⟩ := hall 1 1 2 one_pos
    obtain ⟨H, hH, _, hHp, hcard, _, _⟩ := hN (fun _ => 0)
    have h2 : 2 ≤ H.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    have hgx : Nat.gcd a q ∣ x := by
      have h1 : Nat.gcd a q ∣ a := Nat.gcd_dvd_left a q
      have h2 : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
      have hmod : x % q = a % q := (hHp x hx).2
      have h1' : Nat.gcd a q ∣ a % q := (Nat.dvd_mod_iff (Nat.gcd_dvd_right a q)).mpr h1
      rw [← hmod] at h1'
      exact (Nat.dvd_mod_iff h2).mp h1'
    have hgy : Nat.gcd a q ∣ y := by
      have h1 : Nat.gcd a q ∣ a := Nat.gcd_dvd_left a q
      have h2 : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
      have hmod : y % q = a % q := (hHp y hy).2
      have h1' : Nat.gcd a q ∣ a % q := (Nat.dvd_mod_iff (Nat.gcd_dvd_right a q)).mpr h1
      rw [← hmod] at h1'
      exact (Nat.dvd_mod_iff h2).mp h1'
    have hx_eq : x = Nat.gcd a q := ((Nat.dvd_prime (hHp x hx).1).mp hgx).resolve_left hg_gt.ne' |>.symm
    have hy_eq : y = Nat.gcd a q := ((Nat.dvd_prime (hHp y hy).1).mp hgy).resolve_left hg_gt.ne' |>.symm
    exact hxy (hx_eq.trans hy_eq.symm)
