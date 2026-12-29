import OMAStatements.S_mo_426396_c2

namespace OMA.P_mo_426396_c2

open Filter Asymptotics
open OMA.S_mo_426396_c2 (count)

private abbrev Part (k n : ℕ) :=
  {π : Nat.Partition n // 1 ∉ π.parts ∧ Multiset.card π.parts = k}

private abbrev Ord (k n : ℕ) :=
  {f : Fin k → Fin (n + 1) // (∀ i, 2 ≤ (f i : ℕ)) ∧ ∑ i, (f i : ℕ) = n}

private abbrev CompSet (k m : ℕ) :=
  {g : Fin k → Fin (m + 1) // ∑ i, (g i : ℕ) = m}

private def toPart {k n : ℕ} (f : Ord k n) : Part k n :=
  ⟨{ parts := Multiset.ofList (List.ofFn fun i => (f.1 i : ℕ))
     parts_pos := by
       intro x hx
       simp only [Multiset.mem_coe, List.mem_ofFn] at hx
       rcases hx with ⟨i, rfl⟩
       have := f.2.1 i
       omega
     parts_sum := by
       simpa [Multiset.sum_coe, List.sum_ofFn] using f.2.2 },
   by
     simp only [Multiset.mem_coe, List.mem_ofFn, not_exists]
     intro i hi
     have := f.2.1 i
     omega,
   by simp⟩

private lemma toPart_surjective (k n : ℕ) : Function.Surjective (@toPart k n) := by
  intro π
  let L : List ℕ := π.1.parts.toList
  have hlen : L.length = k := by
    rw [Multiset.length_toList, π.2.2]
  have hmem : ∀ i : Fin k, L.get (i.cast hlen.symm) ∈ π.1.parts := by
    intro i
    rw [← Multiset.mem_toList]
    exact List.get_mem L _
  have hlt : ∀ i : Fin k, L.get (i.cast hlen.symm) < n + 1 := by
    intro i
    have hle : L.get (i.cast hlen.symm) ≤ π.1.parts.sum :=
      Multiset.le_sum_of_mem (hmem i)
    rw [π.1.parts_sum] at hle
    omega
  let f : Fin k → Fin (n + 1) := fun i => ⟨L.get (i.cast hlen.symm), hlt i⟩
  have hofFn : List.ofFn (fun i => (f i : ℕ)) = L := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [f]
  refine ⟨⟨f, ?_, ?_⟩, ?_⟩
  · intro i
    have hp : 0 < L.get (i.cast hlen.symm) := π.1.parts_pos (hmem i)
    have hne : L.get (i.cast hlen.symm) ≠ 1 := fun h => π.2.1 (by have hm := hmem i; rw [h] at hm; exact hm)
    change 2 ≤ L.get (i.cast hlen.symm)
    omega
  · have := congrArg List.sum hofFn
    rw [List.sum_ofFn] at this
    simpa [L, ← Multiset.sum_coe, Multiset.coe_toList, π.1.parts_sum] using this
  · apply Subtype.ext
    apply Nat.Partition.ext
    simp [toPart, hofFn, L]

private lemma sum_range_add_choose (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (i + k).choose k = (m + k + 1).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.choose_succ_succ (m + k + 1) k).symm

private lemma card_compSet : ∀ k m : ℕ, Fintype.card (CompSet (k + 1) m) = (m + k).choose k
  | 0, m => by
    rw [Nat.choose_zero_right]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => ⟨m, Nat.lt_succ_self m⟩, by simp⟩, ?_⟩
    rintro ⟨g, hg⟩
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact Fin.ext (by simpa using hg)
  | k + 1, m => by
    have hsigma_eq : ∀ (a b : Fin (m + 1)) (hab : a = b)
        (x : CompSet (k + 1) (m - a.1)) (y : CompSet (k + 1) (m - b.1)),
        (∀ i, (x.1 i : ℕ) = (y.1 i : ℕ)) →
        (⟨a, x⟩ : Σ j : Fin (m + 1), CompSet (k + 1) (m - j.1)) = ⟨b, y⟩ := by
      rintro a _ rfl x y hxy
      congr 1; apply Subtype.ext; funext i; exact Fin.ext (hxy i)
    let e : CompSet (k + 2) m ≃ Σ j : Fin (m + 1), CompSet (k + 1) (m - j.1) :=
      { toFun := fun g =>
          ⟨g.1 (Fin.last (k + 1)),
           ⟨fun i => ⟨(g.1 i.castSucc : ℕ), by
              have hg : ∑ r : Fin (k + 2), (g.1 r : ℕ) = m := g.2
              rw [Fin.sum_univ_castSucc] at hg
              have hle : (g.1 i.castSucc : ℕ) ≤ ∑ r : Fin (k + 1), (g.1 r.castSucc : ℕ) :=
                Finset.single_le_sum (f := fun r : Fin (k + 1) => (g.1 r.castSucc : ℕ))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩,
            by
              have hg : ∑ r : Fin (k + 2), (g.1 r : ℕ) = m := g.2
              rw [Fin.sum_univ_castSucc] at hg
              change ∑ i : Fin (k + 1), (g.1 i.castSucc : ℕ) = m - (g.1 (Fin.last (k + 1)) : ℕ)
              omega⟩⟩
        invFun := fun ⟨j, h⟩ =>
          ⟨Fin.snoc (fun i => ⟨(h.1 i : ℕ), by have := (h.1 i).2; omega⟩) j,
           by
             rw [Fin.sum_univ_castSucc]
             simp only [Fin.snoc_castSucc, Fin.snoc_last]
             have hh := h.2
             have hj := j.2
             omega⟩
        left_inv := by
          intro g
          apply Subtype.ext
          funext r
          refine Fin.lastCases ?_ ?_ r <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
        right_inv := by
          rintro ⟨j, h⟩
          exact hsigma_eq _ _ (by simp [Fin.snoc_last]) _ _ (fun i => by simp [Fin.snoc_castSucc]) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hsum :
        ∑ j : Fin (m + 1), Fintype.card (CompSet (k + 1) (m - j.1))
          = ∑ j ∈ Finset.range (m + 1), (m - j + k).choose k := by
      rw [← Fin.sum_univ_eq_sum_range]
      congr 1; funext j
      exact card_compSet k (m - j.1)
    have href := Finset.sum_range_reflect (fun i => (i + k).choose k) (m + 1)
    simp only [Nat.add_sub_cancel] at href
    rw [hsum, href]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using sum_range_add_choose k m

private lemma card_ord (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Fintype.card (Ord k n) = (n - k - 1).choose (k - 1) := by
  let e : Ord k n ≃ CompSet k (n - 2 * k) :=
    { toFun := fun f =>
        ⟨fun i => ⟨(f.1 i : ℕ) - 2, by
            have hle : (f.1 i : ℕ) ≤ ∑ r, (f.1 r : ℕ) :=
              Finset.single_le_sum (f := fun r : Fin k => (f.1 r : ℕ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hsum_rest : ∑ r ∈ Finset.univ.erase i, 2 ≤
                ∑ r ∈ Finset.univ.erase i, (f.1 r : ℕ) :=
              Finset.sum_le_sum (fun r _ => f.2.1 r)
            have hsplit := Finset.add_sum_erase Finset.univ (fun r => (f.1 r : ℕ)) (Finset.mem_univ i)
            have hcard : (Finset.univ.erase i).card = k - 1 := by simp
            simp only [Finset.sum_const, smul_eq_mul, hcard] at hsum_rest
            have := f.2.2
            omega⟩,
         by
           have hsum : ∑ i : Fin k, ((f.1 i : ℕ) - 2 + 2) = ∑ i : Fin k, (f.1 i : ℕ) := by
             congr 1; funext i; have := f.2.1 i; omega
           rw [Finset.sum_add_distrib] at hsum
           simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
           have := f.2.2
           change ∑ i : Fin k, ((f.1 i : ℕ) - 2) = n - 2 * k
           omega⟩
      invFun := fun g =>
        ⟨fun i => ⟨(g.1 i : ℕ) + 2, by
            have := (g.1 i).2
            omega⟩,
         by intro i; change 2 ≤ (g.1 i : ℕ) + 2; omega,
         by
           change ∑ i : Fin k, ((g.1 i : ℕ) + 2) = n
           rw [Finset.sum_add_distrib]
           simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, g.2]
           omega⟩
      left_inv := by
        intro f; apply Subtype.ext; funext i; apply Fin.ext
        have := f.2.1 i; dsimp; omega
      right_inv := by
        intro g; apply Subtype.ext; funext i; apply Fin.ext
        dsimp; omega }
  rw [Fintype.card_congr e]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel, show n - 2 * (k' + 1) + k' = n - (k' + 1) - 1 by omega] using
    card_compSet k' (n - 2 * (k' + 1))

private lemma card_bad_le (k n : ℕ) (hk : 2 ≤ k) :
    Fintype.card {f : Ord k n // ¬ Function.Injective f.1} ≤ k * k * (n + 1) ^ (k - 2) := by
  let P := {p : Fin k × Fin k // p.1 ≠ p.2}
  let fiber (p : P) := {f : Ord k n // f.1 p.1.1 = f.1 p.1.2}
  have hle_sum : Fintype.card {f : Ord k n // ¬ Function.Injective f.1} ≤
      ∑ p : P, Fintype.card (fiber p) := by
    rw [← Fintype.card_sigma]
    have hex : ∀ f : {f : Ord k n // ¬ Function.Injective f.1},
        ∃ p : P, f.1.1 p.1.1 = f.1.1 p.1.2 := by
      intro ⟨f, hf⟩
      unfold Function.Injective at hf
      push Not at hf
      rcases hf with ⟨i, j, hij, hne⟩
      exact ⟨⟨(i, j), hne⟩, hij⟩
    refine Fintype.card_le_of_injective
      (fun f => ⟨Classical.choose (hex f), ⟨f.1, Classical.choose_spec (hex f)⟩⟩) ?_
    intro f g hfg
    apply Subtype.ext
    have hval := congrArg (fun x : Σ p : P, fiber p => x.2.1) hfg
    exact hval
  have hfiber : ∀ p : P, Fintype.card (fiber p) ≤ (n + 1) ^ (k - 2) := by
    intro ⟨⟨i, j⟩, hij⟩
    by_cases hk3 : 3 ≤ k
    · have hne_ex : ∃ r₀ : Fin k, r₀ ≠ i ∧ r₀ ≠ j := by
        have hlt : ({i, j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
          have hc : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
          simp; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨r₀, _, hr₀⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr₀
        exact ⟨r₀, hr₀.1, hr₀.2⟩
      rcases hne_ex with ⟨r₀, hr₀i, hr₀j⟩
      let S := {r : Fin k // r ≠ j ∧ r ≠ r₀}
      have hcardS : Fintype.card S = k - 2 := by
        have heq : (Finset.univ.filter fun r : Fin k => r ≠ j ∧ r ≠ r₀) =
            (Finset.univ \ {j, r₀}) := by
          ext r; simp [not_or]
        rw [Fintype.card_subtype, heq, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_pair hr₀j.symm, Finset.card_fin]
      refine le_trans (Fintype.card_le_of_injective
        (fun f : fiber ⟨(i, j), hij⟩ => fun r : S => f.1.1 r.1) ?_) ?_
      · intro f g hfg
        apply Subtype.ext; apply Subtype.ext; funext r
        have hS : ∀ x : Fin k, x ≠ j → x ≠ r₀ → f.1.1 x = g.1.1 x :=
          fun x h1 h2 => congrFun hfg ⟨x, h1, h2⟩
        have hfi : f.1.1 i = g.1.1 i := hS i hij hr₀i.symm
        have hfj : f.1.1 j = g.1.1 j := by rw [← f.2, ← g.2, hfi]
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          apply Fin.ext
          have hfsum := f.1.2.2
          have hgsum := g.1.2.2
          rw [← Finset.add_sum_erase Finset.univ (fun x => (f.1.1 x : ℕ)) (Finset.mem_univ r)] at hfsum
          rw [← Finset.add_sum_erase Finset.univ (fun x => (g.1.1 x : ℕ)) (Finset.mem_univ r)] at hgsum
          have heqsum :
              ∑ x ∈ Finset.univ.erase r, (f.1.1 x : ℕ) =
              ∑ x ∈ Finset.univ.erase r, (g.1.1 x : ℕ) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
            by_cases hxj : x = j
            · subst hxj; exact congrArg Fin.val hfj
            · exact congrArg Fin.val (hS x hxj hxr)
          omega
        · by_cases hrj : r = j
          · subst hrj; exact hfj
          · exact hS r hrj hrr₀
      · simp [hcardS]
    · have hk2 : k = 2 := by omega
      subst hk2
      have : Subsingleton (fiber ⟨(i, j), hij⟩) := by
        refine ⟨fun f g => ?_⟩
        apply Subtype.ext; apply Subtype.ext; funext r
        dsimp only at hij
        have hf2 : (f.1.1 0 : ℕ) + (f.1.1 1 : ℕ) = n := by simpa [Fin.sum_univ_two] using f.1.2.2
        have hg2 : (g.1.1 0 : ℕ) + (g.1.1 1 : ℕ) = n := by simpa [Fin.sum_univ_two] using g.1.2.2
        have hfeq : (f.1.1 0 : ℕ) = (f.1.1 1 : ℕ) := by
          have h := congrArg Fin.val f.2; dsimp only at h
          fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> simp_all
        have hgeq : (g.1.1 0 : ℕ) = (g.1.1 1 : ℕ) := by
          have h := congrArg Fin.val g.2; dsimp only at h
          fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> simp_all
        have h0 : f.1.1 0 = g.1.1 0 := Fin.ext (by omega)
        have h1 : f.1.1 1 = g.1.1 1 := Fin.ext (by omega)
        fin_cases r
        · exact h0
        · exact h1
      have hc := Fintype.card_le_one_iff_subsingleton.mpr this
      simpa using hc
  calc Fintype.card {f : Ord k n // ¬ Function.Injective f.1}
      ≤ ∑ p : P, Fintype.card (fiber p) := hle_sum
    _ ≤ ∑ _p : P, (n + 1) ^ (k - 2) := Finset.sum_le_sum (fun p _ => hfiber p)
    _ = Fintype.card P * (n + 1) ^ (k - 2) := by simp
    _ ≤ Fintype.card (Fin k × Fin k) * (n + 1) ^ (k - 2) :=
        Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
    _ = k * k * (n + 1) ^ (k - 2) := by simp

private lemma toPart_nodup_iff {k n : ℕ} (f : Ord k n) :
    (toPart f).1.parts.Nodup ↔ Function.Injective f.1 := by
  simp only [toPart, Multiset.coe_nodup, List.nodup_ofFn]
  exact ⟨fun h i j hij => h (congrArg Fin.val hij), fun h i j hij => h (Fin.ext hij)⟩

private lemma toPart_comp_perm {k n : ℕ} (f : Ord k n) (σ : Equiv.Perm (Fin k)) :
    toPart ⟨f.1 ∘ σ, fun i => f.2.1 (σ i), by
      simpa using (Equiv.sum_comp σ (fun i => (f.1 i : ℕ))).trans f.2.2⟩ = toPart f := by
  apply Subtype.ext
  apply Nat.Partition.ext
  change Multiset.ofList (List.ofFn fun i => (f.1 (σ i) : ℕ)) =
    Multiset.ofList (List.ofFn fun i => (f.1 i : ℕ))
  have hofFn_map : ∀ g : Fin k → ℕ, Multiset.ofList (List.ofFn g) = Finset.univ.val.map g := by
    intro g
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    have huniv : Multiset.ofList (List.finRange k) = (Finset.univ : Finset (Fin k)).val := by
      apply Multiset.ext.mpr
      intro i
      rw [Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (List.nodup_finRange k)) (List.mem_finRange i),
          Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)]
    rw [huniv]
  rw [hofFn_map, hofFn_map, show (fun i => (f.1 (σ i) : ℕ)) = (fun i => (f.1 i : ℕ)) ∘ σ from rfl,
      ← Multiset.map_map]
  have hperm : Finset.univ.val.map σ = Finset.univ.val := by
    apply Multiset.ext.mpr
    intro i
    conv_lhs => rw [← σ.apply_symm_apply i]
    rw [Multiset.count_map_eq_count' σ _ σ.injective]
    simp
  rw [hperm]

private lemma card_dist_eq (k n : ℕ) :
    Fintype.card {f : Ord k n // Function.Injective f.1} =
      k.factorial * Fintype.card {π : Part k n // π.1.parts.Nodup} := by
  let Dist := {f : Ord k n // Function.Injective f.1}
  let PartDist := {π : Part k n // π.1.parts.Nodup}
  have hsurj : ∀ π : PartDist, ∃ f : Dist, toPart f.1 = π.1 := by
    intro π
    rcases toPart_surjective k n π.1 with ⟨f, hf⟩
    exact ⟨⟨f, (toPart_nodup_iff f).mp (hf ▸ π.2)⟩, hf⟩
  let s : PartDist → Dist := fun π => Classical.choose (hsurj π)
  have hs : ∀ π : PartDist, toPart (s π).1 = π.1 := fun π => Classical.choose_spec (hsurj π)
  let act : Equiv.Perm (Fin k) × PartDist → Dist := fun ⟨σ, π⟩ =>
    ⟨⟨(s π).1.1 ∘ σ, fun i => (s π).1.2.1 (σ i),
      by simpa using (Equiv.sum_comp σ (fun i => ((s π).1.1 i : ℕ))).trans (s π).1.2.2⟩,
     (s π).2.comp σ.injective⟩
  have hbij : Function.Bijective act := by
    constructor
    · rintro ⟨σ₁, π₁⟩ ⟨σ₂, π₂⟩ h
      have hp : π₁ = π₂ := by
        apply Subtype.ext
        have := congrArg (fun f : Dist => toPart f.1) h
        dsimp only [act] at this
        simpa only [toPart_comp_perm, hs] using this
      subst hp
      have hfun : (s π₁).1.1 ∘ σ₁ = (s π₁).1.1 ∘ σ₂ := congrArg (fun f : Dist => f.1.1) h
      have hσ : σ₁ = σ₂ := Equiv.ext fun i => (s π₁).2 (congrFun hfun i)
      subst hσ
      rfl
    · intro f
      let π : PartDist := ⟨toPart f.1, (toPart_nodup_iff f.1).mpr f.2⟩
      have hmult :
          Multiset.ofList (List.ofFn fun i => ((s π).1.1 i : ℕ)) =
          Multiset.ofList (List.ofFn fun i => (f.1.1 i : ℕ)) := by
        have := congrArg (fun p : Part k n => p.1.parts) (hs π)
        exact this
      have hex : ∀ i : Fin k, ∃ j : Fin k, (s π).1.1 j = f.1.1 i := by
        intro i
        have hmem : (f.1.1 i : ℕ) ∈ Multiset.ofList (List.ofFn fun j => ((s π).1.1 j : ℕ)) := by
          rw [hmult]
          simp
        simp only [Multiset.mem_coe, List.mem_ofFn] at hmem
        rcases hmem with ⟨j, hj⟩
        exact ⟨j, Fin.ext hj⟩
      let σfun : Fin k → Fin k := fun i => Classical.choose (hex i)
      have hσfun : ∀ i, (s π).1.1 (σfun i) = f.1.1 i := fun i => Classical.choose_spec (hex i)
      have hinj : Function.Injective σfun := fun i₁ i₂ h => by
        apply f.2
        rw [← hσfun i₁, ← hσfun i₂, h]
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hinj)
      refine ⟨(σ, π), ?_⟩
      apply Subtype.ext; apply Subtype.ext; funext i
      exact hσfun i
  rw [← Fintype.card_congr (Equiv.ofBijective act hbij), Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fin]

private lemma card_count_bounds (k n : ℕ) :
    Fintype.card (Ord k n) ≤ k.factorial * count k n +
        Fintype.card {f : Ord k n // ¬ Function.Injective f.1} ∧
    k.factorial * count k n ≤ Fintype.card (Ord k n) +
        k.factorial * Fintype.card {f : Ord k n // ¬ Function.Injective f.1} := by
  have hord : Fintype.card (Ord k n) =
      Fintype.card {f : Ord k n // Function.Injective f.1} +
      Fintype.card {f : Ord k n // ¬ Function.Injective f.1} := by
    have h1 := Fintype.card_subtype_compl (fun f : Ord k n => Function.Injective f.1)
    have h2 := Fintype.card_subtype_le (fun f : Ord k n => Function.Injective f.1)
    omega
  have hpart : count k n =
      Fintype.card {π : Part k n // π.1.parts.Nodup} +
      Fintype.card {π : Part k n // ¬ π.1.parts.Nodup} := by
    have h1 := Fintype.card_subtype_compl (fun π : Part k n => π.1.parts.Nodup)
    have h2 := Fintype.card_subtype_le (fun π : Part k n => π.1.parts.Nodup)
    change Fintype.card (Part k n) =
      Fintype.card {π : Part k n // π.1.parts.Nodup} +
      Fintype.card {π : Part k n // ¬ π.1.parts.Nodup}
    omega
  have hdist := card_dist_eq k n
  have hdup : Fintype.card {π : Part k n // ¬ π.1.parts.Nodup} ≤
      Fintype.card {f : Ord k n // ¬ Function.Injective f.1} := by
    refine Fintype.card_le_of_surjective
      (fun f : {f : Ord k n // ¬ Function.Injective f.1} =>
        ⟨toPart f.1, fun h => f.2 ((toPart_nodup_iff f.1).mp h)⟩) ?_
    intro π
    rcases toPart_surjective k n π.1 with ⟨f, hf⟩
    exact ⟨⟨f, fun h => π.2 (hf ▸ (toPart_nodup_iff f).mpr h)⟩, Subtype.ext hf⟩
  constructor
  · rw [hord, hdist, hpart, Nat.mul_add]
    omega
  · rw [hord, hdist, hpart, Nat.mul_add]
    have := Nat.mul_le_mul_left k.factorial hdup
    omega

private lemma tendsto_choose_ratio (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ((n - k - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) /
        (n : ℝ) ^ (k - 1)) atTop (nhds 1) := by
  have heq :
      (fun n : ℕ => ((n - k - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) /
          (n : ℝ) ^ (k - 1)) =ᶠ[atTop]
      (fun n : ℕ => ∏ t ∈ Finset.range (k - 1), (1 - ((k + 1 + t : ℕ) : ℝ) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    have hdesc : (n - k - 1).choose (k - 1) * (k - 1).factorial =
        (n - k - 1).descFactorial (k - 1) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hcast : ((n - k - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) =
        ∏ t ∈ Finset.range (k - 1), ((n - k - 1 - t : ℕ) : ℝ) := by
      exact_mod_cast hdesc.trans (Nat.descFactorial_eq_prod_range (n - k - 1) (k - 1))
    rw [hcast, show (n : ℝ) ^ (k - 1) = ∏ _t ∈ Finset.range (k - 1), (n : ℝ) by simp,
        ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hsub : ((n - k - 1 - t : ℕ) : ℝ) = (n : ℝ) - ((k + 1 + t : ℕ) : ℝ) := by
      have : k + 1 + t ≤ n := by omega
      have hnat : n - k - 1 - t = n - (k + 1 + t) := by omega
      rw [hnat, Nat.cast_sub this]
    rw [hsub, sub_div, div_self hnpos]
  refine (tendsto_congr' heq).mpr ?_
  have h1 : (1 : ℝ) = ∏ _t ∈ Finset.range (k - 1), (1 : ℝ) := by simp
  rw [h1]
  apply tendsto_finsetProd
  intro t _
  have h0 : Tendsto (fun n : ℕ => ((k + 1 + t : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub h0

private lemma tendsto_bad_ratio (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ (k - 2)) / (n : ℝ) ^ (k - 1)) atTop (nhds 0) := by
  have heq :
      (fun n : ℕ => ((n + 1 : ℝ) ^ (k - 2)) / (n : ℝ) ^ (k - 1)) =ᶠ[atTop]
      (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ (k - 2) * (1 / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hkexp : k - 1 = (k - 2) + 1 := by omega
    rw [hkexp, pow_succ, ← div_div, ← div_pow, add_div, div_self hnpos, div_eq_mul_one_div]
  refine (tendsto_congr' heq).mpr ?_
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add h0
  simpa using (hbase.pow (k - 2)).mul h0

private lemma count_one (n : ℕ) (hn : 2 ≤ n) : count 1 n = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨{n}, by intro x hx; simp at hx; omega, by simp⟩,
    by simp; omega, by simp⟩, ?_⟩
  rintro ⟨π, hno1, hcard⟩
  apply Subtype.ext
  apply Nat.Partition.ext
  rw [Multiset.card_eq_one] at hcard
  rcases hcard with ⟨a, ha⟩
  have hsum := π.parts_sum
  rw [ha, Multiset.sum_singleton] at hsum
  simp [ha, hsum]

private theorem main_proof : ∀ k : ℕ, 1 ≤ k →
    IsEquivalent atTop (fun n : ℕ => (count k n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ))) := by
  intro k hk
  by_cases hk1 : k = 1
  · subst hk1
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [count_one n hn]
  · have hk2 : 2 ≤ k := by omega
    rw [isEquivalent_iff_tendsto_one]
    · set C : ℝ := ((k.factorial : ℝ) * ((k - 1).factorial : ℝ))
      have hCpos : 0 < C := by positivity
      have hkfpos : (0 : ℝ) < k.factorial := by positivity
      have hkm1pos : (0 : ℝ) < (k - 1).factorial := by positivity
      have hratio_eq :
          (fun n : ℕ => (count k n : ℝ) / ((n : ℝ) ^ (k - 1) / C)) =
          (fun n : ℕ => (k.factorial * count k n : ℝ) * ((k - 1).factorial : ℝ) /
            (n : ℝ) ^ (k - 1)) := by
        funext n
        simp only [C]
        field_simp
      change Tendsto (fun n : ℕ => (count k n : ℝ) / ((n : ℝ) ^ (k - 1) / C)) atTop (nhds 1)
      rw [hratio_eq]
      let lo (n : ℕ) : ℝ :=
        ((n - k - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) / (n : ℝ) ^ (k - 1) -
        (k * k * (k - 1).factorial : ℝ) * ((n + 1 : ℝ) ^ (k - 2) / (n : ℝ) ^ (k - 1))
      let hi (n : ℕ) : ℝ :=
        ((n - k - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) / (n : ℝ) ^ (k - 1) +
        (k.factorial * (k * k * (k - 1).factorial) : ℝ) *
          ((n + 1 : ℝ) ^ (k - 2) / (n : ℝ) ^ (k - 1))
      have hlo : Tendsto lo atTop (nhds 1) := by
        simpa [lo] using (tendsto_choose_ratio k hk).sub
          ((tendsto_bad_ratio k hk2).const_mul (k * k * (k - 1).factorial : ℝ))
      have hhi : Tendsto hi atTop (nhds 1) := by
        simpa [hi] using (tendsto_choose_ratio k hk).add
          ((tendsto_bad_ratio k hk2).const_mul (k.factorial * (k * k * (k - 1).factorial) : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 * k)] with n hn
        have hbn := (card_count_bounds k n).1
        have hord := card_ord k n hk hn
        have hbad := card_bad_le k n hk2
        rw [hord] at hbn
        have h1 : ((n - k - 1).choose (k - 1) : ℝ) - (k * k * (n + 1) ^ (k - 2) : ℝ) ≤
            (k.factorial * count k n : ℝ) := by
          have : ((n - k - 1).choose (k - 1) : ℝ) ≤
              (k.factorial * count k n : ℝ) + (k * k * (n + 1) ^ (k - 2) : ℝ) := by
            exact_mod_cast le_trans hbn (Nat.add_le_add_left hbad _)
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1 hkm1pos.le
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (k - 1))
        dsimp only [lo]
        linarith [show (((n - k - 1).choose (k - 1) : ℝ) - (k * k * (n + 1) ^ (k - 2) : ℝ)) *
              ((k - 1).factorial : ℝ) / (n : ℝ) ^ (k - 1) =
            ((n - k - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) / (n : ℝ) ^ (k - 1) -
            (k * k * (k - 1).factorial : ℝ) * ((n + 1 : ℝ) ^ (k - 2) / (n : ℝ) ^ (k - 1)) by ring]
      · filter_upwards [eventually_ge_atTop (2 * k)] with n hn
        have hbn := (card_count_bounds k n).2
        have hord := card_ord k n hk hn
        have hbad := card_bad_le k n hk2
        rw [hord] at hbn
        have h1 : (k.factorial * count k n : ℝ) ≤
            ((n - k - 1).choose (k - 1) : ℝ) +
            (k.factorial : ℝ) * (k * k * (n + 1) ^ (k - 2) : ℝ) := by
          exact_mod_cast le_trans hbn (Nat.add_le_add_left (Nat.mul_le_mul_left _ hbad) _)
        have hmul := mul_le_mul_of_nonneg_right h1 hkm1pos.le
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (k - 1))
        dsimp only [hi]
        linarith [show (((n - k - 1).choose (k - 1) : ℝ) +
              (k.factorial : ℝ) * (k * k * (n + 1) ^ (k - 2) : ℝ)) *
              ((k - 1).factorial : ℝ) / (n : ℝ) ^ (k - 1) =
            ((n - k - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) / (n : ℝ) ^ (k - 1) +
            (k.factorial * (k * k * (k - 1).factorial) : ℝ) *
              ((n + 1 : ℝ) ^ (k - 2) / (n : ℝ) ^ (k - 1)) by ring]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity

end OMA.P_mo_426396_c2

theorem OMA.solution : type_of% @OMA.S_mo_426396_c2.main := OMA.P_mo_426396_c2.main_proof
