import OMAStatements.S_mo_234537_c2

namespace OMA.P_mo_234537_c2

open Filter Topology

private abbrev V : Type := ℕ →₀ ℝ
private abbrev W : Type := WeakBilin (Module.Dual.eval ℝ V)

private def toW {X : Type*} [AddCommGroup X] [Module ℝ X] :
    X ≃ₗ[ℝ] WeakBilin (Module.Dual.eval ℝ X) :=
  LinearEquiv.refl ℝ X

private lemma eval_injective (X : Type*) [AddCommGroup X] [Module ℝ X] :
    Function.Injective (Module.Dual.eval ℝ X) := by
  intro x y hxy
  let b := Module.Basis.ofVectorSpace ℝ X
  apply b.ext_elem
  intro i
  have h := LinearMap.congr_fun hxy (b.coord i)
  simpa [Module.Dual.eval_apply] using h

private lemma eval_continuous {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X →ₗ[ℝ] ℝ) : Continuous (fun x : WeakBilin (Module.Dual.eval ℝ X) => f (toW.symm x)) :=
  WeakBilin.eval_continuous (Module.Dual.eval ℝ X) f

private lemma tendsto_iff_forall_eval {X : Type*} [AddCommGroup X] [Module ℝ X]
    {α : Type*} {l : Filter α} {u : α → WeakBilin (Module.Dual.eval ℝ X)}
    {y : WeakBilin (Module.Dual.eval ℝ X)} :
    Tendsto u l (𝓝 y) ↔
      ∀ f : X →ₗ[ℝ] ℝ, Tendsto (fun a => f (toW.symm (u a))) l (𝓝 (f (toW.symm y))) := by
  exact WeakBilin.tendsto_iff_forall_eval_tendsto (Module.Dual.eval ℝ X) (eval_injective X)

private lemma mem_nhds_zero_W {U : Set W} (hU : U ∈ 𝓝 (0 : W)) :
    ∃ (F : Finset (V →ₗ[ℝ] ℝ)) (ε : ℝ), 0 < ε ∧
      ∀ x : V, (∀ f ∈ F, |f x| < ε) → toW x ∈ U := by
  rw [nhds_induced, Filter.mem_comap] at hU
  rcases hU with ⟨T, hT, hTU⟩
  have hT' : T ∈ 𝓝 (0 : Module.Dual ℝ V → ℝ) := by
    convert hT using 2
    ext y
    exact (map_zero (Module.Dual.eval ℝ V) |> fun h => congr_fun (congr_arg DFunLike.coe h) y).symm
  rw [nhds_pi, Filter.mem_pi] at hT'
  rcases hT' with ⟨I, hIfin, t, ht, hsub⟩
  refine ⟨hIfin.toFinset, ?_⟩
  have hballs : ∀ f : V →ₗ[ℝ] ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε → r ∈ t f := by
    intro f
    have hf : t f ∈ 𝓝 (0 : ℝ) := ht f
    rcases Metric.mem_nhds_iff.mp hf with ⟨ε, hε, hball⟩
    exact ⟨ε, hε, fun r hr => hball (by simpa [Real.dist_eq] using hr)⟩
  choose εf hεpos hεsub using hballs
  by_cases hne : hIfin.toFinset.Nonempty
  · refine ⟨hIfin.toFinset.inf' hne εf, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff hne).2 fun f _ => hεpos f
    · intro x hx
      apply hTU
      apply hsub
      intro f hf
      have hf' : f ∈ hIfin.toFinset := hIfin.mem_toFinset.mpr hf
      exact hεsub f (f x) (lt_of_lt_of_le (hx f hf') (Finset.inf'_le _ hf'))
  · refine ⟨1, one_pos, fun x _ => hTU (hsub fun f hf => ?_)⟩
    exact (hne ⟨f, hIfin.mem_toFinset.mpr hf⟩).elim

private def S : Set W :=
  {x : W | ∃ m : ℕ, 1 ≤ m ∧ toW.symm x 0 = 1 / (m : ℝ) ∧
    (m : ℝ) ≤ ∑ i ∈ (toW.symm x).support.erase 0, |toW.symm x i|}

private lemma zero_not_mem_S : (0 : W) ∉ S := by
  rintro ⟨m, hm, h0, _⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  rw [LinearEquiv.map_zero, Finsupp.zero_apply] at h0
  linarith

private lemma zero_mem_closure_S : (0 : W) ∈ closure S := by
  rw [mem_closure_iff_nhds]
  intro U hU
  rcases mem_nhds_zero_W hU with ⟨F, ε, hε, hFU⟩
  let Msum : ℝ := ∑ f ∈ F, |f (Finsupp.single 0 1)|
  let m : ℕ := max 1 (Nat.ceil (Msum / ε) + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hMlt : Msum / ε < (m : ℝ) := by
    have h1 : Msum / ε ≤ (Nat.ceil (Msum / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Msum / ε) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (Msum / ε) + 1)
    linarith
  let L : (Fin (F.card + 1) → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun c f => ∑ j : Fin (F.card + 1), c j * f.val (Finsupp.single (j.val + 1) 1)
      map_add' := fun c d => by
        ext f; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext f; simp [mul_assoc, Finset.mul_sum] }
  have hcard : Module.finrank ℝ (F → ℝ) < Module.finrank ℝ (Fin (F.card + 1) → ℝ) := by
    simp [Fintype.card_coe]
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨c, hLc, hcne⟩
  let w : V := ∑ j : Fin (F.card + 1), c j • Finsupp.single (j.val + 1) 1
  have hw_eval : ∀ f ∈ F, f w = 0 := by
    intro f hf
    have h0 : (∑ j : Fin (F.card + 1), c j * f (Finsupp.single (j.val + 1) 1)) = 0 :=
      congr_fun hLc ⟨f, hf⟩
    rw [show w = ∑ j : Fin (F.card + 1), c j • Finsupp.single (j.val + 1) 1 from rfl, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    exact h0
  have hw0 : w 0 = 0 := by
    simp [w, Finsupp.finsetSum_apply]
  have hw_apply : ∀ j : Fin (F.card + 1), w (j.val + 1) = c j := by
    intro j
    simp only [w, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      simp [this]
    · simp
  have hwne : w ≠ 0 := by
    intro h0
    apply hcne
    funext j
    have := congr_arg (fun v : V => v (j.val + 1)) h0
    simpa [hw_apply] using this
  have hwnonempty : (w.support.erase 0).Nonempty := by
    have hsup : w.support.Nonempty := Finsupp.support_nonempty_iff.mpr hwne
    rcases hsup with ⟨i, hi⟩
    refine ⟨i, Finset.mem_erase.mpr ⟨?_, hi⟩⟩
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hi) hw0
  let s : ℝ := ∑ i ∈ w.support.erase 0, |w i|
  have hspos : 0 < s := by
    apply Finset.sum_pos
    · intro i hi
      exact abs_pos.mpr (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hi).2)
    · exact hwnonempty
  let x : V := (1 / (m : ℝ)) • Finsupp.single 0 1 + ((m : ℝ) / s) • w
  have hx_ne : ∀ i : ℕ, i ≠ 0 → x i = ((m : ℝ) / s) * w i := by
    intro i hi0
    simp only [x, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [show (Finsupp.single 0 (1 : ℝ)) i = 0 from Finsupp.single_eq_of_ne hi0]
    ring
  refine ⟨toW x, ?_, ?_⟩
  · apply hFU
    intro f hf
    have hfx : f x = (1 / (m : ℝ)) * f (Finsupp.single 0 1) := by
      simp only [x, map_add, map_smul, hw_eval f hf, smul_eq_mul, mul_zero, add_zero]
    rw [hfx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ)), one_div_mul_eq_div]
    have hle : |f (Finsupp.single 0 1)| ≤ Msum :=
      Finset.single_le_sum (fun g _ => abs_nonneg (g (Finsupp.single 0 1))) hf
    rw [div_lt_iff₀ hmpos]
    have : Msum < (m : ℝ) * ε := by
      rwa [div_lt_iff₀ hε] at hMlt
    linarith
  · refine ⟨m, hm1, ?_, ?_⟩
    · simp [x, hw0]
    · simp only [LinearEquiv.symm_apply_apply]
      have hsupp_eq : x.support.erase 0 = w.support.erase 0 := by
        ext i
        simp only [Finset.mem_erase, Finsupp.mem_support_iff, ne_eq]
        constructor
        · rintro ⟨hi0, hxi⟩
          rw [hx_ne i hi0] at hxi
          exact ⟨hi0, right_ne_zero_of_mul hxi⟩
        · rintro ⟨hi0, hwi⟩
          refine ⟨hi0, ?_⟩
          rw [hx_ne i hi0]
          exact mul_ne_zero (by positivity) hwi
      rw [hsupp_eq]
      have hsum : ∑ i ∈ w.support.erase 0, |x i| = ((m : ℝ) / s) * s := by
        calc ∑ i ∈ w.support.erase 0, |x i|
            = ∑ i ∈ w.support.erase 0, ((m : ℝ) / s) * |w i| := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hx_ne i (Finset.mem_erase.mp hi).1, abs_mul,
                abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / s)]
          _ = ((m : ℝ) / s) * s := by rw [← Finset.mul_sum]
      rw [hsum, div_mul_cancel₀ _ (ne_of_gt hspos)]

private lemma exists_support_subset_of_tendsto (u : ℕ → V) (y : V)
    (h : ∀ f : V →ₗ[ℝ] ℝ, Tendsto (fun k => f (u k)) atTop (𝓝 (f y))) :
    ∃ N : ℕ, ∀ k, (u k).support ⊆ Finset.range N := by
  classical
  by_contra hcontra
  push Not at hcontra
  have hstep : ∀ (K M : ℕ), ∃ p : ℕ × ℕ, K < p.1 ∧ M < p.2 ∧ u p.1 p.2 ≠ 0 := by
    intro K M
    let B : ℕ := max M ((Finset.range (K + 1)).sup fun r => (u r).support.sup id) + 1
    rcases hcontra B with ⟨k, hk⟩
    rw [Finset.not_subset] at hk
    rcases hk with ⟨i, hi_sup, hi_not⟩
    have hi_ge : B ≤ i := by
      simpa [Finset.mem_range, not_lt] using hi_not
    have hi_gt_M : M < i := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hi_ge
    have hk_gt_K : K < k := by
      by_contra hle
      push Not at hle
      have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have h1 : i ≤ (u k).support.sup id := Finset.le_sup (f := id) hi_sup
      have h2 : (u k).support.sup id ≤
          (Finset.range (K + 1)).sup (fun r => (u r).support.sup id) :=
        Finset.le_sup (f := fun r => (u r).support.sup id) hk_mem
      have h3 : (Finset.range (K + 1)).sup (fun r => (u r).support.sup id) < B :=
        Nat.lt_succ_of_le (le_max_right _ _)
      omega
    exact ⟨⟨k, i⟩, hk_gt_K, hi_gt_M, Finsupp.mem_support_iff.mp hi_sup⟩
  let P (j : ℕ) (p : Fin (j + 1) → ℕ × ℕ) : Prop :=
    (∀ r, u (p r).1 (p r).2 ≠ 0) ∧
    (∀ r s, r < s → (p r).1 < (p s).1) ∧
    (∀ r s, r < s → (p r).2 < (p s).2) ∧
    (∀ r s, r < s → (u (p r).1).support.sup id < (p s).2)
  have hnext : ∀ (j : ℕ) (p : Fin (j + 1) → ℕ × ℕ), P j p →
      ∃ q : ℕ × ℕ, P (j + 1) (Fin.snoc (α := fun _ => ℕ × ℕ) p q) := by
    intro j p ⟨hne, hkmono, himono, hisup⟩
    let K := (p ⟨j, Nat.lt_succ_self j⟩).1
    let M := max (p ⟨j, Nat.lt_succ_self j⟩).2
      ((Finset.univ : Finset (Fin (j + 1))).sup fun r => (u (p r).1).support.sup id)
    rcases hstep K M with ⟨q, hqK, hqM, hqne⟩
    let p' : Fin (j + 2) → ℕ × ℕ := Fin.snoc (α := fun _ => ℕ × ℕ) p q
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · intro r
      refine Fin.lastCases (motive := fun r => u (p' r).1 (p' r).2 ≠ 0) ?_ ?_ r
      · simpa [p'] using hqne
      · intro r'; simpa [p'] using hne r'
    · intro r s
      revert r
      refine Fin.lastCases (motive := fun s => ∀ r, r < s → (p' r).1 < (p' s).1) ?_ ?_ s
      · intro r
        revert r
        refine Fin.lastCases (motive := fun r => r < Fin.last (j + 1) →
          (p' r).1 < (p' (Fin.last (j + 1))).1)
          (fun h => (lt_irrefl _ h).elim) (fun r' _ => ?_)
        simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
        have hle : (p r').1 ≤ K := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ r'.isLt) with h | h
          · have : r' = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext h
            simp [K, this]
          · exact le_of_lt (hkmono r' ⟨j, Nat.lt_succ_self j⟩ h)
        exact lt_of_le_of_lt hle hqK
      · intro s' r
        revert r
        refine Fin.lastCases (motive := fun r => r < s'.castSucc → (p' r).1 < (p' s'.castSucc).1)
          (fun h => (not_lt_of_ge (Fin.le_last _) h).elim) (fun r' h' => ?_)
        simp only [p', Fin.snoc_castSucc]
        exact hkmono r' s' (Fin.castSucc_lt_castSucc_iff.mp h')
    · intro r s
      revert r
      refine Fin.lastCases (motive := fun s => ∀ r, r < s → (p' r).2 < (p' s).2) ?_ ?_ s
      · intro r
        revert r
        refine Fin.lastCases (motive := fun r => r < Fin.last (j + 1) →
          (p' r).2 < (p' (Fin.last (j + 1))).2)
          (fun h => (lt_irrefl _ h).elim) (fun r' _ => ?_)
        simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
        have hle : (p r').2 ≤ M := by
          have h1 : (p r').2 ≤ (p ⟨j, Nat.lt_succ_self j⟩).2 := by
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ r'.isLt) with h | h
            · have : r' = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext h
              simp [this]
            · exact le_of_lt (himono r' ⟨j, Nat.lt_succ_self j⟩ h)
          exact le_trans h1 (le_max_left _ _)
        exact lt_of_le_of_lt hle hqM
      · intro s' r
        revert r
        refine Fin.lastCases (motive := fun r => r < s'.castSucc → (p' r).2 < (p' s'.castSucc).2)
          (fun h => (not_lt_of_ge (Fin.le_last _) h).elim) (fun r' h' => ?_)
        simp only [p', Fin.snoc_castSucc]
        exact himono r' s' (Fin.castSucc_lt_castSucc_iff.mp h')
    · intro r s
      revert r
      refine Fin.lastCases (motive := fun s => ∀ r, r < s →
        (u (p' r).1).support.sup id < (p' s).2) ?_ ?_ s
      · intro r
        revert r
        refine Fin.lastCases (motive := fun r => r < Fin.last (j + 1) →
          (u (p' r).1).support.sup id < (p' (Fin.last (j + 1))).2)
          (fun h => (lt_irrefl _ h).elim) (fun r' _ => ?_)
        simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
        have hle : (u (p r').1).support.sup id ≤ M :=
          le_trans (Finset.le_sup (f := fun r => (u (p r).1).support.sup id) (Finset.mem_univ r'))
            (le_max_right _ _)
        exact lt_of_le_of_lt hle hqM
      · intro s' r
        revert r
        refine Fin.lastCases (motive := fun r => r < s'.castSucc →
          (u (p' r).1).support.sup id < (p' s'.castSucc).2)
          (fun h => (not_lt_of_ge (Fin.le_last _) h).elim) (fun r' h' => ?_)
        simp only [p', Fin.snoc_castSucc]
        exact hisup r' s' (Fin.castSucc_lt_castSucc_iff.mp h')
  let pref : (j : ℕ) → {p : Fin (j + 1) → ℕ × ℕ // P j p} :=
    Nat.rec
      ⟨fun _ => (hstep 0 0).choose,
        ⟨fun _ => (hstep 0 0).choose_spec.2.2,
          fun r s h => by
            have hr : r.val = 0 := Nat.lt_one_iff.mp r.isLt
            have hs : s.val = 0 := Nat.lt_one_iff.mp s.isLt
            exact absurd (Fin.lt_def.mp h) (by omega),
          fun r s h => by
            have hr : r.val = 0 := Nat.lt_one_iff.mp r.isLt
            have hs : s.val = 0 := Nat.lt_one_iff.mp s.isLt
            exact absurd (Fin.lt_def.mp h) (by omega),
          fun r s h => by
            have hr : r.val = 0 := Nat.lt_one_iff.mp r.isLt
            have hs : s.val = 0 := Nat.lt_one_iff.mp s.isLt
            exact absurd (Fin.lt_def.mp h) (by omega)⟩⟩
      (fun j prev =>
        ⟨Fin.snoc (α := fun _ => ℕ × ℕ) prev.1 (hnext j prev.1 prev.2).choose,
          (hnext j prev.1 prev.2).choose_spec⟩)
  have hpref_agree : ∀ (j j' : ℕ) (h : j ≤ j') (r : Fin (j + 1)),
      (pref j').1 ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.add_le_add_right h 1)⟩ = (pref j).1 r := by
    intro j j' h
    induction h with
    | refl => intro r; rfl
    | @step m hm ih =>
      intro r
      have hlt : r.val < m + 1 := Nat.lt_of_lt_of_le r.isLt (Nat.add_le_add_right hm 1)
      let r' : Fin (m + 1) := ⟨r.val, hlt⟩
      have hsnoc : (pref (m + 1)).1 r'.castSucc = (pref m).1 r' := by
        change Fin.snoc (α := fun _ => ℕ × ℕ) (pref m).1 _ r'.castSucc = (pref m).1 r'
        exact Fin.snoc_castSucc (α := fun _ => ℕ × ℕ) _ _ _
      simpa [r'] using hsnoc.trans (ih r)
  let seq : ℕ → ℕ × ℕ := fun j => (pref j).1 ⟨j, Nat.lt_succ_self j⟩
  have hseq_eq : ∀ (j : ℕ) (r : Fin (j + 1)), (pref j).1 r = seq r.val := by
    intro j r
    simpa [seq] using hpref_agree r.val j (Nat.le_of_lt_succ r.isLt) ⟨r.val, Nat.lt_succ_self r.val⟩
  have hseq_ne : ∀ j : ℕ, u (seq j).1 (seq j).2 ≠ 0 :=
    fun j => (pref j).2.1 ⟨j, Nat.lt_succ_self j⟩
  have hk_strict : StrictMono (fun j => (seq j).1) := by
    intro r s hrs
    have := (pref s).2.2.1 ⟨r, Nat.lt_trans hrs (Nat.lt_succ_self s)⟩ ⟨s, Nat.lt_succ_self s⟩ hrs
    simpa [hseq_eq] using this
  have hi_strict : StrictMono (fun j => (seq j).2) := by
    intro r s hrs
    have := (pref s).2.2.2.1 ⟨r, Nat.lt_trans hrs (Nat.lt_succ_self s)⟩ ⟨s, Nat.lt_succ_self s⟩ hrs
    simpa [hseq_eq] using this
  have hi_sup : ∀ r s : ℕ, r < s → (u (seq r).1).support.sup id < (seq s).2 := by
    intro r s hrs
    have := (pref s).2.2.2.2 ⟨r, Nat.lt_trans hrs (Nat.lt_succ_self s)⟩ ⟨s, Nat.lt_succ_self s⟩ hrs
    simpa [hseq_eq] using this
  let a : ℕ → ℝ := fun j =>
    Nat.strongRecOn (motive := fun _ => ℝ) j fun k rec =>
      ((k : ℝ) - ∑ r : Fin k, u (seq k).1 (seq r.val).2 * rec r.val r.isLt) /
        u (seq k).1 (seq k).2
  have ha_eq : ∀ j : ℕ,
      a j = ((j : ℝ) - ∑ r ∈ Finset.range j, u (seq j).1 (seq r).2 * a r) /
        u (seq j).1 (seq j).2 := by
    intro j
    have h1 : a j = ((j : ℝ) - ∑ r : Fin j, u (seq j).1 (seq r.val).2 * a r.val) /
        u (seq j).1 (seq j).2 := by
      conv_lhs => unfold a; rw [Nat.strongRecOn_eq]
    rw [h1]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun r => u (seq j).1 (seq r).2 * a r) j
  let c : ℕ → ℝ := fun t => if ht : ∃ j, (seq j).2 = t then a ht.choose else 0
  have hc_seq : ∀ j : ℕ, c (seq j).2 = a j := by
    intro j
    have hex : ∃ r, (seq r).2 = (seq j).2 := ⟨j, rfl⟩
    simp only [c, dif_pos hex]
    congr 1
    exact hi_strict.injective hex.choose_spec
  let f : V →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ c
  have hf_eq : ∀ j : ℕ, f (u (seq j).1) = (j : ℝ) := by
    intro j
    have hfx : f (u (seq j).1) = ∑ t ∈ (u (seq j).1).support, u (seq j).1 t * c t := by
      simp [f, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [hfx]
    have hsub_sum : ∑ t ∈ (u (seq j).1).support, u (seq j).1 t * c t =
        ∑ r ∈ Finset.range (j + 1), u (seq j).1 (seq r).2 * a r := by
      have himg_eq : ∀ t ∈ (u (seq j).1).support,
          t ∉ (Finset.range (j + 1)).image (fun r => (seq r).2) →
          u (seq j).1 t * c t = 0 := by
        intro t ht_sup ht_not
        have hnone : ¬ ∃ r, (seq r).2 = t := by
          rintro ⟨r, rfl⟩
          by_cases hr : r < j + 1
          · exact ht_not (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩)
          · have hlt : j < r := Nat.lt_of_succ_le (Nat.le_of_not_lt hr)
            have hbig := hi_sup j r hlt
            have hle : (seq r).2 ≤ (u (seq j).1).support.sup id :=
              Finset.le_sup (f := id) ht_sup
            omega
        have hc0 : c t = 0 := by simp only [c, dif_neg hnone]
        rw [hc0, mul_zero]
      have h1 : ∑ t ∈ (u (seq j).1).support, u (seq j).1 t * c t =
          ∑ t ∈ (u (seq j).1).support ∪ (Finset.range (j + 1)).image (fun r => (seq r).2),
            u (seq j).1 t * c t := by
        apply Finset.sum_subset Finset.subset_union_left
        intro t _ ht_not
        simp [Finsupp.notMem_support_iff.mp ht_not]
      have h2 : ∑ t ∈ (u (seq j).1).support ∪ (Finset.range (j + 1)).image (fun r => (seq r).2),
            u (seq j).1 t * c t =
          ∑ t ∈ (Finset.range (j + 1)).image (fun r => (seq r).2), u (seq j).1 t * c t := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro t ht_u ht_not
        have ht_s : t ∈ (u (seq j).1).support := (Finset.mem_union.mp ht_u).resolve_right ht_not
        exact himg_eq t ht_s ht_not
      rw [h1, h2, Finset.sum_image (fun r _ s _ hrs => hi_strict.injective hrs)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hc_seq]
    rw [hsub_sum, Finset.sum_range_succ, ha_eq j, mul_div_cancel₀ _ (hseq_ne j)]
    ring
  have htend : Tendsto (fun j => f (u (seq j).1)) atTop (𝓝 (f y)) :=
    (h f).comp hk_strict.tendsto_atTop
  have htend' : Tendsto (fun j : ℕ => (j : ℝ)) atTop (𝓝 (f y)) := by
    simpa [hf_eq] using htend
  have hev : ∀ᶠ j : ℕ in atTop, (j : ℝ) < |f y| + 1 := by
    have hmem : Set.Iio (|f y| + 1) ∈ 𝓝 (f y) :=
      isOpen_Iio.mem_nhds (show f y < |f y| + 1 from lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
    exact htend'.eventually hmem
  rcases Filter.eventually_atTop.mp hev with ⟨J, hJ⟩
  have h1 : ((max J (Nat.ceil (|f y| + 1)) : ℕ) : ℝ) < |f y| + 1 :=
    hJ (max J (Nat.ceil (|f y| + 1))) (le_max_left _ _)
  have h2 : |f y| + 1 ≤ ((max J (Nat.ceil (|f y| + 1)) : ℕ) : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  exact not_lt_of_ge h2 h1

private lemma isSeqClosed_S : IsSeqClosed S := by
  intro u y hu htend
  rw [tendsto_iff_forall_eval] at htend
  let uV : ℕ → V := fun k => toW.symm (u k)
  let yV : V := toW.symm y
  rcases exists_support_subset_of_tendsto uV yV htend with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN : ∀ k, (uV k).support ⊆ Finset.range N :=
    fun k => (hN₀ k).trans (Finset.range_mono (le_max_left _ _))
  have hcoord : ∀ i : ℕ, Tendsto (fun k => uV k i) atTop (𝓝 (yV i)) := by
    intro i
    simpa [uV, yV] using htend (Finsupp.lapply i)
  have hy_supp : yV.support ⊆ Finset.range N := by
    intro i hi
    by_contra hni
    have hzero : ∀ k, uV k i = 0 := fun k =>
      Finsupp.notMem_support_iff.mp fun hik => hni (hN k hik)
    have hlim : yV i = 0 := tendsto_nhds_unique (hcoord i) (by simp [hzero])
    exact Finsupp.mem_support_iff.mp hi hlim
  have hsum_eq : ∀ v : V, v.support ⊆ Finset.range N →
      ∑ i ∈ v.support.erase 0, |v i| = ∑ i ∈ (Finset.range N).erase 0, |v i| := by
    intro v hv
    apply Finset.sum_subset (Finset.erase_subset_erase 0 hv)
    intro i hi hni
    have hns : i ∉ v.support := fun h => hni (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, h⟩)
    simp [Finsupp.notMem_support_iff.mp hns]
  let t : ℕ → ℝ := fun k => ∑ i ∈ (Finset.range N).erase 0, |uV k i|
  let tlim : ℝ := ∑ i ∈ (Finset.range N).erase 0, |yV i|
  have httend : Tendsto t atTop (𝓝 tlim) :=
    tendsto_finsetSum _ fun i _ => (hcoord i).abs
  choose mk hmk1 hmk0 hmkle using hu
  let M : ℕ := Nat.ceil (tlim + 1)
  have hmk_bdd : ∀ᶠ k in atTop, mk k ≤ M := by
    have hev : ∀ᶠ k in atTop, t k < tlim + 1 :=
      httend.eventually (isOpen_Iio.mem_nhds (lt_add_one _))
    filter_upwards [hev] with k hk
    have h1 : (mk k : ℝ) ≤ t k := by
      simpa only [t, ← hsum_eq (uV k) (hN k)] using hmkle k
    have h2 : (mk k : ℝ) ≤ (M : ℝ) := le_trans (le_of_lt (lt_of_le_of_lt h1 hk)) (Nat.le_ceil _)
    exact_mod_cast h2
  rcases Filter.eventually_atTop.mp hmk_bdd with ⟨K₀, hK₀⟩
  let g : ℕ → Fin (M + 1) :=
    fun k => ⟨mk (k + K₀), Nat.lt_succ_of_le (hK₀ (k + K₀) (Nat.le_add_left _ _))⟩
  have hfin : ∃ m : Fin (M + 1), (g ⁻¹' {m}).Infinite := by
    rcases Finite.exists_infinite_fiber g with ⟨m, hm⟩
    exact ⟨m, Set.infinite_coe_iff.mp hm⟩
  rcases hfin with ⟨mfin, hm_inf⟩
  let m₀ : ℕ := mfin.val
  have hfreq : ∃ᶠ k in atTop, mk k = m₀ := by
    rw [Filter.frequently_atTop]
    intro K
    rcases hm_inf.exists_gt K with ⟨j, hj_mem, hj_gt⟩
    refine ⟨j + K₀, by omega, ?_⟩
    exact congr_arg Fin.val hj_mem
  have hm₀_ge1 : 1 ≤ m₀ := by
    rcases hfreq.exists with ⟨k, hk⟩
    exact hk ▸ hmk1 k
  have hy0 : yV 0 = 1 / (m₀ : ℝ) := by
    by_contra hne
    have hpos : 0 < |yV 0 - 1 / (m₀ : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hev : ∀ᶠ k in atTop, |uV k 0 - yV 0| < |yV 0 - 1 / (m₀ : ℝ)| := by
      rw [Filter.eventually_atTop]
      rcases Metric.tendsto_atTop.mp (hcoord 0) _ hpos with ⟨K, hK⟩
      exact ⟨K, fun k hk => by simpa [Real.dist_eq] using hK k hk⟩
    rcases (hfreq.and_eventually hev).exists with ⟨k, hkeq, hklt⟩
    have hmki : uV k 0 = 1 / (mk k : ℝ) := hmk0 k
    rw [hmki, hkeq, abs_sub_comm] at hklt
    exact lt_irrefl _ hklt
  have hle_lim : (m₀ : ℝ) ≤ tlim := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ k in atTop, t k < (m₀ : ℝ) :=
      httend.eventually (isOpen_Iio.mem_nhds hlt)
    rcases (hfreq.and_eventually hev).exists with ⟨k, hkeq, hklt⟩
    have h1 : (mk k : ℝ) ≤ t k := by
      simpa only [t, ← hsum_eq (uV k) (hN k)] using hmkle k
    rw [hkeq] at h1
    linarith
  refine ⟨m₀, hm₀_ge1, hy0, ?_⟩
  change (m₀ : ℝ) ≤ ∑ i ∈ yV.support.erase 0, |yV i|
  rw [hsum_eq yV hy_supp]
  exact hle_lim

private lemma not_sequentialSpace_W : ¬ SequentialSpace W := by
  intro hseq
  have hcl : IsClosed S := isSeqClosed_S.isClosed
  have h0 : (0 : W) ∈ S := hcl.closure_eq ▸ zero_mem_closure_S
  exact zero_not_mem_S h0

private noncomputable def emb (n : ℕ) (v : Fin n → ℝ) : V :=
  ∑ i : Fin n, Finsupp.single i.val (v i)

private lemma emb_apply_lt (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    emb n v i.val = v i := by
  simp only [emb, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [this]
  · simp

private lemma emb_apply_ge (n : ℕ) (v : Fin n → ℝ) (m : ℕ) (hm : n ≤ m) :
    emb n v m = 0 := by
  simp only [emb, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : j.val ≠ m := by omega
  simp [this]

private lemma emb_succ_snoc (n : ℕ) (w : Fin (n + 1) → ℝ) :
    emb (n + 1) w = emb n (fun i => w i.castSucc) + Finsupp.single n (w (Fin.last n)) := by
  simp [emb, Fin.sum_univ_castSucc]

private lemma convexSequential_W : OMA.S_mo_234537_c2.ConvexSequential W := by
  intro s hconv hseq
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  let yV : V := toW.symm y
  let s' : Set V := {x : V | toW (x + yV) ∈ s}
  have hconv' : Convex ℝ s' := by
    intro x hx z hz a b ha hb hab
    change toW (a • x + b • z + yV) ∈ s
    have hEq : a • x + b • z + yV = a • (x + yV) + b • (z + yV) := by
      calc a • x + b • z + yV = a • x + b • z + (a + b) • yV := by rw [hab, one_smul]
        _ = a • (x + yV) + b • (z + yV) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hEq, map_add, map_smul, map_smul]
    exact hconv hx hz ha hb hab
  have hseq' : ∀ (u : ℕ → V) (z : V), (∀ k, u k ∈ s') →
      Tendsto (fun k => toW (u k)) atTop (𝓝 (toW z)) → z ∈ s' := by
    intro u z hu htend
    have htend' : Tendsto (fun k => toW (u k) + y) atTop (𝓝 (toW z + y)) :=
      htend.add tendsto_const_nhds
    have hmem : toW z + y ∈ s := hseq hu htend'
    simpa [s', yV, map_add] using hmem
  have h0_not : (0 : V) ∉ s' := by
    intro h0
    apply hy
    simpa [s', yV] using h0
  let Good (n : ℕ) (r : Fin n → ℝ) : Prop :=
    (∀ i, 0 < r i) ∧ ∀ v : Fin n → ℝ, ∑ i : Fin n, |v i| / r i ≤ 1 → emb n v ∉ s'
  have hnext : ∀ (n : ℕ) (r : Fin n → ℝ), Good n r →
      ∃ δ : ℝ, Good (n + 1) (Fin.snoc (α := fun _ => ℝ) r δ) := by
    intro n r ⟨hrpos, hdisj⟩
    have hδ : ∃ δ : ℝ, 0 < δ ∧
        ∀ (v : Fin n → ℝ) (t : ℝ), ∑ i : Fin n, |v i| / r i ≤ 1 → |t| ≤ δ →
          emb n v + Finsupp.single n t ∉ s' := by
      by_contra hcontra
      push Not at hcontra
      choose v t hvbnd htbnd hmem using fun k : ℕ => hcontra (1 / (k + 1 : ℝ)) (by positivity)
      let K : Set (Fin n → ℝ) := Set.univ.pi fun i => Set.Icc (-r i) (r i)
      have hKcomp : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
      have hvK : ∀ k, v k ∈ K := by
        intro k i _
        have hi : |v k i| / r i ≤ 1 :=
          le_trans
            (Finset.single_le_sum (f := fun j => |v k j| / r j)
              (fun j _ => div_nonneg (abs_nonneg _) (le_of_lt (hrpos j)))
              (Finset.mem_univ i))
            (hvbnd k)
        have hle : |v k i| ≤ r i := (div_le_one (hrpos i)).mp hi
        exact abs_le.mp hle
      rcases hKcomp.tendsto_subseq hvK with ⟨v₀, _, φ, hφ, hvtend⟩
      have httend : Tendsto (fun k => t (φ k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun k => 1 / ((φ k : ℝ) + 1))
          (fun k => norm_nonneg _) (fun k => ?_) ?_
        · simpa [Real.norm_eq_abs] using htbnd (φ k)
        · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have hv₀_bnd : ∑ i : Fin n, |v₀ i| / r i ≤ 1 := by
        have ht : Tendsto (fun k => ∑ i : Fin n, |v (φ k) i| / r i) atTop
            (𝓝 (∑ i : Fin n, |v₀ i| / r i)) :=
          tendsto_finsetSum _ fun i _ =>
            ((tendsto_pi_nhds.mp hvtend i).abs).div_const (r i)
        exact le_of_tendsto ht (Eventually.of_forall fun k => hvbnd (φ k))
      have hwtend : Tendsto (fun k => toW (emb n (v (φ k)) + Finsupp.single n (t (φ k))))
          atTop (𝓝 (toW (emb n v₀))) := by
        rw [tendsto_iff_forall_eval]
        intro f
        have hsm : ∀ (m : ℕ) (a : ℝ), Finsupp.single m a = a • Finsupp.single m (1 : ℝ) :=
          fun m a => by simp [Finsupp.smul_single]
        have hfeq : ∀ k, f (emb n (v (φ k)) + Finsupp.single n (t (φ k))) =
            (∑ i : Fin n, v (φ k) i * f (Finsupp.single i.val 1)) +
              t (φ k) * f (Finsupp.single n 1) := by
          intro k
          rw [map_add]
          congr 1
          · rw [emb, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsm i.val (v (φ k) i), map_smul, smul_eq_mul]
          · rw [hsm n (t (φ k)), map_smul, smul_eq_mul]
        have hf0 : f (emb n v₀) =
            (∑ i : Fin n, v₀ i * f (Finsupp.single i.val 1)) + 0 * f (Finsupp.single n 1) := by
          rw [zero_mul, add_zero, emb, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsm i.val (v₀ i), map_smul, smul_eq_mul]
        simp_rw [LinearEquiv.symm_apply_apply, hfeq, hf0]
        exact (tendsto_finsetSum _ fun i _ =>
          (tendsto_pi_nhds.mp hvtend i).mul_const _).add (httend.mul_const _)
      have hv₀_mem : emb n v₀ ∈ s' := hseq' _ _ (fun k => hmem (φ k)) hwtend
      exact hdisj v₀ hv₀_bnd hv₀_mem
    rcases hδ with ⟨δ, hδpos, hδdisj⟩
    refine ⟨δ, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (motive := fun i => 0 < Fin.snoc (α := fun _ => ℝ) r δ i)
        (by simpa using hδpos) (fun j => by simpa using hrpos j) i
    · intro w hw
      rw [Fin.sum_univ_castSucc] at hw
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hw
      have h1 : ∑ i : Fin n, |w i.castSucc| / r i ≤ 1 := by
        have hnn : 0 ≤ |w (Fin.last n)| / δ := div_nonneg (abs_nonneg _) (le_of_lt hδpos)
        linarith
      have h2 : |w (Fin.last n)| ≤ δ := by
        have hnn : 0 ≤ ∑ i : Fin n, |w i.castSucc| / r i :=
          Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (le_of_lt (hrpos i))
        exact (div_le_one hδpos).mp (by linarith)
      rw [emb_succ_snoc]
      exact hδdisj (fun i => w i.castSucc) (w (Fin.last n)) h1 h2
  let pref : (n : ℕ) → {r : Fin n → ℝ // Good n r} :=
    Nat.rec
      ⟨Fin.elim0, ⟨fun i => i.elim0, fun v _ => by simpa [emb] using h0_not⟩⟩
      (fun n prev => ⟨Fin.snoc (α := fun _ => ℝ) prev.1 (hnext n prev.1 prev.2).choose,
        (hnext n prev.1 prev.2).choose_spec⟩)
  have hpref_agree : ∀ (n m : ℕ) (h : n ≤ m) (i : Fin n),
      (pref m).1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ = (pref n).1 i := by
    intro n m h
    induction h with
    | refl => intro i; rfl
    | @step k hk ih =>
      intro i
      let i' : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
      have hsnoc : (pref (k + 1)).1 i'.castSucc = (pref k).1 i' := by
        change Fin.snoc (α := fun _ => ℝ) (pref k).1 _ i'.castSucc = (pref k).1 i'
        exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
      simpa [i'] using hsnoc.trans (ih i)
  let ε : ℕ → ℝ := fun i => (pref (i + 1)).1 ⟨i, Nat.lt_succ_self i⟩
  have hε_eq : ∀ (n : ℕ) (i : Fin n), (pref n).1 i = ε i.val := by
    intro n i
    simpa [ε] using hpref_agree (i.val + 1) n i.isLt ⟨i.val, Nat.lt_succ_self i.val⟩
  have hεpos : ∀ i : ℕ, 0 < ε i := fun i => (pref (i + 1)).2.1 ⟨i, Nat.lt_succ_self i⟩
  let p : V → ℝ := fun x => ∑ i ∈ x.support, |x i| / ε i
  have hp_zero : p 0 = 0 := by simp [p]
  have hp_sub : ∀ (x : V) (S : Finset ℕ), x.support ⊆ S → p x = ∑ i ∈ S, |x i| / ε i := by
    intro x S hxS
    apply Finset.sum_subset hxS
    intro i _ hni
    simp [Finsupp.notMem_support_iff.mp hni]
  have hp_add : ∀ x z : V, p (x + z) ≤ p x + p z := by
    intro x z
    let S := x.support ∪ z.support
    have hxz : (x + z).support ⊆ S := Finsupp.support_add
    rw [hp_sub (x + z) S hxz, hp_sub x S Finset.subset_union_left,
      hp_sub z S Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finsupp.add_apply, ← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (le_of_lt (hεpos i))
  have hp_smul : ∀ (a : ℝ) (x : V), p (a • x) = |a| * p x := by
    intro a x
    by_cases ha : a = 0
    · simp [ha, hp_zero]
    · have hsupp : (a • x).support = x.support := by
        ext i; simp [Finsupp.mem_support_iff, ha]
      simp only [p, hsupp, Finsupp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  let U : Set V := {x : V | p x < 1}
  have hU_disj : Disjoint U s' := by
    rw [Set.disjoint_left]
    intro x hxU hxs'
    let n : ℕ := x.support.sup id + 1
    have hxn : x.support ⊆ Finset.range n := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    let v : Fin n → ℝ := fun i => x i.val
    have hemb_eq : emb n v = x := by
      ext m
      by_cases hm : m < n
      · exact emb_apply_lt n v ⟨m, hm⟩
      · rw [emb_apply_ge n v m (Nat.le_of_not_lt hm)]
        symm
        exact Finsupp.notMem_support_iff.mp fun hms => hm (Finset.mem_range.mp (hxn hms))
    have hsum_le : ∑ i : Fin n, |v i| / (pref n).1 i ≤ 1 := by
      have : ∑ i : Fin n, |v i| / (pref n).1 i = ∑ i ∈ Finset.range n, |x i| / ε i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by simp [v, hε_eq]
      rw [this, ← hp_sub x (Finset.range n) hxn]
      exact le_of_lt hxU
    exact (pref n).2.2 v hsum_le (hemb_eq.symm ▸ hxs')
  have hU_conv : Convex ℝ U := by
    intro x hx z hz a b ha hb hab
    change p (a • x + b • z) < 1
    calc p (a • x + b • z)
        ≤ p (a • x) + p (b • z) := hp_add _ _
      _ = |a| * p x + |b| * p z := by rw [hp_smul, hp_smul]
      _ = a * p x + b * p z := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            simp [ha0, hb1]; exact hz
          · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * p x < a * 1 := mul_lt_mul_of_pos_left hx hapos
            have h2 : b * p z ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hz) hb
            linarith
      _ = 1 := by linarith
  have hp_neg : ∀ x : V, p (-x) = p x := fun x => by
    simpa [neg_one_smul] using hp_smul (-1) x
  have hsep : ∃ (f : V →ₗ[ℝ] ℝ) (u : ℝ), (∀ a ∈ U, f a < u) ∧ ∀ b ∈ s', u ≤ f b := by
    let pSem : Seminorm ℝ V :=
      { toFun := p
        map_zero' := hp_zero
        add_le' := hp_add
        neg' := hp_neg
        smul' := hp_smul }
    let : SeminormedAddCommGroup V := pSem.toAddGroupSeminorm.toSeminormedAddCommGroup
    let : NormedSpace ℝ V :=
      { toModule := inferInstance
        norm_smul_le := fun a x => by
          change p (a • x) ≤ ‖a‖ * p x
          rw [hp_smul, Real.norm_eq_abs] }
    have hU_open : IsOpen U := by
      have : U = Metric.ball (0 : V) 1 := by
        ext x
        simp only [U, Metric.mem_ball, Set.mem_ofPred_eq, dist_zero_right]
        rfl
      rw [this]
      exact Metric.isOpen_ball
    rcases geometric_hahn_banach_open hU_conv hU_open hconv' hU_disj with ⟨f, u, hfu, hfs⟩
    exact ⟨f.toLinearMap, u, hfu, hfs⟩
  rcases hsep with ⟨f, u, hfu, hfs⟩
  have h0u : 0 < u := by
    have := hfu 0 (by simp [U, hp_zero])
    simpa using this
  have hopen : IsOpen {x : W | f (toW.symm (x - y)) < u} := by
    have hcont : Continuous (fun x : W => f (toW.symm (x - y))) :=
      (eval_continuous f).comp (continuous_sub_right y)
    exact isOpen_Iio.preimage hcont
  have hymem : y ∈ {x : W | f (toW.symm (x - y)) < u} := by
    change f (toW.symm (y - y)) < u
    rw [sub_self, map_zero, map_zero]
    exact h0u
  have hsub : {x : W | f (toW.symm (x - y)) < u} ⊆ sᶜ := by
    intro x hx hxs
    have hxs' : toW.symm (x - y) ∈ s' := by simpa [s', yV, map_add] using hxs
    exact not_lt_of_ge (hfs (toW.symm (x - y)) hxs') hx
  exact Filter.mem_of_superset (hopen.mem_nhds hymem) hsub

private theorem part2.{u} (X : Type u) [AddCommGroup X] [Module ℝ X]
    (hrank : Module.rank ℝ X = Cardinal.aleph0) :
    OMA.S_mo_234537_c2.ConvexSequential (WeakBilin (Module.Dual.eval ℝ X)) ∧
    ¬ SequentialSpace (WeakBilin (Module.Dual.eval ℝ X)) := by
  let b := Module.Basis.ofVectorSpace ℝ X
  have hcard : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ X) = Cardinal.aleph0 := by
    rw [b.mk_eq_rank'', hrank]
  have hcard' : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ X) = Cardinal.mk (ULift.{u} ℕ) := by
    rw [hcard, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  rcases Cardinal.eq.mp hcard' with ⟨eIdx⟩
  let e : X ≃ₗ[ℝ] V := (b.reindex (eIdx.trans Equiv.ulift)).repr
  let eW : WeakBilin (Module.Dual.eval ℝ X) ≃ₗ[ℝ] W := (toW.symm.trans e).trans toW
  have hcont_e : Continuous eW := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_forall_eval]
    intro f
    exact (eval_continuous (f.comp e.toLinearMap)).continuousAt
  have hcont_symm : Continuous eW.symm := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt, tendsto_iff_forall_eval]
    intro f
    exact (eval_continuous (f.comp e.symm.toLinearMap)).continuousAt
  let h : WeakBilin (Module.Dual.eval ℝ X) ≃ₜ W :=
    { toEquiv := eW.toEquiv
      continuous_toFun := hcont_e
      continuous_invFun := hcont_symm }
  constructor
  · intro s hs_conv hs_seq
    have hpre_conv : Convex ℝ (h.symm ⁻¹' s) := by
      intro x hx z hz a b ha hb hab
      change eW.symm (a • x + b • z) ∈ s
      rw [map_add, map_smul, map_smul]
      exact hs_conv hx hz ha hb hab
    have hpre_seq : IsSeqClosed (h.symm ⁻¹' s) := hs_seq.preimage h.symm.continuous.seqContinuous
    have hpre_cl : IsClosed (h.symm ⁻¹' s) := convexSequential_W _ hpre_conv hpre_seq
    have hs_eq : s = h ⁻¹' (h.symm ⁻¹' s) := by ext x; simp
    rw [hs_eq]
    exact hpre_cl.preimage h.continuous
  · intro hseqX
    apply not_sequentialSpace_W
    refine ⟨fun t ht => ?_⟩
    have hpre_seq : IsSeqClosed (h ⁻¹' t) := ht.preimage h.continuous.seqContinuous
    have hpre_cl : IsClosed (h ⁻¹' t) := hpre_seq.isClosed
    have ht_eq : t = h.symm ⁻¹' (h ⁻¹' t) := by ext v; simp
    rw [ht_eq]
    exact hpre_cl.preimage h.symm.continuous

end OMA.P_mo_234537_c2

theorem OMA.solution : type_of% @OMA.S_mo_234537_c2.main := by
  refine ⟨⟨OMA.P_mo_234537_c2.W, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, OMA.P_mo_234537_c2.convexSequential_W,
    OMA.P_mo_234537_c2.not_sequentialSpace_W⟩, ?_⟩
  · intro f
    exact OMA.P_mo_234537_c2.eval_continuous f
  · intro X _ _ hrank
    exact OMA.P_mo_234537_c2.part2 X hrank
