import OMAStatements.S_mo_459853

theorem OMA.solution : type_of% @OMA.S_mo_459853.main := by
  open Polynomial Filter Topology OMA.S_mo_459853 in
  intro n x hx
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · intro i; simp [Close]
    · intro i j h
      dsimp only [Close] at h ⊢
      rw [show x j - x i = -(x i - x j) by ring]
      exact h.neg_right
    · intro i j l hij hjl
      dsimp only [Close] at hij hjl ⊢
      rw [show x i - x l = (x i - x j) + (x j - x l) by ring]
      exact dvd_add hij hjl
  · intro i j; simp [Close]
  · intro k i j h
    exact (pow_dvd_pow X (Nat.le_succ k)).trans h
  · let N : ℕ := (Finset.univ.sup fun i : Fin n => (x i).natDegree) + 1
    refine ⟨N, fun i j h => ?_⟩
    by_contra hne
    have hsub_ne : x i - x j ≠ 0 := sub_ne_zero.mpr (fun he => hne (hx he))
    obtain ⟨q, hq⟩ := h
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hsub_ne)
    have hdeg_ge : N ≤ (x i - x j).natDegree := by
      rw [hq, Polynomial.natDegree_mul (pow_ne_zero N Polynomial.X_ne_zero) hq_ne,
        Polynomial.natDegree_X_pow]
      omega
    have hdeg_le : (x i - x j).natDegree ≤ Finset.univ.sup fun l : Fin n => (x l).natDegree := by
      refine (Polynomial.natDegree_sub_le (x i) (x j)).trans (max_le ?_ ?_)
      · exact Finset.le_sup (f := fun l : Fin n => (x l).natDegree) (Finset.mem_univ i)
      · exact Finset.le_sup (f := fun l : Fin n => (x l).natDegree) (Finset.mem_univ j)
    omega
  · intro k b i j hbi hbj
    have hbij : Close x k i j := by
      dsimp only [Close] at hbi hbj ⊢
      rw [show x i - x j = (x b - x j) - (x b - x i) by ring]
      exact dvd_sub hbj hbi
    have hdvd_iff : ∀ p : ℂ[X], X ^ k ∣ p → (X ^ (k + 1) ∣ p ↔ p.coeff k = 0) := by
      intro p hp
      constructor
      · intro h1
        exact (Polynomial.X_pow_dvd_iff.mp h1) k (Nat.lt_succ_self k)
      · intro hk
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        by_cases hlt : d < k
        · exact (Polynomial.X_pow_dvd_iff.mp hp) d hlt
        · have he : d = k := by omega
          rw [he, hk]
    dsimp only [screen, Close]
    rw [hdvd_iff (x i - x j) hbij]
    have hcoeff : (x i - x j).coeff k = (x i - x b).coeff k - (x j - x b).coeff k := by
      rw [show x i - x j = (x i - x b) - (x j - x b) by ring, Polynomial.coeff_sub]
    rw [hcoeff, sub_eq_zero]
  · intro k b c i
    dsimp only [screen]
    rw [show x i - x c = (x i - x b) - (x c - x b) by ring, Polynomial.coeff_sub]
  · intro k b i hbi
    have hbi' : X ^ k ∣ x i - x b := by
      rw [show x i - x b = -(x b - x i) by ring]
      exact hbi.neg_right
    obtain ⟨q, hq⟩ := hbi'
    have heval : ∀ᶠ t : ℂ in 𝓝[≠] 0, (x i - x b).eval t / t ^ k = q.eval t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ^ k ≠ 0 := pow_ne_zero k ht
      have h1 : (x i - x b).eval t = t ^ k * q.eval t := by
        rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [h1, mul_div_cancel_left₀ _ hne]
    have hq0 : q.eval 0 = screen x k b i := by
      dsimp only [screen]
      rw [hq, (Polynomial.coeff_zero_eq_eval_zero q).symm, Polynomial.coeff_X_pow_mul']
      simp
    have htend : Tendsto (fun t : ℂ => q.eval t) (𝓝[≠] 0) (𝓝 (q.eval 0)) :=
      (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [hq0] at htend
    exact htend.congr' (heval.mono fun _ h => h.symm)
  · intro S hS
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
    let N : ℕ := (Finset.univ.sup fun i : Fin n => (x i).natDegree) + 1
    have hnotN : ¬ ∀ i ∈ S, ∀ j ∈ S, Close x N i j := by
      intro hall
      have hsub_ne : x a - x b ≠ 0 := sub_ne_zero.mpr (fun he => hab (hx he))
      obtain ⟨q, hq⟩ := hall a ha b hb
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hsub_ne)
      have hdeg_ge : N ≤ (x a - x b).natDegree := by
        rw [hq, Polynomial.natDegree_mul (pow_ne_zero N Polynomial.X_ne_zero) hq_ne,
          Polynomial.natDegree_X_pow]
        omega
      have hdeg_le : (x a - x b).natDegree ≤ Finset.univ.sup fun l : Fin n => (x l).natDegree := by
        refine (Polynomial.natDegree_sub_le (x a) (x b)).trans (max_le ?_ ?_)
        · exact Finset.le_sup (f := fun l : Fin n => (x l).natDegree) (Finset.mem_univ a)
        · exact Finset.le_sup (f := fun l : Fin n => (x l).natDegree) (Finset.mem_univ b)
      omega
    have hex : ∃ m : ℕ, ¬ ∀ i ∈ S, ∀ j ∈ S, Close x m i j := ⟨N, hnotN⟩
    classical
    let m := Nat.find hex
    have hm_spec : ¬ ∀ i ∈ S, ∀ j ∈ S, Close x m i j := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hm_spec
      exact hm_spec fun _ _ _ _ => by simp [Close]
    let k := m - 1
    have hmk : m = k + 1 := by omega
    have hk_all : ∀ i ∈ S, ∀ j ∈ S, Close x k i j := by
      by_contra hnot
      exact absurd (Nat.find_min' hex hnot) (by omega)
    have hk_not : ∃ i ∈ S, ∃ j ∈ S, ¬ Close x (k + 1) i j := by
      rw [hmk] at hm_spec
      push Not at hm_spec
      exact hm_spec
    refine ⟨k, ⟨hk_all, hk_not⟩, ?_⟩
    rintro k' ⟨hk'_all, i, hi, j, hj, hnot'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot' (pow_dvd_pow X (Nat.succ_le_of_lt hlt) |>.trans (hk_all i hi j hj))
    · obtain ⟨i', hi', j', hj', hnotk⟩ := hk_not
      exact hnotk (pow_dvd_pow X (Nat.succ_le_of_lt hgt) |>.trans (hk'_all i' hi' j' hj'))
