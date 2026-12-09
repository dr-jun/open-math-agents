import OMAStatements.S_mo_27451

/-! Source: https://mathoverflow.net/questions/27451
Credit: @dr-jun. Rescale a feasible pair to absorb all strictly positive
margins at once. In the reverse direction a common bound restores the box. -/

open OMA.S_mo_27451

namespace PeptideRatioProof

private lemma total_scale {n : ℕ} (pool : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    total pool (fun p => t * x p) = t * total pool x := by
  simp [total, Finset.mul_sum]

private lemma finite_bound {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ b : ℝ, ∀ i, f i ≤ b := by
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  exact ⟨b, fun i => hb ⟨i, rfl⟩⟩

private lemma unit_of_scale {t d : ℝ} (hd : 0 < d) (ht : 1 / d ≤ t) : 1 ≤ t * d :=
  (div_le_iff₀ hd).mp ht

private lemma sign_scale (s : Ordering) {a b c : ℝ} (hb : 0 < b)
    (h : Relation s (a / b) c) :
    ∃ B : ℝ, ∀ t ≥ B, UnitTest s (t * a - c * (t * b)) := by
  cases s with
  | lt =>
    have h' : a < c * b := (div_lt_iff₀ hb).mp h
    refine ⟨1 / (c*b-a), fun t ht => ?_⟩
    have := unit_of_scale (sub_pos.mpr h') ht
    change t * a - c * (t * b) ≤ -1
    linarith only [this]
  | eq =>
    have h' : a = c * b := (div_eq_iff hb.ne').mp h
    refine ⟨0, fun t _ => ?_⟩
    change t*a - c*(t*b) = 0
    rw [h']
    ring
  | gt =>
    have h' : c * b < a := (lt_div_iff₀ hb).mp h
    refine ⟨1 / (a-c*b), fun t ht => ?_⟩
    have := unit_of_scale (sub_pos.mpr h') ht
    change 1 ≤ t*a - c*(t*b)
    linarith only [this]

private lemma sign_unscale (s : Ordering) {a b c t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (h : UnitTest s (a - c*b)) : Relation s ((t*a)/(t*b)) c := by
  rw [mul_div_mul_left _ _ ht.ne']
  cases s with
  | lt =>
    change a-c*b ≤ -1 at h
    exact (div_lt_iff₀ hb).mpr (by linarith)
  | eq =>
    change a-c*b = 0 at h
    exact (div_eq_iff hb.ne').mpr (by linarith)
  | gt =>
    change 1 ≤ a-c*b at h
    exact (lt_div_iff₀ hb).mpr (by linarith)

private lemma test_iff {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (j : Fin n) (c : ℝ) (s : Ordering) :
    (∃ x y, Fits P r x y ∧ 0 < y j ∧ Relation s (x j / y j) c) ↔
      LinearTest P r j c s := by
  constructor
  · rintro ⟨x, y, ⟨box, rows⟩, hj, hsign⟩
    obtain ⟨B, hB⟩ := sign_scale s hj hsign
    obtain ⟨D, hD⟩ := finite_bound (fun i => 1 / total (P i) y)
    let t := max 1 (max B (max D (1 / y j)))
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have lower : max B (max D (1 / y j)) ≤ t := le_max_right ..
    have lower' := (le_max_right B (max D (1 / y j))).trans lower
    refine ⟨fun p => t*x p, fun p => t*y p, fun p =>
      ⟨mul_nonneg ht.le (box p).1.1, mul_nonneg ht.le (box p).2.1⟩,
      unit_of_scale hj ((le_max_right ..).trans lower'), ?_,
      hB t ((le_max_left ..).trans lower)⟩
    intro i
    rw [total_scale, total_scale]
    obtain ⟨positive, quotient⟩ := rows i
    refine ⟨unit_of_scale positive ((hD i).trans ((le_max_left ..).trans lower')), ?_⟩
    rw [(div_eq_iff positive.ne').mp quotient]
    ring
  · rintro ⟨X, Y, nonneg, hj, rows, sign⟩
    obtain ⟨D, hD⟩ := finite_bound (fun p => max (X p) (Y p))
    let b := max 1 D
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have invpos : 0 < b⁻¹ := inv_pos.mpr hb
    have bounded (v : ℝ) (h0 : 0 ≤ v) (hv : v ≤ D) : b⁻¹ * v ∈ Set.Icc 0 1 := by
      refine ⟨mul_nonneg invpos.le h0, ?_⟩
      rw [← div_eq_inv_mul]
      exact (div_le_one hb).mpr (hv.trans (le_max_right ..))
    refine ⟨fun p => b⁻¹ * X p, fun p => b⁻¹ * Y p, ⟨fun p =>
      ⟨bounded _ (nonneg p).1 ((le_max_left ..).trans (hD p)),
       bounded _ (nonneg p).2 ((le_max_right ..).trans (hD p))⟩, ?_⟩,
      mul_pos invpos (by linarith), sign_unscale s (by linarith) invpos sign⟩
    intro i
    rw [total_scale, total_scale]
    obtain ⟨positive, equation⟩ := rows i
    refine ⟨mul_pos invpos (by linarith), ?_⟩
    rw [mul_div_mul_left _ _ invpos.ne']
    exact (div_eq_iff (by linarith : total (P i) Y ≠ 0)).mpr equation

end PeptideRatioProof

theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  intro n m P r j c
  have test := PeptideRatioProof.test_iff P r j c
  refine ⟨test, ?_⟩
  constructor
  · rintro ⟨⟨x,y,h,hy⟩, unique⟩
    refine ⟨(test .eq).mp ⟨x,y,h,hy,unique x y h hy⟩, ?_, ?_⟩
    · intro smaller
      obtain ⟨a,b,h',hb,hs⟩ := (test .lt).mpr smaller
      exact (ne_of_lt hs) (unique a b h' hb)
    · intro larger
      obtain ⟨a,b,h',hb,hs⟩ := (test .gt).mpr larger
      exact (ne_of_gt hs) (unique a b h' hb)
  · rintro ⟨same, smaller, larger⟩
    obtain ⟨x,y,h,hy,_⟩ := (test .eq).mpr same
    refine ⟨⟨x,y,h,hy⟩, ?_⟩
    intro a b hab hb
    rcases lt_trichotomy (a j / b j) c with hl | he | hg
    · exact False.elim (smaller ((test .lt).mp ⟨a,b,hab,hb,hl⟩))
    · exact he
    · exact False.elim (larger ((test .gt).mp ⟨a,b,hab,hb,hg⟩))
