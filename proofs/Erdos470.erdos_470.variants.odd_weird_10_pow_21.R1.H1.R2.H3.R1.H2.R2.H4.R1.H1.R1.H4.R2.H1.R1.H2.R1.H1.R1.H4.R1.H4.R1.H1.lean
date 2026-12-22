import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1
-- Credit: @dr-jun
-- Proof: Half-range divisor-sum completeness for n = 315 * R, R = 197 * q0^f0 * q1^f1 * q2^f2
-- (199 <= q0 < q1 < q2, f0, f1, f2 >= 1).
--   1. Proper-divisor deficiency kills q0 in {199, 211}; abundance gives 223 <= q0 <= 664, q1 <= 170200,
--      and (for q0 >= 227) q1 <= 21945; n < 10^21 gives q2 <= 565000 whenever f2 >= 2 (and q2 <= 287000
--      via deficiency of 62055 * q0^f0 * q1^f1).
--   2. Using S315Lo = [0, 306] \ {2} (all subset sums of 315.divisors, max gap 2):
--      base layer D315 * {1, 197, q0} covers [3, 624*(1+197+q0) - 3] (and 624 >= 306).
--   3. Every subsequent proper divisor d of R satisfies d + 3 <= 153 * sum_{y | R, y < d} y, so greedy
--      folding with S315Lo covers [3, 306 * (sigma(R) - R) - 3].
--   4. Upper bound sigma(R)/R < (198/197)*(223/222)*(227/226)*(229/228) < 324/318 gives
--      E = sigma(n) - 2n = 624*(sigma(R) - R) - 6*R <= 306*(sigma(R) - R) - 3, and 3 | E, E >= 1 give 3 <= E.

namespace Erdos470_315_197

private def S315Good (s : ℕ) : Prop :=
  s ≤ 624 ∧ s ≠ 2 ∧ s ≠ 307 ∧ s ≠ 310 ∧ s ≠ 311 ∧ s ≠ 312 ∧ s ≠ 313 ∧ s ≠ 314 ∧ s ≠ 317 ∧ s ≠ 622

private lemma S315Good_symm {s : ℕ} (h : S315Good s) : S315Good (624 - s) := by
  unfold S315Good at *; omega

private lemma S315Good_of_lo {s : ℕ} (hs : s ≤ 306) (h2 : s ≠ 2) : S315Good s := by
  unfold S315Good; omega

private def SubSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ d ∈ T, d = x

private lemma subSum_insert {S : Finset ℕ} {a x : ℕ} (ha : a ∉ S) :
    SubSum S x → SubSum (insert a S) x := by
  rintro ⟨T, hT, rfl⟩
  exact ⟨T, hT.trans (Finset.subset_insert a S), rfl⟩

private lemma subSum_insert_add {S : Finset ℕ} {a x : ℕ} (ha : a ∉ S) :
    SubSum S x → SubSum (insert a S) (x + a) := by
  rintro ⟨T, hT, rfl⟩
  have haT : a ∉ T := fun h => ha (hT h)
  refine ⟨insert a T, Finset.insert_subset_insert a hT, ?_⟩
  rw [Finset.sum_insert haT, add_comm]

private lemma subSum_union_add {S U : Finset ℕ} {x y : ℕ} (hd : Disjoint S U)
    (hx : SubSum S x) (hy : SubSum U y) : SubSum (S ∪ U) (x + y) := by
  rcases hx with ⟨T₁, hT₁, rfl⟩
  rcases hy with ⟨T₂, hT₂, rfl⟩
  refine ⟨T₁ ∪ T₂, Finset.union_subset_union hT₁ hT₂, ?_⟩
  exact Finset.sum_union (hd.mono hT₁ hT₂)

private lemma subSum_image_mul {S : Finset ℕ} {r x : ℕ} (hr : 0 < r)
    (hx : SubSum S x) : SubSum (S.image (· * r)) (x * r) := by
  rcases hx with ⟨T, hT, rfl⟩
  refine ⟨T.image (· * r), Finset.image_subset_image hT, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hr h), Finset.sum_mul]

private lemma subSum_step_gap2 {S : Finset ℕ} {a b : ℕ} (ha : a ∉ S)
    (hS : ∀ y, y ≤ b → y ≠ 2 → y ≠ b - 2 → SubSum S y)
    (ha_lo : 4 ≤ a) (ha_hi : a + 5 ≤ b) :
    ∀ y, y ≤ b + a → y ≠ 2 → y ≠ b + a - 2 → SubSum (insert a S) y := by
  intro y hy h2 htop
  by_cases hA : y ≤ b ∧ y ≠ b - 2
  · exact subSum_insert ha (hS y hA.1 h2 hA.2)
  · by_cases hB : a ≤ y ∧ y - a ≤ b ∧ y - a ≠ 2 ∧ y - a ≠ b - 2
    · have := subSum_insert_add ha (hS (y - a) hB.2.1 hB.2.2.1 hB.2.2.2)
      rwa [Nat.sub_add_cancel hB.1] at this
    · omega

private lemma subSum_309 (x : ℕ) (hx : x ≤ 309) (h2 : x ≠ 2) (h307 : x ≠ 307) :
    SubSum ({1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} : Finset ℕ) x := by
  let S0 : Finset ℕ := {1, 3, 5, 7, 9}
  have hS0 : ∀ y, y ≤ 25 → y ≠ 2 → y ≠ 23 → SubSum S0 y := by
    intro y hy h2' h23
    have hcov : ∀ z ≤ 25, z ≠ 2 → z ≠ 23 →
        ∃ b1 b3 b5 b7 b9 : Bool,
          b1.toNat + 3 * b3.toNat + 5 * b5.toNat + 7 * b7.toNat + 9 * b9.toNat = z := by
      decide
    obtain ⟨b1, b3, b5, b7, b9, hz⟩ := hcov y hy h2' h23
    refine ⟨(if b1 then {1} else ∅) ∪ (if b3 then {3} else ∅) ∪ (if b5 then {5} else ∅) ∪
            (if b7 then {7} else ∅) ∪ (if b9 then {9} else ∅), ?_, ?_⟩
    · cases b1 <;> cases b3 <;> cases b5 <;> cases b7 <;> cases b9 <;> decide
    · cases b1 <;> cases b3 <;> cases b5 <;> cases b7 <;> cases b9 <;>
        (simp only [↓reduceIte, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true,
          Finset.empty_union, Finset.union_empty] at hz ⊢;
         repeat rw [Finset.sum_union (by decide)]
         simp only [Finset.sum_empty, Finset.sum_singleton]; omega)
  have h1 := subSum_step_gap2 (S := S0) (a := 15) (b := 25) (by decide) hS0 (by omega) (by omega)
  have h2' := subSum_step_gap2 (S := insert 15 S0) (a := 21) (b := 40) (by decide) h1 (by omega) (by omega)
  have h3 := subSum_step_gap2 (S := insert 21 (insert 15 S0)) (a := 35) (b := 61) (by decide) h2' (by omega) (by omega)
  have h4 := subSum_step_gap2 (S := insert 35 (insert 21 (insert 15 S0))) (a := 45) (b := 96) (by decide) h3 (by omega) (by omega)
  have h5 := subSum_step_gap2 (S := insert 45 (insert 35 (insert 21 (insert 15 S0)))) (a := 63) (b := 141) (by decide) h4 (by omega) (by omega)
  have h6 := subSum_step_gap2 (S := insert 63 (insert 45 (insert 35 (insert 21 (insert 15 S0))))) (a := 105) (b := 204) (by decide) h5 (by omega) (by omega)
  have hset : insert 105 (insert 63 (insert 45 (insert 35 (insert 21 (insert 15 S0))))) =
      ({1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} : Finset ℕ) := by decide
  rw [← hset]
  exact h6 x hx h2 h307

private lemma divs_315_eq :
    (315 : ℕ).divisors = insert 315 ({1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} : Finset ℕ) := by
  decide

private lemma subSum_315_of_good {s : ℕ} (hs : S315Good s) : SubSum (315 : ℕ).divisors s := by
  rw [divs_315_eq]
  have hnot : (315 : ℕ) ∉ ({1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105} : Finset ℕ) := by decide
  unfold S315Good at hs
  by_cases hle : s ≤ 309
  · exact subSum_insert hnot (subSum_309 s hle hs.2.1 hs.2.2.1)
  · have hge : 315 ≤ s := by omega
    have := subSum_insert_add hnot (subSum_309 (s - 315) (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel hge] at this

private def pair197 (y : ℕ) : Prop :=
  ∃ s0 s1 : ℕ, S315Good s0 ∧ S315Good s1 ∧ s0 + 197 * s1 = y

private lemma pair197_symm {y : ℕ} (h : pair197 y) : pair197 (624 * 198 - y) := by
  rcases h with ⟨s0, s1, h0, h1, heq⟩
  have hle0 := h0.1; have hle1 := h1.1
  refine ⟨624 - s0, 624 - s1, S315Good_symm h0, S315Good_symm h1, ?_⟩
  omega

private lemma pair197_lo {y : ℕ} (hlo : 3 ≤ y) (hhi : y ≤ 61494) : pair197 y := by
  set q := y / 197
  set r := y % 197
  have hy_eq : y = r + 197 * q := by
    have := (Nat.mod_add_div y 197).symm; omega
  have hr_lt : r < 197 := Nat.mod_lt y (by norm_num)
  have hq_le : q ≤ 312 := by omega
  by_cases h1 : q ≤ 309 ∧ q ≠ 2 ∧ q ≠ 307 ∧ r ≠ 2
  · refine ⟨r, q, ?_, ?_, hy_eq.symm⟩ <;> (unfold S315Good; omega)
  by_cases h2 : 1 ≤ q ∧ q - 1 ≤ 309 ∧ q - 1 ≠ 2 ∧ q - 1 ≠ 307 ∧
      r + 197 ≠ 307 ∧ r + 197 ≠ 310 ∧ r + 197 ≠ 311 ∧ r + 197 ≠ 312 ∧ r + 197 ≠ 313 ∧
      r + 197 ≠ 314 ∧ r + 197 ≠ 317
  · refine ⟨r + 197, q - 1, ?_, ?_, by omega⟩ <;> (unfold S315Good; omega)
  by_cases h3 : 2 ≤ q ∧ q - 2 ≤ 309 ∧ q - 2 ≠ 2 ∧ q - 2 ≠ 307
  · refine ⟨r + 394, q - 2, ?_, ?_, by omega⟩ <;> (unfold S315Good; omega)
  by_cases h4 : 3 ≤ q ∧ 309 ≤ q ∧ r + 197 * (q - 309) ≤ 624 ∧
      r + 197 * (q - 309) ≠ 307 ∧ r + 197 * (q - 309) ≠ 310 ∧ r + 197 * (q - 309) ≠ 311 ∧
      r + 197 * (q - 309) ≠ 312 ∧ r + 197 * (q - 309) ≠ 313 ∧ r + 197 * (q - 309) ≠ 314 ∧
      r + 197 * (q - 309) ≠ 317 ∧ r + 197 * (q - 309) ≠ 622
  · refine ⟨r + 197 * (q - 309), 309, ?_, ?_, by omega⟩ <;> (unfold S315Good; omega)
  · refine ⟨r + 197 * (q - 308), 308, ?_, ?_, by omega⟩ <;> (unfold S315Good; omega)

private def base197 (q0 x : ℕ) : Prop :=
  ∃ s0 s1 s2 : ℕ, S315Good s0 ∧ S315Good s1 ∧ S315Good s2 ∧ s0 + 197 * s1 + q0 * s2 = x

private lemma base197_symm {q0 x : ℕ} (h : base197 q0 x) :
    base197 q0 (624 * (1 + 197 + q0) - x) := by
  rcases h with ⟨s0, s1, s2, h0, h1, h2, heq⟩
  have hle0 := h0.1; have hle1 := h1.1; have hle2 := h2.1
  have htot : x ≤ 624 * (1 + 197 + q0) := by
    calc x = s0 + 197 * s1 + q0 * s2 := heq.symm
      _ ≤ 624 + 197 * 624 + q0 * 624 :=
        Nat.add_le_add (Nat.add_le_add hle0 (Nat.mul_le_mul_left 197 hle1)) (Nat.mul_le_mul_left q0 hle2)
      _ = 624 * (1 + 197 + q0) := by ring
  refine ⟨624 - s0, 624 - s1, 624 - s2, S315Good_symm h0, S315Good_symm h1, S315Good_symm h2, ?_⟩
  zify [hle0, hle1, hle2, htot]
  have heqZ : (s0 : ℤ) + 197 * s1 + q0 * s2 = x := by exact_mod_cast heq
  linarith

private lemma base197_cover {q0 x : ℕ} (hq0_lo : 223 ≤ q0) (hq0_hi : q0 ≤ 664)
    (hx_lo : 3 ≤ x) (hx_hi : x ≤ 624 * (1 + 197 + q0) - 3) : base197 q0 x := by
  have half : ∀ y, 3 ≤ y → y ≤ 624 * (1 + 197 + q0) / 2 → base197 q0 y := by
    intro y hy1 hy2
    by_cases h1 : y ≤ 61494
    · obtain ⟨s0, s1, h0, h1', heq⟩ := pair197_lo hy1 h1
      exact ⟨s0, s1, 0, h0, h1', by unfold S315Good; omega, by omega⟩
    by_cases h2 : y ≤ 62057
    · obtain ⟨s0, s1, h0, h1', heq⟩ := pair197_lo (y := y - 3 * q0) (by omega) (by omega)
      exact ⟨s0, s1, 3, h0, h1', by unfold S315Good; omega, by omega⟩
    by_cases h3 : y ≤ 123549
    · have hp := pair197_symm (pair197_lo (y := 624 * 198 - y) (by omega) (by omega))
      rw [Nat.sub_sub_self (by omega)] at hp
      obtain ⟨s0, s1, h0, h1', heq⟩ := hp
      exact ⟨s0, s1, 0, h0, h1', by unfold S315Good; omega, by omega⟩
    · set k := (y - 10000) / q0
      have hk_lo : k * q0 ≤ y - 10000 := Nat.div_mul_le_self (y - 10000) q0
      have hk_hi : y - 10000 < (k + 1) * q0 := by
        simpa only [mul_comm] using Nat.lt_mul_div_succ (y - 10000) (by omega : 0 < q0)
      have hk_range : 170 ≤ k ∧ k ≤ 544 := by
        constructor
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < q0)).mpr (by omega)
        · have hlt : y - 10000 < q0 * 545 := by omega
          have hklt := Nat.div_lt_of_lt_mul hlt
          omega
      set s2 := if 304 ≤ k ∧ k ≤ 318 then k - 15 else k
      have hs2_le : s2 ≤ k := by dsimp only [s2]; split_ifs <;> omega
      have hs2_ge : k ≤ s2 + 15 := by dsimp only [s2]; split_ifs <;> omega
      have hs2_good : S315Good s2 := by unfold S315Good; dsimp only [s2]; split_ifs <;> omega
      have hs2_mul_le : s2 * q0 ≤ y - 10000 := (Nat.mul_le_mul_right q0 hs2_le).trans hk_lo
      have hkp1_le : (k + 1) * q0 ≤ s2 * q0 + 16 * q0 := by
        calc (k + 1) * q0 ≤ (s2 + 16) * q0 := Nat.mul_le_mul_right q0 (by omega)
          _ = s2 * q0 + 16 * q0 := by ring
      obtain ⟨s0, s1, h0, h1', heq⟩ := pair197_lo (y := y - s2 * q0) (by omega) (by omega)
      exact ⟨s0, s1, s2, h0, h1', hs2_good, by rw [mul_comm q0 s2]; omega⟩
  by_cases hle : x ≤ 624 * (1 + 197 + q0) / 2
  · exact half x hx_lo hle
  · have hcomp := half (624 * (1 + 197 + q0) - x) (by omega) (by omega)
    have hback := base197_symm hcomp
    rwa [Nat.sub_sub_self (by omega)] at hback

private lemma fold_half_step {D : Finset ℕ} {T r x : ℕ}
    (hr : 0 < r)
    (hgap : 2 * r + 6 ≤ T)
    (hcov : ∀ y, 3 ≤ y → y ≤ T - 3 → SubSum D y)
    (hd : Disjoint D ((315 : ℕ).divisors.image (· * r)))
    (hx_lo : 3 ≤ x) (hx_hi : x ≤ T + 306 * r - 3) :
    SubSum (D ∪ (315 : ℕ).divisors.image (· * r)) x := by
  have use_s : ∀ s : ℕ, s ≤ 306 → s ≠ 2 → s * r + 3 ≤ x → x ≤ s * r + (T - 3) →
      SubSum (D ∪ (315 : ℕ).divisors.image (· * r)) x := by
    intro s hs h2 hlo hhi
    have hy := hcov (x - s * r) (by omega) (by omega)
    have hsD := subSum_image_mul hr (subSum_315_of_good (S315Good_of_lo hs h2))
    have hadd := subSum_union_add hd hy hsD
    rwa [Nat.sub_add_cancel (by omega)] at hadd
  by_cases h0 : x ≤ T - 3
  · exact use_s 0 (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : x ≤ r + (T - 3)
  · exact use_s 1 (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : x ≤ 3 * r + (T - 3)
  · exact use_s 3 (by omega) (by omega) (by omega) h3
  · set t := (x - 3) / r
    by_cases ht : t ≤ 306
    · have ht_lo : t * r ≤ x - 3 := Nat.div_mul_le_self (x - 3) r
      have ht_hi : x - 3 < (t + 1) * r := by
        simpa only [mul_comm] using Nat.lt_mul_div_succ (x - 3) hr
      have ht_ge3 : 3 ≤ t := (Nat.le_div_iff_mul_le hr).mpr (by omega)
      have hrem : x - 3 < t * r + r := by rwa [add_mul, one_mul] at ht_hi
      exact use_s t ht (by omega) (by omega) (by omega)
    · have h306 : 306 * r ≤ x - 3 :=
        (Nat.mul_le_mul_right r (by omega : 306 ≤ t)).trans (Nat.div_mul_le_self (x - 3) r)
      exact use_s 306 le_rfl (by omega) (by omega) (by omega)

private lemma fold_sorted_half (base : Finset ℕ) (rs : List ℕ) (accSum T : ℕ)
    (hpos : ∀ r ∈ rs, 0 < r)
    (hpair : rs.Pairwise (· < ·))
    (hT_ge : 306 * accSum ≤ T)
    (hdisj_base : ∀ r ∈ rs, Disjoint base ((315 : ℕ).divisors.image (· * r)))
    (hdisj_rs : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ →
      Disjoint ((315 : ℕ).divisors.image (· * r₁)) ((315 : ℕ).divisors.image (· * r₂)))
    (hstep : ∀ i (hi : i < rs.length),
      rs[i] + 3 ≤ 153 * (accSum + (rs.take i).sum))
    (hcov : ∀ y, 3 ≤ y → y ≤ T - 3 → SubSum base y) :
    ∀ y, 3 ≤ y → y ≤ 306 * (accSum + rs.sum) - 3 →
      SubSum (base ∪ rs.foldr (fun r D => (315 : ℕ).divisors.image (· * r) ∪ D) ∅) y := by
  induction rs generalizing base accSum T with
  | nil =>
    intro y hy1 hy2
    simp only [List.sum_nil, add_zero, List.foldr_nil, Finset.union_empty] at hy2 ⊢
    exact hcov y hy1 (by omega)
  | cons r rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hpos hdisj_base
    have hstep0 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.sum_nil, add_zero] at hstep0
    have hgap : 2 * r + 6 ≤ T := by omega
    have hcov1 : ∀ y, 3 ≤ y → y ≤ (T + 306 * r) - 3 →
        SubSum (base ∪ (315 : ℕ).divisors.image (· * r)) y := by
      intro y hy1 hy2
      exact fold_half_step hpos.1 hgap hcov hdisj_base.1 hy1 hy2
    have hr_not_rest : ∀ r' ∈ rest, r' ≠ r := fun r' hr' =>
      ne_of_gt ((List.pairwise_cons.mp hpair).1 r' hr')
    have hdisj1 : ∀ r' ∈ rest,
        Disjoint (base ∪ (315 : ℕ).divisors.image (· * r)) ((315 : ℕ).divisors.image (· * r')) := by
      intro r' hr'
      exact Finset.disjoint_union_left.mpr
        ⟨hdisj_base.2 r' hr', hdisj_rs r (by simp) r' (by simp [hr']) (hr_not_rest r' hr').symm⟩
    have hdisj_rest : ∀ r₁ ∈ rest, ∀ r₂ ∈ rest, r₁ ≠ r₂ →
        Disjoint ((315 : ℕ).divisors.image (· * r₁)) ((315 : ℕ).divisors.image (· * r₂)) :=
      fun r₁ h1 r₂ h2 hne => hdisj_rs r₁ (by simp [h1]) r₂ (by simp [h2]) hne
    have hstep_rest : ∀ i (hi : i < rest.length),
        rest[i] + 3 ≤ 153 * ((accSum + r) + (rest.take i).sum) := by
      intro i hi
      have h := hstep (i + 1) (by simp [hi])
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at h
      linarith
    have hres := ih (base ∪ (315 : ℕ).divisors.image (· * r)) (accSum + r) (T + 306 * r)
      hpos.2 (List.pairwise_cons.mp hpair).2 (by linarith) hdisj1 hdisj_rest hstep_rest hcov1
    intro y hy1 hy2
    have hbound : y ≤ 306 * (accSum + r + rest.sum) - 3 := by
      simp only [List.sum_cons] at hy2; rwa [add_assoc]
    obtain ⟨S, hS, rfl⟩ := hres y hy1 hbound
    refine ⟨S, hS.trans ?_, rfl⟩
    intro z hz
    simp only [List.foldr_cons, Finset.mem_union] at hz ⊢
    rcases hz with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private lemma coprime_disjoint_divs {r₁ r₂ : ℕ} (hcop : (315 : ℕ).Coprime r₁)
    (hcop2 : (315 : ℕ).Coprime r₂) (hne : r₁ ≠ r₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Disjoint ((315 : ℕ).divisors.image (· * r₁)) ((315 : ℕ).divisors.image (· * r₂)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨d2, hd2, heq⟩ := Finset.mem_image.mp hx2
  have hdvd1 : d1 ∣ 315 := Nat.dvd_of_mem_divisors hd1
  have hdvd2 : d2 ∣ 315 := Nat.dvd_of_mem_divisors hd2
  have h1 : d1 ∣ d2 := (hcop2.coprime_dvd_left hdvd1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d1 r₁)
  have h2 : d2 ∣ d1 := (hcop.coprime_dvd_left hdvd2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right d2 r₂)
  have hdeq : d1 = d2 := Nat.dvd_antisymm h1 h2
  subst hdeq
  exact hne (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd1) heq.symm)

private lemma sigma_315_mul_R {R : ℕ} (hcop : (315 : ℕ).Coprime R) :
    ∑ d ∈ (315 * R).divisors, d = 624 * ∑ d ∈ R.divisors, d := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have h315 : ArithmeticFunction.sigma 1 315 = 624 := by
    rw [ArithmeticFunction.sigma_one_apply]; decide
  simp only [ArithmeticFunction.sigma_one_apply] at hm h315 ⊢
  rw [hm, h315]

private lemma sum_proper_R_eq {R : ℕ} (hR : 0 < R) :
    ∑ d ∈ R.properDivisors, d + R = ∑ d ∈ R.divisors, d := by
  have hmem : R ∈ R.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hR.ne'⟩
  have hpd : R.properDivisors = R.divisors.erase R := by
    ext d; simp [Nat.mem_properDivisors, Nat.mem_divisors, hR.ne']
    constructor
    · rintro ⟨hd, hlt⟩; exact ⟨ne_of_lt hlt, hd⟩
    · rintro ⟨hne, hd⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hR hd) hne⟩
  rw [hpd]; exact Finset.sum_erase_add _ _ hmem

private lemma list_sum_eq_toFinset_sum (l : List ℕ) (hn : l.Nodup) :
    ∑ x ∈ l.toFinset, x = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.sum_insert (by simp [ha]), ih ht, List.sum_cons]

private lemma sigma_pp_lt {p k : ℕ} (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ k) < p * p ^ k := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp k]
  have hgeom : ∀ m : ℕ, (p - 1) * ∑ i ∈ Finset.range (m + 1), p ^ i = p ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
          show p ^ (m + 1 + 1) = p ^ (m + 1) * p from pow_succ p (m + 1)]
      have hp1 : 1 ≤ p := hp.one_le
      have hpow : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp1
      have hpow2 : 1 ≤ p ^ (m + 1) * p := Nat.mul_pos hpow hp1
      zify [hp1, hpow, hpow2]; ring
  have hsum : ∑ d ∈ (Finset.range (k + 1)).map ⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩, d =
      ∑ i ∈ Finset.range (k + 1), p ^ i := by simp [Finset.sum_map]
  rw [hsum, hgeom, pow_succ]
  have : p ^ k * p = p * p ^ k := mul_comm _ _
  have : 1 ≤ p ^ k * p := Nat.mul_pos (Nat.pow_pos hp.pos) hp.pos
  omega

private lemma sigma_pp_ge_add {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k + p ^ (k - 1) ≤ ArithmeticFunction.sigma 1 (p ^ k) := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hne : p ^ k ≠ p ^ (k - 1) := fun h => by
    have := Nat.pow_right_injective hp.two_le h; omega
  have hsub : ({p ^ k, p ^ (k - 1)} : Finset ℕ) ⊆ (p ^ k).divisors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, (Nat.pow_pos hp.pos).ne'⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), (Nat.pow_pos hp.pos).ne'⟩
  have hle := Finset.sum_le_sum_of_subset (f := id) hsub
  simp only [id_eq] at hle
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hle
  exact hle

private lemma ratio_bound {c0 a0 b0 a1 b1 a2 b2 q0 q1 q2 : ℕ}
    (hb0 : 0 < b0) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h0 : q0 * b0 ≤ a0 * (q0 - 1))
    (h1 : q1 * b1 ≤ a1 * (q1 - 1))
    (h2 : q2 * b2 ≤ a2 * (q2 - 1))
    (hconst : 123552 * a0 * a1 * a2 ≤ c0 * b0 * b1 * b2) :
    ¬ (c0 * (q0 - 1) * (q1 - 1) * (q2 - 1) < 123552 * q0 * q1 * q2) := by
  intro hlt
  have hp : 0 < b0 * b1 * b2 := Nat.mul_pos (Nat.mul_pos hb0 hb1) hb2
  have m01 := Nat.mul_le_mul h0 h1
  have m012 := Nat.mul_le_mul m01 h2
  have s1 : 123552 * q0 * q1 * q2 * (b0 * b1 * b2) ≤
      123552 * (a0 * (q0 - 1)) * (a1 * (q1 - 1)) * (a2 * (q2 - 1)) := by
    have := Nat.mul_le_mul_left 123552 m012; linarith
  have s2 := Nat.mul_lt_mul_of_pos_right hlt hp
  have s3 : 123552 * (a0 * (q0 - 1)) * (a1 * (q1 - 1)) * (a2 * (q2 - 1)) ≤
      c0 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (b0 * b1 * b2) := by
    have := Nat.mul_le_mul_right ((q0 - 1) * (q1 - 1) * (q2 - 1)) hconst; linarith
  omega

private lemma factor_R {f0 f1 f2 q0 q1 q2 d : ℕ}
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 223 ≤ q0) (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hdvd : d ∣ 197 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2) :
    ∃ a b c m : ℕ, a ≤ 1 ∧ b ≤ f0 ∧ c ≤ f1 ∧ m ≤ f2 ∧
      d = 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m := by
  set R := 197 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hp197 : Nat.Prime 197 := by norm_num
  have hq0_pos : 0 < q0 := by omega
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hRpos : 0 < R :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hq0_pos _)) (pow_pos hq1_pos _)) (pow_pos hq2_pos _)
  have hd0 : d ≠ 0 := fun h => by subst h; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) hRpos.ne'
  have hle_fac := (Nat.factorization_le_iff_dvd hd0 hRpos.ne').mpr hdvd
  have hne197 : (197 : ℕ) ≠ 0 := by norm_num
  have hne_q0 : q0 ≠ 0 := hq0_pos.ne'
  have hne_q1 : q1 ≠ 0 := hq1_pos.ne'
  have hne_q2 : q2 ≠ 0 := hq2_pos.ne'
  have hRf : ∀ p, R.factorization p =
      (if p = 197 then 1 else 0) + (if p = q0 then f0 else 0) +
      (if p = q1 then f1 else 0) + (if p = q2 then f2 else 0) := by
    intro p
    have h1 := Nat.factorization_mul
      (mul_ne_zero (mul_ne_zero hne197 (pow_ne_zero f0 hne_q0)) (pow_ne_zero f1 hne_q1))
      (pow_ne_zero f2 hne_q2)
    have h2 := Nat.factorization_mul
      (mul_ne_zero hne197 (pow_ne_zero f0 hne_q0)) (pow_ne_zero f1 hne_q1)
    have h3 := Nat.factorization_mul hne197 (pow_ne_zero f0 hne_q0)
    simp only [R, h1, h2, h3,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hp197.factorization, hq0p.factorization, hq1p.factorization, hq2p.factorization,
      Finsupp.single_apply]
    split_ifs <;> omega
  let a := d.factorization 197
  let b := d.factorization q0
  let c := d.factorization q1
  let m := d.factorization q2
  have ha : a ≤ 1 := by have := hle_fac 197; rw [hRf 197] at this; simp only [ite_true, show (197:ℕ) ≠ q0 by omega, show (197:ℕ) ≠ q1 by omega, show (197:ℕ) ≠ q2 by omega, ite_false] at this; omega
  have hb : b ≤ f0 := by have := hle_fac q0; rw [hRf q0] at this; simp only [ite_true, show q0 ≠ 197 by omega, show q0 ≠ q1 by omega, show q0 ≠ q2 by omega, ite_false] at this; omega
  have hc : c ≤ f1 := by have := hle_fac q1; rw [hRf q1] at this; simp only [ite_true, show q1 ≠ 197 by omega, show q1 ≠ q0 by omega, show q1 ≠ q2 by omega, ite_false] at this; omega
  have hm : m ≤ f2 := by have := hle_fac q2; rw [hRf q2] at this; simp only [ite_true, show q2 ≠ 197 by omega, show q2 ≠ q0 by omega, show q2 ≠ q1 by omega, ite_false] at this; omega
  have hdf : ∀ p, d.factorization p = (197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m).factorization p := by
    intro p
    have hsup : p ∈ d.factorization.support → p = 197 ∨ p = q0 ∨ p = q1 ∨ p = q2 := by
      intro hp
      have hposp : 0 < d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hRposp : 0 < R.factorization p := lt_of_lt_of_le hposp (hle_fac p)
      rw [hRf p] at hRposp
      by_contra hnone; push Not at hnone
      simp only [hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2, ite_false] at hRposp; omega
    have h1 := Nat.factorization_mul
      (mul_ne_zero (mul_ne_zero (pow_ne_zero a hne197) (pow_ne_zero b hne_q0)) (pow_ne_zero c hne_q1))
      (pow_ne_zero m hne_q2)
    have h2 := Nat.factorization_mul
      (mul_ne_zero (pow_ne_zero a hne197) (pow_ne_zero b hne_q0)) (pow_ne_zero c hne_q1)
    have h3 := Nat.factorization_mul (pow_ne_zero a hne197) (pow_ne_zero b hne_q0)
    simp only [h1, h2, h3,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hp197.factorization, hq0p.factorization, hq1p.factorization, hq2p.factorization,
      Finsupp.single_apply]
    by_cases h1 : p = 197
    · subst h1; simp [a, show q0 ≠ (197:ℕ) by omega, show q1 ≠ (197:ℕ) by omega, show q2 ≠ (197:ℕ) by omega]
    by_cases h2 : p = q0
    · rw [h2]; simp [b, show (197:ℕ) ≠ q0 by omega, show q1 ≠ q0 by omega, show q2 ≠ q0 by omega]
    by_cases h3 : p = q1
    · rw [h3]; simp [c, show (197:ℕ) ≠ q1 by omega, show q0 ≠ q1 by omega, show q2 ≠ q1 by omega]
    by_cases h4 : p = q2
    · rw [h4]; simp [m, show (197:ℕ) ≠ q2 by omega, show q0 ≠ q2 by omega, show q1 ≠ q2 by omega]
    · simp only [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4),
        add_zero, mul_zero]
      by_contra hne0
      rcases hsup (Finsupp.mem_support_iff.mpr hne0) with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
  exact ⟨a, b, c, m, ha, hb, hc, hm,
    Nat.eq_of_factorization_eq hd0
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by omega)))
        (pow_ne_zero c (by omega))) (pow_ne_zero m (by omega))) hdf⟩

private lemma divisors_le_q0 {f0 f1 f2 q0 q1 q2 d : ℕ}
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 223 ≤ q0) (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hdvd : d ∣ 197 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2) (hdle : d ≤ q0) :
    d = 1 ∨ d = 197 ∨ d = q0 := by
  have hq0_pos : 0 < q0 := by omega
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  obtain ⟨a, b, c, m, ha, hb, hc, hm, rfl⟩ := factor_R hq0p hq1p hq2p hq0_lo hq01 hq12 hdvd
  have hc0 : c = 0 := by
    by_contra h
    have : q1 ≤ 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m :=
      calc q1 ≤ q1 ^ c := Nat.le_self_pow h q1
        _ ≤ 197 ^ a * q0 ^ b * q1 ^ c := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hm0 : m = 0 := by
    by_contra h
    have : q2 ≤ 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m :=
      calc q2 ≤ q2 ^ m := Nat.le_self_pow h q2
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  subst hc0; subst hm0
  simp only [pow_zero, mul_one] at hdle ⊢
  interval_cases a
  · simp only [pow_zero, one_mul] at hdle ⊢
    by_cases hb0 : b = 0
    · subst hb0; left; simp
    · by_cases hb1 : b = 1
      · subst hb1; right; right; simp
      · exfalso
        have : q0 * q0 ≤ q0 ^ b := by
          calc q0 * q0 = q0 ^ 2 := by ring
            _ ≤ q0 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
  · simp only [pow_one] at hdle ⊢
    by_cases hb0 : b = 0
    · subst hb0; right; left; simp
    · exfalso
      have : 197 * q0 ≤ 197 * q0 ^ b := Nat.mul_le_mul_left 197 (Nat.le_self_pow hb0 q0)
      nlinarith

set_option maxHeartbeats 1200000 in
private lemma R_div_gap153 {f0 f1 f2 q0 q1 q2 d : ℕ}
    (hf0 : 1 ≤ f0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 223 ≤ q0) (hq0_hi : q0 ≤ 664) (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hq1_hi : q1 ≤ 170200)
    (hq1_ge227 : 227 ≤ q0 → q1 ≤ 21945)
    (hq1_223_f01 : q0 = 223 → f0 = 1 → q1 ≤ 62757)
    (hq1_f12 : 2 ≤ f1 → q1 ≤ 41654)
    (hq2_info : 2 ≤ f2 → q2 ≤ 287000 ∧ 196100 ≤ q0 * q1 ∧ 885 ≤ q0 + q1)
    (hq2_f21 : f2 = 1 → q2 ≤ 2 * (197 * q0 ^ f0 * q1 ^ f1) ∨ d < q2)
    (hdvd : d ∣ 197 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2)
    (hd_gt : q0 < d) :
    d + 3 ≤ 153 * ∑ x ∈ (197 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2).divisors.filter (· < d), x := by
  set R := 197 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hq0_pos : 0 < q0 := by omega
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hRpos : 0 < R := by positivity
  have hle_sum_at : ∀ (d' : ℕ) (S : Finset ℕ), (∀ x ∈ S, x ∣ R ∧ x < d') →
      ∑ x ∈ S, x ≤ ∑ x ∈ R.divisors.filter (· < d'), x := by
    intro d' S hS
    apply Finset.sum_le_sum_of_subset
    intro x hx
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hS x hx).1, hRpos.ne'⟩, (hS x hx).2⟩
  have hle_sum : ∀ (S : Finset ℕ), (∀ x ∈ S, x ∣ R ∧ x < d) →
      ∑ x ∈ S, x ≤ ∑ x ∈ R.divisors.filter (· < d), x := hle_sum_at d
  have mk_dvd : ∀ a' b' c' m', a' ≤ 1 → b' ≤ f0 → c' ≤ f1 → m' ≤ f2 →
      197 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' ∣ R := by
    intro a' b' c' m' ha' hb' hc' hm'
    refine Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ (Nat.pow_dvd_pow _ hb'))
      (Nat.pow_dvd_pow _ hc')) (Nat.pow_dvd_pow _ hm')
    interval_cases a' <;> simp
  obtain ⟨a, b, c, m, ha, hb, hc, hm, hdeq⟩ := factor_R hq0p hq1p hq2p hq0_lo hq01 hq12 hdvd
  subst hdeq
  have one_div : ∀ x, x ∣ R → x < 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m →
      197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m + 3 ≤ 153 * x →
      197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m + 3 ≤
        153 * ∑ y ∈ R.divisors.filter (· < 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m), y := by
    intro x hx hlt hbd
    have := hle_sum {x} (by simpa using ⟨hx, hlt⟩)
    simp only [Finset.sum_singleton] at this; omega
  have two_div : ∀ x y, x ≠ y → x ∣ R → y ∣ R →
      x < 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m → y < 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m →
      197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m + 3 ≤ 153 * (x + y) →
      197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m + 3 ≤
        153 * ∑ z ∈ R.divisors.filter (· < 197 ^ a * q0 ^ b * q1 ^ c * q2 ^ m), z := by
    intro x y hne hx hy hlx hly hbd
    have hsub := hle_sum {x, y} (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsub; omega
  -- Helper for q1 bound relative to {q0} or {1,197,223} or {197*223}
  have q1_step : ∀ u : ℕ, 1 ≤ u → u * q1 ∣ R → u * q0 ∣ R → u ∣ R → u * 197 ∣ R → (q0 = 223 → u * (197 * 223) ∣ R) →
      u * q1 + 3 ≤ 153 * ∑ z ∈ R.divisors.filter (· < u * q1), z := by
    intro u hu hq1d hq0d h1d h197d h197q0d
    have hq0_eq : q0 = 223 ∨ 227 ≤ q0 := by
      by_cases h : q0 = 223
      · exact Or.inl h
      · right; by_contra hlt; interval_cases q0 <;> first | omega | norm_num at hq0p
    rcases hq0_eq with h223 | h227
    · by_cases hA : q1 ≤ 34116
      · have hsub := hle_sum_at (u * q1) {u * q0} (by
          simpa using ⟨hq0d, Nat.mul_lt_mul_of_pos_left hq01 (by omega)⟩)
        simp only [Finset.sum_singleton] at hsub
        rw [h223] at hsub
        have h1 : u * q1 ≤ u * 34116 := Nat.mul_le_mul_left u hA
        omega
      by_cases hB : q1 ≤ 64410
      · let S : Finset ℕ := {u, u * 197, u * q0}
        have hSsub : ∀ z ∈ S, z ∣ R ∧ z < u * q1 := by
          intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨h1d, lt_mul_of_one_lt_right (by omega) (by omega)⟩
          · exact ⟨h197d, Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
          · exact ⟨hq0d, Nat.mul_lt_mul_of_pos_left hq01 (by omega)⟩
        have hSsum : ∑ z ∈ S, z = u + u * 197 + u * q0 := by
          simp only [S]
          rw [Finset.sum_insert (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 197) (by omega : 0 < u); omega,
                       fun h => by have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < q0) (by omega : 0 < u); omega⟩),
              Finset.sum_insert (by
                simp only [Finset.mem_singleton]
                exact fun h => by have := Nat.mul_lt_mul_of_pos_left (by omega : 197 < q0) (by omega : 0 < u); omega),
              Finset.sum_singleton]; ring
        have hsub := hle_sum_at (u * q1) S hSsub
        rw [hSsum, h223] at hsub
        have h1 : u * q1 ≤ u * 64410 := Nat.mul_le_mul_left u hB
        omega
      · have hsub := hle_sum_at (u * q1) {u * (197 * 223)} (by
          simpa using ⟨h197q0d h223, Nat.mul_lt_mul_of_pos_left (by omega : 197 * 223 < q1) (by omega)⟩)
        simp only [Finset.sum_singleton] at hsub
        have h1 : u * q1 ≤ u * 170200 := Nat.mul_le_mul_left u hq1_hi
        omega
    · have hq1le := hq1_ge227 h227
      have hsub := hle_sum_at (u * q1) {u * q0} (by
        simpa using ⟨hq0d, Nat.mul_lt_mul_of_pos_left hq01 (by omega)⟩)
      simp only [Finset.sum_singleton] at hsub
      have h1 : u * q1 ≤ u * 21945 := Nat.mul_le_mul_left u hq1le
      have h2 : u * 227 ≤ u * q0 := Nat.mul_le_mul_left u h227
      omega
  -- Helper for 197 * q1 (multiplied by u = q1^(c-1) * q2^m)
  have p197_q1_step : ∀ u : ℕ, 1 ≤ u →
      u * q1 ∣ R → u * (197 * q0) ∣ R → (q0 = 223 → 2 ≤ f0 → u * (223 * 223) ∣ R) →
      u * (197 * q1) + 3 ≤ 153 * ∑ z ∈ R.divisors.filter (· < u * (197 * q1)), z := by
    intro u hu hq1d h197q0d h223sq
    have hne : u * q1 ≠ u * (197 * q0) := fun h => by
      have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) h
      have hd197 : 197 ∣ q1 := ⟨q0, by linarith⟩
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 197) hq1p).mp hd197; omega
    have hlt1 : u * q1 < u * (197 * q1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hlt2 : u * (197 * q0) < u * (197 * q1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    by_cases h227 : 227 ≤ q0
    · have hq1le := hq1_ge227 h227
      have hsub := hle_sum_at (u * (197 * q1)) {u * (197 * q0)} (by simpa using ⟨h197q0d, hlt2⟩)
      simp only [Finset.sum_singleton] at hsub
      have h1 : u * (197 * q1) ≤ u * (197 * 21945) := Nat.mul_le_mul_left u (by omega)
      have h2 : u * (197 * 227) ≤ u * (197 * q0) := Nat.mul_le_mul_left u (by omega)
      omega
    · have h223 : q0 = 223 := by interval_cases q0 <;> first | omega | norm_num at hq0p
      by_cases hq1_le : q1 ≤ 152760
      · have hsub := hle_sum_at (u * (197 * q1)) {u * q1, u * (197 * q0)} (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
        rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsub
        rw [h223] at hsub
        have hbd := Nat.mul_le_mul_left u (by omega : 197 * q1 + 3 ≤ 153 * (q1 + 197 * 223))
        rw [mul_add, mul_left_comm u 153, mul_add] at hbd
        linarith only [hbd, hsub, hu]
      · have hf0_ge2 : 2 ≤ f0 := by
          by_contra hf1'; have := hq1_223_f01 h223 (by omega); omega
        let S : Finset ℕ := {u * q1, u * (197 * q0), u * (223 * 223)}
        have hlt3 : u * (223 * 223) < u * (197 * q1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have hSsub : ∀ z ∈ S, z ∣ R ∧ z < u * (197 * q1) := by
          intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨hq1d, hlt1⟩
          · exact ⟨h197q0d, hlt2⟩
          · exact ⟨h223sq h223 hf0_ge2, hlt3⟩
        have hne13 : u * q1 ≠ u * (223 * 223) := fun h => by
          have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) h; omega
        have hne23 : u * (197 * q0) ≠ u * (223 * 223) := fun h => by
          have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) h; omega
        have hSsum : ∑ z ∈ S, z = u * q1 + u * (197 * q0) + u * (223 * 223) := by
          simp only [S]
          rw [Finset.sum_insert (by simp [hne, hne13]), Finset.sum_insert (by simp [hne23]),
              Finset.sum_singleton]; ring
        have hsub := hle_sum_at (u * (197 * q1)) S hSsub
        rw [hSsum, h223] at hsub
        have hbd := Nat.mul_le_mul_left u (by omega : 197 * q1 + 3 ≤ 153 * (q1 + 197 * 223 + 223 * 223))
        rw [mul_add, mul_left_comm u 153, mul_add, mul_add] at hbd
        linarith only [hbd, hsub, hu]
  -- Now dispatch all (a, b, c, m)
  -- Helper: if a = 0 and b >= 1, replace q0 by 197
  by_cases ha0_b1 : a = 0 ∧ 1 ≤ b
  · rcases ha0_b1 with ⟨rfl, hb1⟩
    let u := q0 ^ (b - 1) * q1 ^ c * q2 ^ m
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmeq : 197 ^ 0 * q0 ^ b * q1 ^ c * q2 ^ m = u * q0 := by
      simp only [u, pow_zero, one_mul]
      rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, show b - 1 + 1 = b by omega]]; ring
    have heq2 : u * 197 = 197 ^ 1 * q0 ^ (b - 1) * q1 ^ c * q2 ^ m := by
      simp only [u, pow_one]; ring
    apply one_div (u * 197) (by rw [heq2]; exact mk_dvd _ _ _ _ (by omega) (by omega) hc hm)
    · rw [hmeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · rw [hmeq]; nlinarith
  -- Helper: if a = 1 and b >= 1 and (b >= 2 or c >= 1 or m >= 1), use {q0, 197} * u
  by_cases ha1_b1_big : a = 1 ∧ 1 ≤ b ∧ (2 ≤ b ∨ 1 ≤ c ∨ 1 ≤ m)
  · rcases ha1_b1_big with ⟨rfl, hb1, hbig⟩
    let u := q0 ^ (b - 1) * q1 ^ c * q2 ^ m
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmeq : 197 ^ 1 * q0 ^ b * q1 ^ c * q2 ^ m = u * (197 * q0) := by
      simp only [u, pow_one]
      rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, show b - 1 + 1 = b by omega]]; ring
    have heq1 : u * q0 = 197 ^ 0 * q0 ^ b * q1 ^ c * q2 ^ m := by
      simp only [u, pow_zero, one_mul]
      rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, show b - 1 + 1 = b by omega]]; ring
    have heq2 : u * 197 = 197 ^ 1 * q0 ^ (b - 1) * q1 ^ c * q2 ^ m := by
      simp only [u, pow_one]; ring
    apply two_div (u * q0) (u * 197)
      (fun h => by have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) h; omega)
      (by rw [heq1]; exact mk_dvd _ _ _ _ (by omega) hb hc hm)
      (by rw [heq2]; exact mk_dvd _ _ _ _ (by omega) (by omega) hc hm)
      (by rw [hmeq]; nlinarith) (by rw [hmeq]; nlinarith)
      (by rw [hmeq]; nlinarith)
  -- Case a = 1, b = 1, c = 0, m = 0 (i.e. d = 197 * q0)
  by_cases h197q0 : a = 1 ∧ b = 1 ∧ c = 0 ∧ m = 0
  · rcases h197q0 with ⟨rfl, rfl, rfl, rfl⟩
    simp only [pow_one, pow_zero, mul_one] at hle_sum ⊢
    let S : Finset ℕ := {1, 197, q0}
    have hSsub : ∀ z ∈ S, z ∣ R ∧ z < 197 * q0 := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨by simpa using mk_dvd 1 0 0 0 (by omega) (by omega) (by omega) (by omega), by omega⟩
      · exact ⟨by simpa using mk_dvd 0 1 0 0 (by omega) hf0 (by omega) (by omega), by omega⟩
    have hSsum : ∑ z ∈ S, z = 1 + 197 + q0 := by
      simp only [S]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      omega
    have := hle_sum S hSsub; rw [hSsum] at this; omega
  -- Now b = 0!
  have hb0 : b = 0 := by omega
  subst hb0
  -- Case a = 0, c >= 1
  by_cases ha0_c1 : a = 0 ∧ 1 ≤ c
  · rcases ha0_c1 with ⟨rfl, hc1⟩
    let u := q1 ^ (c - 1) * q2 ^ m
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmeq : 197 ^ 0 * q0 ^ 0 * q1 ^ c * q2 ^ m = u * q1 := by
      simp only [u, pow_zero, one_mul]
      rw [show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, show c - 1 + 1 = c by omega]]; ring
    rw [hmeq]
    refine q1_step u hu
      (by rw [← hmeq]; exact mk_dvd _ _ _ _ (by omega) (by omega) hc hm)
      (by
        have : u * q0 = 197 ^ 0 * q0 ^ 1 * q1 ^ (c - 1) * q2 ^ m := by simp only [u, pow_zero, pow_one, one_mul]; ring
        rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 (by omega) hm)
      (by
        have : u = 197 ^ 0 * q0 ^ 0 * q1 ^ (c - 1) * q2 ^ m := by simp only [u, pow_zero, one_mul]
        rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) hm)
      (by
        have : u * 197 = 197 ^ 1 * q0 ^ 0 * q1 ^ (c - 1) * q2 ^ m := by simp only [u, pow_zero, pow_one, mul_one]; ring
        rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) hm)
      (fun h223 => by
        have : u * (197 * 223) = 197 ^ 1 * q0 ^ 1 * q1 ^ (c - 1) * q2 ^ m := by
          simp only [u, pow_one, h223]; ring
        rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 (by omega) hm)
  -- Case a = 1, c >= 1
  by_cases ha1_c1 : a = 1 ∧ 1 ≤ c
  · rcases ha1_c1 with ⟨rfl, hc1⟩
    let u := q1 ^ (c - 1) * q2 ^ m
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmeq : 197 ^ 1 * q0 ^ 0 * q1 ^ c * q2 ^ m = u * (197 * q1) := by
      simp only [u, pow_one, pow_zero, mul_one]
      rw [show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, show c - 1 + 1 = c by omega]]; ring
    rw [hmeq]
    exact p197_q1_step u hu
      (by
        have : u * q1 = 197 ^ 0 * q0 ^ 0 * q1 ^ c * q2 ^ m := by
          simp only [u, pow_zero, one_mul]
          rw [show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, show c - 1 + 1 = c by omega]]; ring
        rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) hc hm)
      (by
        have : u * (197 * q0) = 197 ^ 1 * q0 ^ 1 * q1 ^ (c - 1) * q2 ^ m := by simp only [u, pow_one]; ring
        rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 (by omega) hm)
      (fun h223 hf02 => by
        have : u * (223 * 223) = 197 ^ 0 * q0 ^ 2 * q1 ^ (c - 1) * q2 ^ m := by
          simp only [u, pow_zero, one_mul, h223]; ring
        rw [this]; exact mk_dvd _ _ _ _ (by omega) hf02 (by omega) hm)
  -- Now b = 0, c = 0! Since d > q0 > 197, must have m >= 1!
  have hc0 : c = 0 := by omega
  subst hc0
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exfalso; interval_cases a <;> simp only [pow_zero, pow_one, mul_one, one_mul] at hd_gt <;> omega
    · exact h
  by_cases hf2_eq1 : f2 = 1
  · -- f2 = 1 => m = 1, and q2 <= 2 * R0 where R0 = 197 * q0^f0 * q1^f1
    have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    set R0 := 197 * q0 ^ f0 * q1 ^ f1
    have hR0_pos : 0 < R0 := by positivity
    have hq2_le2R0 : q2 ≤ 2 * R0 := by
      rcases hq2_f21 hf2_eq1 with h | h
      · exact h
      · exfalso
        have : q2 ≤ 197 ^ a * q0 ^ 0 * q1 ^ 0 * q2 ^ 1 := by
          simp only [pow_zero, pow_one, mul_one]; exact Nat.le_mul_of_pos_left q2 (by positivity)
        omega
    have hR0_div_R : ∀ z, z ∣ R0 → z ∣ R := fun z hz => hz.trans (dvd_mul_right R0 _)
    interval_cases a
    · -- d = q2
      simp only [pow_zero, pow_one, one_mul] at hle_sum ⊢
      by_cases hgt : R0 < q2
      · have := hle_sum {R0} (by simpa using ⟨hR0_div_R R0 dvd_rfl, hgt⟩)
        simp only [Finset.sum_singleton] at this; nlinarith
      · set G := R0.divisors.filter (q2 ≤ ·)
        have hGne : G.Nonempty := ⟨R0, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hR0_pos.ne'⟩, by omega⟩⟩
        set z := G.min' hGne
        have hz_mem : z ∈ G := Finset.min'_mem G hGne
        have hz_dvd : z ∣ R0 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hz_mem).1
        have hz_ge : q2 ≤ z := (Finset.mem_filter.mp hz_mem).2
        have hmin : ∀ w, w ∣ R0 → w < z → w < q2 := by
          intro w hw hlt
          by_contra hge; push Not at hge
          have hwm : w ∈ G := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hw, hR0_pos.ne'⟩, hge⟩
          exact absurd (Finset.min'_le G w hwm) (not_le_of_gt hlt)
        -- Factor directly with m2 = 0
        have hz_fac := factor_R (f2 := 0) hq0p hq1p hq2p hq0_lo hq01 hq12 (by simpa [R0] using hz_dvd)
        obtain ⟨a', b', c', m', ha', hb', hc', hm', hzeq⟩ := hz_fac
        have hm'0 : m' = 0 := by omega
        subst hm'0; simp only [pow_zero, mul_one] at hzeq
        have mk0 : ∀ x y w, x ≤ 1 → y ≤ f0 → w ≤ f1 → 197 ^ x * q0 ^ y * q1 ^ w ∣ R0 := by
          intro x y w hx hy hw
          refine Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ (Nat.pow_dvd_pow _ hy)) (Nat.pow_dvd_pow _ hw)
          interval_cases x <;> simp
        rw [hzeq] at hz_ge hmin
        interval_cases a'
        · simp only [pow_zero, one_mul] at hz_ge hmin
          by_cases hb'1 : 1 ≤ b'
          · let v := q0 ^ (b' - 1) * q1 ^ c'
            have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (by positivity)
            have hzeq' : q0 ^ b' * q1 ^ c' = v * q0 := by
              simp only [v]; rw [show q0 ^ b' = q0 ^ (b' - 1) * q0 by rw [← pow_succ, show b' - 1 + 1 = b' by omega]]; ring
            have h197v_dvd : v * 197 ∣ R0 := by
              have : v * 197 = 197 ^ 1 * q0 ^ (b' - 1) * q1 ^ c' := by simp only [v, pow_one]; ring
              rw [this]; exact mk0 _ _ _ (by omega) (by omega) hc'
            have hlt_q2 : v * 197 < q2 := hmin (v * 197) h197v_dvd (by rw [hzeq']; nlinarith)
            have hsub := hle_sum {v * 197} (by simpa using ⟨hR0_div_R _ h197v_dvd, hlt_q2⟩)
            simp only [Finset.sum_singleton] at hsub; rw [hzeq'] at hz_ge; nlinarith
          · have hb'0 : b' = 0 := by omega
            subst hb'0; simp only [pow_zero, one_mul] at hz_ge hmin ⊢
            have hc'2 : 2 ≤ c' := by
              by_contra hlt; interval_cases c' <;> simp at hz_ge <;> omega
            let v := q1 ^ (c' - 1)
            have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (by positivity)
            have hzeq' : q1 ^ c' = v * q1 := by
              simp only [v]; rw [show q1 ^ c' = q1 ^ (c' - 1) * q1 by rw [← pow_succ, show c' - 1 + 1 = c' by omega]]
            have hq0v_dvd : v * q0 ∣ R0 := by
              have : v * q0 = 197 ^ 0 * q0 ^ 1 * q1 ^ (c' - 1) := by simp only [v, pow_zero, pow_one, one_mul]; ring
              rw [this]; exact mk0 _ _ _ (by omega) hf0 (by omega)
            have h197v_dvd : v * 197 ∣ R0 := by
              have : v * 197 = 197 ^ 1 * q0 ^ 0 * q1 ^ (c' - 1) := by simp only [v, pow_zero, pow_one, mul_one]; ring
              rw [this]; exact mk0 _ _ _ (by omega) (by omega) (by omega)
            have hlt1 : v * q0 < q2 := hmin (v * q0) hq0v_dvd (by rw [hzeq']; nlinarith)
            have hlt2 : v * 197 < q2 := hmin (v * 197) h197v_dvd (by rw [hzeq']; nlinarith)
            have hne : v * q0 ≠ v * 197 := fun h => by have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) h; omega
            have hsub := hle_sum {v * q0, v * 197} (by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact ⟨hR0_div_R _ hq0v_dvd, hlt1⟩
              · exact ⟨hR0_div_R _ h197v_dvd, hlt2⟩)
            rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsub
            by_cases h227 : 227 ≤ q0
            · have := hq1_ge227 h227; rw [hzeq'] at hz_ge; nlinarith
            · have hq1f := hq1_f12 (by omega : 2 ≤ f1)
              rw [hzeq'] at hz_ge; nlinarith
        · simp only [pow_one] at hz_ge hmin ⊢
          by_cases hb'1 : 1 ≤ b'
          · let v := q0 ^ (b' - 1) * q1 ^ c'
            have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (by positivity)
            have hzeq' : 197 * q0 ^ b' * q1 ^ c' = v * (197 * q0) := by
              simp only [v]; rw [show q0 ^ b' = q0 ^ (b' - 1) * q0 by rw [← pow_succ, show b' - 1 + 1 = b' by omega]]; ring
            have hq0v : v * q0 ∣ R0 := by
              have : v * q0 = 197 ^ 0 * q0 ^ b' * q1 ^ c' := by
                simp only [v, pow_zero, one_mul]
                rw [show q0 ^ b' = q0 ^ (b' - 1) * q0 by rw [← pow_succ, show b' - 1 + 1 = b' by omega]]; ring
              rw [this]; exact mk0 _ _ _ (by omega) hb' hc'
            have h197v : v * 197 ∣ R0 := by
              have : v * 197 = 197 ^ 1 * q0 ^ (b' - 1) * q1 ^ c' := by simp only [v, pow_one]; ring
              rw [this]; exact mk0 _ _ _ (by omega) (by omega) hc'
            have hlt1 : v * q0 < q2 := hmin (v * q0) hq0v (by rw [hzeq']; nlinarith)
            have hlt2 : v * 197 < q2 := hmin (v * 197) h197v (by rw [hzeq']; nlinarith)
            have hne : v * q0 ≠ v * 197 := fun h => by have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) h; omega
            have hsub := hle_sum {v * q0, v * 197} (by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact ⟨hR0_div_R _ hq0v, hlt1⟩
              · exact ⟨hR0_div_R _ h197v, hlt2⟩)
            rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsub
            rw [hzeq'] at hz_ge; nlinarith
          · have hb'0 : b' = 0 := by omega
            subst hb'0; simp only [pow_zero, mul_one] at hz_ge hmin ⊢
            have hc'1 : 1 ≤ c' := by
              rcases Nat.eq_zero_or_pos c' with rfl | h
              · exfalso; simp only [pow_zero, mul_one] at hz_ge; omega
              · exact h
            let v := q1 ^ (c' - 1)
            have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (by positivity)
            have hzeq' : 197 * q1 ^ c' = v * (197 * q1) := by
              simp only [v]; rw [show q1 ^ c' = q1 ^ (c' - 1) * q1 by rw [← pow_succ, show c' - 1 + 1 = c' by omega]]; ring
            have hq1v : v * q1 ∣ R0 := by
              have : v * q1 = 197 ^ 0 * q0 ^ 0 * q1 ^ c' := by
                simp only [v, pow_zero, one_mul]
                rw [show q1 ^ c' = q1 ^ (c' - 1) * q1 by rw [← pow_succ, show c' - 1 + 1 = c' by omega]]
              rw [this]; exact mk0 _ _ _ (by omega) (by omega) hc'
            have h197q0v : v * (197 * q0) ∣ R0 := by
              have : v * (197 * q0) = 197 ^ 1 * q0 ^ 1 * q1 ^ (c' - 1) := by simp only [v, pow_one]; ring
              rw [this]; exact mk0 _ _ _ (by omega) hf0 (by omega)
            have hlt1 : v * q1 < q2 := hmin (v * q1) hq1v (by rw [hzeq']; nlinarith)
            have hlt2 : v * (197 * q0) < q2 := hmin (v * (197 * q0)) h197q0v (by rw [hzeq']; nlinarith)
            have hne : v * q1 ≠ v * (197 * q0) := fun h => by
              have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) h
              have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 197) hq1p).mp ⟨q0, by linarith⟩; omega
            by_cases h227 : 227 ≤ q0
            · have hq1le := hq1_ge227 h227
              have hsub := hle_sum {v * (197 * q0)} (by simpa using ⟨hR0_div_R _ h197q0v, hlt2⟩)
              simp only [Finset.sum_singleton] at hsub; rw [hzeq'] at hz_ge
              have hm := Nat.mul_le_mul_left v (by omega : 197 * q1 + 3 ≤ 153 * (197 * q0))
              rw [mul_add, mul_left_comm v 153] at hm
              linarith only [hm, hsub, hz_ge, hv]
            · have h223 : q0 = 223 := by interval_cases q0 <;> first | omega | norm_num at hq0p
              by_cases hq1_le : q1 ≤ 152760
              · have hsub := hle_sum {v * q1, v * (197 * q0)} (by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact ⟨hR0_div_R _ hq1v, hlt1⟩
                  · exact ⟨hR0_div_R _ h197q0v, hlt2⟩)
                rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsub
                rw [hzeq'] at hz_ge; rw [h223] at hsub
                have hm := Nat.mul_le_mul_left v (by omega : 197 * q1 + 3 ≤ 153 * (q1 + 197 * 223))
                rw [mul_add, mul_left_comm v 153, mul_add] at hm
                linarith only [hm, hsub, hz_ge, hv]
              · have hf0_ge2 : 2 ≤ f0 := by
                  by_contra hf1'; have := hq1_223_f01 h223 (by omega); omega
                have h223sq : v * (223 * 223) ∣ R0 := by
                  have : v * (223 * 223) = 197 ^ 0 * q0 ^ 2 * q1 ^ (c' - 1) := by
                    simp only [v, pow_zero, one_mul, h223]; ring
                  rw [this]; exact mk0 _ _ _ (by omega) hf0_ge2 (by omega)
                have hlt3 : v * (223 * 223) < q2 := hmin (v * (223 * 223)) h223sq
                  (by rw [hzeq']; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
                have hne13 : v * q1 ≠ v * (223 * 223) := fun h => by
                  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) h; omega
                have hne23 : v * (197 * q0) ≠ v * (223 * 223) := fun h => by
                  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) h; omega
                let S : Finset ℕ := {v * q1, v * (197 * q0), v * (223 * 223)}
                have hSsub : ∀ w ∈ S, w ∣ R ∧ w < q2 := by
                  intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact ⟨hR0_div_R _ hq1v, hlt1⟩
                  · exact ⟨hR0_div_R _ h197q0v, hlt2⟩
                  · exact ⟨hR0_div_R _ h223sq, hlt3⟩
                have hSsum : ∑ w ∈ S, w = v * q1 + v * (197 * q0) + v * (223 * 223) := by
                  simp only [S]
                  rw [Finset.sum_insert (by simp [hne, hne13]), Finset.sum_insert (by simp [hne23]),
                      Finset.sum_singleton]; ring
                have hsub := hle_sum S hSsub; rw [hSsum, h223] at hsub; rw [hzeq'] at hz_ge
                have hm := Nat.mul_le_mul_left v (by omega : 197 * q1 + 3 ≤ 153 * (q1 + 197 * 223 + 223 * 223))
                rw [mul_add, mul_left_comm v 153, mul_add, mul_add] at hm
                linarith only [hm, hsub, hz_ge, hv]
    · -- d = 197 * q2 (f2 = 1, q2 <= 2 * R0)
      simp only [pow_one, pow_zero, mul_one] at hle_sum ⊢
      have hq2d : q2 ∣ R := by rw [show R = R0 * q2 by simp only [R, R0, hf2_eq1, pow_one]]; exact dvd_mul_left q2 R0
      by_cases hgt : R0 < q2
      · have hne : q2 ≠ R0 := by omega
        have hsub := hle_sum {q2, R0} (by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact ⟨hq2d, by omega⟩
          · exact ⟨hR0_div_R R0 dvd_rfl, by omega⟩)
        rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsub; nlinarith
      · set G := R0.divisors.filter (q2 ≤ ·)
        have hGne : G.Nonempty := ⟨R0, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hR0_pos.ne'⟩, by omega⟩⟩
        set z := G.min' hGne
        have hz_mem : z ∈ G := Finset.min'_mem G hGne
        have hz_dvd : z ∣ R0 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hz_mem).1
        have hz_ge : q2 ≤ z := (Finset.mem_filter.mp hz_mem).2
        have hmin : ∀ w, w ∣ R0 → w < z → w < q2 := by
          intro w hw hlt
          by_contra hge; push Not at hge
          have hwm : w ∈ G := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hw, hR0_pos.ne'⟩, hge⟩
          exact absurd (Finset.min'_le G w hwm) (not_le_of_gt hlt)
        have hne_qz : q2 ≠ z := fun h => by
          have hdvd_R0 : q2 ∣ R0 := by rwa [h]
          have hcop : q2.Coprime R0 :=
            Nat.Coprime.mul_right (Nat.Coprime.mul_right
              ((hq2p.coprime_iff_not_dvd.mpr fun hd => by
                have := (Nat.prime_dvd_prime_iff_eq hq2p (by norm_num : Nat.Prime 197)).mp hd; omega))
              ((hq2p.coprime_iff_not_dvd.mpr fun hd => by
                have := (Nat.prime_dvd_prime_iff_eq hq2p hq0p).mp hd; omega).pow_right f0))
              ((hq2p.coprime_iff_not_dvd.mpr fun hd => by
                have := (Nat.prime_dvd_prime_iff_eq hq2p hq1p).mp hd; omega).pow_right f1)
          have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd_R0; omega
        by_cases hlt197 : z < 197 * q2
        · have hsub := hle_sum {q2, z} (by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ⟨hq2d, by omega⟩
            · exact ⟨hR0_div_R z hz_dvd, hlt197⟩)
          rw [Finset.sum_insert (by simp [hne_qz]), Finset.sum_singleton] at hsub; nlinarith
        · have hz_fac := factor_R (f2 := 0) hq0p hq1p hq2p hq0_lo hq01 hq12 (by simpa only [R0, pow_zero, mul_one] using hz_dvd)
          obtain ⟨a', b', c', m', ha', hb', hc', hm', hzeq⟩ := hz_fac
          have hm'0 : m' = 0 := by omega
          subst hm'0; simp only [pow_zero, mul_one] at hzeq
          have mk0 : ∀ x y w, x ≤ 1 → y ≤ f0 → w ≤ f1 → 197 ^ x * q0 ^ y * q1 ^ w ∣ R0 := by
            intro x y w hx hy hw
            refine Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ (Nat.pow_dvd_pow _ hy)) (Nat.pow_dvd_pow _ hw)
            interval_cases x <;> simp
          rw [hzeq] at hz_ge hmin hlt197
          interval_cases a'
          · simp only [pow_zero, one_mul] at hz_ge hmin hlt197
            by_cases hb'1 : 1 ≤ b'
            · let v := q0 ^ (b' - 1) * q1 ^ c'
              have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (by positivity)
              have hzeq' : q0 ^ b' * q1 ^ c' = v * q0 := by
                simp only [v]; rw [show q0 ^ b' = q0 ^ (b' - 1) * q0 by rw [← pow_succ, show b' - 1 + 1 = b' by omega]]; ring
              have h197v_dvd : v * 197 ∣ R0 := by
                have : v * 197 = 197 ^ 1 * q0 ^ (b' - 1) * q1 ^ c' := by simp only [v, pow_one]; ring
                rw [this]; exact mk0 _ _ _ (by omega) (by omega) hc'
              have hlt_q2 : v * 197 < q2 := hmin (v * 197) h197v_dvd (by rw [hzeq']; nlinarith)
              have hne12 : q2 ≠ v * 197 := by omega
              have hsub := hle_sum {q2, v * 197} (by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact ⟨hq2d, by omega⟩
                · exact ⟨hR0_div_R _ h197v_dvd, by omega⟩)
              rw [Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hsub
              rw [hzeq'] at hlt197; nlinarith
            · have hb'0 : b' = 0 := by omega
              subst hb'0; simp only [pow_zero, one_mul] at hz_ge hmin hlt197 ⊢
              have hc'2 : 2 ≤ c' := by
                by_contra hlt; interval_cases c' <;> simp at hlt197 <;> omega
              let v := q1 ^ (c' - 1)
              have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (by positivity)
              have hzeq' : q1 ^ c' = v * q1 := by
                simp only [v]; rw [show q1 ^ c' = q1 ^ (c' - 1) * q1 by rw [← pow_succ, show c' - 1 + 1 = c' by omega]]
              have hq0v_dvd : v * q0 ∣ R0 := by
                have : v * q0 = 197 ^ 0 * q0 ^ 1 * q1 ^ (c' - 1) := by simp only [v, pow_zero, pow_one, one_mul]; ring
                rw [this]; exact mk0 _ _ _ (by omega) hf0 (by omega)
              have h197q0v_dvd : v * (197 * q0) ∣ R0 := by
                have : v * (197 * q0) = 197 ^ 1 * q0 ^ 1 * q1 ^ (c' - 1) := by simp only [v, pow_one]; ring
                rw [this]; exact mk0 _ _ _ (by omega) hf0 (by omega)
              have hq0v_lt : v * q0 < q2 := hmin (v * q0) hq0v_dvd (by rw [hzeq']; nlinarith)
              have h197q0v_lt : v * (197 * q0) < 197 * q2 := by nlinarith
              have hne12 : q2 ≠ v * (197 * q0) := fun h => by
                have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 197) hq2p).mp ⟨v * q0, by linarith⟩; omega
              have hsub := hle_sum {q2, v * (197 * q0)} (by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact ⟨hq2d, by omega⟩
                · exact ⟨hR0_div_R _ h197q0v_dvd, h197q0v_lt⟩)
              rw [Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hsub
              by_cases h227 : 227 ≤ q0
              · have := hq1_ge227 h227; rw [hzeq'] at hlt197; nlinarith
              · have hq1f := hq1_f12 (by omega : 2 ≤ f1)
                rw [hzeq'] at hlt197; nlinarith
          · simp only [pow_one] at hz_ge hmin hlt197 ⊢
            have hdiv : q0 ^ b' * q1 ^ c' ∣ R0 := by
              have : q0 ^ b' * q1 ^ c' = 197 ^ 0 * q0 ^ b' * q1 ^ c' := by simp
              rw [this]; exact mk0 _ _ _ (by omega) hb' hc'
            have hlt_q2 : q0 ^ b' * q1 ^ c' < q2 := hmin _ hdiv (by rw [mul_assoc]; exact lt_mul_of_one_lt_left (Nat.mul_pos (pow_pos hq0_pos _) (pow_pos hq1_pos _)) (by norm_num : 1 < 197))
            have h197lt : 197 * (q0 ^ b' * q1 ^ c') < 197 * q2 := Nat.mul_lt_mul_of_pos_left hlt_q2 (by norm_num)
            have h197eq : 197 * q0 ^ b' * q1 ^ c' = 197 * (q0 ^ b' * q1 ^ c') := by ring
            omega
  have hf2_ge2 : 2 ≤ f2 := by omega
  have ⟨hq2_hi, hq01_lo, hq01_sum⟩ := hq2_info hf2_ge2
  let u := q2 ^ (m - 1)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  interval_cases a
  · -- d = q2^m
    have hmeq : 197 ^ 0 * q0 ^ 0 * q1 ^ 0 * q2 ^ m = u * q2 := by
      simp only [u, pow_zero, one_mul, mul_one]
      rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, show m - 1 + 1 = m by omega]]
    by_cases hq2_small : q2 ≤ 197 * q0
    · let S : Finset ℕ := {u, u * 197, u * q0, u * q1}
      have hSsub : ∀ z ∈ S, z ∣ R ∧ z < u * q2 := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨by
            have : u = 197 ^ 0 * q0 ^ 0 * q1 ^ 0 * q2 ^ (m - 1) := by simp only [u, pow_zero, one_mul]
            rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) (by omega),
            lt_mul_of_one_lt_right (by omega) (by omega)⟩
        · exact ⟨by
            have : u * 197 = 197 ^ 1 * q0 ^ 0 * q1 ^ 0 * q2 ^ (m - 1) := by simp only [u, pow_one, pow_zero, mul_one]; ring
            rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) (by omega),
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
        · exact ⟨by
            have : u * q0 = 197 ^ 0 * q0 ^ 1 * q1 ^ 0 * q2 ^ (m - 1) := by simp only [u, pow_one, pow_zero, one_mul, mul_one]; ring
            rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 (by omega) (by omega),
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
        · exact ⟨by
            have : u * q1 = 197 ^ 0 * q0 ^ 0 * q1 ^ 1 * q2 ^ (m - 1) := by simp only [u, pow_one, pow_zero, one_mul, mul_one]; ring
            rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) hf1 (by omega),
            Nat.mul_lt_mul_of_pos_left hq12 (by omega)⟩
      have hSsum : ∑ z ∈ S, z = u * (1 + 197 + q0 + q1) := by
        have hne : ∀ x y : ℕ, x ≠ y → u * x ≠ u * y := fun x y h heq => h (Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) heq)
        simp only [S]
        rw [Finset.sum_insert (by simp; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne _ _ (by omega), hne _ _ (by omega)⟩),
            Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne _ _ (by omega)), Finset.sum_singleton]; ring
      have hsub := hle_sum_at (u * q2) S hSsub; rw [hSsum] at hsub; rw [hmeq]; nlinarith
    · have h197q0d : u * (197 * q0) ∣ R := by
        have : u * (197 * q0) = 197 ^ 1 * q0 ^ 1 * q1 ^ 0 * q2 ^ (m - 1) := by simp only [u, pow_one, pow_zero, mul_one]; ring
        rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 (by omega) (by omega)
      apply one_div (u * (197 * q0)) h197q0d (by rw [hmeq]; nlinarith) (by rw [hmeq]; nlinarith)
  · -- d = 197 * q2^m
    have hmeq : 197 ^ 1 * q0 ^ 0 * q1 ^ 0 * q2 ^ m = u * (197 * q2) := by
      simp only [u, pow_one, pow_zero, mul_one]
      rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, show m - 1 + 1 = m by omega]]; ring
    have hq2d : u * q2 ∣ R := by
      have : u * q2 = 197 ^ 0 * q0 ^ 0 * q1 ^ 0 * q2 ^ m := by
        simp only [u, pow_zero, one_mul, mul_one]
        rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, show m - 1 + 1 = m by omega]]
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) hm
    have h197q1d : u * (197 * q1) ∣ R := by
      have : u * (197 * q1) = 197 ^ 1 * q0 ^ 0 * q1 ^ 1 * q2 ^ (m - 1) := by simp only [u, pow_one, pow_zero, mul_one]; ring
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) hf1 (by omega)
    by_cases hcmp : q0 * q1 < 197 * q2
    · let S : Finset ℕ := {u * q2, u * (197 * q0), u * (197 * q1), u * (q0 * q1)}
      have hSsub : ∀ z ∈ S, z ∣ R ∧ z < u * (197 * q2) := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨hq2d, Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
        · exact ⟨by
            have : u * (197 * q0) = 197 ^ 1 * q0 ^ 1 * q1 ^ 0 * q2 ^ (m - 1) := by simp only [u, pow_one, pow_zero, mul_one]; ring
            rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 (by omega) (by omega),
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
        · exact ⟨h197q1d, Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
        · exact ⟨by
            have : u * (q0 * q1) = 197 ^ 0 * q0 ^ 1 * q1 ^ 1 * q2 ^ (m - 1) := by simp only [u, pow_one, pow_zero, one_mul]; ring
            rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 hf1 (by omega),
            Nat.mul_lt_mul_of_pos_left hcmp (by omega)⟩
      have hne : ∀ x y : ℕ, x ≠ y → u * x ≠ u * y := fun x y h heq => h (Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) heq)
      have hq2_ne_197 : ∀ p, p.Prime → p < q2 → q2 ≠ 197 * p := fun p hp hlt heq => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 197) hq2p).mp ⟨p, heq⟩
        omega
      have hq2_ne_prod : q2 ≠ q0 * q1 := fun heq => by
        rcases hq2p.dvd_mul.mp (by rw [← heq] : q2 ∣ q0 * q1) with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hq2p hq0p).mp h; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq2p hq1p).mp h; omega
      have hSsum : ∑ z ∈ S, z = u * (q2 + 197 * q0 + 197 * q1 + q0 * q1) := by
        simp only [S]
        have h12 : u * q2 ≠ u * (197 * q0) := hne _ _ (hq2_ne_197 q0 hq0p (by omega))
        have h13 : u * q2 ≠ u * (197 * q1) := hne _ _ (hq2_ne_197 q1 hq1p hq12)
        have h14 : u * q2 ≠ u * (q0 * q1) := hne _ _ hq2_ne_prod
        have h23 : u * (197 * q0) ≠ u * (197 * q1) := hne _ _ (by omega)
        have h24 : u * (197 * q0) ≠ u * (q0 * q1) := hne _ _ fun heq => by
          have : 197 = q1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q0) (by linarith)
          omega
        have h34 : u * (197 * q1) ≠ u * (q0 * q1) := hne _ _ fun heq => by
          have : 197 = q0 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q1) heq
          omega
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩),
            Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h34),
            Finset.sum_singleton]; ring
      have hsub := hle_sum_at (u * (197 * q2)) S hSsub; rw [hSsum] at hsub; rw [hmeq]
      have hbd : 197 * q2 + 3 ≤ 153 * (q2 + 197 * q0 + 197 * q1 + q0 * q1) := by omega
      have hmul := Nat.mul_le_mul_left u hbd
      rw [mul_add, mul_left_comm u 153] at hmul
      linarith only [hmul, hsub, hu]
    · have hne2 : u * q2 ≠ u * (197 * q1) := fun h => by
        have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) h
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 197) hq2p).mp ⟨q1, heq⟩; omega
      apply two_div (u * q2) (u * (197 * q1)) hne2 hq2d h197q1d
        (by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
        (by rw [hmeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
        (by
          rw [hmeq]
          have h44 : 44 * (197 * q2) ≤ 44 * (q0 * q1) := Nat.mul_le_mul_left 44 (by omega)
          have hq0q1 : q0 * q1 ≤ 664 * q1 := Nat.mul_le_mul_right q1 hq0_hi
          have hbd : 197 * q2 + 3 ≤ 153 * (q2 + 197 * q1) := by omega
          have hmul := Nat.mul_le_mul_left u hbd
          rw [mul_add, mul_left_comm u 153, mul_add] at hmul
          linarith only [hmul, hu])

private lemma is_pseudoperfect_of_excess_sum {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (hE : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hE
  have hpd_sum : ∑ d ∈ n.properDivisors, d = (∑ d ∈ n.divisors, d) - n := by
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
    have hpd : n.properDivisors = n.divisors.erase n := by
      ext d; simp [Nat.mem_properDivisors, Nat.mem_divisors, hn.ne']
      constructor
      · rintro ⟨hd, hlt⟩; exact ⟨ne_of_lt hlt, hd⟩
      · rintro ⟨hne, hd⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne⟩
    rw [hpd]
    have := Finset.sum_erase_add n.divisors id hmem
    simp only [id_eq] at this; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hT (f := id)
  simp only [id_eq] at hadd
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := by
    unfold Nat.Abundant at hab
    have : ∑ d ∈ n.properDivisors, d > n := hab
    omega
  omega

end Erdos470_315_197

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro xs ys _ ⟨hxs, hys, hlen⟩ _ _n hn hweird hprim
  rcases hxs with _ | ⟨hx0, hxs⟩
  rcases hxs with _ | ⟨hx1, hxs⟩
  rcases hxs with _ | ⟨hx2, hxs⟩
  rcases hxs with _ | ⟨hx3, hxs⟩
  cases hxs
  rename_i x0 x1 x2 x3 _
  rcases x0 with ⟨p0, e0⟩; rcases x1 with ⟨p1, e1⟩; rcases x2 with ⟨p2, e2⟩; rcases x3 with ⟨p3, e3⟩
  have hp0 : p0 = 3 := hx0.2.1.symm
  have he0 : e0 = 2 := (hx0.2.2.2 rfl).symm
  have hp1 : p1 = 5 := hx1.2.1.symm
  have he1 : e1 = 1 := (hx1.2.2.2 rfl).symm
  have hp2 : p2 = 7 := hx2.2.1.symm
  have he2 : e2 = 1 := (hx2.2.2.2 rfl).symm
  have hp3 : p3 = 197 := hx3.2.1.symm
  have he3 : e3 = 1 := (hx3.2.2.2 rfl).symm
  subst hp0; subst he0; subst hp1; subst he1; subst hp2; subst he2; subst hp3; subst he3
  rcases ys with _ | ⟨y0, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  cases ys; swap; · simp at hlen
  rcases y0 with ⟨q0, f0⟩; rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hq0_ge, _, hq0p, hq0odd, hf0, hq1_ge, _, hq1p, hq1odd, hf1, hq2_ge, _, hq2p, hq2odd, hf2, _⟩ := hys
  have hq01 : q0 < q1 := by omega
  have hq12 : q1 < q2 := by omega
  set R := 197 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hn_eq : _n = 315 * R := by
    simp only [_n, R, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]; ring
  rw [hn_eq] at hn hweird hprim
  have hq0_pos : 0 < q0 := by omega
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hRpos : 0 < R := by positivity
  have hcop315_p : ∀ p, p.Prime → 199 ≤ p → (315 : ℕ).Coprime p := by
    intro p hp hgt
    rw [show (315 : ℕ) = 3 ^ 2 * 5 * 7 by norm_num]
    refine (Nat.Coprime.mul_left ?_ ?_).mul_left ?_
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega).pow_left 2
    · exact (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
    · exact (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
  have hcop315 : (315 : ℕ).Coprime R :=
    (((by decide : Nat.Coprime 315 197).mul_right ((hcop315_p q0 hq0p (by omega)).pow_right f0)).mul_right
      ((hcop315_p q1 hq1p (by omega)).pow_right f1)).mul_right ((hcop315_p q2 hq2p (by omega)).pow_right f2)
  have hcop_62055_p : ∀ p, p.Prime → 199 ≤ p → (62055 : ℕ).Coprime p := by
    intro p hp hgt
    rw [show (62055 : ℕ) = 315 * 197 by norm_num]
    exact Nat.Coprime.mul_left (hcop315_p p hp hgt)
      ((by norm_num : Nat.Prime 197).coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega)
  have hcop0 : (62055 : ℕ).Coprime q0 := hcop_62055_p q0 hq0p (by omega)
  have hcop1 : (62055 * q0 ^ f0).Coprime q1 :=
    Nat.Coprime.mul_left (hcop_62055_p q1 hq1p (by omega))
      ((hq0p.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hq0p hq1p).mp h; omega).pow_left f0)
  have hcop2 : (62055 * q0 ^ f0 * q1 ^ f1).Coprime q2 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (hcop_62055_p q2 hq2p (by omega))
        ((hq0p.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hq0p hq2p).mp h; omega).pow_left f0))
      ((hq1p.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hq1p hq2p).mp h; omega).pow_left f1)
  have hsig_62055 : ArithmeticFunction.sigma 1 62055 = 123552 := by
    rw [show (62055 : ℕ) = 315 * 197 by norm_num,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 315 197),
        show ArithmeticFunction.sigma 1 315 = 624 by rw [ArithmeticFunction.sigma_one_apply]; decide,
        show ArithmeticFunction.sigma 1 197 = 198 by
          rw [ArithmeticFunction.sigma_one_apply, (by norm_num : Nat.Prime 197).divisors]; decide]
    norm_num
  have hsig_fac : ArithmeticFunction.sigma 1 (315 * R) =
      123552 * ArithmeticFunction.sigma 1 (q0 ^ f0) * ArithmeticFunction.sigma 1 (q1 ^ f1) *
        ArithmeticFunction.sigma 1 (q2 ^ f2) := by
    have heq : 315 * R = 62055 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := by simp only [R]; ring
    rw [heq,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop2.pow_right f2),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop1.pow_right f1),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop0.pow_right f0),
        hsig_62055]
  -- Kill q0 in {199, 211} via deficiency of 62055 * q0
  have hq0_lo : 223 ≤ q0 := by
    by_contra hlt
    have hcases : q0 = 199 ∨ q0 = 211 := by
      interval_cases q0 <;> first | omega | (exfalso; norm_num at hq0p)
    have hd_mem : 62055 * q0 ∈ (315 * R).properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · have heq : 315 * R = 62055 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := by simp only [R]; ring
        rw [heq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 62055 (dvd_pow_self q0 (by omega))) _) _
      · have heq : 315 * R = 62055 * q0 ^ f0 * (q1 ^ f1 * q2 ^ f2) := by simp only [R]; ring
        rw [heq]
        have h1 : 62055 * q0 ≤ 62055 * q0 ^ f0 := Nat.mul_le_mul_left 62055 (Nat.le_self_pow (by omega) q0)
        have h2 : 1 < q1 ^ f1 * q2 ^ f2 := by
          have : 1 < q1 ^ f1 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q1)
          have : 1 ≤ q2 ^ f2 := Nat.one_le_pow _ _ hq2_pos
          nlinarith
        exact lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (by positivity) h2)
    have hdef : (62055 * q0).Deficient := hprim _ hd_mem
    have hsig_lt : ArithmeticFunction.sigma 1 (62055 * q0) < 2 * (62055 * q0) := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hmem : 62055 * q0 ∈ (62055 * q0).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
      have hpd : (62055 * q0).properDivisors = (62055 * q0).divisors.erase (62055 * q0) := by
        ext d; simp [Nat.mem_properDivisors, Nat.mem_divisors, (by positivity : 62055 * q0 ≠ 0)]
        constructor
        · rintro ⟨hd, hlt'⟩; exact ⟨ne_of_lt hlt', hd⟩
        · rintro ⟨hne, hd⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hd) hne⟩
      have := Finset.sum_erase_add (62055 * q0).divisors id hmem
      simp only [id_eq] at this; rw [← hpd] at this
      have : ∑ d ∈ (62055 * q0).properDivisors, d < 62055 * q0 := hdef
      omega
    have hsig_eq : ArithmeticFunction.sigma 1 (62055 * q0) = 123552 * (q0 + 1) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop0, hsig_62055,
          ArithmeticFunction.sigma_one_apply, hq0p.divisors, Finset.sum_insert (by simp; omega), Finset.sum_singleton]; ring
    rw [hsig_eq] at hsig_lt
    rcases hcases with rfl | rfl <;> omega
  have hab : (315 * R).Abundant := hweird.1
  have hsig_gt : 2 * (315 * R) < ArithmeticFunction.sigma 1 (315 * R) := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hmem : 315 * R ∈ (315 * R).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
    have hpd : (315 * R).properDivisors = (315 * R).divisors.erase (315 * R) := by
      ext d; simp [Nat.mem_properDivisors, Nat.mem_divisors, (by positivity : 315 * R ≠ 0)]
      constructor
      · rintro ⟨hd, hlt'⟩; exact ⟨ne_of_lt hlt', hd⟩
      · rintro ⟨hne, hd⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hd) hne⟩
    have := Finset.sum_erase_add (315 * R).divisors id hmem
    simp only [id_eq] at this; rw [← hpd] at this
    have : 315 * R < ∑ d ∈ (315 * R).properDivisors, d := hab
    omega
  have s0_lt := Erdos470_315_197.sigma_pp_lt (p := q0) (k := f0) hq0p
  have s1_lt := Erdos470_315_197.sigma_pp_lt (p := q1) (k := f1) hq1p
  have s2_lt := Erdos470_315_197.sigma_pp_lt (p := q2) (k := f2) hq2p
  have hratio_gt : 124110 * (q0 - 1) * (q1 - 1) * (q2 - 1) < 123552 * q0 * q1 * q2 := by
    set Q := q0 ^ f0 * q1 ^ f1 * q2 ^ f2
    have hpos_d : 0 < (q0 - 1) * (q1 - 1) * (q2 - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hp0' : 0 < (q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0) :=
      Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
    have hp1' : 0 < (q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1) :=
      Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
    have hp2' : 0 < (q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2) :=
      Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
    have hprod_lt :
        123552 * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
          ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) *
          ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)) <
        123552 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) := by
      have step1 := Nat.mul_lt_mul_of_pos_left s0_lt (by norm_num : 0 < 123552)
      have step2 := Nat.mul_lt_mul_of_pos_right step1 hp1'
      have step3 := Nat.mul_lt_mul_of_pos_left s1_lt (by positivity : 0 < 123552 * (q0 * q0 ^ f0))
      have step4 := Nat.mul_lt_mul_of_pos_right (lt_trans step2 step3) hp2'
      have step5 := Nat.mul_lt_mul_of_pos_left s2_lt (by positivity : 0 < 123552 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1))
      exact lt_trans step4 step5
    have hmul_gt : Q * (124110 * (q0 - 1) * (q1 - 1) * (q2 - 1)) < Q * (123552 * q0 * q1 * q2) := by
      calc Q * (124110 * (q0 - 1) * (q1 - 1) * (q2 - 1))
          = 2 * (315 * R) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) := by simp only [Q, R]; ring
        _ < ArithmeticFunction.sigma 1 (315 * R) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) :=
            Nat.mul_lt_mul_of_pos_right hsig_gt hpos_d
        _ = 123552 * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
              ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) *
              ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)) := by rw [hsig_fac]; ring
        _ < 123552 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) := hprod_lt
        _ = Q * (123552 * q0 * q1 * q2) := by simp only [Q]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul_gt
  have hq0_hi : q0 ≤ 664 := by
    by_contra h
    exact Erdos470_315_197.ratio_bound (c0 := 124110)
      (a0 := 665) (b0 := 664) (a1 := 667) (b1 := 666) (a2 := 669) (b2 := 668)
      (by norm_num) (by norm_num) (by norm_num)
      (by zify [show 1 ≤ q0 by omega]; linarith)
      (by zify [show 1 ≤ q1 by omega]; linarith)
      (by zify [show 1 ≤ q2 by omega]; linarith)
      (by norm_num) hratio_gt
  have hq1_hi : q1 ≤ 170200 := by
    by_contra h
    exact Erdos470_315_197.ratio_bound (c0 := 124110)
      (a0 := 223) (b0 := 222) (a1 := 170201) (b1 := 170200) (a2 := 170203) (b2 := 170202)
      (by norm_num) (by norm_num) (by norm_num)
      (by zify [show 1 ≤ q0 by omega]; linarith)
      (by zify [show 1 ≤ q1 by omega]; linarith)
      (by zify [show 1 ≤ q2 by omega]; linarith)
      (by norm_num) hratio_gt
  have hq1_ge227 : 227 ≤ q0 → q1 ≤ 21945 := by
    intro h227; by_contra h
    exact Erdos470_315_197.ratio_bound (c0 := 124110)
      (a0 := 227) (b0 := 226) (a1 := 21946) (b1 := 21945) (a2 := 21948) (b2 := 21947)
      (by norm_num) (by norm_num) (by norm_num)
      (by zify [show 1 ≤ q0 by omega]; linarith)
      (by zify [show 1 ≤ q1 by omega]; linarith)
      (by zify [show 1 ≤ q2 by omega]; linarith)
      (by norm_num) hratio_gt
  have hq1_223_f01 : q0 = 223 → f0 = 1 → q1 ≤ 62757 := by
    intro h223 hf01; by_contra h
    have hsig_q0 : ArithmeticFunction.sigma 1 (q0 ^ f0) = 224 := by
      rw [h223, hf01, pow_one, ArithmeticFunction.sigma_one_apply,
          (by norm_num : Nat.Prime 223).divisors]; decide
    have hmul : q1 ^ f1 * q2 ^ f2 * (124110 * 223 * (q1 - 1) * (q2 - 1)) <
        q1 ^ f1 * q2 ^ f2 * (123552 * 224 * q1 * q2) := by
      have hpos : 0 < (q1 - 1) * (q2 - 1) := Nat.mul_pos (by omega) (by omega)
      have hp1' : 0 < (q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1) :=
        Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
      have hp2' : 0 < (q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2) :=
        Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
      calc q1 ^ f1 * q2 ^ f2 * (124110 * 223 * (q1 - 1) * (q2 - 1))
          = 2 * (315 * R) * ((q1 - 1) * (q2 - 1)) := by simp only [R, h223, hf01, pow_one]; ring
        _ < ArithmeticFunction.sigma 1 (315 * R) * ((q1 - 1) * (q2 - 1)) := Nat.mul_lt_mul_of_pos_right hsig_gt hpos
        _ = (123552 * 224) * ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) *
              ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)) := by rw [hsig_fac, hsig_q0]; ring
        _ < (123552 * 224) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) := by
            have s1 := Nat.mul_lt_mul_of_pos_left s1_lt (by norm_num : 0 < 123552 * 224)
            have s2 := Nat.mul_lt_mul_of_pos_right s1 hp2'
            have s3 := Nat.mul_lt_mul_of_pos_left s2_lt (by positivity : 0 < 123552 * 224 * (q1 * q1 ^ f1))
            exact lt_trans s2 s3
        _ = q1 ^ f1 * q2 ^ f2 * (123552 * 224 * q1 * q2) := by ring
    have hr' := Nat.lt_of_mul_lt_mul_left hmul
    have hq1_le : q1 * 62757 ≤ 62758 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
    have hq2_le : q2 * 62759 ≤ 62760 * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; linarith
    have hbd2 : (123552 * 224 * (q1 * q2)) * (62757 * 62759) ≤
        (123552 * 224 * 62758 * 62760) * ((q1 - 1) * (q2 - 1)) := by
      have hm := Nat.mul_le_mul hq1_le hq2_le
      have := Nat.mul_le_mul_left (123552 * 224) hm
      linarith
    have hlt_c : 124110 * 223 * 62757 * 62759 < 123552 * 224 * 62758 * 62760 := by
      have h1 : (124110 * 223 * 62757 * 62759) * ((q1 - 1) * (q2 - 1)) <
          (123552 * 224 * 62758 * 62760) * ((q1 - 1) * (q2 - 1)) := by
        have s := Nat.mul_lt_mul_of_pos_right hr' (by norm_num : 0 < 62757 * 62759)
        linarith [s, hbd2]
      exact Nat.lt_of_mul_lt_mul_right h1
    norm_num at hlt_c
  have hq1_f12 : 2 ≤ f1 → q1 ≤ 41654 := by
    intro hf12; by_contra h
    have h1 : 223 ≤ q0 ^ f0 := le_trans hq0_lo (Nat.le_self_pow (by omega) q0)
    have h2 : 41655 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq1_pos hf12)
    have h3 : 41657 ≤ q2 ^ f2 := le_trans (by omega) (Nat.le_self_pow (by omega) q2)
    have hbd : 62055 * 223 * 41655 ^ 2 * 41657 ≤ 315 * R := by
      have : 315 * R = 62055 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := by simp only [R]; ring
      rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 62055 h1) h2) h3
    exact absurd (lt_of_le_of_lt hbd hn) (by norm_num)
  have hD1_def_info : ∀ (D1 : ℕ), D1 = 62055 * q0 ^ f0 * q1 ^ f1 →
      18 ≤ 2 * D1 - ∑ d ∈ D1.divisors, d ∧ ∑ d ∈ D1.divisors, d < 2 * D1 := by
    intro D1 hD1eq
    have hD1_pos : 0 < D1 := by rw [hD1eq]; positivity
    have hD1_mem : D1 ∈ (315 * R).properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · have : 315 * R = D1 * q2 ^ f2 := by rw [hD1eq]; simp only [R]; ring
        rw [this]; exact dvd_mul_right D1 _
      · have : 315 * R = D1 * q2 ^ f2 := by rw [hD1eq]; simp only [R]; ring
        rw [this]
        exact lt_mul_of_one_lt_right hD1_pos (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q2))
    have hdef : D1.Deficient := hprim D1 hD1_mem
    have hlt : ∑ d ∈ D1.divisors, d < 2 * D1 := by
      have hmem : D1 ∈ D1.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hD1_pos.ne'⟩
      have hpd : D1.properDivisors = D1.divisors.erase D1 := by
        ext d; simp [Nat.mem_properDivisors, Nat.mem_divisors, hD1_pos.ne']
        constructor
        · rintro ⟨hd, hlt'⟩; exact ⟨ne_of_lt hlt', hd⟩
        · rintro ⟨hne, hd⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hD1_pos hd) hne⟩
      have := Finset.sum_erase_add D1.divisors id hmem
      simp only [id_eq] at this; rw [← hpd] at this
      have : ∑ d ∈ D1.properDivisors, d < D1 := hdef
      omega
    have h9_sig : 9 ∣ ∑ d ∈ D1.divisors, d := by
      rw [← ArithmeticFunction.sigma_one_apply, hD1eq,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop1.pow_right f1),
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop0.pow_right f0),
          hsig_62055]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
    have h9_D1 : 9 ∣ 2 * D1 := by
      rw [hD1eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _) 2
    have h9_diff : 9 ∣ 2 * D1 - ∑ d ∈ D1.divisors, d := Nat.dvd_sub h9_D1 h9_sig
    have h4_sig : 4 ∣ ∑ d ∈ D1.divisors, d := by
      rw [← ArithmeticFunction.sigma_one_apply, hD1eq,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop1.pow_right f1),
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop0.pow_right f0),
          hsig_62055]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
    have hD1_odd : D1 % 2 = 1 := by
      have h0 := Nat.odd_iff.mp hq0odd
      have h1 := Nat.odd_iff.mp hq1odd
      rw [hD1eq]; simp [Nat.mul_mod, Nat.pow_mod, h0, h1]
    have hdiff_even : (2 * D1 - ∑ d ∈ D1.divisors, d) % 2 = 0 := by omega
    have hge18 : 18 ≤ 2 * D1 - ∑ d ∈ D1.divisors, d := by
      obtain ⟨k, hk⟩ := h9_diff
      have hkpos : 1 ≤ k := by omega
      have hk2 : 2 ≤ k := by omega
      omega
    exact ⟨hge18, hlt⟩
  have hq2_info : 2 ≤ f2 → q2 ≤ 287000 ∧ 196100 ≤ q0 * q1 ∧ 885 ≤ q0 + q1 := by
    intro hf22
    set D1 := 62055 * q0 ^ f0 * q1 ^ f1
    have ⟨_, hD1lt⟩ := hD1_def_info D1 rfl
    have hsig_D1_ge : 123552 * (q0 + 1) * q0 ^ (f0 - 1) * ((q1 + 1) * q1 ^ (f1 - 1)) ≤ ∑ d ∈ D1.divisors, d := by
      rw [← ArithmeticFunction.sigma_one_apply]
      have hf : ArithmeticFunction.sigma 1 D1 =
          123552 * ArithmeticFunction.sigma 1 (q0 ^ f0) * ArithmeticFunction.sigma 1 (q1 ^ f1) := by
        dsimp only [D1]
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop1.pow_right f1),
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop0.pow_right f0),
            hsig_62055]
      rw [hf]
      have hs0 := Erdos470_315_197.sigma_pp_ge_add hq0p hf0
      have hs1 := Erdos470_315_197.sigma_pp_ge_add hq1p hf1
      have e0 : q0 ^ f0 + q0 ^ (f0 - 1) = (q0 + 1) * q0 ^ (f0 - 1) := by
        rw [show q0 ^ f0 = q0 ^ (f0 - 1) * q0 by rw [← pow_succ, show f0 - 1 + 1 = f0 by omega]]; ring
      have e1 : q1 ^ f1 + q1 ^ (f1 - 1) = (q1 + 1) * q1 ^ (f1 - 1) := by
        rw [show q1 ^ f1 = q1 ^ (f1 - 1) * q1 by rw [← pow_succ, show f1 - 1 + 1 = f1 by omega]]; ring
      rw [e0] at hs0; rw [e1] at hs1
      have hmul_le := Nat.mul_le_mul (Nat.mul_le_mul_left 123552 hs0) hs1
      rw [show 123552 * (q0 + 1) * q0 ^ (f0 - 1) * ((q1 + 1) * q1 ^ (f1 - 1)) =
            123552 * ((q0 + 1) * q0 ^ (f0 - 1)) * ((q1 + 1) * q1 ^ (f1 - 1)) by ring]
      exact hmul_le
    have hD1_eq : D1 = q0 ^ (f0 - 1) * q1 ^ (f1 - 1) * (62055 * q0 * q1) := by
      dsimp only [D1]
      rw [show q0 ^ f0 = q0 ^ (f0 - 1) * q0 by rw [← pow_succ, show f0 - 1 + 1 = f0 by omega],
          show q1 ^ f1 = q1 ^ (f1 - 1) * q1 by rw [← pow_succ, show f1 - 1 + 1 = f1 by omega]]
      ring
    have hprod_lt : 123552 * (q0 + 1) * (q1 + 1) < 124110 * q0 * q1 := by
      have h1 : q0 ^ (f0 - 1) * q1 ^ (f1 - 1) * (123552 * (q0 + 1) * (q1 + 1)) <
          q0 ^ (f0 - 1) * q1 ^ (f1 - 1) * (124110 * q0 * q1) := by
        calc q0 ^ (f0 - 1) * q1 ^ (f1 - 1) * (123552 * (q0 + 1) * (q1 + 1))
            = 123552 * (q0 + 1) * q0 ^ (f0 - 1) * ((q1 + 1) * q1 ^ (f1 - 1)) := by ring
          _ ≤ ∑ d ∈ D1.divisors, d := hsig_D1_ge
          _ < 2 * D1 := hD1lt
          _ = q0 ^ (f0 - 1) * q1 ^ (f1 - 1) * (124110 * q0 * q1) := by rw [hD1_eq]; ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hsum_ge : 886 ≤ q0 + q1 := by
      have h1 : 123552 * (q0 + q1) < 558 * (q0 * q1) := by linarith only [hprod_lt]
      have h2 : 4 * (q0 * q1) ≤ (q0 + q1) * (q0 + q1) := by zify; nlinarith only [sq_nonneg ((q1 : ℤ) - (q0 : ℤ))]
      have h3 : 4 * (123552 * (q0 + q1)) < 558 * ((q0 + q1) * (q0 + q1)) := by linarith only [h1, h2]
      have h4 : 0 < q0 + q1 := by omega
      have h5 : 494208 < 558 * (q0 + q1) := Nat.lt_of_mul_lt_mul_right (by linarith only [h3] : 494208 * (q0 + q1) < 558 * (q0 + q1) * (q0 + q1))
      omega
    have hq01_lo : 196100 ≤ q0 * q1 := by
      have h1 : 123552 * (q0 + q1) < 558 * (q0 * q1) := by linarith only [hprod_lt]
      linarith only [h1, hsum_ge]
    have hq2_hi : q2 ≤ 287000 := by
      by_contra hgt
      have hp01 : 196100 ≤ q0 ^ f0 * q1 ^ f1 :=
        le_trans hq01_lo (Nat.mul_le_mul (Nat.le_self_pow (by omega) q0) (Nat.le_self_pow (by omega) q1))
      have hp2 : 287001 ^ 2 ≤ q2 ^ f2 :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq2_pos hf22)
      have hbd : 62055 * 196100 * 287001 ^ 2 ≤ 315 * R := by
        have : 315 * R = 62055 * (q0 ^ f0 * q1 ^ f1) * q2 ^ f2 := by simp only [R]; ring
        rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 62055 hp01) hp2
      exact absurd (lt_of_le_of_lt hbd hn) (by norm_num)
    exact ⟨hq2_hi, hq01_lo, by omega⟩
  -- Compute excess E = sigma(315*R) - 2*(315*R) = 624*(sigma(R) - R) - 6*R
  set E := (∑ d ∈ (315 * R).divisors, d) - 2 * (315 * R)
  have hE_eq : E = 624 * (∑ d ∈ R.properDivisors, d) - 6 * R := by
    have hsig := Erdos470_315_197.sigma_315_mul_R hcop315
    have hpdR := Erdos470_315_197.sum_proper_R_eq hRpos
    dsimp only [E]
    rw [hsig, ← hpdR, show 624 * (∑ d ∈ R.properDivisors, d + R) = 624 * ∑ d ∈ R.properDivisors, d + 624 * R by ring,
        show 2 * (315 * R) = 624 * R + 6 * R by ring, ← Nat.sub_sub, Nat.add_sub_cancel]
  have hE_pos : 1 ≤ E := by rw [ArithmeticFunction.sigma_one_apply] at hsig_gt; dsimp only [E]; omega
  have h3_dvd_E : 3 ∣ E := by
    have h1 : 3 ∣ ∑ d ∈ (315 * R).divisors, d := by
      rw [← ArithmeticFunction.sigma_one_apply, hsig_fac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _) _
    exact Nat.dvd_sub h1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by norm_num) _) 2)
  have hE_lo : 3 ≤ E := Nat.le_of_dvd hE_pos h3_dvd_E
  -- Show 318 * (sigma(R) - R) + 3 <= 6 * R, hence E <= 306 * (sigma(R) - R) - 3
  have hE_hi : E ≤ 306 * (∑ d ∈ R.properDivisors, d) - 3 := by
    have hq1_227 : 227 ≤ q1 := by by_contra h; interval_cases q1 <;> first | omega | norm_num at hq1p
    have hq2_229 : 229 ≤ q2 := by by_contra h; interval_cases q2 <;> first | omega | norm_num at hq2p
    have hsigR_fac : ArithmeticFunction.sigma 1 R =
        198 * ArithmeticFunction.sigma 1 (q0 ^ f0) * ArithmeticFunction.sigma 1 (q1 ^ f1) *
          ArithmeticFunction.sigma 1 (q2 ^ f2) := by
      have hcop197_0 : (197 : ℕ).Coprime (q0 ^ f0) :=
        ((by norm_num : Nat.Prime 197).coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq0p).mp h; omega).pow_right f0
      have hcop_1 : (197 * q0 ^ f0).Coprime (q1 ^ f1) :=
        Nat.Coprime.mul_left
          (((by norm_num : Nat.Prime 197).coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq1p).mp h; omega).pow_right f1)
          (((hq0p.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq hq0p hq1p).mp h; omega).pow_left f0).pow_right f1)
      have hcop_2 : (197 * q0 ^ f0 * q1 ^ f1).Coprime (q2 ^ f2) :=
        Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (((by norm_num : Nat.Prime 197).coprime_iff_not_dvd.mpr fun h => by
              have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq2p).mp h; omega).pow_right f2)
            (((hq0p.coprime_iff_not_dvd.mpr fun h => by
              have := (Nat.prime_dvd_prime_iff_eq hq0p hq2p).mp h; omega).pow_left f0).pow_right f2))
          (((hq1p.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq hq1p hq2p).mp h; omega).pow_left f1).pow_right f2)
      have hs197 : ArithmeticFunction.sigma 1 197 = 198 := by rw [ArithmeticFunction.sigma_one_apply]; decide
      simp only [R]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_2,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_1,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop197_0, hs197]
    have hsigR_lt : 318 * (∑ d ∈ R.divisors, d) < 324 * R := by
      have hp1' : 0 < (q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1) :=
        Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
      have hp2' : 0 < (q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2) :=
        Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
      have hpos_d : 0 < (q0 - 1) * (q1 - 1) * (q2 - 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hprod_lt :
          198 * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
            ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) *
            ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)) <
          198 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) := by
        have step1 := Nat.mul_lt_mul_of_pos_left s0_lt (by norm_num : 0 < 198)
        have step2 := Nat.mul_lt_mul_of_pos_right step1 hp1'
        have step3 := Nat.mul_lt_mul_of_pos_left s1_lt (by positivity : 0 < 198 * (q0 * q0 ^ f0))
        have step4 := Nat.mul_lt_mul_of_pos_right (lt_trans step2 step3) hp2'
        have step5 := Nat.mul_lt_mul_of_pos_left s2_lt (by positivity : 0 < 198 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1))
        exact lt_trans step4 step5
      have hm0 : q0 * 222 ≤ 223 * (q0 - 1) := by zify [show 1 ≤ q0 by omega]; linarith
      have hm1 : q1 * 226 ≤ 227 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
      have hm2 : q2 * 228 ≤ 229 * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; linarith
      have hbound : 318 * (198 * q0 * q1 * q2) * (222 * 226 * 228) ≤
          324 * (197 * (q0 - 1) * (q1 - 1) * (q2 - 1)) * (222 * 226 * 228) := by
        have mm := Nat.mul_le_mul (Nat.mul_le_mul hm0 hm1) hm2
        have c1 := Nat.mul_le_mul_left (318 * 198) mm
        have c2 := Nat.mul_le_mul_right ((q0 - 1) * (q1 - 1) * (q2 - 1))
          (by norm_num : 318 * 198 * 223 * 227 * 229 ≤ 324 * 197 * (222 * 226 * 228))
        linarith
      have hbound' : 318 * (198 * q0 * q1 * q2) ≤ 324 * (197 * (q0 - 1) * (q1 - 1) * (q2 - 1)) :=
        Nat.le_of_mul_le_mul_right hbound (by norm_num)
      have hmul :
          ((q0 - 1) * (q1 - 1) * (q2 - 1)) * (318 * ∑ d ∈ R.divisors, d) <
          ((q0 - 1) * (q1 - 1) * (q2 - 1)) * (324 * R) := by
        have hLHS : ((q0 - 1) * (q1 - 1) * (q2 - 1)) * (318 * ∑ d ∈ R.divisors, d) =
            318 * (198 * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
              ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) *
              ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2))) := by
          rw [← ArithmeticFunction.sigma_one_apply, hsigR_fac]; ring
        rw [hLHS]
        calc 318 * (198 * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
              ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) *
              ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)))
            < 318 * (198 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2)) :=
              Nat.mul_lt_mul_of_pos_left hprod_lt (by norm_num)
          _ = (q0 ^ f0 * q1 ^ f1 * q2 ^ f2) * (318 * (198 * q0 * q1 * q2)) := by ring
          _ ≤ (q0 ^ f0 * q1 ^ f1 * q2 ^ f2) * (324 * (197 * (q0 - 1) * (q1 - 1) * (q2 - 1))) :=
              Nat.mul_le_mul_left _ hbound'
          _ = ((q0 - 1) * (q1 - 1) * (q2 - 1)) * (324 * R) := by simp only [R]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hpdR := Erdos470_315_197.sum_proper_R_eq hRpos
    have h318_diff : 318 * (∑ d ∈ R.properDivisors, d) < 6 * R := by
      rw [← hpdR] at hsigR_lt; omega
    have h6_diff : 6 ∣ (6 * R - 318 * ∑ d ∈ R.properDivisors, d) :=
      Nat.dvd_sub (dvd_mul_right 6 R) (dvd_mul_of_dvd_left (by norm_num : 6 ∣ 318) _)
    have h3_gap : 318 * (∑ d ∈ R.properDivisors, d) + 3 ≤ 6 * R := by
      obtain ⟨k, hk⟩ := h6_diff
      have hk1 : 1 ≤ k := by omega
      omega
    rw [hE_eq]; omega
  -- Base layer Dbase = D315 * {1, 197, q0}
  let D315 := (315 : ℕ).divisors
  let Dbase : Finset ℕ := D315.image (· * 1) ∪ (D315.image (· * 197) ∪ D315.image (· * q0))
  have hcop_div : ∀ r, r ∣ R → (315 : ℕ).Coprime r := fun r hr => hcop315.coprime_dvd_right hr
  have h1_dvd : (1 : ℕ) ∣ R := one_dvd R
  have h197_dvd : (197 : ℕ) ∣ R := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _
  have hq0_dvd : q0 ∣ R := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q0 (by omega)) _) _) _
  have h197q0_le : 197 * q0 ≤ R := Nat.le_of_dvd hRpos
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 197 (dvd_pow_self q0 (by omega))) _) _)
  have hd_1_197 := Erdos470_315_197.coprime_disjoint_divs (r₁ := 1) (r₂ := 197) (by decide) (by decide) (by omega) (by norm_num) (by norm_num)
  have hd_1_q0 := Erdos470_315_197.coprime_disjoint_divs (r₁ := 1) (r₂ := q0) (by decide) (hcop_div q0 hq0_dvd) (by omega) (by norm_num) hq0_pos
  have hd_197_q0 := Erdos470_315_197.coprime_disjoint_divs (r₁ := 197) (r₂ := q0) (by decide) (hcop_div q0 hq0_dvd) (by omega) (by norm_num) hq0_pos
  have hmem_img : ∀ r, r ∣ R → r < R → ∀ x ∈ D315.image (· * r), x ∈ (315 * R).properDivisors := by
    intro r hr hlt x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hsd := Nat.dvd_of_mem_divisors hs
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hsd hr,
      lt_of_le_of_lt (Nat.mul_le_mul_right r (Nat.le_of_dvd (by decide) hsd))
        (Nat.mul_lt_mul_of_pos_left hlt (by decide))⟩
  have hbase_sub : Dbase ⊆ (315 * R).properDivisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h23
    · exact hmem_img 1 h1_dvd (by omega) x h1
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · exact hmem_img 197 h197_dvd (by nlinarith) x h2
      · exact hmem_img q0 hq0_dvd (by nlinarith) x h3
  have hbase_cov : ∀ y, 3 ≤ y → y ≤ 624 * (1 + 197 + q0) - 3 → Erdos470_315_197.SubSum Dbase y := by
    intro y hy1 hy2
    obtain ⟨s0, s1, s2, h0, h1', h2', heq⟩ := Erdos470_315_197.base197_cover hq0_lo hq0_hi hy1 hy2
    have u0 := Erdos470_315_197.subSum_image_mul (by norm_num : 0 < 1) (Erdos470_315_197.subSum_315_of_good h0)
    have u1 := Erdos470_315_197.subSum_image_mul (by norm_num : 0 < 197) (Erdos470_315_197.subSum_315_of_good h1')
    have u2 := Erdos470_315_197.subSum_image_mul hq0_pos (Erdos470_315_197.subSum_315_of_good h2')
    have u12 := Erdos470_315_197.subSum_union_add hd_197_q0 u1 u2
    have u012 := Erdos470_315_197.subSum_union_add (Finset.disjoint_union_right.mpr ⟨hd_1_197, hd_1_q0⟩) u0 u12
    rwa [show s0 * 1 + (s1 * 197 + s2 * q0) = y by linarith] at u012
  have hfold_sub : ∀ l : List ℕ, (∀ r ∈ l, r ∈ R.properDivisors) →
      ∀ y ∈ l.foldr (fun r D => D315.image (· * r) ∪ D) ∅, y ∈ (315 * R).properDivisors := by
    intro l hl; induction l with
    | nil => simp
    | cons r l ih =>
      intro y hy; simp only [List.foldr_cons, Finset.mem_union] at hy
      rcases hy with h | h
      · have hrr := Nat.mem_properDivisors.mp (hl r (by simp))
        exact hmem_img r hrr.1 hrr.2 y h
      · exact ih (fun r' hr' => hl r' (by simp [hr'])) y h
  -- Split on f2 = 1 && 2 * R0 < q2 vs the general full R.properDivisors fold
  set R0 := 197 * q0 ^ f0 * q1 ^ f1
  have hT_exists : ∃ T ⊆ (315 * R).properDivisors, ∑ d ∈ T, d = E := by
    by_cases hbig_q2 : f2 = 1 ∧ 2 * R0 < q2
    · rcases hbig_q2 with ⟨hf21, hq2_gt⟩
      let R0rest : Finset ℕ := R0.divisors.filter (q0 < ·)
      let rs0 : List ℕ := R0rest.sort (· ≤ ·)
      have hrs0_mem : ∀ r, r ∈ rs0 ↔ r ∈ R0rest := fun r => Finset.mem_sort (· ≤ ·)
      have hrs0_nodup : rs0.Nodup := Finset.sort_nodup _ _
      have hrs0_strict : rs0.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hle := (List.pairwise_iff_getElem.mp (Finset.pairwise_sort R0rest (· ≤ ·))) i j hi hj hij
        have hne : rs0[i] ≠ rs0[j] := (List.pairwise_iff_getElem.mp hrs0_nodup) i j hi hj hij
        exact lt_of_le_of_ne hle hne
      have hR0_low : R0.divisors.filter (· ≤ q0) = {1, 197, q0} := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hdle⟩
          exact Erdos470_315_197.divisors_le_q0 hq0p hq1p hq2p hq0_lo hq01 hq12 (hdvd.trans (dvd_mul_right R0 (q2 ^ f2))) hdle
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨one_dvd _, (by positivity : R0 ≠ 0)⟩, by omega⟩
          · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _, (by positivity : R0 ≠ 0)⟩, by omega⟩
          · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self d (by omega)) _) _, ne_of_gt (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hq0_pos _)) (pow_pos hq1_pos _))⟩, le_rfl⟩
      have hR0_sum_eq : (1 + 197 + q0) + rs0.sum = ∑ d ∈ R0.divisors, d := by
        have h1 : rs0.sum = ∑ d ∈ R0rest, d := by
          rw [← Erdos470_315_197.list_sum_eq_toFinset_sum rs0 hrs0_nodup]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp only [List.mem_toFinset, hrs0_mem]
        have hsp := Finset.sum_filter_add_sum_filter_not R0.divisors (· ≤ q0) id
        simp only [id_eq, not_le] at hsp
        rw [hR0_low, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsp
        dsimp only [R0rest] at h1
        omega
      let rs := rs0 ++ [q2]
      have hq2_gt_R0 : ∀ r ∈ rs0, r < q2 := fun r hr => by
        have hrR0 := Nat.le_of_dvd (by positivity : 0 < R0) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ((hrs0_mem r).mp hr)).1)
        omega
      have hrs_strict : rs.Pairwise (· < ·) := by
        rw [List.pairwise_append]; exact ⟨hrs0_strict, by simp, fun a ha b hb => by simp at hb; subst hb; exact hq2_gt_R0 a ha⟩
      have hq2_in_R : q2 ∣ R := by simp only [R, hf21, pow_one]; exact dvd_mul_left q2 R0
      have hR0_lt_R : R0 < R := by simp only [R, hf21, pow_one]; exact lt_mul_of_one_lt_right (by positivity) (by omega)
      have hq2_lt_R : q2 < R := by
        simp only [R, hf21, pow_one]
        have h1 : 1 ≤ q0 ^ f0 := Nat.one_le_pow _ _ hq0_pos
        have h2 : 1 ≤ q1 ^ f1 := Nat.one_le_pow _ _ hq1_pos
        have hgt1 : 1 < 197 * q0 ^ f0 * q1 ^ f1 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left 197 h1) h2
          omega
        exact lt_mul_of_one_lt_left hq2_pos hgt1
      have hstep_all : ∀ i (hi : i < rs.length), rs[i] + 3 ≤ 153 * ((1 + 197 + q0) + (rs.take i).sum) := by
        intro i hi
        by_cases hi0 : i < rs0.length
        · have hget : rs[i] = rs0[i] := List.getElem_append_left hi0
          have htake : rs.take i = rs0.take i := List.take_append_of_le_length (le_of_lt hi0)
          rw [hget, htake]
          have hmem_i := (hrs0_mem _).mp (List.getElem_mem hi0)
          have hgt_i := (Finset.mem_filter.mp hmem_i).2
          have hdvd_i := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hmem_i).1
          have hlt_q2 := hq2_gt_R0 _ (List.getElem_mem hi0)
          have hgap := Erdos470_315_197.R_div_gap153 hf0 hf1 hf2 hq0p hq1p hq2p hq0_lo hq0_hi hq01 hq12
            hq1_hi hq1_ge227 hq1_223_f01 hq1_f12 hq2_info (fun _ => Or.inr hlt_q2) (hdvd_i.trans (dvd_mul_right R0 (q2 ^ f2))) hgt_i
          have hsub_f : R.divisors.filter (· < rs0[i]) ⊆ {1, 197, q0} ∪ (rs0.take i).toFinset := by
            intro x hx; obtain ⟨hxR, hxlt⟩ := Finset.mem_filter.mp hx
            have hx_dvd : x ∣ R0 := by
              have hcp : x.Coprime q2 := hq2p.coprime_iff_not_dvd.mpr (fun hd => by
                have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hxR) hd; omega) |>.symm
              have hxd := Nat.dvd_of_mem_divisors hxR
              have hReq : R = R0 * q2 := by simp only [R, R0, hf21, pow_one]
              rw [hReq] at hxd; exact hcp.dvd_of_dvd_mul_right hxd
            by_cases hxq0 : x ≤ q0
            · apply Finset.mem_union_left
              simpa using Erdos470_315_197.divisors_le_q0 hq0p hq1p hq2p hq0_lo hq01 hq12 (hx_dvd.trans (dvd_mul_right R0 (q2 ^ f2))) hxq0
            · apply Finset.mem_union_right
              obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem ((hrs0_mem x).mpr (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hx_dvd, (by positivity : R0 ≠ 0)⟩, by omega⟩))
              have hji : j < i := by
                by_contra hge
                have hle : rs0[i] ≤ rs0[j] := by
                  by_cases heq : i = j
                  · subst heq; exact le_rfl
                  · exact le_of_lt ((List.pairwise_iff_getElem.mp hrs0_strict) i j hi0 hj (by omega))
                omega
              rw [List.mem_toFinset, List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_take, hxj]⟩
          have hsum_le := Finset.sum_le_sum_of_subset (f := id) hsub_f
          simp only [id_eq] at hsum_le
          have hdisj_l : Disjoint ({1, 197, q0} : Finset ℕ) (rs0.take i).toFinset := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; rw [List.mem_toFinset] at hx2
            have := (Finset.mem_filter.mp ((hrs0_mem x).mp (List.mem_of_mem_take hx2))).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1; omega
          rw [Finset.sum_union hdisj_l, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
              Finset.sum_singleton, Erdos470_315_197.list_sum_eq_toFinset_sum _ hrs0_nodup.take] at hsum_le
          exact hgap.trans (Nat.mul_le_mul_left 153 (by linarith))
        · have hi_eq : i = rs0.length := by simp [rs] at hi; omega
          subst hi_eq
          have hget : rs[rs0.length] = q2 := by simp [rs]
          have htake : rs.take rs0.length = rs0 := by simp [rs]
          rw [hget, htake, hR0_sum_eq]
          set D1 := 315 * R0
          have hD1eq : D1 = 62055 * q0 ^ f0 * q1 ^ f1 := by dsimp only [D1, R0]; ring
          have ⟨hdef18, _⟩ := hD1_def_info D1 hD1eq
          have hsig_D1 : ∑ d ∈ D1.divisors, d = 624 * ∑ d ∈ R0.divisors, d :=
            Erdos470_315_197.sigma_315_mul_R (hcop315.coprime_dvd_right (dvd_mul_right R0 (q2 ^ f2)))
          have hsig_n_eq : ∑ d ∈ (315 * R).divisors, d = (q2 + 1) * ∑ d ∈ D1.divisors, d := by
            rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply]
            have hReq : 315 * R = D1 * q2 := by simp only [D1, R, hf21, pow_one]; ring
            have hcop_D1_q2 : D1.Coprime q2 := by rw [hD1eq]; exact hcop2
            rw [hReq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_D1_q2,
                show ArithmeticFunction.sigma 1 q2 = q2 + 1 by
                  rw [ArithmeticFunction.sigma_one_apply, hq2p.divisors, Finset.sum_insert (by simp; omega), Finset.sum_singleton]; ring]
            ring
          have hgt0 : 2 * (D1 * q2) < (q2 + 1) * ∑ d ∈ D1.divisors, d := by
            rw [ArithmeticFunction.sigma_one_apply, hsig_n_eq] at hsig_gt
            have : 315 * R = D1 * q2 := by simp only [D1, R, hf21, pow_one]; ring
            rwa [this] at hsig_gt
          have h18q2 : 18 * q2 < ∑ d ∈ D1.divisors, d := by
            have hm := Nat.mul_le_mul_left q2 hdef18
            have hsub := Nat.mul_sub_left_distrib q2 (2 * D1) (∑ d ∈ D1.divisors, d)
            have heq_mul : q2 * (2 * D1) = 2 * (D1 * q2) := by ring
            have hle_mul : q2 * ∑ d ∈ D1.divisors, d ≤ q2 * (2 * D1) := Nat.mul_le_mul_left q2 (by omega)
            rw [add_mul, one_mul] at hgt0
            omega
          rw [hsig_D1] at h18q2
          have hsigR0_pos : 1 ≤ ∑ d ∈ R0.divisors, d :=
            Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩
          omega
      have hE_le : E ≤ 306 * ((1 + 197 + q0) + rs.sum) - 3 := by
        have hsum_rs : (1 + 197 + q0) + rs.sum = ∑ d ∈ R0.divisors, d + q2 := by
          simp only [rs, List.sum_append, List.sum_cons, List.sum_nil, add_zero]; linarith [hR0_sum_eq]
        rw [hsum_rs]
        set D1 := 315 * R0
        have hsig_D1 : ∑ d ∈ D1.divisors, d = 624 * ∑ d ∈ R0.divisors, d :=
          Erdos470_315_197.sigma_315_mul_R (hcop315.coprime_dvd_right (dvd_mul_right R0 (q2 ^ f2)))
        have hsig_n_eq : ∑ d ∈ (315 * R).divisors, d = (q2 + 1) * ∑ d ∈ D1.divisors, d := by
          rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply]
          have hReq : 315 * R = D1 * q2 := by simp only [D1, R, hf21, pow_one]; ring
          have hcop_D1_q2 : D1.Coprime q2 := by rw [show D1 = 62055 * q0 ^ f0 * q1 ^ f1 by dsimp only [D1, R0]; ring]; exact hcop2
          rw [hReq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_D1_q2,
              show ArithmeticFunction.sigma 1 q2 = q2 + 1 by
                rw [ArithmeticFunction.sigma_one_apply, hq2p.divisors, Finset.sum_insert (by simp; omega), Finset.sum_singleton]; ring]
          ring
        have hE_lt_D1 : E ≤ 624 * ∑ d ∈ R0.divisors, d := by
          dsimp only [E]; rw [hsig_n_eq, show 315 * R = D1 * q2 by simp only [D1, R, hf21, pow_one]; ring, hsig_D1]
          have ⟨_, hltD⟩ := hD1_def_info D1 (by dsimp only [D1, R0]; ring)
          rw [hsig_D1] at hltD
          have hle_q2 := Nat.mul_le_mul_left q2 (le_of_lt hltD)
          have hring : q2 * (2 * D1) = 2 * (D1 * q2) := by ring
          rw [add_mul, one_mul]
          omega
        -- Show 318 * sigR0 + 3 <= 306 * q2 using R0 < q2/2 and 50 * sigR0 < 51 * R0
        have hsigR0_tight : 50 * ∑ d ∈ R0.divisors, d < 51 * R0 := by
          have hs0 := Erdos470_315_197.sigma_pp_lt (p := q0) (k := f0) hq0p
          have hs1 := Erdos470_315_197.sigma_pp_lt (p := q1) (k := f1) hq1p
          have hc0 : (197 : ℕ).Coprime (q0 ^ f0) :=
            ((by norm_num : Nat.Prime 197).coprime_iff_not_dvd.mpr fun h => by
              have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq0p).mp h; omega).pow_right f0
          have hc1 : (197 * q0 ^ f0).Coprime (q1 ^ f1) :=
            Nat.Coprime.mul_left
              (((by norm_num : Nat.Prime 197).coprime_iff_not_dvd.mpr fun h => by
                have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq1p).mp h; omega).pow_right f1)
              (((hq0p.coprime_iff_not_dvd.mpr fun h => by
                have := (Nat.prime_dvd_prime_iff_eq hq0p hq1p).mp h; omega).pow_left f0).pow_right f1)
          have hsigR0_eq : ArithmeticFunction.sigma 1 R0 =
              198 * ArithmeticFunction.sigma 1 (q0 ^ f0) * ArithmeticFunction.sigma 1 (q1 ^ f1) := by
            dsimp only [R0]
            rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1,
                ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc0,
                show ArithmeticFunction.sigma 1 197 = 198 by rw [ArithmeticFunction.sigma_one_apply]; decide]
          have hq1_227 : 227 ≤ q1 := by by_contra h; interval_cases q1 <;> first | omega | norm_num at hq1p
          have hm0 : q0 * 222 ≤ 223 * (q0 - 1) := by zify [show 1 ≤ q0 by omega]; linarith
          have hm1 : q1 * 226 ≤ 227 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
          have hp1' : 0 < (q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1) :=
            Nat.mul_pos (by omega) (by rw [ArithmeticFunction.sigma_one_apply]; exact Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩)
          have hprod : 198 * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) * ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) <
              198 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) :=
            lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hs0 (by norm_num : 0 < 198)) hp1')
              (Nat.mul_lt_mul_of_pos_left hs1 (by positivity : 0 < 198 * (q0 * q0 ^ f0)))
          have hbd1 : 50 * (198 * q0 * q1) * (222 * 226) ≤ 51 * (197 * (q0 - 1) * (q1 - 1)) * (222 * 226) := by
            have mm := Nat.mul_le_mul hm0 hm1
            have c1 := Nat.mul_le_mul_left (50 * 198) mm
            have c2 := Nat.mul_le_mul_right ((q0 - 1) * (q1 - 1)) (by norm_num : 50 * 198 * 223 * 227 ≤ 51 * 197 * (222 * 226))
            linarith only [c1, c2]
          have hbd2 := Nat.le_of_mul_le_mul_right hbd1 (by norm_num)
          have hmul : (q0 - 1) * (q1 - 1) * (50 * ∑ d ∈ R0.divisors, d) < (q0 - 1) * (q1 - 1) * (51 * R0) := by
            rw [← ArithmeticFunction.sigma_one_apply]
            calc (q0 - 1) * (q1 - 1) * (50 * ArithmeticFunction.sigma 1 R0)
                = 50 * (198 * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) * ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1))) := by
                  rw [hsigR0_eq]; ring
              _ < 50 * (198 * (q0 * q0 ^ f0) * (q1 * q1 ^ f1)) := Nat.mul_lt_mul_of_pos_left hprod (by norm_num)
              _ = (q0 ^ f0 * q1 ^ f1) * (50 * (198 * q0 * q1)) := by ring
              _ ≤ (q0 ^ f0 * q1 ^ f1) * (51 * (197 * (q0 - 1) * (q1 - 1))) := Nat.mul_le_mul_left _ hbd2
              _ = (q0 - 1) * (q1 - 1) * (51 * R0) := by dsimp only [R0]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        omega
      have hrs_in_R : ∀ r ∈ rs, r ∈ R.properDivisors := by
        intro r hr; rcases List.mem_append.mp hr with h | h
        · have hrR0 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ((hrs0_mem r).mp h)).1
          exact Nat.mem_properDivisors.mpr ⟨hrR0.trans (dvd_mul_right R0 (q2 ^ f2)), lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hrR0) hR0_lt_R⟩
        · simp at h; subst h; exact Nat.mem_properDivisors.mpr ⟨hq2_in_R, hq2_lt_R⟩
      have hres := Erdos470_315_197.fold_sorted_half Dbase rs (1 + 197 + q0) (624 * (1 + 197 + q0))
        (fun r hr => Nat.pos_of_mem_properDivisors (hrs_in_R r hr))
        hrs_strict (by omega)
        (fun r hr => by
          have hrr := Nat.mem_properDivisors.mp (hrs_in_R r hr)
          have hgt : q0 < r := by
            rcases List.mem_append.mp hr with h | h
            · exact (Finset.mem_filter.mp ((hrs0_mem r).mp h)).2
            · simp at h; subst h; omega
          exact Finset.disjoint_union_left.mpr
            ⟨Erdos470_315_197.coprime_disjoint_divs (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega),
             Finset.disjoint_union_left.mpr
               ⟨Erdos470_315_197.coprime_disjoint_divs (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega),
                Erdos470_315_197.coprime_disjoint_divs (hcop_div q0 hq0_dvd) (hcop_div r hrr.1) (by omega) hq0_pos (by omega)⟩⟩)
        (fun r1 h1 r2 h2 hne => by
          have hr1 := Nat.mem_properDivisors.mp (hrs_in_R r1 h1)
          have hr2 := Nat.mem_properDivisors.mp (hrs_in_R r2 h2)
          exact Erdos470_315_197.coprime_disjoint_divs (hcop_div r1 hr1.1) (hcop_div r2 hr2.1) hne
            (Nat.pos_of_mem_properDivisors (hrs_in_R r1 h1)) (Nat.pos_of_mem_properDivisors (hrs_in_R r2 h2)))
        hstep_all hbase_cov E hE_lo hE_le
      obtain ⟨T, hT, hTsum⟩ := hres
      exact ⟨T, hT.trans (Finset.union_subset hbase_sub (hfold_sub rs hrs_in_R)), hTsum⟩
    · have hq2_f21 : f2 = 1 → q2 ≤ 2 * R0 ∨ False := fun hf21 => Or.inl (by
        by_contra h; exact hbig_q2 ⟨hf21, by omega⟩)
      let Rrest : Finset ℕ := R.properDivisors.filter (q0 < ·)
      let rs : List ℕ := Rrest.sort (· ≤ ·)
      have hrs_mem : ∀ r, r ∈ rs ↔ r ∈ Rrest := fun r => Finset.mem_sort (· ≤ ·)
      have hrs_nodup : rs.Nodup := Finset.sort_nodup _ _
      have hrs_strict : rs.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hle := (List.pairwise_iff_getElem.mp (Finset.pairwise_sort Rrest (· ≤ ·))) i j hi hj hij
        have hne : rs[i] ≠ rs[j] := (List.pairwise_iff_getElem.mp hrs_nodup) i j hi hj hij
        exact lt_of_le_of_ne hle hne
      have hR_low : R.properDivisors.filter (· ≤ q0) = {1, 197, q0} := by
        ext d; simp only [Finset.mem_filter, Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hdle⟩
          exact Erdos470_315_197.divisors_le_q0 hq0p hq1p hq2p hq0_lo hq01 hq12 hdvd hdle
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨h1_dvd, by omega⟩, by omega⟩
          · exact ⟨⟨h197_dvd, lt_of_lt_of_le (lt_mul_of_one_lt_right (by norm_num) (by omega : 1 < q0)) h197q0_le⟩, by omega⟩
          · exact ⟨⟨hq0_dvd, lt_of_lt_of_le (lt_mul_of_one_lt_left hq0_pos (by norm_num : 1 < 197)) h197q0_le⟩, le_rfl⟩
      have hbase_sum_eq : (1 + 197 + q0) + rs.sum = ∑ d ∈ R.properDivisors, d := by
        have h1 : rs.sum = ∑ d ∈ Rrest, d := by
          rw [← Erdos470_315_197.list_sum_eq_toFinset_sum rs hrs_nodup]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp only [List.mem_toFinset, hrs_mem]
        have hsp := Finset.sum_filter_add_sum_filter_not R.properDivisors (· ≤ q0) id
        simp only [id_eq, not_le] at hsp
        rw [hR_low, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsp
        dsimp only [Rrest] at h1
        omega
      have hstep_all : ∀ i (hi : i < rs.length), rs[i] + 3 ≤ 153 * ((1 + 197 + q0) + (rs.take i).sum) := by
        intro i hi
        have hmem_i := (hrs_mem _).mp (List.getElem_mem hi)
        obtain ⟨⟨hdvd_i, hlt_i⟩, hgt_i⟩ := by simpa only [Rrest, Finset.mem_filter, Nat.mem_properDivisors] using hmem_i
        have hgap_i := Erdos470_315_197.R_div_gap153 hf0 hf1 hf2 hq0p hq1p hq2p hq0_lo hq0_hi hq01 hq12
          hq1_hi hq1_ge227 hq1_223_f01 hq1_f12 hq2_info (fun hf21 => (hq2_f21 hf21).elim Or.inl (fun h => h.elim)) hdvd_i hgt_i
        have hsub_f : R.divisors.filter (· < rs[i]) ⊆ {1, 197, q0} ∪ (rs.take i).toFinset := by
          intro x hx; obtain ⟨hxR, hxlt⟩ := Finset.mem_filter.mp hx
          have hxdvd := Nat.dvd_of_mem_divisors hxR
          by_cases hxq0 : x ≤ q0
          · apply Finset.mem_union_left
            simpa using Erdos470_315_197.divisors_le_q0 hq0p hq1p hq2p hq0_lo hq01 hq12 hxdvd hxq0
          · apply Finset.mem_union_right
            obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem ((hrs_mem x).mpr (Finset.mem_filter.mpr
              ⟨Nat.mem_properDivisors.mpr ⟨hxdvd, lt_trans hxlt hlt_i⟩, by omega⟩))
            have hji : j < i := by
              by_contra hge
              have hle : rs[i] ≤ rs[j] := by
                by_cases heq : i = j
                · subst heq; exact le_rfl
                · exact le_of_lt ((List.pairwise_iff_getElem.mp hrs_strict) i j hi hj (by omega))
              omega
            rw [List.mem_toFinset, List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp [List.getElem_take, hxj]⟩
        have hsum_le := Finset.sum_le_sum_of_subset (f := id) hsub_f
        simp only [id_eq] at hsum_le
        have hdisj_l : Disjoint ({1, 197, q0} : Finset ℕ) (rs.take i).toFinset := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; rw [List.mem_toFinset] at hx2
          have := (Finset.mem_filter.mp ((hrs_mem x).mp (List.mem_of_mem_take hx2))).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1; omega
        rw [Finset.sum_union hdisj_l, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_singleton, Erdos470_315_197.list_sum_eq_toFinset_sum _ hrs_nodup.take] at hsum_le
        exact hgap_i.trans (Nat.mul_le_mul_left 153 (by linarith))
      have hrs_in_R : ∀ r ∈ rs, r ∈ R.properDivisors := fun r hr => (Finset.mem_filter.mp ((hrs_mem r).mp hr)).1
      have hres := Erdos470_315_197.fold_sorted_half Dbase rs (1 + 197 + q0) (624 * (1 + 197 + q0))
        (fun r hr => Nat.pos_of_mem_properDivisors (hrs_in_R r hr))
        hrs_strict (by omega)
        (fun r hr => by
          have hrr := Nat.mem_properDivisors.mp (hrs_in_R r hr)
          have hgt := (Finset.mem_filter.mp ((hrs_mem r).mp hr)).2
          exact Finset.disjoint_union_left.mpr
            ⟨Erdos470_315_197.coprime_disjoint_divs (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega),
             Finset.disjoint_union_left.mpr
               ⟨Erdos470_315_197.coprime_disjoint_divs (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega),
                Erdos470_315_197.coprime_disjoint_divs (hcop_div q0 hq0_dvd) (hcop_div r hrr.1) (by omega) hq0_pos (by omega)⟩⟩)
        (fun r1 h1 r2 h2 hne => by
          have hr1 := Nat.mem_properDivisors.mp (hrs_in_R r1 h1)
          have hr2 := Nat.mem_properDivisors.mp (hrs_in_R r2 h2)
          exact Erdos470_315_197.coprime_disjoint_divs (hcop_div r1 hr1.1) (hcop_div r2 hr2.1) hne
            (Nat.pos_of_mem_properDivisors (hrs_in_R r1 h1)) (Nat.pos_of_mem_properDivisors (hrs_in_R r2 h2)))
        hstep_all hbase_cov E hE_lo (by rwa [hbase_sum_eq])
      obtain ⟨T, hT, hTsum⟩ := hres
      exact ⟨T, hT.trans (Finset.union_subset hbase_sub (hfold_sub rs hrs_in_R)), hTsum⟩
  exact hweird.2 (Erdos470_315_197.is_pseudoperfect_of_excess_sum (by positivity) hab hT_exists)
