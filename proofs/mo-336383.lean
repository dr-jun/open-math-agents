import OMAStatements.S_mo_336383

namespace OMA.P_mo_336383

open OMA.S_mo_336383

private def blocks (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.range (k + 1)).filter fun ij => ij.1 < ij.2

private def blkSum (A : List ℕ) (ij : ℕ × ℕ) : ℕ :=
  ((A.drop ij.1).take (ij.2 - ij.1)).sum

private lemma le_card_blocks {k n : ℕ} (h : Achievable k n) : n ≤ (blocks k).card := by
  obtain ⟨A, hlen, _, hgood⟩ := h
  have hsub : Finset.Icc 1 n ⊆ (blocks k).image (blkSum A) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨i, j, hij, hjl, hsum⟩ := hgood m h1 h2
    refine Finset.mem_image.mpr ⟨(i, j), ?_, hsum⟩
    simp only [blocks, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hij⟩
  calc n = (Finset.Icc 1 n).card := by simp
    _ ≤ ((blocks k).image (blkSum A)).card := Finset.card_le_card hsub
    _ ≤ (blocks k).card := Finset.card_image_le

private lemma not_achievable_4_10 : ¬ Achievable 4 10 := by
  rintro ⟨A, hlen, _, hgood⟩
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp only [List.length_nil,
    List.length_cons, Nat.reduceEqDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.reduceAdd, false_and, reduceCtorEq] at hlen
  let M : List ℕ := [a, a + b, a + b + c, a + b + c + d, b, b + c, b + c + d, c, c + d, d]
  have hmem : ∀ m ∈ Finset.Icc 1 10, m ∈ M := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨i, j, hij, hjl, hsum⟩ := hgood m h1 h2
    have hi : i < 4 := by simp only [List.length_cons, List.length_nil] at hjl; omega
    have hj : j ≤ 4 := by simp only [List.length_cons, List.length_nil] at hjl; omega
    interval_cases i <;> interval_cases j <;>
      first
      | omega
      | (simp only [List.drop, List.take, List.sum_cons, List.sum_nil, add_zero] at hsum
         simp only [M, List.mem_cons, List.not_mem_nil, or_false]
         omega)
  have hsub : Finset.Icc 1 10 ⊆ M.toFinset := fun m hm => List.mem_toFinset.mpr (hmem m hm)
  have hcard_le : M.toFinset.card ≤ 10 := le_trans M.toFinset_card_le (by rfl)
  have h10 : (Finset.Icc 1 10).card = 10 := by decide
  have heq : M.toFinset = Finset.Icc 1 10 :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hnd : M.Nodup := by
    have hdedup_sub : M.dedup.toFinset = M.toFinset := by
      ext x; simp
    have hcard1 : M.dedup.length = M.toFinset.card := by
      rw [← hdedup_sub, List.toFinset_card_of_nodup (List.nodup_dedup M)]
    have hcard2 : M.toFinset.card = 10 := by rw [heq]; exact h10
    have hmlen : M.length = 10 := rfl
    exact List.dedup_eq_self.mp ((List.dedup_sublist M).eq_of_length (by omega))
  have hsum : M.sum = ∑ m ∈ Finset.Icc 1 10, m := by
    have h1 : ∑ m ∈ M.toFinset, m = (M.map fun x : ℕ => x).sum := List.sum_toFinset (fun x : ℕ => x) hnd
    rw [← heq, h1, List.map_id']
  have h55 : ∑ m ∈ Finset.Icc 1 10, m = 55 := by norm_num [Finset.sum_Icc_succ_top]
  rw [h55] at hsum
  simp only [M, List.sum_cons, List.sum_nil, add_zero] at hsum
  omega

private lemma proof :
    IsGreatest {n | Achievable 1 n} 1 ∧ IsGreatest {n | Achievable 2 n} 3 ∧
    IsGreatest {n | Achievable 3 n} 6 ∧ IsGreatest {n | Achievable 4 n} 9 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨[1], by simp, by simp, fun m h1 h2 => ?_⟩
    interval_cases m; exact ⟨0, 1, by omega, by simp, by simp⟩
  · intro n hn
    have h := le_card_blocks hn
    have hc : (blocks 1).card = 1 := by decide
    omega
  · refine ⟨[1, 2], by simp, by simp, fun m h1 h2 => ?_⟩
    interval_cases m
    · exact ⟨0, 1, by omega, by simp, by simp⟩
    · exact ⟨1, 2, by omega, by simp, by simp⟩
    · exact ⟨0, 2, by omega, by simp, by simp⟩
  · intro n hn
    have h := le_card_blocks hn
    have hc : (blocks 2).card = 3 := by decide
    omega
  · refine ⟨[1, 3, 2], by simp, by simp, fun m h1 h2 => ?_⟩
    interval_cases m
    · exact ⟨0, 1, by omega, by simp, by simp⟩
    · exact ⟨2, 3, by omega, by simp, by simp⟩
    · exact ⟨1, 2, by omega, by simp, by simp⟩
    · exact ⟨0, 2, by omega, by simp, by simp⟩
    · exact ⟨1, 3, by omega, by simp, by simp⟩
    · exact ⟨0, 3, by omega, by simp, by simp⟩
  · intro n hn
    have h := le_card_blocks hn
    have hc : (blocks 3).card = 6 := by decide
    omega
  · refine ⟨[1, 1, 4, 3], by simp, by simp, fun m h1 h2 => ?_⟩
    interval_cases m
    · exact ⟨0, 1, by omega, by simp, by simp⟩
    · exact ⟨0, 2, by omega, by simp, by simp⟩
    · exact ⟨3, 4, by omega, by simp, by simp⟩
    · exact ⟨2, 3, by omega, by simp, by simp⟩
    · exact ⟨1, 3, by omega, by simp, by simp⟩
    · exact ⟨0, 3, by omega, by simp, by simp⟩
    · exact ⟨2, 4, by omega, by simp, by simp⟩
    · exact ⟨1, 4, by omega, by simp, by simp⟩
    · exact ⟨0, 4, by omega, by simp, by simp⟩
  · intro n hn
    have h := le_card_blocks hn
    have hc : (blocks 4).card = 10 := by decide
    by_contra hgt
    have hn10 : n = 10 := by omega
    rw [hn10] at hn
    exact not_achievable_4_10 hn

end OMA.P_mo_336383

theorem OMA.solution : type_of% @OMA.S_mo_336383.main :=
  OMA.P_mo_336383.proof
