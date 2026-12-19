import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def prefix7 : List ℕ := [1, 3, 7, 9, 11, 19, 21]

private def baseDivs31 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]
private def tail31 : List ℕ := [31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 28861, 30723, 31899, 33957, 37107, 45353, 50127, 58311, 58653, 71687, 86583, 92169, 95697, 116963, 136059, 150381, 202027, 215061, 259749, 317471, 350889, 408177, 606081, 645183, 952413, 1052667, 1818243, 2222297, 2857239, 6666891]
private def baseDivs41 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 7203, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 21609, 26411, 28861, 30723, 31899, 33957, 37107, 45353, 45619, 50127, 58311, 58653, 71687, 74431, 79233, 86583, 92169, 95697, 116963, 136059, 136857, 150381, 202027, 215061, 223293, 237699, 259749, 317471, 350889, 408177, 410571, 501809, 606081, 645183, 669879, 818741, 952413, 1052667, 1414189, 1505427, 1818243, 2222297, 2456223, 2857239, 4242567, 4516281, 6666891, 7368669, 12727701, 15556079, 20000673, 46668237]
private def tail41 : List ℕ := [31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 7203, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 19437, 19551, 21483, 21609, 26411, 28861, 30723, 31899, 33957, 37107, 45353, 45619, 50127, 58311, 58653, 71687, 74431, 79233, 86583, 92169, 95697, 116963, 136059, 136857, 150381, 202027, 215061, 223293, 237699, 259749, 317471, 350889, 408177, 410571, 501809, 606081, 645183, 669879, 818741, 952413, 1052667, 1414189, 1505427, 1818243, 2222297, 2456223, 2857239, 4242567, 4516281, 6666891, 7368669, 12727701, 15556079, 20000673, 46668237]
private def baseDivs32 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 961, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 2883, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 6727, 7161, 8379, 8649, 10241, 10571, 10633, 11319, 12369, 13167, 13671, 16709, 18259, 19437, 19551, 20181, 21483, 28861, 30723, 31713, 31899, 33957, 37107, 45353, 47089, 50127, 54777, 58311, 58653, 60543, 71687, 73997, 86583, 92169, 95139, 95697, 116963, 127813, 136059, 141267, 150381, 164331, 200849, 202027, 215061, 221991, 259749, 317471, 329623, 350889, 383439, 408177, 423801, 517979, 602547, 606081, 645183, 665973, 894691, 952413, 988869, 1052667, 1150317, 1405943, 1553937, 1807641, 1818243, 2222297, 2684073, 2857239, 2966607, 3625853, 4217829, 4661811, 6262837, 6666891, 8052219, 9841601, 10877559, 12653487, 18788511, 20000673, 29524803, 32632677, 56365533, 68891207, 88574409, 206673621]
private def tail32 : List ℕ := [31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 961, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2793, 2883, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 6727, 7161, 8379, 8649, 10241, 10571, 10633, 11319, 12369, 13167, 13671, 16709, 18259, 19437, 19551, 20181, 21483, 28861, 30723, 31713, 31899, 33957, 37107, 45353, 47089, 50127, 54777, 58311, 58653, 60543, 71687, 73997, 86583, 92169, 95139, 95697, 116963, 127813, 136059, 141267, 150381, 164331, 200849, 202027, 215061, 221991, 259749, 317471, 329623, 350889, 383439, 408177, 423801, 517979, 602547, 606081, 645183, 665973, 894691, 952413, 988869, 1052667, 1150317, 1405943, 1553937, 1807641, 1818243, 2222297, 2684073, 2857239, 2966607, 3625853, 4217829, 4661811, 6262837, 6666891, 8052219, 9841601, 10877559, 12653487, 18788511, 20000673, 29524803, 32632677, 56365533, 68891207, 88574409, 206673621]
private def baseDivs51 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 7203, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 16807, 19437, 19551, 21483, 21609, 26411, 28861, 30723, 31899, 33957, 37107, 45353, 45619, 50127, 50421, 58311, 58653, 71687, 74431, 79233, 86583, 92169, 95697, 116963, 136059, 136857, 150381, 151263, 184877, 202027, 215061, 223293, 237699, 259749, 317471, 319333, 350889, 408177, 410571, 501809, 521017, 554631, 606081, 645183, 669879, 818741, 952413, 957999, 1052667, 1414189, 1505427, 1563051, 1663893, 1818243, 2222297, 2456223, 2857239, 2873997, 3512663, 4242567, 4516281, 4689153, 5731187, 6666891, 7368669, 9899323, 10537989, 12727701, 15556079, 17193561, 20000673, 29697969, 31613967, 46668237, 51580683, 89093907, 108892553, 140004711, 326677659]
private def tail51 : List ℕ := [31, 33, 49, 57, 63, 77, 93, 99, 133, 147, 171, 209, 217, 231, 279, 341, 343, 399, 441, 539, 589, 627, 651, 693, 931, 1023, 1029, 1197, 1463, 1519, 1617, 1767, 1881, 1953, 2387, 2401, 2793, 3069, 3087, 3773, 4123, 4389, 4557, 4851, 5301, 6479, 6517, 7161, 7203, 8379, 10241, 10633, 11319, 12369, 13167, 13671, 16709, 16807, 19437, 19551, 21483, 21609, 26411, 28861, 30723, 31899, 33957, 37107, 45353, 45619, 50127, 50421, 58311, 58653, 71687, 74431, 79233, 86583, 92169, 95697, 116963, 136059, 136857, 150381, 151263, 184877, 202027, 215061, 223293, 237699, 259749, 317471, 319333, 350889, 408177, 410571, 501809, 521017, 554631, 606081, 645183, 669879, 818741, 952413, 957999, 1052667, 1414189, 1505427, 1563051, 1663893, 1818243, 2222297, 2456223, 2857239, 2873997, 3512663, 4242567, 4516281, 4689153, 5731187, 6666891, 7368669, 9899323, 10537989, 12727701, 15556079, 17193561, 20000673, 29697969, 31613967, 46668237, 51580683, 89093907, 108892553, 140004711, 326677659]

private def checkListSum : List ℕ → ℕ → Bool
  | [], s => s == 0
  | d :: ds, s => checkListSum ds s || (d ≤ s && checkListSum ds (s - d))

private def checkRange (L : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i => checkListSum L (lo + i)

private def tailHi (hi : ℕ) : List ℕ → ℕ
  | [] => hi
  | d :: ds => tailHi (hi + d) ds

private def checkTail (hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (7 + d ≤ hi + 1) && checkTail (hi + d) ds

private theorem ok_p7 : checkRange prefix7 7 64 = true := by decide +kernel

private theorem ok_split31 : prefix7 ++ tail31 = baseDivs31 := by decide +kernel
private theorem ok_nodup31 : baseDivs31.Nodup := by decide +kernel
private theorem ok_dvd31 : baseDivs31.all (fun d => 20000673 % d == 0 && decide (d < 20000673)) = true := by
  decide +kernel
private theorem ok_tail31 : checkTail 64 tail31 = true := by decide +kernel
private theorem ok_tailHi31 : tailHi 64 tail31 = 19935320 := by decide +kernel

private theorem ok_split41 : prefix7 ++ tail41 = baseDivs41 := by decide +kernel
private theorem ok_nodup41 : baseDivs41.Nodup := by decide +kernel
private theorem ok_dvd41 : baseDivs41.all (fun d => 140004711 % d == 0 && decide (d < 140004711)) = true := by
  decide +kernel
private theorem ok_tail41 : checkTail 64 tail41 = true := by decide +kernel
private theorem ok_tailHi41 : tailHi 64 tail41 = 139647122 := by decide +kernel

private theorem ok_split32 : prefix7 ++ tail32 = baseDivs32 := by decide +kernel
private theorem ok_nodup32 : baseDivs32.Nodup := by decide +kernel
private theorem ok_dvd32 : baseDivs32.all (fun d => 620020863 % d == 0 && decide (d < 620020863)) = true := by
  decide +kernel
private theorem ok_tail32 : checkTail 64 tail32 = true := by decide +kernel
private theorem ok_tailHi32 : tailHi 64 tail32 = 619243130 := by decide +kernel

private theorem ok_split51 : prefix7 ++ tail51 = baseDivs51 := by decide +kernel
private theorem ok_nodup51 : baseDivs51.Nodup := by decide +kernel
private theorem ok_dvd51 : baseDivs51.all (fun d => 980032977 % d == 0 && decide (d < 980032977)) = true := by
  decide +kernel
private theorem ok_tail51 : checkTail 64 tail51 = true := by decide +kernel
private theorem ok_tailHi51 : tailHi 64 tail51 = 977629736 := by decide +kernel

private def IntervalCovered (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ hi → ∃ t ⊆ S, ∑ x ∈ t, x = s

private lemma subsetSum_of_checkListSum :
    ∀ (L : List ℕ) (_ : L.Nodup) (s : ℕ), checkListSum L s = true →
      ∃ t ⊆ L.toFinset, ∑ x ∈ t, x = s
  | [], _, s, h => by
    simp [checkListSum] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | d :: ds, hnd, s, h => by
    simp only [checkListSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hnd
    rcases h with h | ⟨hd_le, hs⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 s h
      exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢; exact Or.inr hx), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_checkListSum ds hnd.2 (s - d) hs
      have hd_not : d ∉ t := fun hm => hnd.1 (by simpa using ht hm)
      refine ⟨insert d t, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.toFinset_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ht hx)
      · rw [Finset.sum_insert hd_not, hsum]
        omega

private lemma intervalCovered_of_checkRange (L : List ℕ) (hnd : L.Nodup) (lo hi : ℕ)
    (h : checkRange L lo hi = true) : IntervalCovered L.toFinset lo hi := by
  intro s hs1 hs2
  simp only [checkRange, List.all_eq_true, List.mem_range] at h
  have hmem := h (s - lo) (by omega)
  rw [show lo + (s - lo) = s by omega] at hmem
  exact subsetSum_of_checkListSum L hnd s hmem

private lemma intervalCovered_tail :
    ∀ (L2 L1 : List ℕ) (hi : ℕ), (L1 ++ L2).Nodup →
      IntervalCovered L1.toFinset 7 hi →
      checkTail hi L2 = true →
      IntervalCovered (L1 ++ L2).toFinset 7 (tailHi hi L2)
  | [], L1, hi, _, hcov, _ => by simpa [tailHi] using hcov
  | d :: ds, L1, hi, hnd, hcov, hchk => by
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ L1 := by
      rw [List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 d hm d (List.mem_cons_self ..) rfl
    have hnd' : ((L1 ++ [d]) ++ ds).Nodup := by simpa [List.append_assoc] using hnd
    have hcov' : IntervalCovered (L1 ++ [d]).toFinset 7 (hi + d) := by
      intro s hs1 hs2
      by_cases hs : s ≤ hi
      · obtain ⟨t, ht, hsum⟩ := hcov s hs1 hs
        exact ⟨t, ht.trans (fun x hx => by simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx), hsum⟩
      · have hlo : 7 ≤ s - d := by omega
        have hhi : s - d ≤ hi := by omega
        obtain ⟨t, ht, hsum⟩ := hcov (s - d) hlo hhi
        have hd_not_t : d ∉ t := fun hm => hd_not (by simpa using ht hm)
        refine ⟨insert d t, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (ht hx)
        · rw [Finset.sum_insert hd_not_t, hsum]
          omega
    have hfin := intervalCovered_tail ds (L1 ++ [d]) (hi + d) hnd' hcov' hchk.2
    simpa [List.append_assoc, tailHi] using hfin

private lemma baseDivs31_covered :
    (∀ x ∈ baseDivs31.toFinset, x ∣ 20000673 ∧ x < 20000673) ∧
    IntervalCovered baseDivs31.toFinset 7 19935320 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd31
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hnd_p7 : prefix7.Nodup := by
      have h := ok_nodup31
      rw [← ok_split31, List.nodup_append] at h
      exact h.1
    have hcov0 : IntervalCovered prefix7.toFinset 7 64 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 7 64 ok_p7
    have hnd_sp : (prefix7 ++ tail31).Nodup := ok_split31 ▸ ok_nodup31
    have hcov1 := intervalCovered_tail tail31 prefix7 64 hnd_sp hcov0 ok_tail31
    rw [ok_split31, ok_tailHi31] at hcov1
    exact hcov1

private lemma baseDivs41_covered :
    (∀ x ∈ baseDivs41.toFinset, x ∣ 140004711 ∧ x < 140004711) ∧
    IntervalCovered baseDivs41.toFinset 7 139647122 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd41
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hnd_p7 : prefix7.Nodup := by
      have h := ok_nodup41
      rw [← ok_split41, List.nodup_append] at h
      exact h.1
    have hcov0 : IntervalCovered prefix7.toFinset 7 64 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 7 64 ok_p7
    have hnd_sp : (prefix7 ++ tail41).Nodup := ok_split41 ▸ ok_nodup41
    have hcov1 := intervalCovered_tail tail41 prefix7 64 hnd_sp hcov0 ok_tail41
    rw [ok_split41, ok_tailHi41] at hcov1
    exact hcov1

private lemma baseDivs32_covered :
    (∀ x ∈ baseDivs32.toFinset, x ∣ 620020863 ∧ x < 620020863) ∧
    IntervalCovered baseDivs32.toFinset 7 619243130 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd32
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hnd_p7 : prefix7.Nodup := by
      have h := ok_nodup32
      rw [← ok_split32, List.nodup_append] at h
      exact h.1
    have hcov0 : IntervalCovered prefix7.toFinset 7 64 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 7 64 ok_p7
    have hnd_sp : (prefix7 ++ tail32).Nodup := ok_split32 ▸ ok_nodup32
    have hcov1 := intervalCovered_tail tail32 prefix7 64 hnd_sp hcov0 ok_tail32
    rw [ok_split32, ok_tailHi32] at hcov1
    exact hcov1

private lemma baseDivs51_covered :
    (∀ x ∈ baseDivs51.toFinset, x ∣ 980032977 ∧ x < 980032977) ∧
    IntervalCovered baseDivs51.toFinset 7 977629736 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset] at hx
    have h := ok_dvd51
    rw [List.all_eq_true] at h
    have hx' := h x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    exact ⟨Nat.dvd_of_mod_eq_zero hx'.1, hx'.2⟩
  · have hnd_p7 : prefix7.Nodup := by
      have h := ok_nodup51
      rw [← ok_split51, List.nodup_append] at h
      exact h.1
    have hcov0 : IntervalCovered prefix7.toFinset 7 64 :=
      intervalCovered_of_checkRange prefix7 hnd_p7 7 64 ok_p7
    have hnd_sp : (prefix7 ++ tail51).Nodup := ok_split51 ▸ ok_nodup51
    have hcov1 := intervalCovered_tail tail51 prefix7 64 hnd_sp hcov0 ok_tail51
    rw [ok_split51, ok_tailHi51] at hcov1
    exact hcov1

private lemma covered_scale_step {S : Finset ℕ} {M q hi : ℕ}
    (hS : ∀ x ∈ S, x ∣ M ∧ x < M)
    (hcov : IntervalCovered S 7 hi)
    (hq1 : 1 < q)
    (hcop : q.Coprime M)
    (hstep : 7 * q + 7 ≤ hi + 1) :
    (∀ x ∈ S ∪ S.image (q * ·), x ∣ M * q ∧ x < M * q) ∧
    IntervalCovered (S ∪ S.image (q * ·)) 7 (hi * (q + 1)) := by
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    simp at hcop
    omega
  have hdisj : Disjoint S (S.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxIm
    rw [Finset.mem_image] at hxIm
    rcases hxIm with ⟨y, _, rfl⟩
    have hdvdM : q ∣ M := dvd_trans (dvd_mul_right q y) (hS (q * y) hxS).1
    have hq_dvd_one : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl q) hdvdM
    have hq_eq_one := Nat.dvd_one.mp hq_dvd_one
    omega
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxS | ⟨y, hyS, rfl⟩
    · refine ⟨dvd_mul_of_dvd_left (hS x hxS).1 q, ?_⟩
      exact lt_of_lt_of_le (hS x hxS).2 (Nat.le_mul_of_pos_right M (by omega))
    · refine ⟨mul_dvd_mul_left q (hS y hyS).1 |>.trans (by rw [mul_comm]), ?_⟩
      calc q * y < q * M := Nat.mul_lt_mul_of_pos_left (hS y hyS).2 (by omega)
        _ = M * q := mul_comm q M
  · intro s hs7 hshi
    by_cases hs : s ≤ hi
    · obtain ⟨t, ht, hsum⟩ := hcov s hs7 hs
      exact ⟨t, ht.trans Finset.subset_union_left, hsum⟩
    · have hq0 : 0 < q := by omega
      let k := min hi ((s - 7) / q)
      let r := s - q * k
      have hk_lo : 7 ≤ k := by
        dsimp [k]
        apply le_min
        · omega
        · rw [Nat.le_div_iff_mul_le hq0]
          omega
      have hk_hi : k ≤ hi := min_le_left _ _
      have hdiv_mod := Nat.div_add_mod (s - 7) q
      have hmod_lt := Nat.mod_lt (s - 7) hq0
      have hqr_eq : q * k + r = s := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_lo : 7 ≤ r := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hle : q * hi ≤ s - 7 := by linarith [(Nat.le_div_iff_mul_le hq0).mp hcmp]
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          omega
      have hr_hi : r ≤ hi := by
        dsimp [k, r]
        by_cases hcmp : hi ≤ (s - 7) / q
        · rw [min_eq_left hcmp]
          have hmul : hi * (q + 1) = q * hi + hi := by ring
          omega
        · rw [min_eq_right (le_of_not_ge hcmp)]
          have hq_hi : q + 6 ≤ hi := by nlinarith
          omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov r hr_lo hr_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov k hk_lo hk_hi
      have hdt : Disjoint t1 (t2.image (q * ·)) :=
        hdisj.mono ht1 (Finset.image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
      rw [Finset.sum_union hdt, hsum1, Finset.sum_image]
      · have hqsum : ∑ x ∈ t2, q * x = q * ∑ x ∈ t2, x := (Finset.mul_sum t2 id q).symm
        rw [hqsum, hsum2]
        omega
      · intro a _ b _ hab
        exact mul_left_cancel₀ (by omega) hab

private lemma sum_divisors_prime_eq {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private lemma coprime_prime_of_lt {p q : ℕ} (hq : q.Prime) (hp : 0 < p) (hlt : p < q) :
    q.Coprime p :=
  hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hlt)

private lemma prime_919 : Nat.Prime 919 := by decide +kernel

private lemma sum_divisors_baseM31 : ∑ d ∈ (20000673 : ℕ).divisors, d = 39936000 := by
  have h1 : (20000673 : ℕ) = 9 * (343 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 9 (343 * (11 * (19 * 31))) := by decide +kernel
  have c2 : Nat.Coprime 343 (11 * (19 * 31)) := by decide +kernel
  have c3 : Nat.Coprime 11 (19 * 31) := by decide +kernel
  have c4 : Nat.Coprime 19 31 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul, c4.sum_divisors_mul]
  have s9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide +kernel
  have s7 : ∑ d ∈ (343 : ℕ).divisors, d = 400 := by decide +kernel
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide +kernel
  have s19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide +kernel
  have s31 : ∑ d ∈ (31 : ℕ).divisors, d = 32 := by decide +kernel
  rw [s9, s7, s11, s19, s31]

private lemma coprime_baseM31 {q : ℕ} (hq : q.Prime) (hgt : 31 < q) :
    q.Coprime 20000673 := by
  have h1 : (20000673 : ℕ) = 9 * (343 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c9 : q.Coprime 9 := (coprime_prime_of_lt (p := 3) hq (by decide) (by omega)).pow_right 2
  have c7 : q.Coprime 343 := (coprime_prime_of_lt (p := 7) hq (by decide) (by omega)).pow_right 3
  have c11 : q.Coprime 11 := coprime_prime_of_lt hq (by decide) (by omega)
  have c19 : q.Coprime 19 := coprime_prime_of_lt hq (by decide) (by omega)
  have c31 : q.Coprime 31 := (coprime_prime_of_lt (p := 31) hq (by decide) (by omega)).pow_right 1
  exact c9.mul_right (c7.mul_right (c11.mul_right (c19.mul_right c31)))

private lemma sum_divisors_baseM41 : ∑ d ∈ (140004711 : ℕ).divisors, d = 279651840 := by
  have h1 : (140004711 : ℕ) = 9 * (2401 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 9 (2401 * (11 * (19 * 31))) := by decide +kernel
  have c2 : Nat.Coprime 2401 (11 * (19 * 31)) := by decide +kernel
  have c3 : Nat.Coprime 11 (19 * 31) := by decide +kernel
  have c4 : Nat.Coprime 19 31 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul, c4.sum_divisors_mul]
  have s9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide +kernel
  have s7 : ∑ d ∈ (2401 : ℕ).divisors, d = 2801 := by decide +kernel
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide +kernel
  have s19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide +kernel
  have s31 : ∑ d ∈ (31 : ℕ).divisors, d = 32 := by decide +kernel
  rw [s9, s7, s11, s19, s31]

private lemma coprime_baseM41 {q : ℕ} (hq : q.Prime) (hgt : 31 < q) :
    q.Coprime 140004711 := by
  have h1 : (140004711 : ℕ) = 9 * (2401 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c9 : q.Coprime 9 := (coprime_prime_of_lt (p := 3) hq (by decide) (by omega)).pow_right 2
  have c7 : q.Coprime 2401 := (coprime_prime_of_lt (p := 7) hq (by decide) (by omega)).pow_right 4
  have c11 : q.Coprime 11 := coprime_prime_of_lt hq (by decide) (by omega)
  have c19 : q.Coprime 19 := coprime_prime_of_lt hq (by decide) (by omega)
  have c31 : q.Coprime 31 := (coprime_prime_of_lt (p := 31) hq (by decide) (by omega)).pow_right 1
  exact c9.mul_right (c7.mul_right (c11.mul_right (c19.mul_right c31)))

private lemma sum_divisors_baseM32 : ∑ d ∈ (620020863 : ℕ).divisors, d = 1239264000 := by
  have h1 : (620020863 : ℕ) = 9 * (343 * (11 * (19 * 961))) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 9 (343 * (11 * (19 * 961))) := by decide +kernel
  have c2 : Nat.Coprime 343 (11 * (19 * 961)) := by decide +kernel
  have c3 : Nat.Coprime 11 (19 * 961) := by decide +kernel
  have c4 : Nat.Coprime 19 961 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul, c4.sum_divisors_mul]
  have s9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide +kernel
  have s7 : ∑ d ∈ (343 : ℕ).divisors, d = 400 := by decide +kernel
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide +kernel
  have s19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide +kernel
  have s31 : ∑ d ∈ (961 : ℕ).divisors, d = 993 := by decide +kernel
  rw [s9, s7, s11, s19, s31]

private lemma coprime_baseM32 {q : ℕ} (hq : q.Prime) (hgt : 31 < q) :
    q.Coprime 620020863 := by
  have h1 : (620020863 : ℕ) = 9 * (343 * (11 * (19 * 961))) := by norm_num
  rw [h1]
  have c9 : q.Coprime 9 := (coprime_prime_of_lt (p := 3) hq (by decide) (by omega)).pow_right 2
  have c7 : q.Coprime 343 := (coprime_prime_of_lt (p := 7) hq (by decide) (by omega)).pow_right 3
  have c11 : q.Coprime 11 := coprime_prime_of_lt hq (by decide) (by omega)
  have c19 : q.Coprime 19 := coprime_prime_of_lt hq (by decide) (by omega)
  have c31 : q.Coprime 961 := (coprime_prime_of_lt (p := 31) hq (by decide) (by omega)).pow_right 2
  exact c9.mul_right (c7.mul_right (c11.mul_right (c19.mul_right c31)))

private lemma sum_divisors_baseM51 : ∑ d ∈ (980032977 : ℕ).divisors, d = 1957662720 := by
  have h1 : (980032977 : ℕ) = 9 * (16807 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c1 : Nat.Coprime 9 (16807 * (11 * (19 * 31))) := by decide +kernel
  have c2 : Nat.Coprime 16807 (11 * (19 * 31)) := by decide +kernel
  have c3 : Nat.Coprime 11 (19 * 31) := by decide +kernel
  have c4 : Nat.Coprime 19 31 := by decide +kernel
  rw [c1.sum_divisors_mul, c2.sum_divisors_mul, c3.sum_divisors_mul, c4.sum_divisors_mul]
  have s9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide +kernel
  have s7 : ∑ d ∈ (16807 : ℕ).divisors, d = 19608 := by decide +kernel
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide +kernel
  have s19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide +kernel
  have s31 : ∑ d ∈ (31 : ℕ).divisors, d = 32 := by decide +kernel
  rw [s9, s7, s11, s19, s31]

private lemma coprime_baseM51 {q : ℕ} (hq : q.Prime) (hgt : 31 < q) :
    q.Coprime 980032977 := by
  have h1 : (980032977 : ℕ) = 9 * (16807 * (11 * (19 * 31))) := by norm_num
  rw [h1]
  have c9 : q.Coprime 9 := (coprime_prime_of_lt (p := 3) hq (by decide) (by omega)).pow_right 2
  have c7 : q.Coprime 16807 := (coprime_prime_of_lt (p := 7) hq (by decide) (by omega)).pow_right 5
  have c11 : q.Coprime 11 := coprime_prime_of_lt hq (by decide) (by omega)
  have c19 : q.Coprime 19 := coprime_prime_of_lt hq (by decide) (by omega)
  have c31 : q.Coprime 31 := (coprime_prime_of_lt (p := 31) hq (by decide) (by omega)).pow_right 1
  exact c9.mul_right (c7.mul_right (c11.mul_right (c19.mul_right c31)))

private lemma amgm3_cube {a b c : ℕ} : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  zify
  have h : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * ((a : ℤ) * b * c)) =
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 + (c : ℤ) * ((a : ℤ) - b) ^ 2) := by
    ring
  have hnn : 0 ≤ 2 * (((a : ℤ) + b + c) ^ 3 - 27 * ((a : ℤ) * b * c)) := by
    rw [h]
    positivity
  linarith

private lemma e_ge_seven_amgm {M S Pmax coeff q1 q2 q3 e : ℕ}
    (hS_le : S ≤ 2 * M)
    (hcoeff : coeff = 2 * M - S + 1)
    (hP_lo : 6 ≤ q1 * q2 * q3)
    (hP_hi : q1 * q2 * q3 ≤ Pmax)
    (hcube : coeff ^ 3 * Pmax < 27 * S ^ 3)
    (he_eq : 2 * M * (q1 * q2 * q3) + e = S * ((q1 + 1) * (q2 + 1) * (q3 + 1))) :
    7 ≤ e := by
  by_contra hlt
  have he6 : e ≤ 6 := by omega
  set P := q1 * q2 * q3 with hP_def
  have hP_pos : 0 < P := by omega
  have h1 : 27 * S ^ 3 * P ^ 2 ≤ (S * (q1 * q2 + q1 * q3 + q2 * q3)) ^ 3 := by
    have ham := amgm3_cube (a := q1 * q2) (b := q1 * q3) (c := q2 * q3)
    have hprod : q1 * q2 * (q1 * q3) * (q2 * q3) = P ^ 2 := by rw [hP_def]; ring
    rw [hprod] at ham
    calc 27 * S ^ 3 * P ^ 2 = S ^ 3 * (27 * P ^ 2) := by ring
      _ ≤ S ^ 3 * (q1 * q2 + q1 * q3 + q2 * q3) ^ 3 := Nat.mul_le_mul_left _ ham
      _ = (S * (q1 * q2 + q1 * q3 + q2 * q3)) ^ 3 := by ring
  have hsum_le : S * (q1 * q2 + q1 * q3 + q2 * q3) ≤ coeff * P := by
    have hadd : (q1 + 1) * (q2 + 1) * (q3 + 1) =
        P + (q1 * q2 + q1 * q3 + q2 * q3) + (q1 + q2 + q3 + 1) := by rw [hP_def]; ring
    have he_exp : (2 * M - S) * P + e =
        S * (q1 * q2 + q1 * q3 + q2 * q3) + S * (q1 + q2 + q3 + 1) := by
      have h2MP : S * P + (2 * M - S) * P = 2 * M * P := by
        rw [← add_mul, Nat.add_sub_of_le hS_le]
      rw [hadd] at he_eq
      linarith
    have hle1 : S * (q1 * q2 + q1 * q3 + q2 * q3) ≤ (2 * M - S) * P + 6 :=
      le_trans (Nat.le_add_right _ _) (by rw [← he_exp]; exact Nat.add_le_add_left he6 _)
    have hle2 : (2 * M - S) * P + 6 ≤ coeff * P := by
      rw [hcoeff, add_one_mul]
      omega
    exact le_trans hle1 hle2
  have h2 : (S * (q1 * q2 + q1 * q3 + q2 * q3)) ^ 3 ≤ coeff ^ 3 * P ^ 3 := by
    calc (S * (q1 * q2 + q1 * q3 + q2 * q3)) ^ 3
        ≤ (coeff * P) ^ 3 := Nat.pow_le_pow_left hsum_le 3
      _ = coeff ^ 3 * P ^ 3 := by ring
  have h3 : 27 * S ^ 3 * P ^ 2 ≤ coeff ^ 3 * P * P ^ 2 := by
    have : coeff ^ 3 * P ^ 3 = coeff ^ 3 * P * P ^ 2 := by ring
    exact this ▸ le_trans h1 h2
  have hP2_pos : 0 < P ^ 2 := Nat.pow_pos hP_pos
  have h4 : 27 * S ^ 3 ≤ coeff ^ 3 * P := Nat.le_of_mul_le_mul_right h3 hP2_pos
  have h5 : coeff ^ 3 * P ≤ coeff ^ 3 * Pmax := Nat.mul_le_mul_left _ hP_hi
  omega

private lemma e_upper_bound {q3 m sdiv n e : ℕ}
    (hq3 : 921 ≤ q3) (hn_mq3 : n = m * q3)
    (hs_eq : sdiv = 2 * n + e)
    (hs_le : sdiv ≤ (2 * m - 1) * (q3 + 1)) (hm1 : 1 ≤ m) :
    e < 2 * m := by
  have hadd : (2 * m - 1) * (q3 + 1) + (q3 + 1) = 2 * m * (q3 + 1) := by
    rw [← add_one_mul]
    congr 1
    omega
  have hle2 : 2 * m * q3 + e + (q3 + 1) ≤ 2 * m * q3 + 2 * m := by
    calc 2 * m * q3 + e + (q3 + 1)
        = sdiv + (q3 + 1) := by rw [hs_eq, hn_mq3]; ring
      _ ≤ (2 * m - 1) * (q3 + 1) + (q3 + 1) := Nat.add_le_add_right hs_le _
      _ = 2 * m * (q3 + 1) := hadd
      _ = 2 * m * q3 + 2 * m := by ring
  omega

private lemma sub_eq_add_of_lt {a b e : ℕ} (hlt : b < a) (he : e = a - b) : a = b + e := by omega

private lemma mul_four_le_mul_four {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private lemma mul_four_ge_left {a x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    a ≤ a * x * y * z :=
  le_trans (Nat.le_mul_of_pos_right a hx)
    (le_trans (Nat.le_mul_of_pos_right (a * x) hy)
      (Nat.le_mul_of_pos_right (a * x * y) hz))

private lemma mul_three_ge_left {a x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    a ≤ a * x * y :=
  le_trans (Nat.le_mul_of_pos_right a hx) (Nat.le_mul_of_pos_right (a * x) hy)

private lemma mul_five_ge_left {a x y z w : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    a ≤ a * x * y * z * w :=
  le_trans (mul_four_ge_left hx hy hz) (Nat.le_mul_of_pos_right (a * x * y * z) hw)

private lemma q_prod_le_Pmax {M Pmax q1 q2 q3 : ℕ}
    (_hMpos : 0 < M)
    (hP : M * Pmax < 10 ^ 21 ∧ 10 ^ 21 ≤ M * (Pmax + 1))
    (hbd : M * q1 * q2 * q3 < 10 ^ 21) :
    q1 * q2 * q3 ≤ Pmax := by
  by_contra hgt
  have hge : Pmax + 1 ≤ q1 * q2 * q3 := by omega
  have hmul : M * (Pmax + 1) ≤ M * (q1 * q2 * q3) := Nat.mul_le_mul_left M hge
  have heq : M * q1 * q2 * q3 = M * (q1 * q2 * q3) := by ring
  omega

private lemma q3_le_bd {Pmax q3_bd q1 q2 q3 : ℕ}
    (hq1 : 921 ≤ q1) (hq2 : 923 ≤ q2)
    (hP_le : q1 * q2 * q3 ≤ Pmax)
    (hbd : Pmax < 921 * 923 * (q3_bd + 1)) :
    q3 ≤ q3_bd := by
  by_contra hgt
  have h1 : 921 * 923 * (q3_bd + 1) ≤ q1 * q2 * q3 :=
    Nat.mul_le_mul (Nat.mul_le_mul hq1 hq2) (by omega)
  omega

private lemma step_le_of_mul_ge {q q3_bd hi base : ℕ}
    (hq : q ≤ q3_bd) (hbase : base ≤ hi) (hfit : 7 * q3_bd + 7 ≤ base + 1) :
    7 * q + 7 ≤ hi + 1 := by
  have : 7 * q + 7 ≤ 7 * q3_bd + 7 := by omega
  omega

private lemma e_le_final_hi {M0 hi0 q1 q2 q3 e : ℕ}
    (hq3 : 925 ≤ q3)
    (hhe : e < 2 * (M0 * 919 * q1 * q2))
    (hbase : 2 * M0 * 919 ≤ hi0 * 920 * 3) :
    e ≤ hi0 * 920 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
  have h1 : 2 * (M0 * 919 * q1 * q2) = (2 * M0 * 919) * (q1 * q2) := by ring
  have h2 : (2 * M0 * 919) * (q1 * q2) ≤ (hi0 * 920 * 3) * ((q1 + 1) * (q2 + 1)) :=
    Nat.mul_le_mul hbase (Nat.mul_le_mul (Nat.le_succ q1) (Nat.le_succ q2))
  have h3 : (hi0 * 920 * 3) * ((q1 + 1) * (q2 + 1)) ≤
      hi0 * 920 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have : (hi0 * 920 * 3) * ((q1 + 1) * (q2 + 1)) =
        (hi0 * 920 * (q1 + 1) * (q2 + 1)) * 3 := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)
  exact le_trans (le_of_lt hhe) (le_trans (le_of_eq h1) (le_trans h2 h3))

private lemma exp_eq_one_of_bound {M q1 q2 q3 e1 e2 e3 : ℕ}
    (hM : 18380618487 ≤ M)
    (hq1 : 921 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3)
    (hbd : M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < 10 ^ 21) :
    e1 = 1 ∧ e2 = 1 ∧ e3 = 1 := by
  have h4 : 10 ^ 21 < 18380618487 * 921 ^ 4 := by decide +kernel
  have h1 : 921 ^ e1 ≤ q1 ^ e1 := Nat.pow_le_pow_left hq1 e1
  have h2 : 921 ^ e2 ≤ q2 ^ e2 := Nat.pow_le_pow_left (by omega) e2
  have h3 : 921 ^ e3 ≤ q3 ^ e3 := Nat.pow_le_pow_left (by omega) e3
  have hmul : 18380618487 * 921 ^ (e1 + e2 + e3) ≤
      M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    calc 18380618487 * 921 ^ (e1 + e2 + e3)
        = 18380618487 * 921 ^ e1 * 921 ^ e2 * 921 ^ e3 := by simp only [pow_add, mul_assoc]
      _ ≤ M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := mul_four_le_mul_four hM h1 h2 h3
  by_contra hne
  have hsum4 : 4 ≤ e1 + e2 + e3 := by omega
  have hpow4 : 921 ^ 4 ≤ 921 ^ (e1 + e2 + e3) := Nat.pow_le_pow_right (by omega) hsum4
  have hpow4' : 18380618487 * 921 ^ 4 ≤ 18380618487 * 921 ^ (e1 + e2 + e3) :=
    Nat.mul_le_mul_left _ hpow4
  omega

private lemma classify_exps {a1 a4 a5 q1 q2 q3 e1 e2 e3 : ℕ}
    (ha1 : 3 ≤ a1) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hq1 : 921 ≤ q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 + 2 ≤ q3)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3)
    (hbd : 3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < 10 ^ 21) :
    (a1 = 3 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 4 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 3 ∧ a4 = 2 ∧ a5 = 1) ∨
    (a1 = 5 ∧ a4 = 1 ∧ a5 = 1) := by
  have hq1_le : 921 ≤ q1 ^ e1 := le_trans hq1 (Nat.le_self_pow (by omega) q1)
  have hq2_le : 923 ≤ q2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) q2)
  have hq3_le : 925 ≤ q3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) q3)
  have hq_prod : 921 * 923 * 925 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul (Nat.mul_le_mul hq1_le hq2_le) hq3_le
  have hB_le : 3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * (921 * 923 * 925) < 10 ^ 21 := by
    have : 3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * (921 * 923 * 925) ≤
        3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
      calc 3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * (921 * 923 * 925)
          ≤ 3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
            Nat.mul_le_mul_left _ hq_prod
        _ = _ := by ring
    omega
  have ha5_eq : a5 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ a5 := by omega
    have hbig : 10 ^ 21 < 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 919 ^ 2 * (921 * 923 * 925) := by decide +kernel
    have hle : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 919 ^ 2 * (921 * 923 * 925) ≤
        3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * (921 * 923 * 925) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha1))))
          (Nat.pow_le_pow_right (by decide) ha4))
        (Nat.pow_le_pow_right (by decide) hge2))
    omega
  subst ha5_eq
  have ha1_le5 : a1 ≤ 5 := by
    by_contra hgt
    have hge6 : 6 ≤ a1 := by omega
    have hbig : 10 ^ 21 < 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 919 ^ 1 * (921 * 923 * 925) := by decide +kernel
    have hle : 3 ^ 2 * 7 ^ 6 * 11 * 19 * 31 ^ 1 * 919 ^ 1 * (921 * 923 * 925) ≤
        3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ 1 * (921 * 923 * 925) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hge6))))
        (Nat.pow_le_pow_right (by decide) ha4)))
    omega
  have ha1_cases : a1 = 3 ∨ a1 = 4 ∨ a1 = 5 := by omega
  rcases ha1_cases with rfl | rfl | rfl
  · have ha4_le2 : a4 ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ a4 := by omega
      have hbig : 10 ^ 21 < 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 919 ^ 1 * (921 * 923 * 925) := by decide +kernel
      have hle : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 919 ^ 1 * (921 * 923 * 925) ≤
          3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ a4 * 919 ^ 1 * (921 * 923 * 925) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hge3)))
      omega
    have ha4_cases : a4 = 1 ∨ a4 = 2 := by omega
    rcases ha4_cases with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · have ha4_eq1 : a4 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ a4 := by omega
      have hbig : 10 ^ 21 < 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 919 ^ 1 * (921 * 923 * 925) := by decide +kernel
      have hle : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 919 ^ 1 * (921 * 923 * 925) ≤
          3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ a4 * 919 ^ 1 * (921 * 923 * 925) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hge2)))
      omega
    subst ha4_eq1
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · have ha4_eq1 : a4 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ a4 := by omega
      have hbig : 10 ^ 21 < 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 919 ^ 1 * (921 * 923 * 925) := by decide +kernel
      have hle : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 2 * 919 ^ 1 * (921 * 923 * 925) ≤
          3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ a4 * 919 ^ 1 * (921 * 923 * 925) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hge2)))
      omega
    subst ha4_eq1
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

private lemma contradict_case31 (q1 q2 q3 : ℕ)
    (hq1_lo : 921 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime)
    (hn_lt : 18380618487 * q1 * q2 * q3 < 10 ^ 21)
    (hn_weird : (18380618487 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (18380618487 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  set n := 18380618487 * q1 * q2 * q3 with hn_def
  set m := 18380618487 * q1 * q2 with hm_def
  have hn_mq3 : n = m * q3 := by rw [hn_def, hm_def]
  have hm_pos : 0 < m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have c919 : Nat.Coprime 919 20000673 := coprime_baseM31 prime_919 (by norm_num)
  have c1 : q1.Coprime 18380618487 := by
    have c1a := coprime_baseM31 hq1_p (by omega)
    have c1b := coprime_prime_of_lt hq1_p (by norm_num) (by omega : 919 < q1)
    rw [show (18380618487 : ℕ) = 20000673 * 919 by norm_num]
    exact c1a.mul_right c1b
  have c2 : q2.Coprime (18380618487 * q1) := by
    have c2a := coprime_baseM31 hq2_p (by omega)
    have c2b := coprime_prime_of_lt hq2_p (by norm_num) (by omega : 919 < q2)
    have c2c := coprime_prime_of_lt hq2_p (by omega) (by omega : q1 < q2)
    rw [show (18380618487 : ℕ) * q1 = 20000673 * 919 * q1 by norm_num]
    exact (c2a.mul_right c2b).mul_right c2c
  have c3 : q3.Coprime m := by
    have c3a := coprime_baseM31 hq3_p (by omega)
    have c3b := coprime_prime_of_lt hq3_p (by norm_num) (by omega : 919 < q3)
    have c3c := coprime_prime_of_lt hq3_p (by omega) (by omega : q1 < q3)
    have c3d := coprime_prime_of_lt hq3_p (by omega) (by omega : q2 < q3)
    rw [hm_def, show (18380618487 : ℕ) * q1 * q2 = 20000673 * 919 * q1 * q2 by norm_num]
    exact ((c3a.mul_right c3b).mul_right c3c).mul_right c3d
  have hsum_M : ∑ d ∈ (18380618487 : ℕ).divisors, d = 36741120000 := by
    rw [show (18380618487 : ℕ) = 919 * 20000673 by norm_num, c919.sum_divisors_mul,
      sum_divisors_prime_eq prime_919, sum_divisors_baseM31]
  have hdiv_m : ∑ d ∈ m.divisors, d = 36741120000 * (q1 + 1) * (q2 + 1) := by
    have cm1 : Nat.Coprime (18380618487 * q1) q2 := c2.symm
    have cm2 : Nat.Coprime 18380618487 q1 := c1.symm
    rw [hm_def, cm1.sum_divisors_mul, cm2.sum_divisors_mul,
      hsum_M, sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p]
  have hdiv_sum : ∑ d ∈ n.divisors, d = 36741120000 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have cm3 : Nat.Coprime m q3 := c3.symm
    rw [hn_mq3, cm3.sum_divisors_mul, hdiv_m, sum_divisors_prime_eq hq3_p]
    ring
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + (∑ d ∈ n.divisors, d - 2 * n) := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hlt : 2 * n < ∑ d ∈ n.divisors, d := by
      have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
      linarith
    omega
  set e := ∑ d ∈ n.divisors, d - 2 * n with he_def
  have hlt_2n : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
    linarith
  have he_add : ∑ d ∈ n.divisors, d = 2 * n + e := sub_eq_add_of_lt hlt_2n he_def
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hn_mq3]
    exact ⟨dvd_mul_right m q3, calc m = m * 1 := (mul_one m).symm
      _ < m * q3 := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos⟩
  have hm_def_h : ∑ d ∈ m.properDivisors, d < m := hdef m hm_prop
  have hm_div_le : ∑ d ∈ m.divisors, d ≤ 2 * m - 1 := by
    have hmp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    omega
  have hn_div_le : ∑ d ∈ n.divisors, d ≤ (2 * m - 1) * (q3 + 1) := by
    rw [hn_mq3, c3.symm.sum_divisors_mul, sum_divisors_prime_eq hq3_p]
    exact Nat.mul_le_mul_right _ hm_div_le
  have he_lt_2m : e < 2 * m := e_upper_bound (by omega) hn_mq3 he_add hn_div_le hm_pos
  have hP_le : q1 * q2 * q3 ≤ 54405133358 := by
    have hPdef : (18380618487 : ℕ) * 54405133358 < 10 ^ 21 ∧ 10 ^ 21 ≤ (18380618487 : ℕ) * (54405133358 + 1) := by decide +kernel
    exact q_prod_le_Pmax (by norm_num) hPdef hn_lt
  have hP_lo : 6 ≤ q1 * q2 * q3 := by
    have : 921 * 923 * 925 ≤ q1 * q2 * q3 := Nat.mul_le_mul (Nat.mul_le_mul hq1_lo (by omega)) (by omega)
    omega
  have he7 : 7 ≤ e := by
    have hcube : (20116975 : ℕ) ^ 3 * 54405133358 < 27 * (36741120000 : ℕ) ^ 3 := by decide +kernel
    have he_eq : 2 * (18380618487 : ℕ) * (q1 * q2 * q3) + e = (36741120000 : ℕ) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
      have : 2 * (18380618487 : ℕ) * (q1 * q2 * q3) = 2 * n := by rw [hn_def]; ring
      rw [this, ← hdiv_sum]
      linarith
    exact e_ge_seven_amgm (M := 18380618487) (S := 36741120000) (Pmax := 54405133358) (coeff := 20116975) (by norm_num) (by norm_num) hP_lo hP_le hcube he_eq
  have hq3_le : q3 ≤ 63999 := q3_le_bd hq1_lo (by omega) hP_le (by norm_num)
  obtain ⟨hS0, hcov0⟩ := baseDivs31_covered
  have hstep1 : 7 * 919 + 7 ≤ 19935320 + 1 := by norm_num
  have ⟨hS1, hcov1⟩ := covered_scale_step hS0 hcov0 (by norm_num) c919 hstep1
  have hstep2 : 7 * q1 + 7 ≤ 19935320 * (919 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q1 ≤ 63999) (Nat.le_mul_of_pos_right 19935320 (by norm_num)) (by norm_num)
  have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by omega)
    (show q1.Coprime (20000673 * 919) by rw [show (20000673 * 919 : ℕ) = 18380618487 by norm_num]; exact c1) hstep2
  have hstep3 : 7 * q2 + 7 ≤ 19935320 * (919 + 1) * (q1 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q2 ≤ 63999) (mul_three_ge_left (by norm_num) (by omega)) (by norm_num)
  have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by omega)
    (show q2.Coprime (20000673 * 919 * q1) by rw [show (20000673 * 919 * q1 : ℕ) = 18380618487 * q1 by norm_num]; exact c2) hstep3
  have hstep4 : 7 * q3 + 7 ≤ 19935320 * (919 + 1) * (q1 + 1) * (q2 + 1) + 1 :=
    step_le_of_mul_ge hq3_le (mul_four_ge_left (by norm_num) (by omega) (by omega)) (by norm_num)
  have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by omega)
    (show q3.Coprime (20000673 * 919 * q1 * q2) by rw [show (20000673 * 919 * q1 * q2 : ℕ) = 18380618487 * q1 * q2 by norm_num]; exact hm_def ▸ c3) hstep4
  have he_le : e ≤ 19935320 * 920 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
    e_le_final_hi (M0 := 20000673) (by omega) (by rw [hm_def] at he_lt_2m; simpa [show (18380618487 : ℕ) = 20000673 * 919 by norm_num] using he_lt_2m) (by norm_num)
  obtain ⟨t, ht_sub, hsum_t⟩ := hcov4 e he7 he_le
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxn := hS4 x (ht_sub hx)
    rw [Nat.mem_properDivisors, hn_mq3, hm_def]
    exact ⟨by simpa [show (18380618487 : ℕ) = 20000673 * 919 by norm_num, mul_assoc] using hxn.1,
      by simpa [show (18380618487 : ℕ) = 20000673 * 919 by norm_num, mul_assoc] using hxn.2⟩
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    exact Nat.add_right_cancel hs
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

private lemma contradict_case41 (q1 q2 q3 : ℕ)
    (hq1_lo : 921 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime)
    (hn_lt : 128664329409 * q1 * q2 * q3 < 10 ^ 21)
    (hn_weird : (128664329409 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (128664329409 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  set n := 128664329409 * q1 * q2 * q3 with hn_def
  set m := 128664329409 * q1 * q2 with hm_def
  have hn_mq3 : n = m * q3 := by rw [hn_def, hm_def]
  have hm_pos : 0 < m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have c919 : Nat.Coprime 919 140004711 := coprime_baseM41 prime_919 (by norm_num)
  have c1 : q1.Coprime 128664329409 := by
    have c1a := coprime_baseM41 hq1_p (by omega)
    have c1b := coprime_prime_of_lt hq1_p (by norm_num) (by omega : 919 < q1)
    rw [show (128664329409 : ℕ) = 140004711 * 919 by norm_num]
    exact c1a.mul_right c1b
  have c2 : q2.Coprime (128664329409 * q1) := by
    have c2a := coprime_baseM41 hq2_p (by omega)
    have c2b := coprime_prime_of_lt hq2_p (by norm_num) (by omega : 919 < q2)
    have c2c := coprime_prime_of_lt hq2_p (by omega) (by omega : q1 < q2)
    rw [show (128664329409 : ℕ) * q1 = 140004711 * 919 * q1 by norm_num]
    exact (c2a.mul_right c2b).mul_right c2c
  have c3 : q3.Coprime m := by
    have c3a := coprime_baseM41 hq3_p (by omega)
    have c3b := coprime_prime_of_lt hq3_p (by norm_num) (by omega : 919 < q3)
    have c3c := coprime_prime_of_lt hq3_p (by omega) (by omega : q1 < q3)
    have c3d := coprime_prime_of_lt hq3_p (by omega) (by omega : q2 < q3)
    rw [hm_def, show (128664329409 : ℕ) * q1 * q2 = 140004711 * 919 * q1 * q2 by norm_num]
    exact ((c3a.mul_right c3b).mul_right c3c).mul_right c3d
  have hsum_M : ∑ d ∈ (128664329409 : ℕ).divisors, d = 257279692800 := by
    rw [show (128664329409 : ℕ) = 919 * 140004711 by norm_num, c919.sum_divisors_mul,
      sum_divisors_prime_eq prime_919, sum_divisors_baseM41]
  have hdiv_m : ∑ d ∈ m.divisors, d = 257279692800 * (q1 + 1) * (q2 + 1) := by
    have cm1 : Nat.Coprime (128664329409 * q1) q2 := c2.symm
    have cm2 : Nat.Coprime 128664329409 q1 := c1.symm
    rw [hm_def, cm1.sum_divisors_mul, cm2.sum_divisors_mul,
      hsum_M, sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p]
  have hdiv_sum : ∑ d ∈ n.divisors, d = 257279692800 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have cm3 : Nat.Coprime m q3 := c3.symm
    rw [hn_mq3, cm3.sum_divisors_mul, hdiv_m, sum_divisors_prime_eq hq3_p]
    ring
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + (∑ d ∈ n.divisors, d - 2 * n) := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hlt : 2 * n < ∑ d ∈ n.divisors, d := by
      have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
      linarith
    omega
  set e := ∑ d ∈ n.divisors, d - 2 * n with he_def
  have hlt_2n : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
    linarith
  have he_add : ∑ d ∈ n.divisors, d = 2 * n + e := sub_eq_add_of_lt hlt_2n he_def
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hn_mq3]
    exact ⟨dvd_mul_right m q3, calc m = m * 1 := (mul_one m).symm
      _ < m * q3 := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos⟩
  have hm_def_h : ∑ d ∈ m.properDivisors, d < m := hdef m hm_prop
  have hm_div_le : ∑ d ∈ m.divisors, d ≤ 2 * m - 1 := by
    have hmp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    omega
  have hn_div_le : ∑ d ∈ n.divisors, d ≤ (2 * m - 1) * (q3 + 1) := by
    rw [hn_mq3, c3.symm.sum_divisors_mul, sum_divisors_prime_eq hq3_p]
    exact Nat.mul_le_mul_right _ hm_div_le
  have he_lt_2m : e < 2 * m := e_upper_bound (by omega) hn_mq3 he_add hn_div_le hm_pos
  have hP_le : q1 * q2 * q3 ≤ 7772161908 := by
    have hPdef : (128664329409 : ℕ) * 7772161908 < 10 ^ 21 ∧ 10 ^ 21 ≤ (128664329409 : ℕ) * (7772161908 + 1) := by decide +kernel
    exact q_prod_le_Pmax (by norm_num) hPdef hn_lt
  have hP_lo : 6 ≤ q1 * q2 * q3 := by
    have : 921 * 923 * 925 ≤ q1 * q2 * q3 := Nat.mul_le_mul (Nat.mul_le_mul hq1_lo (by omega)) (by omega)
    omega
  have he7 : 7 ≤ e := by
    have hcube : (48966019 : ℕ) ^ 3 * 7772161908 < 27 * (257279692800 : ℕ) ^ 3 := by decide +kernel
    have he_eq : 2 * (128664329409 : ℕ) * (q1 * q2 * q3) + e = (257279692800 : ℕ) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
      have : 2 * (128664329409 : ℕ) * (q1 * q2 * q3) = 2 * n := by rw [hn_def]; ring
      rw [this, ← hdiv_sum]
      linarith
    exact e_ge_seven_amgm (M := 128664329409) (S := 257279692800) (Pmax := 7772161908) (coeff := 48966019) (by norm_num) (by norm_num) hP_lo hP_le hcube he_eq
  have hq3_le : q3 ≤ 9142 := q3_le_bd hq1_lo (by omega) hP_le (by norm_num)
  obtain ⟨hS0, hcov0⟩ := baseDivs41_covered
  have hstep1 : 7 * 919 + 7 ≤ 139647122 + 1 := by norm_num
  have ⟨hS1, hcov1⟩ := covered_scale_step hS0 hcov0 (by norm_num) c919 hstep1
  have hstep2 : 7 * q1 + 7 ≤ 139647122 * (919 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q1 ≤ 9142) (Nat.le_mul_of_pos_right 139647122 (by norm_num)) (by norm_num)
  have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by omega)
    (show q1.Coprime (140004711 * 919) by rw [show (140004711 * 919 : ℕ) = 128664329409 by norm_num]; exact c1) hstep2
  have hstep3 : 7 * q2 + 7 ≤ 139647122 * (919 + 1) * (q1 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q2 ≤ 9142) (mul_three_ge_left (by norm_num) (by omega)) (by norm_num)
  have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by omega)
    (show q2.Coprime (140004711 * 919 * q1) by rw [show (140004711 * 919 * q1 : ℕ) = 128664329409 * q1 by norm_num]; exact c2) hstep3
  have hstep4 : 7 * q3 + 7 ≤ 139647122 * (919 + 1) * (q1 + 1) * (q2 + 1) + 1 :=
    step_le_of_mul_ge hq3_le (mul_four_ge_left (by norm_num) (by omega) (by omega)) (by norm_num)
  have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by omega)
    (show q3.Coprime (140004711 * 919 * q1 * q2) by rw [show (140004711 * 919 * q1 * q2 : ℕ) = 128664329409 * q1 * q2 by norm_num]; exact hm_def ▸ c3) hstep4
  have he_le : e ≤ 139647122 * 920 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
    e_le_final_hi (M0 := 140004711) (by omega) (by rw [hm_def] at he_lt_2m; simpa [show (128664329409 : ℕ) = 140004711 * 919 by norm_num] using he_lt_2m) (by norm_num)
  obtain ⟨t, ht_sub, hsum_t⟩ := hcov4 e he7 he_le
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxn := hS4 x (ht_sub hx)
    rw [Nat.mem_properDivisors, hn_mq3, hm_def]
    exact ⟨by simpa [show (128664329409 : ℕ) = 140004711 * 919 by norm_num, mul_assoc] using hxn.1,
      by simpa [show (128664329409 : ℕ) = 140004711 * 919 by norm_num, mul_assoc] using hxn.2⟩
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    exact Nat.add_right_cancel hs
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

private lemma contradict_case32 (q1 q2 q3 : ℕ)
    (hq1_lo : 921 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime)
    (hn_lt : 569799173097 * q1 * q2 * q3 < 10 ^ 21)
    (hn_weird : (569799173097 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (569799173097 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  set n := 569799173097 * q1 * q2 * q3 with hn_def
  set m := 569799173097 * q1 * q2 with hm_def
  have hn_mq3 : n = m * q3 := by rw [hn_def, hm_def]
  have hm_pos : 0 < m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have c919 : Nat.Coprime 919 620020863 := coprime_baseM32 prime_919 (by norm_num)
  have c1 : q1.Coprime 569799173097 := by
    have c1a := coprime_baseM32 hq1_p (by omega)
    have c1b := coprime_prime_of_lt hq1_p (by norm_num) (by omega : 919 < q1)
    rw [show (569799173097 : ℕ) = 620020863 * 919 by norm_num]
    exact c1a.mul_right c1b
  have c2 : q2.Coprime (569799173097 * q1) := by
    have c2a := coprime_baseM32 hq2_p (by omega)
    have c2b := coprime_prime_of_lt hq2_p (by norm_num) (by omega : 919 < q2)
    have c2c := coprime_prime_of_lt hq2_p (by omega) (by omega : q1 < q2)
    rw [show (569799173097 : ℕ) * q1 = 620020863 * 919 * q1 by norm_num]
    exact (c2a.mul_right c2b).mul_right c2c
  have c3 : q3.Coprime m := by
    have c3a := coprime_baseM32 hq3_p (by omega)
    have c3b := coprime_prime_of_lt hq3_p (by norm_num) (by omega : 919 < q3)
    have c3c := coprime_prime_of_lt hq3_p (by omega) (by omega : q1 < q3)
    have c3d := coprime_prime_of_lt hq3_p (by omega) (by omega : q2 < q3)
    rw [hm_def, show (569799173097 : ℕ) * q1 * q2 = 620020863 * 919 * q1 * q2 by norm_num]
    exact ((c3a.mul_right c3b).mul_right c3c).mul_right c3d
  have hsum_M : ∑ d ∈ (569799173097 : ℕ).divisors, d = 1140122880000 := by
    rw [show (569799173097 : ℕ) = 919 * 620020863 by norm_num, c919.sum_divisors_mul,
      sum_divisors_prime_eq prime_919, sum_divisors_baseM32]
  have hdiv_m : ∑ d ∈ m.divisors, d = 1140122880000 * (q1 + 1) * (q2 + 1) := by
    have cm1 : Nat.Coprime (569799173097 * q1) q2 := c2.symm
    have cm2 : Nat.Coprime 569799173097 q1 := c1.symm
    rw [hm_def, cm1.sum_divisors_mul, cm2.sum_divisors_mul,
      hsum_M, sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p]
  have hdiv_sum : ∑ d ∈ n.divisors, d = 1140122880000 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have cm3 : Nat.Coprime m q3 := c3.symm
    rw [hn_mq3, cm3.sum_divisors_mul, hdiv_m, sum_divisors_prime_eq hq3_p]
    ring
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + (∑ d ∈ n.divisors, d - 2 * n) := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hlt : 2 * n < ∑ d ∈ n.divisors, d := by
      have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
      linarith
    omega
  set e := ∑ d ∈ n.divisors, d - 2 * n with he_def
  have hlt_2n : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
    linarith
  have he_add : ∑ d ∈ n.divisors, d = 2 * n + e := sub_eq_add_of_lt hlt_2n he_def
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hn_mq3]
    exact ⟨dvd_mul_right m q3, calc m = m * 1 := (mul_one m).symm
      _ < m * q3 := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos⟩
  have hm_def_h : ∑ d ∈ m.properDivisors, d < m := hdef m hm_prop
  have hm_div_le : ∑ d ∈ m.divisors, d ≤ 2 * m - 1 := by
    have hmp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    omega
  have hn_div_le : ∑ d ∈ n.divisors, d ≤ (2 * m - 1) * (q3 + 1) := by
    rw [hn_mq3, c3.symm.sum_divisors_mul, sum_divisors_prime_eq hq3_p]
    exact Nat.mul_le_mul_right _ hm_div_le
  have he_lt_2m : e < 2 * m := e_upper_bound (by omega) hn_mq3 he_add hn_div_le hm_pos
  have hP_le : q1 * q2 * q3 ≤ 1755004301 := by
    have hPdef : (569799173097 : ℕ) * 1755004301 < 10 ^ 21 ∧ 10 ^ 21 ≤ (569799173097 : ℕ) * (1755004301 + 1) := by decide +kernel
    exact q_prod_le_Pmax (by norm_num) hPdef hn_lt
  have he7 : 7 ≤ e := by
    have hexp : (1140122880000 : ℕ) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) =
        (1140122880000 : ℕ) * (q1 * q2 * q3) + (1140122880000 : ℕ) * (q1 * q2 + q1 * q3 + q2 * q3 + q1 + q2 + q3 + 1) := by ring
    have h2MS : 2 * (569799173097 : ℕ) * (q1 * q2 * q3) ≤ (1140122880000 : ℕ) * (q1 * q2 * q3) :=
      Nat.mul_le_mul_right _ (by norm_num)
    have hge7 : 7 ≤ (1140122880000 : ℕ) * (q1 * q2 + q1 * q3 + q2 * q3 + q1 + q2 + q3 + 1) := by
      have : 1 ≤ q1 * q2 + q1 * q3 + q2 * q3 + q1 + q2 + q3 + 1 := by omega
      exact le_trans (by norm_num : 7 ≤ (1140122880000 : ℕ)) (Nat.le_mul_of_pos_right _ this)
    have h2n : 2 * n = 2 * (569799173097 : ℕ) * (q1 * q2 * q3) := by rw [hn_def]; ring
    omega
  have hq3_le : q3 ≤ 2064 := q3_le_bd hq1_lo (by omega) hP_le (by norm_num)
  obtain ⟨hS0, hcov0⟩ := baseDivs32_covered
  have hstep1 : 7 * 919 + 7 ≤ 619243130 + 1 := by norm_num
  have ⟨hS1, hcov1⟩ := covered_scale_step hS0 hcov0 (by norm_num) c919 hstep1
  have hstep2 : 7 * q1 + 7 ≤ 619243130 * (919 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q1 ≤ 2064) (Nat.le_mul_of_pos_right 619243130 (by norm_num)) (by norm_num)
  have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by omega)
    (show q1.Coprime (620020863 * 919) by rw [show (620020863 * 919 : ℕ) = 569799173097 by norm_num]; exact c1) hstep2
  have hstep3 : 7 * q2 + 7 ≤ 619243130 * (919 + 1) * (q1 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q2 ≤ 2064) (mul_three_ge_left (by norm_num) (by omega)) (by norm_num)
  have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by omega)
    (show q2.Coprime (620020863 * 919 * q1) by rw [show (620020863 * 919 * q1 : ℕ) = 569799173097 * q1 by norm_num]; exact c2) hstep3
  have hstep4 : 7 * q3 + 7 ≤ 619243130 * (919 + 1) * (q1 + 1) * (q2 + 1) + 1 :=
    step_le_of_mul_ge hq3_le (mul_four_ge_left (by norm_num) (by omega) (by omega)) (by norm_num)
  have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by omega)
    (show q3.Coprime (620020863 * 919 * q1 * q2) by rw [show (620020863 * 919 * q1 * q2 : ℕ) = 569799173097 * q1 * q2 by norm_num]; exact hm_def ▸ c3) hstep4
  have he_le : e ≤ 619243130 * 920 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
    e_le_final_hi (M0 := 620020863) (by omega) (by rw [hm_def] at he_lt_2m; simpa [show (569799173097 : ℕ) = 620020863 * 919 by norm_num] using he_lt_2m) (by norm_num)
  obtain ⟨t, ht_sub, hsum_t⟩ := hcov4 e he7 he_le
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxn := hS4 x (ht_sub hx)
    rw [Nat.mem_properDivisors, hn_mq3, hm_def]
    exact ⟨by simpa [show (569799173097 : ℕ) = 620020863 * 919 by norm_num, mul_assoc] using hxn.1,
      by simpa [show (569799173097 : ℕ) = 620020863 * 919 by norm_num, mul_assoc] using hxn.2⟩
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    exact Nat.add_right_cancel hs
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

private lemma contradict_case51 (q1 q2 q3 : ℕ)
    (hq1_lo : 921 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3)
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime)
    (hn_lt : 900650305863 * q1 * q2 * q3 < 10 ^ 21)
    (hn_weird : (900650305863 * q1 * q2 * q3).Weird)
    (hdef : ∀ d ∈ (900650305863 * q1 * q2 * q3).properDivisors, d.Deficient) : False := by
  set n := 900650305863 * q1 * q2 * q3 with hn_def
  set m := 900650305863 * q1 * q2 with hm_def
  have hn_mq3 : n = m * q3 := by rw [hn_def, hm_def]
  have hm_pos : 0 < m := by
    rw [hm_def]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have c919 : Nat.Coprime 919 980032977 := coprime_baseM51 prime_919 (by norm_num)
  have c1 : q1.Coprime 900650305863 := by
    have c1a := coprime_baseM51 hq1_p (by omega)
    have c1b := coprime_prime_of_lt hq1_p (by norm_num) (by omega : 919 < q1)
    rw [show (900650305863 : ℕ) = 980032977 * 919 by norm_num]
    exact c1a.mul_right c1b
  have c2 : q2.Coprime (900650305863 * q1) := by
    have c2a := coprime_baseM51 hq2_p (by omega)
    have c2b := coprime_prime_of_lt hq2_p (by norm_num) (by omega : 919 < q2)
    have c2c := coprime_prime_of_lt hq2_p (by omega) (by omega : q1 < q2)
    rw [show (900650305863 : ℕ) * q1 = 980032977 * 919 * q1 by norm_num]
    exact (c2a.mul_right c2b).mul_right c2c
  have c3 : q3.Coprime m := by
    have c3a := coprime_baseM51 hq3_p (by omega)
    have c3b := coprime_prime_of_lt hq3_p (by norm_num) (by omega : 919 < q3)
    have c3c := coprime_prime_of_lt hq3_p (by omega) (by omega : q1 < q3)
    have c3d := coprime_prime_of_lt hq3_p (by omega) (by omega : q2 < q3)
    rw [hm_def, show (900650305863 : ℕ) * q1 * q2 = 980032977 * 919 * q1 * q2 by norm_num]
    exact ((c3a.mul_right c3b).mul_right c3c).mul_right c3d
  have hsum_M : ∑ d ∈ (900650305863 : ℕ).divisors, d = 1801049702400 := by
    rw [show (900650305863 : ℕ) = 919 * 980032977 by norm_num, c919.sum_divisors_mul,
      sum_divisors_prime_eq prime_919, sum_divisors_baseM51]
  have hdiv_m : ∑ d ∈ m.divisors, d = 1801049702400 * (q1 + 1) * (q2 + 1) := by
    have cm1 : Nat.Coprime (900650305863 * q1) q2 := c2.symm
    have cm2 : Nat.Coprime 900650305863 q1 := c1.symm
    rw [hm_def, cm1.sum_divisors_mul, cm2.sum_divisors_mul,
      hsum_M, sum_divisors_prime_eq hq1_p, sum_divisors_prime_eq hq2_p]
  have hdiv_sum : ∑ d ∈ n.divisors, d = 1801049702400 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have cm3 : Nat.Coprime m q3 := c3.symm
    rw [hn_mq3, cm3.sum_divisors_mul, hdiv_m, sum_divisors_prime_eq hq3_p]
    ring
  have hprop_eq : ∑ d ∈ n.properDivisors, d = n + (∑ d ∈ n.divisors, d - 2 * n) := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hlt : 2 * n < ∑ d ∈ n.divisors, d := by
      have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
      linarith
    omega
  set e := ∑ d ∈ n.divisors, d - 2 * n with he_def
  have hlt_2n : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsum_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : ∑ d ∈ n.properDivisors, d > n := hn_weird.1
    linarith
  have he_add : ∑ d ∈ n.divisors, d = 2 * n + e := sub_eq_add_of_lt hlt_2n he_def
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hn_mq3]
    exact ⟨dvd_mul_right m q3, calc m = m * 1 := (mul_one m).symm
      _ < m * q3 := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos⟩
  have hm_def_h : ∑ d ∈ m.properDivisors, d < m := hdef m hm_prop
  have hm_div_le : ∑ d ∈ m.divisors, d ≤ 2 * m - 1 := by
    have hmp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    omega
  have hn_div_le : ∑ d ∈ n.divisors, d ≤ (2 * m - 1) * (q3 + 1) := by
    rw [hn_mq3, c3.symm.sum_divisors_mul, sum_divisors_prime_eq hq3_p]
    exact Nat.mul_le_mul_right _ hm_div_le
  have he_lt_2m : e < 2 * m := e_upper_bound (by omega) hn_mq3 he_add hn_div_le hm_pos
  have hP_le : q1 * q2 * q3 ≤ 1110308844 := by
    have hPdef : (900650305863 : ℕ) * 1110308844 < 10 ^ 21 ∧ 10 ^ 21 ≤ (900650305863 : ℕ) * (1110308844 + 1) := by decide +kernel
    exact q_prod_le_Pmax (by norm_num) hPdef hn_lt
  have hP_lo : 6 ≤ q1 * q2 * q3 := by
    have : 921 * 923 * 925 ≤ q1 * q2 * q3 := Nat.mul_le_mul (Nat.mul_le_mul hq1_lo (by omega)) (by omega)
    omega
  have he7 : 7 ≤ e := by
    have hcube : (250909327 : ℕ) ^ 3 * 1110308844 < 27 * (1801049702400 : ℕ) ^ 3 := by decide +kernel
    have he_eq : 2 * (900650305863 : ℕ) * (q1 * q2 * q3) + e = (1801049702400 : ℕ) * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
      have : 2 * (900650305863 : ℕ) * (q1 * q2 * q3) = 2 * n := by rw [hn_def]; ring
      rw [this, ← hdiv_sum]
      linarith
    exact e_ge_seven_amgm (M := 900650305863) (S := 1801049702400) (Pmax := 1110308844) (coeff := 250909327) (by norm_num) (by norm_num) hP_lo hP_le hcube he_eq
  have hq3_le : q3 ≤ 1306 := q3_le_bd hq1_lo (by omega) hP_le (by norm_num)
  obtain ⟨hS0, hcov0⟩ := baseDivs51_covered
  have hstep1 : 7 * 919 + 7 ≤ 977629736 + 1 := by norm_num
  have ⟨hS1, hcov1⟩ := covered_scale_step hS0 hcov0 (by norm_num) c919 hstep1
  have hstep2 : 7 * q1 + 7 ≤ 977629736 * (919 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q1 ≤ 1306) (Nat.le_mul_of_pos_right 977629736 (by norm_num)) (by norm_num)
  have ⟨hS2, hcov2⟩ := covered_scale_step hS1 hcov1 (by omega)
    (show q1.Coprime (980032977 * 919) by rw [show (980032977 * 919 : ℕ) = 900650305863 by norm_num]; exact c1) hstep2
  have hstep3 : 7 * q2 + 7 ≤ 977629736 * (919 + 1) * (q1 + 1) + 1 :=
    step_le_of_mul_ge (by omega : q2 ≤ 1306) (mul_three_ge_left (by norm_num) (by omega)) (by norm_num)
  have ⟨hS3, hcov3⟩ := covered_scale_step hS2 hcov2 (by omega)
    (show q2.Coprime (980032977 * 919 * q1) by rw [show (980032977 * 919 * q1 : ℕ) = 900650305863 * q1 by norm_num]; exact c2) hstep3
  have hstep4 : 7 * q3 + 7 ≤ 977629736 * (919 + 1) * (q1 + 1) * (q2 + 1) + 1 :=
    step_le_of_mul_ge hq3_le (mul_four_ge_left (by norm_num) (by omega) (by omega)) (by norm_num)
  have ⟨hS4, hcov4⟩ := covered_scale_step hS3 hcov3 (by omega)
    (show q3.Coprime (980032977 * 919 * q1 * q2) by rw [show (980032977 * 919 * q1 * q2 : ℕ) = 900650305863 * q1 * q2 by norm_num]; exact hm_def ▸ c3) hstep4
  have he_le : e ≤ 977629736 * 920 * (q1 + 1) * (q2 + 1) * (q3 + 1) :=
    e_le_final_hi (M0 := 980032977) (by omega) (by rw [hm_def] at he_lt_2m; simpa [show (900650305863 : ℕ) = 980032977 * 919 by norm_num] using he_lt_2m) (by norm_num)
  obtain ⟨t, ht_sub, hsum_t⟩ := hcov4 e he7 he_le
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxn := hS4 x (ht_sub hx)
    rw [Nat.mem_properDivisors, hn_mq3, hm_def]
    exact ⟨by simpa [show (900650305863 : ℕ) = 980032977 * 919 by norm_num, mul_assoc] using hxn.1,
      by simpa [show (900650305863 : ℕ) = 980032977 * 919 by norm_num, mul_assoc] using hxn.2⟩
  have hcomp : ∑ x ∈ n.properDivisors \ t, x = n := by
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) ht_prop
    rw [hsum_t, hprop_eq] at hs
    exact Nat.add_right_cancel hs
  exact hn_weird.2 ⟨hn_weird.pos, n.properDivisors \ t, Finset.sdiff_subset, hcomp⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  dsimp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1]
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ hn_lt hn_weird hdef
  cases hxs with | cons h0 hxs1 =>
  cases hxs1 with | cons h1 hxs2 =>
  cases hxs2 with | cons h2 hxs3 =>
  cases hxs3 with | cons h3 hxs4 =>
  cases hxs4 with | cons h4 hxs5 =>
  cases hxs5 with | cons h5 hxs6 =>
  cases hxs6 with | nil =>
  obtain ⟨_, hp0, _, ha0b⟩ := h0
  obtain ⟨_, hp1, ha1_lo, _⟩ := h1
  obtain ⟨_, hp2, _, ha2b⟩ := h2
  obtain ⟨_, hp3, _, ha3b⟩ := h3
  obtain ⟨_, hp4, ha4_lo, _⟩ := h4
  obtain ⟨_, hp5, ha5_lo, _⟩ := h5
  have ha0 : _ = 2 := (ha0b rfl).symm
  have ha2 : _ = 1 := (ha2b rfl).symm
  have ha3 : _ = 1 := (ha3b rfl).symm
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
    try (simp at hys_len; done)
  dsimp [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_lo, _, hq1_p, _, he1, hq2_lo, _, hq2_p, _, he2,
    hq3_lo, _, hq3_p, _, he3, _⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ← hp0, ← hp1, ← hp2, ← hp3, ← hp4, ← hp5,
    ha0, ha2, ha3] at hn_lt hn_weird hdef
  have hn_norm : ∀ a1 a4 a5 : ℕ,
      (3 ^ 2 * (7 ^ a1 * (11 ^ 1 * (19 ^ 1 * (31 ^ a4 * (919 ^ a5 * (q1 ^ e1 * (q2 ^ e2 * q3 ^ e3)))))))) =
      3 ^ 2 * 7 ^ a1 * 11 * 19 * 31 ^ a4 * 919 ^ a5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := fun _ _ _ => by ring
  rw [hn_norm] at hn_lt hn_weird hdef
  rcases classify_exps ha1_lo ha4_lo ha5_lo hq1_lo hq2_lo hq3_lo he1 he2 he3 hn_lt with
    ⟨ha1, ha4, ha5⟩ | ⟨ha1, ha4, ha5⟩ | ⟨ha1, ha4, ha5⟩ | ⟨ha1, ha4, ha5⟩
  · rw [ha1, ha4, ha5] at hn_lt hn_weird hdef
    have hM_eq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 1 * 919 ^ 1 = 18380618487 := by norm_num
    rw [hM_eq] at hn_lt hn_weird hdef
    obtain ⟨rfl, rfl, rfl⟩ := exp_eq_one_of_bound (le_refl _) hq1_lo hq2_lo hq3_lo he1 he2 he3 hn_lt
    simp only [pow_one] at hn_lt hn_weird hdef
    exact contradict_case31 q1 q2 q3 hq1_lo hq2_lo hq3_lo hq1_p hq2_p hq3_p hn_lt hn_weird hdef
  · rw [ha1, ha4, ha5] at hn_lt hn_weird hdef
    have hM_eq : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 ^ 1 * 919 ^ 1 = 128664329409 := by norm_num
    rw [hM_eq] at hn_lt hn_weird hdef
    obtain ⟨rfl, rfl, rfl⟩ := exp_eq_one_of_bound (by norm_num) hq1_lo hq2_lo hq3_lo he1 he2 he3 hn_lt
    simp only [pow_one] at hn_lt hn_weird hdef
    exact contradict_case41 q1 q2 q3 hq1_lo hq2_lo hq3_lo hq1_p hq2_p hq3_p hn_lt hn_weird hdef
  · rw [ha1, ha4, ha5] at hn_lt hn_weird hdef
    have hM_eq : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 919 ^ 1 = 569799173097 := by norm_num
    rw [hM_eq] at hn_lt hn_weird hdef
    obtain ⟨rfl, rfl, rfl⟩ := exp_eq_one_of_bound (by norm_num) hq1_lo hq2_lo hq3_lo he1 he2 he3 hn_lt
    simp only [pow_one] at hn_lt hn_weird hdef
    exact contradict_case32 q1 q2 q3 hq1_lo hq2_lo hq3_lo hq1_p hq2_p hq3_p hn_lt hn_weird hdef
  · rw [ha1, ha4, ha5] at hn_lt hn_weird hdef
    have hM_eq : 3 ^ 2 * 7 ^ 5 * 11 * 19 * 31 ^ 1 * 919 ^ 1 = 900650305863 := by norm_num
    rw [hM_eq] at hn_lt hn_weird hdef
    obtain ⟨rfl, rfl, rfl⟩ := exp_eq_one_of_bound (by norm_num) hq1_lo hq2_lo hq3_lo he1 he2 he3 hn_lt
    simp only [pow_one] at hn_lt hn_weird hdef
    exact contradict_case51 q1 q2 q3 hq1_lo hq2_lo hq3_lo hq1_p hq2_p hq3_p hn_lt hn_weird hdef
