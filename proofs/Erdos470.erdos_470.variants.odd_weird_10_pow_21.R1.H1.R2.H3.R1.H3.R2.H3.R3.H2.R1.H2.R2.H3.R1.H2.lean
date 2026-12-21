import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
Proof of hypothesis `H2` of reduction `Erdos470.erdos.470.variants.odd.weird.10.pow.21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3`:
no primitive odd weird number below `10 ^ 21` has prime support
`3 * 5 * 7 * 11 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4`
with `1237 ≤ q1 < 1321` and `q1 < q2 < q3 < q4`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def fullB : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def goodFull (c : ℕ) : Prop :=
  c ≤ 2304 ∧ c ≠ 2 ∧ ¬ (1147 ≤ c ∧ c ≤ 1154) ∧ c ≠ 1157 ∧ c ≠ 2302

private abbrev goodProp (c : ℕ) : Prop :=
  c ≤ 1146 ∧ c ≠ 2

private lemma goodProp_sub {c : ℕ} (h : goodProp c) : goodFull c := by
  unfold goodProp at h; unfold goodFull; omega

private lemma goodFull_iv {b x : ℕ}
    (h : (b + 3 ≤ x ∧ x ≤ b + 1146) ∨ (b + 1158 ≤ x ∧ x ≤ b + 2301) ∨
      x = b + 1155 ∨ x = b + 1156) :
    goodFull (x - b) := by
  unfold goodFull; omega

private theorem fullB_dvd : ∀ b ∈ fullB, b ∣ 1155 := by decide +kernel

private def HasSubSum (L : List ℕ) (s : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ L.toFinset ∧ ∑ x ∈ S, x = s

private theorem subSum_step' {L : List ℕ} {d hi s : ℕ}
    (hd_not : d ∉ L) (hcover : ∀ t : ℕ, 3 ≤ t → t ≤ hi → HasSubSum L t)
    (hd_hi : d + 3 ≤ hi) (hslo : 3 ≤ s) (hshi : s ≤ hi + d) :
    HasSubSum (d :: L) s := by
  by_cases h1 : s ≤ hi
  · obtain ⟨S, hS, hsum⟩ := hcover s hslo h1
    exact ⟨S, hS.trans (fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp hx))), hsum⟩
  · obtain ⟨S, hS, hsum⟩ := hcover (s - d) (by omega) (by omega)
    have hdS : d ∉ S := fun hd => hd_not (List.mem_toFinset.mp (hS hd))
    refine ⟨insert d S, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hS hx)))
    · rw [Finset.sum_insert hdS, hsum]; omega

private theorem propB_cover : ∀ s : ℕ, 3 ≤ s → s ≤ 1146 →
    HasSubSum [385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1] s := by
  have h11 : ∀ s : ℕ, 3 ≤ s → s ≤ 24 → HasSubSum [11, 7, 5, 3, 1] s := by
    intro s hlo hhi
    interval_cases s
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1, 3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1, 5}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{1, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 5}, by decide, by decide⟩
    · exact ⟨{3, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 7}, by decide, by decide⟩
    · exact ⟨{5, 7}, by decide, by decide⟩
    · exact ⟨{1, 5, 7}, by decide, by decide⟩
    · exact ⟨{3, 11}, by decide, by decide⟩
    · exact ⟨{1, 3, 11}, by decide, by decide⟩
    · exact ⟨{5, 11}, by decide, by decide⟩
    · exact ⟨{1, 5, 11}, by decide, by decide⟩
    · exact ⟨{7, 11}, by decide, by decide⟩
    · exact ⟨{1, 7, 11}, by decide, by decide⟩
    · exact ⟨{1, 3, 5, 11}, by decide, by decide⟩
    · exact ⟨{3, 7, 11}, by decide, by decide⟩
    · exact ⟨{1, 3, 7, 11}, by decide, by decide⟩
    · exact ⟨{5, 7, 11}, by decide, by decide⟩
    · exact ⟨{1, 5, 7, 11}, by decide, by decide⟩
  have h15 : ∀ s : ℕ, 3 ≤ s → s ≤ 39 → HasSubSum [15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h11 (by omega) h1 h2
  have h21 : ∀ s : ℕ, 3 ≤ s → s ≤ 60 → HasSubSum [21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h15 (by omega) h1 h2
  have h33 : ∀ s : ℕ, 3 ≤ s → s ≤ 93 → HasSubSum [33, 21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h21 (by omega) h1 h2
  have h35 : ∀ s : ℕ, 3 ≤ s → s ≤ 128 → HasSubSum [35, 33, 21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h33 (by omega) h1 h2
  have h55 : ∀ s : ℕ, 3 ≤ s → s ≤ 183 → HasSubSum [55, 35, 33, 21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h35 (by omega) h1 h2
  have h77 : ∀ s : ℕ, 3 ≤ s → s ≤ 260 → HasSubSum [77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h55 (by omega) h1 h2
  have h105 : ∀ s : ℕ, 3 ≤ s → s ≤ 365 → HasSubSum [105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h77 (by omega) h1 h2
  have h165 : ∀ s : ℕ, 3 ≤ s → s ≤ 530 → HasSubSum [165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h105 (by omega) h1 h2
  have h231 : ∀ s : ℕ, 3 ≤ s → s ≤ 761 → HasSubSum [231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1] s :=
    fun s h1 h2 => subSum_step' (by decide) h165 (by omega) h1 h2
  exact fun s h1 h2 => subSum_step' (by decide) h231 (by omega) h1 h2

private theorem goodFull_has_subset {c : ℕ} (hc : goodFull c) :
    ∃ S : Finset ℕ, S ⊆ fullB.toFinset ∧ ∑ x ∈ S, x = c := by
  have hsub_prop : ∀ L : List ℕ, L = [385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1] →
      ∀ s : ℕ, HasSubSum L s →
      (∃ S : Finset ℕ, S ⊆ fullB.toFinset ∧ 1155 ∉ S ∧ ∑ x ∈ S, x = s) := by
    rintro _ rfl s ⟨S, hS, hsum⟩
    refine ⟨S, ?_, ?_, hsum⟩
    · intro x hx
      have hm : x ∈ ([385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1] : List ℕ) :=
        List.mem_toFinset.mp (hS hx)
      exact List.mem_toFinset.mpr ((by decide : ∀ z ∈ [385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1], z ∈ fullB) x hm)
    · intro h1155
      have hm := List.mem_toFinset.mp (hS h1155)
      exact absurd hm (by decide)
  have hlift : ∀ s : ℕ, (s = 0 ∨ s = 1 ∨ (3 ≤ s ∧ s ≤ 1146)) →
      ∃ S : Finset ℕ, S ⊆ fullB.toFinset ∧ 1155 ∉ S ∧ ∑ x ∈ S, x = s := by
    intro s hs
    rcases hs with rfl | rfl | ⟨h1, h2⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨{1}, by decide, by decide, by decide⟩
    · exact hsub_prop _ rfl s (propB_cover s h1 h2)
  have h1155_mem : 1155 ∈ fullB.toFinset := by decide
  unfold goodFull at hc
  by_cases hlow : c ≤ 1146
  · obtain ⟨S, hS, _, hsum⟩ := hlift c (by omega)
    exact ⟨S, hS, hsum⟩
  · by_cases h2303 : c = 2303
    · exact ⟨fullB.toFinset.erase 1, Finset.erase_subset _ _, by subst h2303; decide⟩
    · by_cases h2304 : c = 2304
      · exact ⟨fullB.toFinset, Finset.Subset.refl _, by subst h2304; decide⟩
      · obtain ⟨S, hS, hnot, hsum⟩ := hlift (c - 1155) (by omega)
        refine ⟨insert 1155 S, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h1155_mem
          · exact hS hx
        · rw [Finset.sum_insert hnot, hsum]; omega

/-! ### Pair-bridge and base cover lemmas for `B = 1155` -/

private theorem cover_pair {a c x : ℕ} (hlo : 12 ≤ c - a) (hhi : c - a ≤ 1143)
    (hac : a ≤ c) (hxlo : a + 3 ≤ x) (hxhi : x ≤ c + 2301) :
    (a ≤ x ∧ goodFull (x - a)) ∨ (c ≤ x ∧ goodFull (x - c)) := by
  by_cases h1 : x ≤ a + 1146
  · exact Or.inl ⟨by omega, goodFull_iv (Or.inl ⟨by omega, h1⟩)⟩
  · by_cases h2 : x ≤ c + 1146
    · exact Or.inr ⟨by omega, goodFull_iv (Or.inl ⟨by omega, h2⟩)⟩
    · by_cases h3 : x ≤ a + 2301
      · exact Or.inl ⟨by omega, goodFull_iv (Or.inr (Or.inl ⟨by omega, h3⟩))⟩
      · exact Or.inr ⟨by omega, goodFull_iv (Or.inr (Or.inl ⟨by omega, hxhi⟩))⟩

private theorem cover_pair_triple {q1 q2 q3 a c x : ℕ}
    (ca1 ca2 ca3 cc1 cc2 cc3 : ℕ)
    (ha_eq : a = ca1 * q1 + ca2 * q2 + ca3 * q3)
    (hc_eq : c = cc1 * q1 + cc2 * q2 + cc3 * q3)
    (hca : goodProp ca1 ∧ goodProp ca2 ∧ goodProp ca3)
    (hcc : goodProp cc1 ∧ goodProp cc2 ∧ goodProp cc3)
    (hlo : 12 ≤ c - a) (hhi : c - a ≤ 1143) (hac : a ≤ c)
    (hxlo : a + 3 ≤ x) (hxhi : x ≤ c + 2301) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * q1 + c2 * q2 + c3 * q3 := by
  rcases cover_pair hlo hhi hac hxlo hxhi with ⟨hle, hg⟩ | ⟨hle, hg⟩
  · exact ⟨x - a, ca1, ca2, ca3, hg, hca.1, hca.2.1, hca.2.2, by omega⟩
  · exact ⟨x - c, cc1, cc2, cc3, hg, hcc.1, hcc.2.1, hcc.2.2, by omega⟩

private theorem cover_high_window {q2 q3 x : ℕ}
    (hq23 : q2 < q3) (hd : q3 - q2 ≤ 841)
    (hgap2 : q2 + 2 ≤ q3)
    (hxlo : 4 * q2 + 6 * q3 + 3 ≤ x) (hxhi : x ≤ 4 * q2 + 6 * q3 + 2301) :
    ∃ c0 c2 c3 : ℕ, goodFull c0 ∧ 4 ≤ c2 ∧ c2 ≤ 10 ∧ (c3 = 0 ∨ c3 = 5 ∨ c3 = 6) ∧
      (c3 = 0 → c0 + 10 * q2 = x ∧ q3 - q2 < 12 ∧ 1158 ≤ c0 ∧ c0 ≤ 1223) ∧
      x = c0 + c2 * q2 + c3 * q3 := by
  set b := 4 * q2 + 6 * q3
  by_cases h1 : x ≤ b + 1146
  · exact ⟨x - b, 4, 6, goodFull_iv (Or.inl ⟨by omega, h1⟩), by omega, by omega, by omega, fun h => by omega, by omega⟩
  · by_cases h2 : b + 1158 ≤ x
    · exact ⟨x - b, 4, 6, goodFull_iv (Or.inr (Or.inl ⟨h2, hxhi⟩)), by omega, by omega, by omega, fun h => by omega, by omega⟩
    · by_cases h3 : q3 - q2 ≥ 12
      · by_cases h4 : x - (5 * q2 + 5 * q3) ≤ 1146
        · exact ⟨x - (5 * q2 + 5 * q3), 5, 5, goodFull_iv (Or.inl ⟨by omega, by omega⟩),
            by omega, by omega, by omega, fun h => by omega, by omega⟩
        · exact ⟨x - (5 * q2 + 5 * q3), 5, 5, goodFull_iv (Or.inr (Or.inl ⟨by omega, by omega⟩)),
            by omega, by omega, by omega, fun h => by omega, by omega⟩
      · exact ⟨x - 10 * q2, 10, 0, goodFull_iv (Or.inr (Or.inl ⟨by omega, by omega⟩)),
          by omega, by omega, by omega, fun _ => ⟨by omega, by omega, by omega, by omega⟩, by omega⟩

private theorem cover_low_gap {q1 q2 q3 x : ℕ}
    (hq1lo : 1223 ≤ q1) (hq1hi : q1 ≤ 1439) (hq12 : q1 < q2) (hq23 : q2 < q3)
    (hq2hi : q2 ≤ 1683) (hq3hi : q3 ≤ 2064) (hgap : 12 ≤ q3 - q1)
    (hxlo : 1158 ≤ x) (hxhi : x ≤ 4 * q2 + 6 * q3 + 2) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * q1 + c2 * q2 + c3 * q3 := by
  have hq3m1 : q3 - q1 ≤ 1143 := by omega
  by_cases hm0 : x ≤ 2301
  · exact ⟨x, 0, 0, 0, goodFull_iv (Or.inr (Or.inl ⟨hxlo, hm0⟩)),
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  by_cases hm1 : x ≤ q3 + 2301
  · exact cover_pair_triple (a := q1) (c := q3) 1 0 0 0 0 1 (by ring) (by ring)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      hgap hq3m1 (by omega) (by omega) hm1
  by_cases hm2 : x ≤ q2 + q3 + 2301
  · exact cover_pair_triple (a := q1 + q2) (c := q2 + q3) 1 1 0 0 1 1 (by ring) (by ring)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      (by omega) (by omega) (by omega) (by omega) hm2
  by_cases hm3 : x ≤ 3 * q1 + 2301
  · by_cases h3a : x ≤ 3 * q1 + 1146
    · exact ⟨x - 3 * q1, 3, 0, 0, goodFull_iv (Or.inl ⟨by omega, h3a⟩),
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    · by_cases h3b : 3 * q1 + 1158 ≤ x
      · exact ⟨x - 3 * q1, 3, 0, 0, goodFull_iv (Or.inr (Or.inl ⟨h3b, hm3⟩)),
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
      · by_cases hbr : q2 + q3 ≤ 2 * q1 + 1144
        · exact ⟨x - (q1 + q2 + q3), 1, 1, 1,
            goodFull_iv (Or.inl ⟨by omega, by omega⟩),
            ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨x - (q1 + q3), 1, 0, 1,
            goodFull_iv (Or.inr (Or.inl ⟨by omega, by omega⟩)),
            ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  let k := (x - 3) / q1
  have hkx : k * q1 ≤ x - 3 := Nat.div_mul_le_self _ _
  have hkx' : x - 3 < k * q1 + q1 := by
    have := Nat.lt_div_mul_add (a := x - 3) (by omega : 0 < q1); omega
  have hk4 : 4 ≤ k := by
    by_contra hlt4; push_neg at hlt4
    have : (k + 1) * q1 ≤ 4 * q1 := Nat.mul_le_mul_right q1 (by omega)
    rw [Nat.succ_mul] at this; omega
  have hk17 : k ≤ 17 := by
    have h1 : k * 1223 ≤ k * q1 := Nat.mul_le_mul_left k hq1lo
    omega
  have hk_split : (k - 1) * q1 + q1 = k * q1 := by
    calc (k - 1) * q1 + q1 = ((k - 1) + 1) * q1 := (Nat.succ_mul _ _).symm
      _ = k * q1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact cover_pair_triple (a := k * q1) (c := (k - 1) * q1 + q3) k 0 0 (k - 1) 0 1 (by ring) (by ring)
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    (by omega) (by omega) (by omega) (by omega) (by
      have h1 : k * q1 + q1 + 2 ≤ k * q1 + 1441 := by omega
      have h2 : k * q1 + 1441 ≤ (k - 1) * q1 + q3 + 2301 := by omega
      omega)

private theorem cover_base3_high {q1 q2 q3 x : ℕ}
    (hq1lo : 1223 ≤ q1) (hq1hi : q1 ≤ 1439) (hq12 : q1 < q2) (hq23 : q2 < q3)
    (hq2hi : q2 ≤ 1683) (hq3hi : q3 ≤ 2064) (hgap2 : q2 + 2 ≤ q3)
    (hxlo : 4 * q2 + 6 * q3 + 3 ≤ x) (hxhi : x ≤ 1136 * (1 + q1 + q2 + q3) - 3) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * q1 + c2 * q2 + c3 * q3 := by
  set b := 4 * q2 + 6 * q3
  have hpeel3 : ∃ c3' x3 : ℕ, c3' ≤ 1136 ∧ x = c3' * q3 + x3 ∧
      b + 3 ≤ x3 ∧ x3 ≤ 1136 * q1 + 1126 * q2 + b + 2301 := by
    by_cases h : x ≤ 1136 * q1 + 1126 * q2 + b + 2301
    · exact ⟨0, x, by omega, by omega, hxlo, h⟩
    · let t := (x - (1136 * q1 + 1126 * q2 + b + 2301) + q3 - 1) / q3
      have hpos : 0 < q3 := by omega
      have htpos : 0 < t := Nat.div_pos (by omega) hpos
      have ht_split : t * q3 = (t - 1) * q3 + q3 := by
        calc t * q3 = ((t - 1) + 1) * q3 := by rw [Nat.sub_add_cancel htpos]
          _ = (t - 1) * q3 + q3 := Nat.succ_mul _ _
      have hle1 : t * q3 ≤ x - (1136 * q1 + 1126 * q2 + b + 2301) + q3 - 1 := Nat.div_mul_le_self _ _
      have hlt1 : x - (1136 * q1 + 1126 * q2 + b + 2301) + q3 - 1 < t * q3 + q3 :=
        Nat.lt_div_mul_add (a := x - (1136 * q1 + 1126 * q2 + b + 2301) + q3 - 1) hpos
      have htle : t ≤ 1136 := by
        have h1 : 1136 * (1 + q1 + q2 + q3) = 1136 + 1136 * q1 + 1136 * q2 + 1136 * q3 := by ring
        have h2 : 1136 * q2 = 1126 * q2 + 4 * q2 + 6 * q2 := by ring
        have hstrict : (t - 1) * q3 < 1136 * q3 := by omega
        have : t - 1 < 1136 := by
          by_contra hg; push Not at hg
          have := Nat.mul_le_mul_right q3 hg; omega
        omega
      exact ⟨t, x - t * q3, htle, by omega, by omega, by omega⟩
  obtain ⟨c3', x3, hc3', hx3_eq, hx3_lo, hx3_hi⟩ := hpeel3
  have hpeel2 : ∃ c2' x2 : ℕ, c2' ≤ 1126 ∧ x3 = c2' * q2 + x2 ∧
      b + 3 ≤ x2 ∧ x2 ≤ 1136 * q1 + b + 2301 := by
    by_cases h : x3 ≤ 1136 * q1 + b + 2301
    · exact ⟨0, x3, by omega, by omega, hx3_lo, h⟩
    · let t := (x3 - (1136 * q1 + b + 2301) + q2 - 1) / q2
      have hpos : 0 < q2 := by omega
      have htpos : 0 < t := Nat.div_pos (by omega) hpos
      have ht_split : t * q2 = (t - 1) * q2 + q2 := by
        calc t * q2 = ((t - 1) + 1) * q2 := by rw [Nat.sub_add_cancel htpos]
          _ = (t - 1) * q2 + q2 := Nat.succ_mul _ _
      have hle1 : t * q2 ≤ x3 - (1136 * q1 + b + 2301) + q2 - 1 := Nat.div_mul_le_self _ _
      have hlt1 : x3 - (1136 * q1 + b + 2301) + q2 - 1 < t * q2 + q2 :=
        Nat.lt_div_mul_add (a := x3 - (1136 * q1 + b + 2301) + q2 - 1) hpos
      have htle : t ≤ 1126 := by
        have hstrict : (t - 1) * q2 < 1126 * q2 := by omega
        have : t - 1 < 1126 := by
          by_contra hg; push Not at hg
          have := Nat.mul_le_mul_right q2 hg; omega
        omega
      exact ⟨t, x3 - t * q2, htle, by omega, by omega, by omega⟩
  obtain ⟨c2', x2, hc2', hx2_eq, hx2_lo, hx2_hi⟩ := hpeel2
  have hpeel1 : ∃ c1 dc2 x1 : ℕ, goodProp c1 ∧ dc2 ≤ 1 ∧ x2 = c1 * q1 + dc2 * q2 + x1 ∧
      b + 3 ≤ x1 ∧ x1 ≤ b + 2301 := by
    let t := (x2 - (b + 3)) / q1
    have hpos : 0 < q1 := by omega
    have hle1 : t * q1 ≤ x2 - (b + 3) := Nat.div_mul_le_self _ _
    have hlt1 : x2 - (b + 3) < t * q1 + q1 := by
      have := Nat.lt_div_mul_add (a := x2 - (b + 3)) hpos; omega
    have htle : t ≤ 1137 := by
      by_contra hg; push_neg at hg
      have := Nat.mul_le_mul_right q1 hg; omega
    by_cases ht2 : t = 2
    · rw [ht2] at hle1 hlt1
      by_cases hr : (x2 - 2 * q1) + q1 ≤ b + 2301
      · exact ⟨1, 0, x2 - q1, ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, 1, x2 - q1 - q2, ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
    · by_cases ht1137 : t = 1137
      · rw [ht1137] at hle1 hlt1
        exact ⟨1136, 0, x2 - 1136 * q1, ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
      · exact ⟨t, 0, x2 - t * q1, ⟨by omega, ht2⟩, by omega, by omega, by omega, by omega⟩
  obtain ⟨c1, dc2, x1, hc1, hdc2, hx1_eq, hx1_lo, hx1_hi⟩ := hpeel1
  obtain ⟨c0, bc2, bc3, hc0, hbc2_lo, hbc2_hi, hbc3_vals, hbc3_zero, hx1_rep⟩ :=
    cover_high_window hq23 (by omega) hgap2 hx1_lo hx1_hi
  by_cases hbad2 : c3' = 2 ∧ bc3 = 0
  · obtain ⟨hc0eq, hdlt12, hc0lo, hc0hi⟩ := hbc3_zero hbad2.2
    refine ⟨c0 + (q3 - q2), c1, c2' + dc2 + 11, 1,
      by unfold goodFull; omega, hc1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    rw [hx3_eq, hx2_eq, hx1_eq, ← hc0eq, hbad2.1]
    have hq23le : q2 ≤ q3 := hq23.le
    zify [hq23le]; ring
  · refine ⟨c0, c1, c2' + dc2 + bc2, c3' + bc3, hc0, hc1, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ?_⟩
    rw [hx3_eq, hx2_eq, hx1_eq, hx1_rep]; ring

private theorem gap_q1_lo : ∀ k : ℕ, 1237 ≤ k → k < 1237 → ¬ k.Prime := by intro k h1 h2; omega

private theorem gap_q1_hi : ∀ k : ℕ, 1320 ≤ k → k < 1321 → ¬ k.Prime := by
  intro k hlo hhi hp
  have hw : ∀ i : Fin 1,
      let w := ([2] : List ℕ).getD i.val 0
      1 < w ∧ w < 1320 + i.val ∧ w ∣ (1320 + i.val) := by
    decide +kernel
  have h := hw ⟨k - 1320, by omega⟩
  have hk : 1320 + (k - 1320) = k := by omega
  dsimp only at h
  rw [hk] at h
  rcases hp.eq_one_or_self_of_dvd _ h.2.2 with h1 | h2 <;> omega

private theorem gap_q2 : ∀ k : ℕ, 1238 ≤ k → k < 1249 → ¬ k.Prime := by
  intro k hlo hhi hp
  have hw : ∀ i : Fin 11,
      let w := ([2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2] : List ℕ).getD i.val 0
      1 < w ∧ w < 1238 + i.val ∧ w ∣ (1238 + i.val) := by
    decide +kernel
  have h := hw ⟨k - 1238, by omega⟩
  have hk : 1238 + (k - 1238) = k := by omega
  dsimp only at h
  rw [hk] at h
  rcases hp.eq_one_or_self_of_dvd _ h.2.2 with h1 | h2 <;> omega

private theorem gap_q3 : ∀ k : ℕ, 1250 ≤ k → k < 1259 → ¬ k.Prime := by
  intro k hlo hhi hp
  have hw : ∀ i : Fin 9,
      let w := ([2, 3, 2, 7, 2, 5, 2, 3, 2] : List ℕ).getD i.val 0
      1 < w ∧ w < 1250 + i.val ∧ w ∣ (1250 + i.val) := by
    decide +kernel
  have h := hw ⟨k - 1250, by omega⟩
  have hk : 1250 + (k - 1250) = k := by omega
  dsimp only at h
  rw [hk] at h
  rcases hp.eq_one_or_self_of_dvd _ h.2.2 with h1 | h2 <;> omega

private theorem gap_q4 : ∀ k : ℕ, 1260 ≤ k → k < 1277 → ¬ k.Prime := by
  intro k hlo hhi hp
  have hw : ∀ i : Fin 17,
      let w := ([2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2] : List ℕ).getD i.val 0
      1 < w ∧ w < 1260 + i.val ∧ w ∣ (1260 + i.val) := by
    decide +kernel
  have h := hw ⟨k - 1260, by omega⟩
  have hk : 1260 + (k - 1260) = k := by omega
  dsimp only at h
  rw [hk] at h
  rcases hp.eq_one_or_self_of_dvd _ h.2.2 with h1 | h2 <;> omega

private def closeTriples : List (ℕ × ℕ × ℕ) := [(1277, 1279, 1283), (1279, 1283, 1289), (1283, 1289, 1291), (1289, 1291, 1297), (1291, 1297, 1301), (1297, 1301, 1303), (1297, 1301, 1307), (1297, 1303, 1307), (1301, 1303, 1307), (1319, 1321, 1327)]

private def primeWit (n : ℕ) : ℕ :=
  ([0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2] : List ℕ).getD (n - 1237) 0

private theorem wit_sound : ∀ i : Fin 94,
    let n := 1237 + i.val
    let w := primeWit n
    w = 0 ∨ (1 < w ∧ w < n ∧ w ∣ n) := by
  decide +kernel

private theorem is_in_close_primes :
    ∀ i : Fin 83, ∀ d1 d2 : Fin 12,
      let a := 1237 + i.val
      let b := a + d1.val
      let c := a + d2.val
      0 < d1.val → d1.val < d2.val →
      primeWit a = 0 → primeWit b = 0 → primeWit c = 0 →
      (a, b, c) ∈ closeTriples := by
  decide +kernel

private theorem close_triple_mem {a b c : ℕ}
    (ha_lo : 1237 ≤ a) (ha_hi : a ≤ 1319)
    (hab : a < b) (hbc : b < c) (hac : c < a + 12)
    (hpa : a.Prime) (hpb : b.Prime) (hpc : c.Prime) :
    (a, b, c) ∈ closeTriples := by
  have hwa : primeWit a = 0 := by
    rcases wit_sound ⟨a - 1237, by omega⟩ with h | ⟨h1, h2, h3⟩
    · dsimp only at h
      rwa [show 1237 + (a - 1237) = a by omega] at h
    · dsimp only at h1 h2 h3
      rw [show 1237 + (a - 1237) = a by omega] at h1 h2 h3
      rcases hpa.eq_one_or_self_of_dvd _ h3 with e | e <;> omega
  have hwb : primeWit b = 0 := by
    rcases wit_sound ⟨b - 1237, by omega⟩ with h | ⟨h1, h2, h3⟩
    · dsimp only at h
      rwa [show 1237 + (b - 1237) = b by omega] at h
    · dsimp only at h1 h2 h3
      rw [show 1237 + (b - 1237) = b by omega] at h1 h2 h3
      rcases hpb.eq_one_or_self_of_dvd _ h3 with e | e <;> omega
  have hwc : primeWit c = 0 := by
    rcases wit_sound ⟨c - 1237, by omega⟩ with h | ⟨h1, h2, h3⟩
    · dsimp only at h
      rwa [show 1237 + (c - 1237) = c by omega] at h
    · dsimp only at h1 h2 h3
      rw [show 1237 + (c - 1237) = c by omega] at h1 h2 h3
      rcases hpc.eq_one_or_self_of_dvd _ h3 with e | e <;> omega
  have hm := is_in_close_primes ⟨a - 1237, by omega⟩ ⟨b - a, by omega⟩ ⟨c - a, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rw [show 1237 + (a - 1237) = a by omega]; exact hwa)
    (by dsimp only; rw [show 1237 + (a - 1237) + (b - a) = b by omega]; exact hwb)
    (by dsimp only; rw [show 1237 + (a - 1237) + (c - a) = c by omega]; exact hwc)
  have hfix : (1237 + (a - 1237), 1237 + (a - 1237) + (b - a),
      1237 + (a - 1237) + (c - a)) = (a, b, c) := by
    ext <;> dsimp only <;> omega
  rwa [hfix] at hm

private theorem close_cov_1277_1279_1283 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 12816) (hne : x ≠ 2430) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1277 + c2 * 1279 + c3 * 1283 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1286 ≤ x ∧ x ≤ 2429
  · exact ⟨x - 1283, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2441 ≤ x ∧ x ≤ 3584
  · exact ⟨x - 1283, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2565 ≤ x ∧ x ≤ 3708
  · exact ⟨x - 2562, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3714 ≤ x ∧ x ≤ 4857
  · exact ⟨x - 2556, 1, 1, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3852 ≤ x ∧ x ≤ 4995
  · exact ⟨x - 3849, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 4995 ≤ x ∧ x ≤ 6138
  · exact ⟨x - 3837, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5135 ≤ x ∧ x ≤ 6278
  · exact ⟨x - 5132, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6278 ≤ x ∧ x ≤ 7421
  · exact ⟨x - 5120, 0, 3, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6418 ≤ x ∧ x ≤ 7561
  · exact ⟨x - 6415, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7563 ≤ x ∧ x ≤ 8706
  · exact ⟨x - 6405, 1, 1, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7701 ≤ x ∧ x ≤ 8844
  · exact ⟨x - 7698, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8850 ≤ x ∧ x ≤ 9993
  · exact ⟨x - 7692, 1, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8980 ≤ x ∧ x ≤ 10123
  · exact ⟨x - 8977, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10133 ≤ x ∧ x ≤ 11276
  · exact ⟨x - 8975, 1, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10255 ≤ x ∧ x ≤ 11398
  · exact ⟨x - 10252, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11406 ≤ x ∧ x ≤ 12549
  · exact ⟨x - 10248, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11538 ≤ x ∧ x ≤ 12681
  · exact ⟨x - 11535, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12689 ≤ x ∧ x ≤ 12816
  · exact ⟨x - 11531, 0, 4, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1279_1283_1289 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 12868) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1279 + c2 * 1283 + c3 * 1289 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1292 ≤ x ∧ x ≤ 2435
  · exact ⟨x - 1289, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2441 ≤ x ∧ x ≤ 3584
  · exact ⟨x - 1283, 0, 1, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2575 ≤ x ∧ x ≤ 3718
  · exact ⟨x - 2572, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3726 ≤ x ∧ x ≤ 4869
  · exact ⟨x - 2568, 1, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3870 ≤ x ∧ x ≤ 5013
  · exact ⟨x - 3867, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5007 ≤ x ∧ x ≤ 6150
  · exact ⟨x - 3849, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5159 ≤ x ∧ x ≤ 6302
  · exact ⟨x - 5156, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6304 ≤ x ∧ x ≤ 7447
  · exact ⟨x - 5146, 1, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6448 ≤ x ∧ x ≤ 7591
  · exact ⟨x - 6445, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7597 ≤ x ∧ x ≤ 8740
  · exact ⟨x - 6439, 0, 1, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7737 ≤ x ∧ x ≤ 8880
  · exact ⟨x - 7734, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8886 ≤ x ∧ x ≤ 10029
  · exact ⟨x - 7728, 0, 1, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9020 ≤ x ∧ x ≤ 10163
  · exact ⟨x - 9017, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10163 ≤ x ∧ x ≤ 11306
  · exact ⟨x - 9005, 0, 3, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10299 ≤ x ∧ x ≤ 11442
  · exact ⟨x - 10296, 1, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11452 ≤ x ∧ x ≤ 12595
  · exact ⟨x - 10294, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11586 ≤ x ∧ x ≤ 12729
  · exact ⟨x - 11583, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12735 ≤ x ∧ x ≤ 12868
  · exact ⟨x - 11577, 0, 4, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1283_1289_1291 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 12904) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1283 + c2 * 1289 + c3 * 1291 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1294 ≤ x ∧ x ≤ 2437
  · exact ⟨x - 1291, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2441 ≤ x ∧ x ≤ 3584
  · exact ⟨x - 1283, 1, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2583 ≤ x ∧ x ≤ 3726
  · exact ⟨x - 2580, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3738 ≤ x ∧ x ≤ 4881
  · exact ⟨x - 2580, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3876 ≤ x ∧ x ≤ 5019
  · exact ⟨x - 3873, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5021 ≤ x ∧ x ≤ 6164
  · exact ⟨x - 3863, 1, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5167 ≤ x ∧ x ≤ 6310
  · exact ⟨x - 5164, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6316 ≤ x ∧ x ≤ 7459
  · exact ⟨x - 5158, 0, 3, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6458 ≤ x ∧ x ≤ 7601
  · exact ⟨x - 6455, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7599 ≤ x ∧ x ≤ 8742
  · exact ⟨x - 6441, 1, 3, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7749 ≤ x ∧ x ≤ 8892
  · exact ⟨x - 7746, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8898 ≤ x ∧ x ≤ 10041
  · exact ⟨x - 7740, 0, 3, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9038 ≤ x ∧ x ≤ 10181
  · exact ⟨x - 9035, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10181 ≤ x ∧ x ≤ 11324
  · exact ⟨x - 9023, 1, 3, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10325 ≤ x ∧ x ≤ 11468
  · exact ⟨x - 10322, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11478 ≤ x ∧ x ≤ 12621
  · exact ⟨x - 10320, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11616 ≤ x ∧ x ≤ 12759
  · exact ⟨x - 11613, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12761 ≤ x ∧ x ≤ 12904
  · exact ⟨x - 11603, 1, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1289_1291_1297 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 12948) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1289 + c2 * 1291 + c3 * 1297 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1300 ≤ x ∧ x ≤ 2443
  · exact ⟨x - 1297, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2449 ≤ x ∧ x ≤ 3592
  · exact ⟨x - 1291, 0, 1, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2591 ≤ x ∧ x ≤ 3734
  · exact ⟨x - 2588, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3738 ≤ x ∧ x ≤ 4881
  · exact ⟨x - 2580, 1, 1, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3894 ≤ x ∧ x ≤ 5037
  · exact ⟨x - 3891, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5031 ≤ x ∧ x ≤ 6174
  · exact ⟨x - 3873, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5191 ≤ x ∧ x ≤ 6334
  · exact ⟨x - 5188, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6340 ≤ x ∧ x ≤ 7483
  · exact ⟨x - 5182, 0, 1, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6488 ≤ x ∧ x ≤ 7631
  · exact ⟨x - 6485, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7637 ≤ x ∧ x ≤ 8780
  · exact ⟨x - 6479, 0, 1, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7785 ≤ x ∧ x ≤ 8928
  · exact ⟨x - 7782, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8934 ≤ x ∧ x ≤ 10077
  · exact ⟨x - 7776, 0, 1, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9076 ≤ x ∧ x ≤ 10219
  · exact ⟨x - 9073, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10229 ≤ x ∧ x ≤ 11372
  · exact ⟨x - 9071, 1, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10361 ≤ x ∧ x ≤ 11504
  · exact ⟨x - 10358, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11510 ≤ x ∧ x ≤ 12653
  · exact ⟨x - 10352, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11658 ≤ x ∧ x ≤ 12801
  · exact ⟨x - 11655, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12807 ≤ x ∧ x ≤ 12948
  · exact ⟨x - 11649, 0, 4, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1291_1297_1301 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 12996) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1291 + c2 * 1297 + c3 * 1301 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1304 ≤ x ∧ x ≤ 2447
  · exact ⟨x - 1301, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2449 ≤ x ∧ x ≤ 3592
  · exact ⟨x - 1291, 1, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2601 ≤ x ∧ x ≤ 3744
  · exact ⟨x - 2598, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3750 ≤ x ∧ x ≤ 4893
  · exact ⟨x - 2592, 1, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3906 ≤ x ∧ x ≤ 5049
  · exact ⟨x - 3903, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5049 ≤ x ∧ x ≤ 6192
  · exact ⟨x - 3891, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5207 ≤ x ∧ x ≤ 6350
  · exact ⟨x - 5204, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6352 ≤ x ∧ x ≤ 7495
  · exact ⟨x - 5194, 1, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6508 ≤ x ∧ x ≤ 7651
  · exact ⟨x - 6505, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7659 ≤ x ∧ x ≤ 8802
  · exact ⟨x - 6501, 0, 1, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7809 ≤ x ∧ x ≤ 8952
  · exact ⟨x - 7806, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8952 ≤ x ∧ x ≤ 10095
  · exact ⟨x - 7794, 0, 3, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9106 ≤ x ∧ x ≤ 10249
  · exact ⟨x - 9103, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10253 ≤ x ∧ x ≤ 11396
  · exact ⟨x - 9095, 0, 3, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10399 ≤ x ∧ x ≤ 11542
  · exact ⟨x - 10396, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11550 ≤ x ∧ x ≤ 12693
  · exact ⟨x - 10392, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11700 ≤ x ∧ x ≤ 12843
  · exact ⟨x - 11697, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12845 ≤ x ∧ x ≤ 12996
  · exact ⟨x - 11687, 1, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1297_1301_1303 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 13024) (hne : x ≠ 2454) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1297 + c2 * 1301 + c3 * 1303 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1306 ≤ x ∧ x ≤ 2449
  · exact ⟨x - 1303, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2461 ≤ x ∧ x ≤ 3604
  · exact ⟨x - 1303, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2607 ≤ x ∧ x ≤ 3750
  · exact ⟨x - 2604, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3762 ≤ x ∧ x ≤ 4905
  · exact ⟨x - 2604, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3912 ≤ x ∧ x ≤ 5055
  · exact ⟨x - 3909, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5049 ≤ x ∧ x ≤ 6192
  · exact ⟨x - 3891, 3, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5215 ≤ x ∧ x ≤ 6358
  · exact ⟨x - 5212, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6364 ≤ x ∧ x ≤ 7507
  · exact ⟨x - 5206, 0, 3, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6518 ≤ x ∧ x ≤ 7661
  · exact ⟨x - 6515, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7661 ≤ x ∧ x ≤ 8804
  · exact ⟨x - 6503, 1, 3, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7821 ≤ x ∧ x ≤ 8964
  · exact ⟨x - 7818, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8970 ≤ x ∧ x ≤ 10113
  · exact ⟨x - 7812, 0, 3, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9122 ≤ x ∧ x ≤ 10265
  · exact ⟨x - 9119, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10263 ≤ x ∧ x ≤ 11406
  · exact ⟨x - 9105, 1, 5, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10421 ≤ x ∧ x ≤ 11564
  · exact ⟨x - 10418, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11574 ≤ x ∧ x ≤ 12717
  · exact ⟨x - 10416, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11724 ≤ x ∧ x ≤ 12867
  · exact ⟨x - 11721, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12869 ≤ x ∧ x ≤ 13024
  · exact ⟨x - 11711, 1, 5, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1297_1301_1307 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 13048) (hne : x ≠ 2454) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1297 + c2 * 1301 + c3 * 1307 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1310 ≤ x ∧ x ≤ 2453
  · exact ⟨x - 1307, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2465 ≤ x ∧ x ≤ 3608
  · exact ⟨x - 1307, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2611 ≤ x ∧ x ≤ 3754
  · exact ⟨x - 2608, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3762 ≤ x ∧ x ≤ 4905
  · exact ⟨x - 2604, 1, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3924 ≤ x ∧ x ≤ 5067
  · exact ⟨x - 3921, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5061 ≤ x ∧ x ≤ 6204
  · exact ⟨x - 3903, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5231 ≤ x ∧ x ≤ 6374
  · exact ⟨x - 5228, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6376 ≤ x ∧ x ≤ 7519
  · exact ⟨x - 5218, 1, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6538 ≤ x ∧ x ≤ 7681
  · exact ⟨x - 6535, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7683 ≤ x ∧ x ≤ 8826
  · exact ⟨x - 6525, 1, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7845 ≤ x ∧ x ≤ 8988
  · exact ⟨x - 7842, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8994 ≤ x ∧ x ≤ 10137
  · exact ⟨x - 7836, 0, 1, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9146 ≤ x ∧ x ≤ 10289
  · exact ⟨x - 9143, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10289 ≤ x ∧ x ≤ 11432
  · exact ⟨x - 9131, 0, 3, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10443 ≤ x ∧ x ≤ 11586
  · exact ⟨x - 10440, 1, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11596 ≤ x ∧ x ≤ 12739
  · exact ⟨x - 10438, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11748 ≤ x ∧ x ≤ 12891
  · exact ⟨x - 11745, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12891 ≤ x ∧ x ≤ 13048
  · exact ⟨x - 11733, 0, 5, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1297_1303_1307 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 13056) (hne : x ≠ 2454) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1297 + c2 * 1303 + c3 * 1307 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1310 ≤ x ∧ x ≤ 2453
  · exact ⟨x - 1307, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2465 ≤ x ∧ x ≤ 3608
  · exact ⟨x - 1307, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2613 ≤ x ∧ x ≤ 3756
  · exact ⟨x - 2610, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3762 ≤ x ∧ x ≤ 4905
  · exact ⟨x - 2604, 1, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3924 ≤ x ∧ x ≤ 5067
  · exact ⟨x - 3921, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5067 ≤ x ∧ x ≤ 6210
  · exact ⟨x - 3909, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5231 ≤ x ∧ x ≤ 6374
  · exact ⟨x - 5228, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6376 ≤ x ∧ x ≤ 7519
  · exact ⟨x - 5218, 1, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6538 ≤ x ∧ x ≤ 7681
  · exact ⟨x - 6535, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7683 ≤ x ∧ x ≤ 8826
  · exact ⟨x - 6525, 1, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7845 ≤ x ∧ x ≤ 8988
  · exact ⟨x - 7842, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8988 ≤ x ∧ x ≤ 10131
  · exact ⟨x - 7830, 0, 3, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9148 ≤ x ∧ x ≤ 10291
  · exact ⟨x - 9145, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10295 ≤ x ∧ x ≤ 11438
  · exact ⟨x - 9137, 0, 3, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10447 ≤ x ∧ x ≤ 11590
  · exact ⟨x - 10444, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11598 ≤ x ∧ x ≤ 12741
  · exact ⟨x - 10440, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11754 ≤ x ∧ x ≤ 12897
  · exact ⟨x - 11751, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12905 ≤ x ∧ x ≤ 13056
  · exact ⟨x - 11747, 0, 4, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1301_1303_1307 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 13056) (hne : x ≠ 2454) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1301 + c2 * 1303 + c3 * 1307 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1310 ≤ x ∧ x ≤ 2453
  · exact ⟨x - 1307, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2465 ≤ x ∧ x ≤ 3608
  · exact ⟨x - 1307, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2613 ≤ x ∧ x ≤ 3756
  · exact ⟨x - 2610, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3762 ≤ x ∧ x ≤ 4905
  · exact ⟨x - 2604, 1, 1, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3924 ≤ x ∧ x ≤ 5067
  · exact ⟨x - 3921, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5067 ≤ x ∧ x ≤ 6210
  · exact ⟨x - 3909, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5231 ≤ x ∧ x ≤ 6374
  · exact ⟨x - 5228, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6374 ≤ x ∧ x ≤ 7517
  · exact ⟨x - 5216, 0, 3, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6538 ≤ x ∧ x ≤ 7681
  · exact ⟨x - 6535, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7683 ≤ x ∧ x ≤ 8826
  · exact ⟨x - 6525, 1, 1, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7845 ≤ x ∧ x ≤ 8988
  · exact ⟨x - 7842, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 8994 ≤ x ∧ x ≤ 10137
  · exact ⟨x - 7836, 1, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9148 ≤ x ∧ x ≤ 10291
  · exact ⟨x - 9145, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10301 ≤ x ∧ x ≤ 11444
  · exact ⟨x - 9143, 1, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10447 ≤ x ∧ x ≤ 11590
  · exact ⟨x - 10444, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11598 ≤ x ∧ x ≤ 12741
  · exact ⟨x - 10440, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11754 ≤ x ∧ x ≤ 12897
  · exact ⟨x - 11751, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 12905 ≤ x ∧ x ≤ 13056
  · exact ⟨x - 11747, 0, 4, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega

private theorem close_cov_1319_1321_1327 {x : ℕ} (hmod : x % 12 = 6) (hlo : 1158 ≤ x) (hhi : x ≤ 13248) :
    ∃ c0 c1 c2 c3 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
      x = c0 + c1 * 1319 + c2 * 1321 + c3 * 1327 := by
  by_cases h : 1158 ≤ x ∧ x ≤ 2301
  · exact ⟨x - 0, 0, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 1330 ≤ x ∧ x ≤ 2473
  · exact ⟨x - 1327, 0, 0, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2477 ≤ x ∧ x ≤ 3620
  · exact ⟨x - 1319, 1, 0, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 2651 ≤ x ∧ x ≤ 3794
  · exact ⟨x - 2648, 0, 1, 1, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3798 ≤ x ∧ x ≤ 4941
  · exact ⟨x - 2640, 1, 1, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 3984 ≤ x ∧ x ≤ 5127
  · exact ⟨x - 3981, 0, 0, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5121 ≤ x ∧ x ≤ 6264
  · exact ⟨x - 3963, 0, 3, 0, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 5311 ≤ x ∧ x ≤ 6454
  · exact ⟨x - 5308, 0, 0, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6460 ≤ x ∧ x ≤ 7603
  · exact ⟨x - 5302, 0, 1, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 6638 ≤ x ∧ x ≤ 7781
  · exact ⟨x - 6635, 0, 0, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7779 ≤ x ∧ x ≤ 8922
  · exact ⟨x - 6621, 1, 1, 3, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 7965 ≤ x ∧ x ≤ 9108
  · exact ⟨x - 7962, 0, 0, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9114 ≤ x ∧ x ≤ 10257
  · exact ⟨x - 7956, 0, 1, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 9286 ≤ x ∧ x ≤ 10429
  · exact ⟨x - 9283, 0, 1, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10433 ≤ x ∧ x ≤ 11576
  · exact ⟨x - 9275, 1, 1, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 10601 ≤ x ∧ x ≤ 11744
  · exact ⟨x - 10598, 0, 3, 5, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11750 ≤ x ∧ x ≤ 12893
  · exact ⟨x - 10592, 0, 4, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 11928 ≤ x ∧ x ≤ 13071
  · exact ⟨x - 11925, 0, 3, 6, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  by_cases h : 13071 ≤ x ∧ x ≤ 13248
  · exact ⟨x - 11913, 0, 5, 4, by unfold goodFull; omega, by decide, by decide, by decide, by omega⟩
  omega


private theorem no_hit_e1 {A B q q0 x : ℤ} (hAB : A < B)
    (h1 : x < A * (q0 + 1) - B * q0) (h2 : A * (q0 + 2) - B * (q0 + 1) < x) :
    A * (q + 1) - B * q ≠ x := by
  by_cases h : q ≤ q0
  · nlinarith
  · nlinarith

private theorem no_hit_e2 {A B q qmin q0 x : ℤ} (hAB : A < B)
    (hqmin : qmin ≤ q) (hmono : A < (B - A) * (2 * qmin))
    (h1 : x < A * (q0 ^ 2 + q0 + 1) - B * q0 ^ 2)
    (h2 : A * ((q0 + 1) ^ 2 + (q0 + 1) + 1) - B * (q0 + 1) ^ 2 < x) :
    A * (q ^ 2 + q + 1) - B * q ^ 2 ≠ x := by
  by_cases h : q ≤ q0
  · have hd : (A * (q ^ 2 + q + 1) - B * q ^ 2) - (A * (q0 ^ 2 + q0 + 1) - B * q0 ^ 2) =
        (q0 - q) * ((B - A) * (q + q0) - A) := by ring
    have hpos : 0 ≤ (q0 - q) * ((B - A) * (q + q0) - A) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · have hge : q0 + 1 ≤ q := by linarith
    have hd : (A * ((q0 + 1) ^ 2 + (q0 + 1) + 1) - B * (q0 + 1) ^ 2) - (A * (q ^ 2 + q + 1) - B * q ^ 2) =
        (q - (q0 + 1)) * ((B - A) * (q + q0 + 1) - A) := by ring
    have hpos : 0 ≤ (q - (q0 + 1)) * ((B - A) * (q + q0 + 1) - A) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith


private theorem rare_ne_1277_1279_1283 {q4 e1 e2 e3 e4 : ℕ}
    (hpa : (1277 : ℕ).Prime) (hpb : (1279 : ℕ).Prime) (hpc : (1283 : ℕ).Prime)
    (hq4p : q4.Prime) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq4lo : 2428 ≤ q4)
    (hlt : 1155 * (1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * q4 ^ e4) < 10 ^ 21)
    (hsig_n : σ 1 (1155 * (1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * q4 ^ e4)) =
      2304 * (σ 1 (1277 ^ e1) * σ 1 (1279 ^ e2) * σ 1 (1283 ^ e3) * σ 1 (q4 ^ e4)))
    (hEeq : σ 1 (1155 * (1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * q4 ^ e4)) = 2430) : False := by
  have hsum_le : e1 + e2 + e3 + e4 ≤ 5 := by
    by_contra hge; push Not at hge
    have hpow_ge : 1277 ^ (e1 + e2 + e3 + (e4 - 1)) * 2428 ≤
        1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * q4 ^ e4 := by
      have hq4s : q4 ^ e4 = q4 ^ (e4 - 1) * q4 := by
        cases e4 with | zero => omega | succ k => simp [pow_succ]
      rw [hq4s, pow_add, pow_add, pow_add]
      have h1 : 1277 ^ e1 ≤ 1277 ^ e1 := le_refl _
      have h2 : 1277 ^ e2 ≤ 1279 ^ e2 := Nat.pow_le_pow_left (by omega) e2
      have h3 : 1277 ^ e3 ≤ 1283 ^ e3 := Nat.pow_le_pow_left (by omega) e3
      have h4 : 1277 ^ (e4 - 1) ≤ q4 ^ (e4 - 1) := Nat.pow_le_pow_left (by omega) (e4 - 1)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hq4lo
      calc 1277 ^ e1 * 1277 ^ e2 * 1277 ^ e3 * 1277 ^ (e4 - 1) * 2428
          ≤ 1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * q4 ^ (e4 - 1) * q4 := hm
        _ = 1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * (q4 ^ (e4 - 1) * q4) := by ring
    have h5 : 1277 ^ 5 ≤ 1277 ^ (e1 + e2 + e3 + (e4 - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 10 ^ 21 ≤ 1155 * (1277 ^ 5 * 2428) := by norm_num
    have hle : 1155 * (1277 ^ 5 * 2428) ≤ 1155 * (1277 ^ e1 * 1279 ^ e2 * 1283 ^ e3 * q4 ^ e4) :=
      Nat.mul_le_mul_left 1155 (le_trans (Nat.mul_le_mul_right 2428 h5) hpow_ge)
    omega
  have hcases : (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 2) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 2 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 2 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 4839364362240) (B := 4840609825590) (q := (q4 : ℤ)) (q0 := 3885) (x := 2430)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1277 ^ 1 * 1279 ^ 1 * 1283 ^ 1 * q4 ^ 1)) = 4839364362240 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 4839364362240 * (q4 + 1) - 4840609825590 * q4 = 2430 := by
      rw [hsig, show 2 * (1155 * (1277 ^ 1 * 1279 ^ 1 * 1283 ^ 1 * q4 ^ 1)) = 4840609825590 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 4840609825590 * q4 ≤ 4839364362240 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e2 (A := 4839364362240) (B := 4840609825590) (q := (q4 : ℤ)) (qmin := 2428) (q0 := 3886) (x := 2430)
      (by norm_num) (by exact_mod_cast hq4lo) (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1277 ^ 1 * 1279 ^ 1 * 1283 ^ 1 * q4 ^ 2)) = 4839364362240 * (q4 ^ 2 + q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 4839364362240 * (q4 ^ 2 + q4 + 1) - 4840609825590 * q4 ^ 2 = 2430 := by
      rw [hsig, show 2 * (1155 * (1277 ^ 1 * 1279 ^ 1 * 1283 ^ 1 * q4 ^ 2)) = 4840609825590 * q4 ^ 2 by ring] at hEeq
      exact hEeq
    have hge' : 4840609825590 * q4 ^ 2 ≤ 4839364362240 * (q4 ^ 2 + q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6208908245729280) (B := 6210502406231970) (q := (q4 : ℤ)) (q0 := 3894) (x := 2430)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1277 ^ 1 * 1279 ^ 1 * 1283 ^ 2 * q4 ^ 1)) = 6208908245729280 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 2)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6208908245729280 * (q4 + 1) - 6210502406231970 * q4 = 2430 := by
      rw [hsig, show 2 * (1155 * (1277 ^ 1 * 1279 ^ 1 * 1283 ^ 2 * q4 ^ 1)) = 6210502406231970 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6210502406231970 * q4 ≤ 6208908245729280 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6189550800058368) (B := 6191139966929610) (q := (q4 : ℤ)) (q0 := 3894) (x := 2430)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1277 ^ 1 * 1279 ^ 2 * 1283 ^ 1 * q4 ^ 1)) = 6189550800058368 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6189550800058368 * (q4 + 1) - 6191139966929610 * q4 = 2430 := by
      rw [hsig, show 2 * (1155 * (1277 ^ 1 * 1279 ^ 2 * 1283 ^ 1 * q4 ^ 1)) = 6191139966929610 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6191139966929610 * q4 ≤ 6189550800058368 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6179872077250560) (B := 6181458747278430) (q := (q4 : ℤ)) (q0 := 3894) (x := 2430)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1277 ^ 2 * 1279 ^ 1 * 1283 ^ 1 * q4 ^ 1)) = 6179872077250560 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6179872077250560 * (q4 + 1) - 6181458747278430 * q4 = 2430 := by
      rw [hsig, show 2 * (1155 * (1277 ^ 2 * 1279 ^ 1 * 1283 ^ 1 * q4 ^ 1)) = 6181458747278430 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6181458747278430 * q4 ≤ 6179872077250560 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq

private theorem rare_ne_1297_1301_1303 {q4 e1 e2 e3 e4 : ℕ}
    (hpa : (1297 : ℕ).Prime) (hpb : (1301 : ℕ).Prime) (hpc : (1303 : ℕ).Prime)
    (hq4p : q4.Prime) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq4lo : 2452 ≤ q4)
    (hlt : 1155 * (1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * q4 ^ e4) < 10 ^ 21)
    (hsig_n : σ 1 (1155 * (1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * q4 ^ e4)) =
      2304 * (σ 1 (1297 ^ e1) * σ 1 (1301 ^ e2) * σ 1 (1303 ^ e3) * σ 1 (q4 ^ e4)))
    (hEeq : σ 1 (1155 * (1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * q4 ^ e4)) = 2454) : False := by
  have hsum_le : e1 + e2 + e3 + e4 ≤ 5 := by
    by_contra hge; push Not at hge
    have hpow_ge : 1297 ^ (e1 + e2 + e3 + (e4 - 1)) * 2452 ≤
        1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * q4 ^ e4 := by
      have hq4s : q4 ^ e4 = q4 ^ (e4 - 1) * q4 := by
        cases e4 with | zero => omega | succ k => simp [pow_succ]
      rw [hq4s, pow_add, pow_add, pow_add]
      have h1 : 1297 ^ e1 ≤ 1297 ^ e1 := le_refl _
      have h2 : 1297 ^ e2 ≤ 1301 ^ e2 := Nat.pow_le_pow_left (by omega) e2
      have h3 : 1297 ^ e3 ≤ 1303 ^ e3 := Nat.pow_le_pow_left (by omega) e3
      have h4 : 1297 ^ (e4 - 1) ≤ q4 ^ (e4 - 1) := Nat.pow_le_pow_left (by omega) (e4 - 1)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hq4lo
      calc 1297 ^ e1 * 1297 ^ e2 * 1297 ^ e3 * 1297 ^ (e4 - 1) * 2452
          ≤ 1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * q4 ^ (e4 - 1) * q4 := hm
        _ = 1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * (q4 ^ (e4 - 1) * q4) := by ring
    have h5 : 1297 ^ 5 ≤ 1297 ^ (e1 + e2 + e3 + (e4 - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 10 ^ 21 ≤ 1155 * (1297 ^ 5 * 2452) := by norm_num
    have hle : 1155 * (1297 ^ 5 * 2452) ≤ 1155 * (1297 ^ e1 * 1301 ^ e2 * 1303 ^ e3 * q4 ^ e4) :=
      Nat.mul_le_mul_left 1155 (le_trans (Nat.mul_le_mul_right 2452 h5) hpow_ge)
    omega
  have hcases : (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 2) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 2 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 2 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 5077451022336) (B := 5078946852210) (q := (q4 : ℤ)) (q0 := 3394) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 1 * 1303 ^ 1 * q4 ^ 1)) = 5077451022336 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5077451022336 * (q4 + 1) - 5078946852210 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 1 * 1303 ^ 1 * q4 ^ 1)) = 5078946852210 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 5078946852210 * q4 ≤ 5077451022336 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e2 (A := 5077451022336) (B := 5078946852210) (q := (q4 : ℤ)) (qmin := 2452) (q0 := 3395) (x := 2454)
      (by norm_num) (by exact_mod_cast hq4lo) (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 1 * 1303 ^ 1 * q4 ^ 2)) = 5077451022336 * (q4 ^ 2 + q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5077451022336 * (q4 ^ 2 + q4 + 1) - 5078946852210 * q4 ^ 2 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 1 * 1303 ^ 1 * q4 ^ 2)) = 5078946852210 * q4 ^ 2 by ring] at hEeq
      exact hEeq
    have hge' : 5078946852210 * q4 ^ 2 ≤ 5077451022336 * (q4 ^ 2 + q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6615922575854592) (B := 6617867748429630) (q := (q4 : ℤ)) (q0 := 3401) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 1 * 1303 ^ 2 * q4 ^ 1)) = 6615922575854592 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 2)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6615922575854592 * (q4 + 1) - 6617867748429630 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 1 * 1303 ^ 2 * q4 ^ 1)) = 6617867748429630 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6617867748429630 * q4 ≤ 6615922575854592 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6605767679791104) (B := 6607709854725210) (q := (q4 : ℤ)) (q0 := 3401) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 2 * 1303 ^ 1 * q4 ^ 1)) = 6605767679791104 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6605767679791104 * (q4 + 1) - 6607709854725210 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 2 * 1303 ^ 1 * q4 ^ 1)) = 6607709854725210 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6607709854725210 * q4 ≤ 6605767679791104 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6585457887719424) (B := 6587394067316370) (q := (q4 : ℤ)) (q0 := 3401) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 2 * 1301 ^ 1 * 1303 ^ 1 * q4 ^ 1)) = 6585457887719424 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6585457887719424 * (q4 + 1) - 6587394067316370 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 2 * 1301 ^ 1 * 1303 ^ 1 * q4 ^ 1)) = 6587394067316370 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6587394067316370 * q4 ≤ 6585457887719424 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq

private theorem rare_ne_1297_1301_1307 {q4 e1 e2 e3 e4 : ℕ}
    (hpa : (1297 : ℕ).Prime) (hpb : (1301 : ℕ).Prime) (hpc : (1307 : ℕ).Prime)
    (hq4p : q4.Prime) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq4lo : 2452 ≤ q4)
    (hlt : 1155 * (1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * q4 ^ e4) < 10 ^ 21)
    (hsig_n : σ 1 (1155 * (1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * q4 ^ e4)) =
      2304 * (σ 1 (1297 ^ e1) * σ 1 (1301 ^ e2) * σ 1 (1307 ^ e3) * σ 1 (q4 ^ e4)))
    (hEeq : σ 1 (1155 * (1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * q4 ^ e4)) = 2454) : False := by
  have hsum_le : e1 + e2 + e3 + e4 ≤ 5 := by
    by_contra hge; push Not at hge
    have hpow_ge : 1297 ^ (e1 + e2 + e3 + (e4 - 1)) * 2452 ≤
        1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * q4 ^ e4 := by
      have hq4s : q4 ^ e4 = q4 ^ (e4 - 1) * q4 := by
        cases e4 with | zero => omega | succ k => simp [pow_succ]
      rw [hq4s, pow_add, pow_add, pow_add]
      have h1 : 1297 ^ e1 ≤ 1297 ^ e1 := le_refl _
      have h2 : 1297 ^ e2 ≤ 1301 ^ e2 := Nat.pow_le_pow_left (by omega) e2
      have h3 : 1297 ^ e3 ≤ 1307 ^ e3 := Nat.pow_le_pow_left (by omega) e3
      have h4 : 1297 ^ (e4 - 1) ≤ q4 ^ (e4 - 1) := Nat.pow_le_pow_left (by omega) (e4 - 1)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hq4lo
      calc 1297 ^ e1 * 1297 ^ e2 * 1297 ^ e3 * 1297 ^ (e4 - 1) * 2452
          ≤ 1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * q4 ^ (e4 - 1) * q4 := hm
        _ = 1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * (q4 ^ (e4 - 1) * q4) := by ring
    have h5 : 1297 ^ 5 ≤ 1297 ^ (e1 + e2 + e3 + (e4 - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 10 ^ 21 ≤ 1155 * (1297 ^ 5 * 2452) := by norm_num
    have hle : 1155 * (1297 ^ 5 * 2452) ≤ 1155 * (1297 ^ e1 * 1301 ^ e2 * 1307 ^ e3 * q4 ^ e4) :=
      Nat.mul_le_mul_left 1155 (le_trans (Nat.mul_le_mul_right 2452 h5) hpow_ge)
    omega
  have hcases : (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 2) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 2 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 2 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 5093026025472) (B := 5094538400490) (q := (q4 : ℤ)) (q0 := 3367) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 5093026025472 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5093026025472 * (q4 + 1) - 5094538400490 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 5094538400490 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 5094538400490 * q4 ≤ 5093026025472 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e2 (A := 5093026025472) (B := 5094538400490) (q := (q4 : ℤ)) (qmin := 2452) (q0 := 3368) (x := 2454)
      (by norm_num) (by exact_mod_cast hq4lo) (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 1 * 1307 ^ 1 * q4 ^ 2)) = 5093026025472 * (q4 ^ 2 + q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5093026025472 * (q4 ^ 2 + q4 + 1) - 5094538400490 * q4 ^ 2 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 1 * 1307 ^ 1 * q4 ^ 2)) = 5094538400490 * q4 ^ 2 by ring] at hEeq
      exact hEeq
    have hge' : 5094538400490 * q4 ^ 2 ≤ 5093026025472 * (q4 ^ 2 + q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6656588909042688) (B := 6658561689440430) (q := (q4 : ℤ)) (q0 := 3374) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 1 * 1307 ^ 2 * q4 ^ 1)) = 6656588909042688 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 2)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6656588909042688 * (q4 + 1) - 6658561689440430 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 1 * 1307 ^ 2 * q4 ^ 1)) = 6658561689440430 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6658561689440430 * q4 ≤ 6656588909042688 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6626030770833408) (B := 6627994459037490) (q := (q4 : ℤ)) (q0 := 3374) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1301 ^ 2 * 1307 ^ 1 * q4 ^ 1)) = 6626030770833408 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6626030770833408 * (q4 + 1) - 6627994459037490 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1301 ^ 2 * 1307 ^ 1 * q4 ^ 1)) = 6627994459037490 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6627994459037490 * q4 ≤ 6626030770833408 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6605658678786048) (B := 6607616305435530) (q := (q4 : ℤ)) (q0 := 3374) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 2 * 1301 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 6605658678786048 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6605658678786048 * (q4 + 1) - 6607616305435530 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 2 * 1301 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 6607616305435530 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6607616305435530 * q4 ≤ 6605658678786048 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq

private theorem rare_ne_1297_1303_1307 {q4 e1 e2 e3 e4 : ℕ}
    (hpa : (1297 : ℕ).Prime) (hpb : (1303 : ℕ).Prime) (hpc : (1307 : ℕ).Prime)
    (hq4p : q4.Prime) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq4lo : 2452 ≤ q4)
    (hlt : 1155 * (1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4) < 10 ^ 21)
    (hsig_n : σ 1 (1155 * (1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4)) =
      2304 * (σ 1 (1297 ^ e1) * σ 1 (1303 ^ e2) * σ 1 (1307 ^ e3) * σ 1 (q4 ^ e4)))
    (hEeq : σ 1 (1155 * (1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4)) = 2454) : False := by
  have hsum_le : e1 + e2 + e3 + e4 ≤ 5 := by
    by_contra hge; push Not at hge
    have hpow_ge : 1297 ^ (e1 + e2 + e3 + (e4 - 1)) * 2452 ≤
        1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4 := by
      have hq4s : q4 ^ e4 = q4 ^ (e4 - 1) * q4 := by
        cases e4 with | zero => omega | succ k => simp [pow_succ]
      rw [hq4s, pow_add, pow_add, pow_add]
      have h1 : 1297 ^ e1 ≤ 1297 ^ e1 := le_refl _
      have h2 : 1297 ^ e2 ≤ 1303 ^ e2 := Nat.pow_le_pow_left (by omega) e2
      have h3 : 1297 ^ e3 ≤ 1307 ^ e3 := Nat.pow_le_pow_left (by omega) e3
      have h4 : 1297 ^ (e4 - 1) ≤ q4 ^ (e4 - 1) := Nat.pow_le_pow_left (by omega) (e4 - 1)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hq4lo
      calc 1297 ^ e1 * 1297 ^ e2 * 1297 ^ e3 * 1297 ^ (e4 - 1) * 2452
          ≤ 1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ (e4 - 1) * q4 := hm
        _ = 1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * (q4 ^ (e4 - 1) * q4) := by ring
    have h5 : 1297 ^ 5 ≤ 1297 ^ (e1 + e2 + e3 + (e4 - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 10 ^ 21 ≤ 1155 * (1297 ^ 5 * 2452) := by norm_num
    have hle : 1155 * (1297 ^ 5 * 2452) ≤ 1155 * (1297 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4) :=
      Nat.mul_le_mul_left 1155 (le_trans (Nat.mul_le_mul_right 2452 h5) hpow_ge)
    omega
  have hcases : (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 2) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 2 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 2 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 5100849414144) (B := 5102370127470) (q := (q4 : ℤ)) (q0 := 3354) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 5100849414144 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5100849414144 * (q4 + 1) - 5102370127470 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 5102370127470 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 5102370127470 * q4 ≤ 5100849414144 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e2 (A := 5100849414144) (B := 5102370127470) (q := (q4 : ℤ)) (qmin := 2452) (q0 := 3355) (x := 2454)
      (by norm_num) (by exact_mod_cast hq4lo) (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 2)) = 5100849414144 * (q4 ^ 2 + q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5100849414144 * (q4 ^ 2 + q4 + 1) - 5102370127470 * q4 ^ 2 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 2)) = 5102370127470 * q4 ^ 2 by ring] at hEeq
      exact hEeq
    have hge' : 5102370127470 * q4 ^ 2 ≤ 5100849414144 * (q4 ^ 2 + q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6666814084018176) (B := 6668797756603290) (q := (q4 : ℤ)) (q0 := 3360) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1303 ^ 1 * 1307 ^ 2 * q4 ^ 1)) = 6666814084018176 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 2)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6666814084018176 * (q4 + 1) - 6668797756603290 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1303 ^ 1 * 1307 ^ 2 * q4 ^ 1)) = 6668797756603290 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6668797756603290 * q4 ≤ 6666814084018176 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6646410698323968) (B := 6648388276093410) (q := (q4 : ℤ)) (q0 := 3360) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 1 * 1303 ^ 2 * 1307 ^ 1 * q4 ^ 1)) = 6646410698323968 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6646410698323968 * (q4 + 1) - 6648388276093410 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 1 * 1303 ^ 2 * 1307 ^ 1 * q4 ^ 1)) = 6648388276093410 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6648388276093410 * q4 ≤ 6646410698323968 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6615805619920896) (B := 6617774055328590) (q := (q4 : ℤ)) (q0 := 3360) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1297 ^ 2 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 6615805619920896 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6615805619920896 * (q4 + 1) - 6617774055328590 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1297 ^ 2 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 6617774055328590 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6617774055328590 * q4 ≤ 6615805619920896 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq

private theorem rare_ne_1301_1303_1307 {q4 e1 e2 e3 e4 : ℕ}
    (hpa : (1301 : ℕ).Prime) (hpb : (1303 : ℕ).Prime) (hpc : (1307 : ℕ).Prime)
    (hq4p : q4.Prime) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq4lo : 2452 ≤ q4)
    (hlt : 1155 * (1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4) < 10 ^ 21)
    (hsig_n : σ 1 (1155 * (1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4)) =
      2304 * (σ 1 (1301 ^ e1) * σ 1 (1303 ^ e2) * σ 1 (1307 ^ e3) * σ 1 (q4 ^ e4)))
    (hEeq : σ 1 (1155 * (1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4)) = 2454) : False := by
  have hsum_le : e1 + e2 + e3 + e4 ≤ 5 := by
    by_contra hge; push Not at hge
    have hpow_ge : 1301 ^ (e1 + e2 + e3 + (e4 - 1)) * 2452 ≤
        1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4 := by
      have hq4s : q4 ^ e4 = q4 ^ (e4 - 1) * q4 := by
        cases e4 with | zero => omega | succ k => simp [pow_succ]
      rw [hq4s, pow_add, pow_add, pow_add]
      have h1 : 1301 ^ e1 ≤ 1301 ^ e1 := le_refl _
      have h2 : 1301 ^ e2 ≤ 1303 ^ e2 := Nat.pow_le_pow_left (by omega) e2
      have h3 : 1301 ^ e3 ≤ 1307 ^ e3 := Nat.pow_le_pow_left (by omega) e3
      have h4 : 1301 ^ (e4 - 1) ≤ q4 ^ (e4 - 1) := Nat.pow_le_pow_left (by omega) (e4 - 1)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hq4lo
      calc 1301 ^ e1 * 1301 ^ e2 * 1301 ^ e3 * 1301 ^ (e4 - 1) * 2452
          ≤ 1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ (e4 - 1) * q4 := hm
        _ = 1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * (q4 ^ (e4 - 1) * q4) := by ring
    have h5 : 1301 ^ 5 ≤ 1301 ^ (e1 + e2 + e3 + (e4 - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 10 ^ 21 ≤ 1155 * (1301 ^ 5 * 2452) := by norm_num
    have hle : 1155 * (1301 ^ 5 * 2452) ≤ 1155 * (1301 ^ e1 * 1303 ^ e2 * 1307 ^ e3 * q4 ^ e4) :=
      Nat.mul_le_mul_left 1155 (le_trans (Nat.mul_le_mul_right 2452 h5) hpow_ge)
    omega
  have hcases : (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 2) ∨
      (e1 = 1 ∧ e2 = 1 ∧ e3 = 2 ∧ e4 = 1) ∨
      (e1 = 1 ∧ e2 = 2 ∧ e3 = 1 ∧ e4 = 1) ∨
      (e1 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 5116568518656) (B := 5118106041510) (q := (q4 : ℤ)) (q0 := 3327) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1301 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 5116568518656 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5116568518656 * (q4 + 1) - 5118106041510 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1301 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 5118106041510 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 5118106041510 * q4 ≤ 5116568518656 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e2 (A := 5116568518656) (B := 5118106041510) (q := (q4 : ℤ)) (qmin := 2452) (q0 := 3328) (x := 2454)
      (by norm_num) (by exact_mod_cast hq4lo) (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1301 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 2)) = 5116568518656 * (q4 ^ 2 + q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 5116568518656 * (q4 ^ 2 + q4 + 1) - 5118106041510 * q4 ^ 2 = 2454 := by
      rw [hsig, show 2 * (1155 * (1301 ^ 1 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 2)) = 5118106041510 * q4 ^ 2 by ring] at hEeq
      exact hEeq
    have hge' : 5118106041510 * q4 ^ 2 ≤ 5116568518656 * (q4 ^ 2 + q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6687358965633024) (B := 6689364596253570) (q := (q4 : ℤ)) (q0 := 3334) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1301 ^ 1 * 1303 ^ 1 * 1307 ^ 2 * q4 ^ 1)) = 6687358965633024 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 2)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6687358965633024 * (q4 + 1) - 6689364596253570 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1301 ^ 1 * 1303 ^ 1 * 1307 ^ 2 * q4 ^ 1)) = 6689364596253570 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6689364596253570 * q4 ≤ 6687358965633024 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6666892703557632) (B := 6668892172087530) (q := (q4 : ℤ)) (q0 := 3334) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1301 ^ 1 * 1303 ^ 2 * 1307 ^ 1 * q4 ^ 1)) = 6666892703557632 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6666892703557632 * (q4 + 1) - 6668892172087530 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1301 ^ 1 * 1303 ^ 2 * 1307 ^ 1 * q4 ^ 1)) = 6668892172087530 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6668892172087530 * q4 ≤ 6666892703557632 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq
  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have h := no_hit_e1 (A := 6656659572547584) (B := 6658655960004510) (q := (q4 : ℤ)) (q0 := 3334) (x := 2454)
      (by norm_num) (by norm_num) (by norm_num)
    have hsig : σ 1 (1155 * (1301 ^ 2 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 6656659572547584 * (q4 + 1) := by
      rw [hsig_n,
        ArithmeticFunction.sigma_one_apply_prime_pow hq4p (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpa (i := 2),
        ArithmeticFunction.sigma_one_apply_prime_pow hpb (i := 1),
        ArithmeticFunction.sigma_one_apply_prime_pow hpc (i := 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hnat : 6656659572547584 * (q4 + 1) - 6658655960004510 * q4 = 2454 := by
      rw [hsig, show 2 * (1155 * (1301 ^ 2 * 1303 ^ 1 * 1307 ^ 1 * q4 ^ 1)) = 6658655960004510 * q4 by ring] at hEeq
      exact hEeq
    have hge' : 6658655960004510 * q4 ≤ 6656659572547584 * (q4 + 1) := by
      by_contra hlt'; push Not at hlt'
      rw [Nat.sub_eq_zero_of_le hlt'.le] at hnat; norm_num at hnat
    have hq := congrArg (fun z : ℕ => (z : ℤ)) hnat
    rw [Nat.cast_sub hge'] at hq; push_cast at hq
    exact h hq

private theorem sigma_pp_ge_prime {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ((p : ℚ) + 1) / (p : ℚ) ≤ (σ 1 (p ^ e) : ℚ) / (p ^ e : ℚ) := by
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := pow_pos hp_pos e
  rw [div_le_div_iff₀ hp_pos hpe_pos]
  have hsum : σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp (i := e)
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]; rcases hi with rfl | rfl <;> omega
  have hge_s : 1 + p ≤ σ 1 (p ^ e) := by
    rw [hsum]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p ^ i) hsub (fun _ _ _ => Nat.zero_le _)
    have h2 : ∑ i ∈ ({0, 1} : Finset ℕ), p ^ i = 1 + p := by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]; simp
    omega
  have hge_sq : ((p : ℚ) + 1) * (p : ℚ) ^ (e - 1) ≤ (σ 1 (p ^ e) : ℚ) := by
    have hq_sub : ((p + 1 : ℕ) : ℚ) ≤ (σ 1 (p ^ e) : ℚ) := by exact_mod_cast (show p + 1 ≤ σ 1 (p ^ e) by omega)
    have h2 : σ 1 (p ^ e) ≥ p ^ e + p ^ (e - 1) := by
      rw [hsum]
      have hsub' : ({e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_range]; rcases hi with rfl | rfl <;> omega
      have hne : e - 1 ≠ e := by omega
      have h1' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p ^ i) hsub' (fun _ _ _ => Nat.zero_le _)
      have h2' : ∑ i ∈ ({e - 1, e} : Finset ℕ), p ^ i = p ^ (e - 1) + p ^ e := by
        rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
      omega
    have h2q : (p : ℚ) ^ e + (p : ℚ) ^ (e - 1) ≤ (σ 1 (p ^ e) : ℚ) := by exact_mod_cast h2
    have hpe_sp : (p : ℚ) ^ e = (p : ℚ) * (p : ℚ) ^ (e - 1) := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    linarith
  have hpe_sp : (p : ℚ) ^ e = (p : ℚ) * (p : ℚ) ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  nlinarith

private theorem sigma_4_ge {q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) :
    (((q1 : ℚ) + 1) / q1) * (((q2 : ℚ) + 1) / q2) * (((q3 : ℚ) + 1) / q3) * (((q4 : ℚ) + 1) / q4) ≤
      (σ 1 (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) : ℚ) / ((q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 : ℕ) : ℚ) := by
  have hc12 : Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
    ((Nat.coprime_primes hp1 hp2).mpr h12.ne).pow _ _
  have hc123 : Nat.Coprime (q1 ^ e1 * q2 ^ e2) (q3 ^ e3) :=
    Nat.Coprime.mul_left (((Nat.coprime_primes hp1 hp3).mpr (by omega)).pow _ _)
      (((Nat.coprime_primes hp2 hp3).mpr h23.ne).pow _ _)
  have hc1234 : Nat.Coprime (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) (q4 ^ e4) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (((Nat.coprime_primes hp1 hp4).mpr (by omega)).pow _ _)
      (((Nat.coprime_primes hp2 hp4).mpr (by omega)).pow _ _))
      (((Nat.coprime_primes hp3 hp4).mpr h34.ne).pow _ _)
  have hmul : (σ 1 (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) : ℚ) /
      ((q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 : ℕ) : ℚ) =
      ((σ 1 (q1 ^ e1) : ℚ) / (q1 ^ e1 : ℚ)) * ((σ 1 (q2 ^ e2) : ℚ) / (q2 ^ e2 : ℚ)) *
      ((σ 1 (q3 ^ e3) : ℚ) / (q3 ^ e3 : ℚ)) * ((σ 1 (q4 ^ e4) : ℚ) / (q4 ^ e4 : ℚ)) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1234,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc123,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc12]
    push_cast; ring
  rw [hmul]
  have h1 := sigma_pp_ge_prime hp1 he1
  have h2 := sigma_pp_ge_prime hp2 he2
  have h3 := sigma_pp_ge_prime hp3 he3
  have h4 := sigma_pp_ge_prime hp4 he4
  have h12' := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h123' := mul_le_mul h12' h3 (by positivity) (by positivity)
  exact mul_le_mul h123' h4 (by positivity) (by positivity)

private theorem close_dispatch_l4 {q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq1lo : 1237 ≤ q1) (hq1hi : q1 ≤ 1319)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (hac : q3 < q1 + 12)
    (hodd4 : Odd q4)
    (hlt : 1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < 10 ^ 21)
    (hM_pos : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
    (hsig_n : σ 1 (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) =
      2304 * σ 1 (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))
    (hE_mod : (σ 1 (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) % 12 = 6)
    (hE_gt : 1158 ≤ σ 1 (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)))
    (hE_low : σ 1 (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) -
      2 * (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ≤ 4 * q2 + 6 * q3 + 2) :
    ∃ c0 c1 c2 c3 c4 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧ goodProp c4 ∧
      σ 1 (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) -
        2 * (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) =
      c0 + c1 * q1 + c2 * q2 + c3 * q3 + c4 * q4 := by
  set M := q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
  set n := 1155 * M
  set E := σ 1 n - 2 * n
  have hsig_mul : σ 1 n = 2304 * (σ 1 (q1 ^ e1) * σ 1 (q2 ^ e2) * σ 1 (q3 ^ e3) * σ 1 (q4 ^ e4)) := by
    have hc12 : Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
      ((Nat.coprime_primes hq1p hq2p).mpr h12.ne).pow _ _
    have hc123 : Nat.Coprime (q1 ^ e1 * q2 ^ e2) (q3 ^ e3) :=
      Nat.Coprime.mul_left (((Nat.coprime_primes hq1p hq3p).mpr (by omega)).pow _ _)
        (((Nat.coprime_primes hq2p hq3p).mpr h23.ne).pow _ _)
    have hc1234 : Nat.Coprime (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) (q4 ^ e4) :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (((Nat.coprime_primes hq1p hq4p).mpr (by omega)).pow _ _)
        (((Nat.coprime_primes hq2p hq4p).mpr (by omega)).pow _ _))
        (((Nat.coprime_primes hq3p hq4p).mpr h34.ne).pow _ _)
    rw [hsig_n]; dsimp only [M]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1234,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc123,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc12]
  if htr0 : q1 = 1277 ∧ q2 = 1279 ∧ q3 = 1283 then
    rcases htr0 with ⟨rfl, rfl, rfl⟩
    by_cases hxm : E = 2430
    · by_cases hq4_sm : q4 ≤ 2427
      ·
        have hq4_lb_sp : 1283 + 2 ≤ q4 := by obtain ⟨k4, hk4⟩ := hodd4; omega
        exact ⟨2430 - q4, 0, 0, 0, 1, by unfold goodFull; omega, by decide,
          by decide, by decide, by decide, by omega⟩
      · exfalso
        exact rare_ne_1277_1279_1283 hq1p hq2p hq3p hq4p he1 he2 he3 he4 (by omega) hlt hsig_mul hxm
    · obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
        close_cov_1277_1279_1283 hE_mod hE_gt hE_low hxm
      exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr1 : q1 = 1279 ∧ q2 = 1283 ∧ q3 = 1289 then
    rcases htr1 with ⟨rfl, rfl, rfl⟩
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
      close_cov_1279_1283_1289 hE_mod hE_gt hE_low
    exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr2 : q1 = 1283 ∧ q2 = 1289 ∧ q3 = 1291 then
    rcases htr2 with ⟨rfl, rfl, rfl⟩
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
      close_cov_1283_1289_1291 hE_mod hE_gt hE_low
    exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr3 : q1 = 1289 ∧ q2 = 1291 ∧ q3 = 1297 then
    rcases htr3 with ⟨rfl, rfl, rfl⟩
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
      close_cov_1289_1291_1297 hE_mod hE_gt hE_low
    exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr4 : q1 = 1291 ∧ q2 = 1297 ∧ q3 = 1301 then
    rcases htr4 with ⟨rfl, rfl, rfl⟩
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
      close_cov_1291_1297_1301 hE_mod hE_gt hE_low
    exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr5 : q1 = 1297 ∧ q2 = 1301 ∧ q3 = 1303 then
    rcases htr5 with ⟨rfl, rfl, rfl⟩
    by_cases hxm : E = 2454
    · by_cases hq4_sm : q4 ≤ 2451
      ·
        by_cases hq4_lo : 1308 ≤ q4
        · exact ⟨2454 - q4, 0, 0, 0, 1, by unfold goodFull; omega, by decide,
            by decide, by decide, by decide, by omega⟩
        · have hq4_eq : q4 = 1307 := by
            have hq4_gt : 1303 < q4 := h34
            have hq4_lt8 : q4 < 1308 := by omega
            have hodd' : q4 % 2 = 1 := by obtain ⟨k4, hk4⟩ := hodd4; omega
            have hne1305 : q4 ≠ 1305 := fun h5 => by
              subst h5
              have h3d : (3 : ℕ) ∣ 1305 := by norm_num
              rcases hq4p.eq_one_or_self_of_dvd 3 h3d with e | e <;> norm_num at e
            omega
          subst hq4_eq
          exfalso
          have hsig_ge : (1298 / 1297 : ℚ) * (1302 / 1301) * (1304 / 1303) * (1308 / 1307) ≤ (σ 1 M : ℚ) / (M : ℚ) := by
            have h := sigma_4_ge hq1p hq2p hq3p hq4p he1 he2 he3 he4 h12 h23 h34
            have hlhs : (((1297 : ℕ) : ℚ) + 1) / ((1297 : ℕ) : ℚ) * ((((1301 : ℕ) : ℚ) + 1) / ((1301 : ℕ) : ℚ)) *
                ((((1303 : ℕ) : ℚ) + 1) / ((1303 : ℕ) : ℚ)) * ((((1307 : ℕ) : ℚ) + 1) / ((1307 : ℕ) : ℚ)) =
                (1298 / 1297 : ℚ) * (1302 / 1301) * (1304 / 1303) * (1308 / 1307) := by norm_num
            rw [hlhs] at h; exact h
          have hM_lb : (1297 * 1301 * 1303 * 1307 : ℕ) ≤ M := by
            have h1 : 1297 ≤ 1297 ^ e1 := Nat.le_self_pow he1.ne' 1297
            have h2 : 1301 ≤ 1301 ^ e2 := Nat.le_self_pow he2.ne' 1301
            have h3 : 1303 ≤ 1303 ^ e3 := Nat.le_self_pow he3.ne' 1303
            have h4 : 1307 ≤ 1307 ^ e4 := Nat.le_self_pow he4.ne' 1307
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
          have hE_q : (2454 : ℚ) = (2304 * (σ 1 M : ℚ) - 2310 * (M : ℚ)) := by
            have hnat : 2304 * σ 1 M - 2310 * M = 2454 := by
              have := hxm; dsimp only [E, n] at this; rw [hsig_n] at this; omega
            have hge' : 2310 * M ≤ 2304 * σ 1 M := by omega
            have hq := congrArg (fun z : ℕ => (z : ℚ)) hnat
            rw [Nat.cast_sub hge'] at hq; push_cast at hq; linarith
          have hMposQ : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
          have hmul := mul_le_mul_of_nonneg_right hsig_ge hMposQ.le
          rw [div_mul_cancel₀ _ hMposQ.ne'] at hmul
          have hdiff : (1 / 1000000000 : ℚ) ≤
              2304 * ((1298 / 1297 : ℚ) * (1302 / 1301) * (1304 / 1303) * (1308 / 1307)) - 2310 := by norm_num
          have hmul1 : (1 / 1000000000 : ℚ) * (M : ℚ) ≤
              (2304 * ((1298 / 1297 : ℚ) * (1302 / 1301) * (1304 / 1303) * (1308 / 1307)) - 2310) * (M : ℚ) :=
            mul_le_mul_of_nonneg_right hdiff hMposQ.le
          have hMQ : (1297 * 1301 * 1303 * 1307 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_lb
          linarith
      · exfalso
        exact rare_ne_1297_1301_1303 hq1p hq2p hq3p hq4p he1 he2 he3 he4 (by omega) hlt hsig_mul hxm
    · obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
        close_cov_1297_1301_1303 hE_mod hE_gt hE_low hxm
      exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr6 : q1 = 1297 ∧ q2 = 1301 ∧ q3 = 1307 then
    rcases htr6 with ⟨rfl, rfl, rfl⟩
    by_cases hxm : E = 2454
    · by_cases hq4_sm : q4 ≤ 2451
      ·
        have hq4_lb_sp : 1307 + 2 ≤ q4 := by obtain ⟨k4, hk4⟩ := hodd4; omega
        exact ⟨2454 - q4, 0, 0, 0, 1, by unfold goodFull; omega, by decide,
          by decide, by decide, by decide, by omega⟩
      · exfalso
        exact rare_ne_1297_1301_1307 hq1p hq2p hq3p hq4p he1 he2 he3 he4 (by omega) hlt hsig_mul hxm
    · obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
        close_cov_1297_1301_1307 hE_mod hE_gt hE_low hxm
      exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr7 : q1 = 1297 ∧ q2 = 1303 ∧ q3 = 1307 then
    rcases htr7 with ⟨rfl, rfl, rfl⟩
    by_cases hxm : E = 2454
    · by_cases hq4_sm : q4 ≤ 2451
      ·
        have hq4_lb_sp : 1307 + 2 ≤ q4 := by obtain ⟨k4, hk4⟩ := hodd4; omega
        exact ⟨2454 - q4, 0, 0, 0, 1, by unfold goodFull; omega, by decide,
          by decide, by decide, by decide, by omega⟩
      · exfalso
        exact rare_ne_1297_1303_1307 hq1p hq2p hq3p hq4p he1 he2 he3 he4 (by omega) hlt hsig_mul hxm
    · obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
        close_cov_1297_1303_1307 hE_mod hE_gt hE_low hxm
      exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr8 : q1 = 1301 ∧ q2 = 1303 ∧ q3 = 1307 then
    rcases htr8 with ⟨rfl, rfl, rfl⟩
    by_cases hxm : E = 2454
    · by_cases hq4_sm : q4 ≤ 2451
      ·
        have hq4_lb_sp : 1307 + 2 ≤ q4 := by obtain ⟨k4, hk4⟩ := hodd4; omega
        exact ⟨2454 - q4, 0, 0, 0, 1, by unfold goodFull; omega, by decide,
          by decide, by decide, by decide, by omega⟩
      · exfalso
        exact rare_ne_1301_1303_1307 hq1p hq2p hq3p hq4p he1 he2 he3 he4 (by omega) hlt hsig_mul hxm
    · obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
        close_cov_1301_1303_1307 hE_mod hE_gt hE_low hxm
      exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  if htr9 : q1 = 1319 ∧ q2 = 1321 ∧ q3 = 1327 then
    rcases htr9 with ⟨rfl, rfl, rfl⟩
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
      close_cov_1319_1321_1327 hE_mod hE_gt hE_low
    exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, by decide, by omega⟩
  else
  exfalso
  have hmem := close_triple_mem hq1lo hq1hi h12 h23 hac hq1p hq2p hq3p
  simp only [closeTriples, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact htr0 h0
  · exact htr1 h1
  · exact htr2 h2
  · exact htr3 h3
  · exact htr4 h4
  · exact htr5 h5
  · exact htr6 h6
  · exact htr7 h7
  · exact htr8 h8
  · exact htr9 h9

private theorem sigma_pp_lt_prime {p e : ℕ} (hp : p.Prime) :
    (σ 1 (p ^ e) : ℚ) / (p ^ e : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    linarith
  have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  rw [div_lt_div_iff₀ hpe_pos hp1_pos]
  have hsum : σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
    simpa using (ArithmeticFunction.sigma_one_apply_prime_pow hp (i := e))
  have hgeom : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 :=
    geom_sum_mul (p : ℚ) (e + 1)
  rw [hsum]; push_cast
  have hpow : (p : ℚ) ^ (e + 1) = (p : ℚ) * (p : ℚ) ^ e := by rw [pow_succ']
  linarith

private theorem q_ratio_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem sigma_4_lt {q1 q2 q3 q4 e1 e2 e3 e4 a1 a2 a3 a4 : ℕ}
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (ha1 : 2 ≤ a1) (ha2 : 2 ≤ a2) (ha3 : 2 ≤ a3) (ha4 : 2 ≤ a4)
    (hge1 : a1 ≤ q1) (hge2 : a2 ≤ q2) (hge3 : a3 ≤ q3) (hge4 : a4 ≤ q4) :
    (σ 1 (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) : ℚ) / ((q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 : ℕ) : ℚ) <
      ((a1 : ℚ) / (a1 - 1)) * ((a2 : ℚ) / (a2 - 1)) * ((a3 : ℚ) / (a3 - 1)) * ((a4 : ℚ) / (a4 - 1)) := by
  have hc12 : Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
    ((Nat.coprime_primes hp1 hp2).mpr h12.ne).pow _ _
  have hc123 : Nat.Coprime (q1 ^ e1 * q2 ^ e2) (q3 ^ e3) :=
    Nat.Coprime.mul_left (((Nat.coprime_primes hp1 hp3).mpr (by omega)).pow _ _)
      (((Nat.coprime_primes hp2 hp3).mpr h23.ne).pow _ _)
  have hc1234 : Nat.Coprime (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) (q4 ^ e4) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (((Nat.coprime_primes hp1 hp4).mpr (by omega)).pow _ _)
      (((Nat.coprime_primes hp2 hp4).mpr (by omega)).pow _ _))
      (((Nat.coprime_primes hp3 hp4).mpr h34.ne).pow _ _)
  have hmul : (σ 1 (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) : ℚ) /
      ((q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 : ℕ) : ℚ) =
      ((σ 1 (q1 ^ e1) : ℚ) / (q1 ^ e1 : ℚ)) * ((σ 1 (q2 ^ e2) : ℚ) / (q2 ^ e2 : ℚ)) *
      ((σ 1 (q3 ^ e3) : ℚ) / (q3 ^ e3 : ℚ)) * ((σ 1 (q4 ^ e4) : ℚ) / (q4 ^ e4 : ℚ)) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1234,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc123,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc12]
    push_cast; ring
  rw [hmul]
  have h1 := lt_of_lt_of_le (sigma_pp_lt_prime hp1 (e := e1)) (q_ratio_mono ha1 hge1)
  have h2 := lt_of_lt_of_le (sigma_pp_lt_prime hp2 (e := e2)) (q_ratio_mono ha2 hge2)
  have h3 := lt_of_lt_of_le (sigma_pp_lt_prime hp3 (e := e3)) (q_ratio_mono ha3 hge3)
  have h4 := lt_of_lt_of_le (sigma_pp_lt_prime hp4 (e := e4)) (q_ratio_mono ha4 hge4)
  have hp1q : (0 : ℚ) < (a1 : ℚ) / (a1 - 1) := by
    have : (2 : ℚ) ≤ a1 := by exact_mod_cast ha1
    exact div_pos (by linarith) (by linarith)
  have hp2q : (0 : ℚ) < (a2 : ℚ) / (a2 - 1) := by
    have : (2 : ℚ) ≤ a2 := by exact_mod_cast ha2
    exact div_pos (by linarith) (by linarith)
  have hp3q : (0 : ℚ) < (a3 : ℚ) / (a3 - 1) := by
    have : (2 : ℚ) ≤ a3 := by exact_mod_cast ha3
    exact div_pos (by linarith) (by linarith)
  have h12' : ((σ 1 (q1 ^ e1) : ℚ) / (q1 ^ e1 : ℚ)) * ((σ 1 (q2 ^ e2) : ℚ) / (q2 ^ e2 : ℚ)) <
      ((a1 : ℚ) / (a1 - 1)) * ((a2 : ℚ) / (a2 - 1)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1.le (by positivity)) (mul_lt_mul_of_pos_left h2 hp1q)
  have h123' : ((σ 1 (q1 ^ e1) : ℚ) / (q1 ^ e1 : ℚ)) * ((σ 1 (q2 ^ e2) : ℚ) / (q2 ^ e2 : ℚ)) *
      ((σ 1 (q3 ^ e3) : ℚ) / (q3 ^ e3 : ℚ)) <
      ((a1 : ℚ) / (a1 - 1)) * ((a2 : ℚ) / (a2 - 1)) * ((a3 : ℚ) / (a3 - 1)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h12'.le (by positivity))
      (mul_lt_mul_of_pos_left h3 (mul_pos hp1q hp2q))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h123'.le (by positivity))
    (mul_lt_mul_of_pos_left h4 (mul_pos (mul_pos hp1q hp2q) hp3q))

private theorem prim_gap_check (lo hi : ℕ) (h : ∀ k : ℕ, lo ≤ k → k < hi → ¬ k.Prime)
    {p : ℕ} (hp : p.Prime) (hlo : lo ≤ p) : hi ≤ p := by
  by_contra hlt; push_neg at hlt; exact h p hlo hlt hp

/-! ### Induction over sorted proper divisors of `M` -/

private theorem cover_add_div {lo d U x : ℕ}
    (hstep : 2 * d + lo + 3 ≤ U)
    (hlo : lo ≤ x) (hhi : x ≤ U + 1136 * d - 3) :
    ∃ c : ℕ, goodProp c ∧ c * d ≤ x ∧ lo ≤ x - c * d ∧ x - c * d ≤ U - 3 := by
  by_cases h0 : x ≤ U - 3
  · exact ⟨0, ⟨by omega, by omega⟩, by simp, by simpa using hlo, by simpa using h0⟩
  · have hd_pos : 0 < d := by omega
    let t := (x - (U - 3) + d - 1) / d
    have hle1 : t * d ≤ x - (U - 3) + d - 1 := Nat.div_mul_le_self _ _
    have hlt1 : x - (U - 3) + d - 1 < t * d + d := by
      have := Nat.lt_div_mul_add (a := x - (U - 3) + d - 1) hd_pos; omega
    have ht_pos : 1 ≤ t := Nat.div_pos (by omega) hd_pos
    have ht_le : t ≤ 1136 := by
      by_contra hgt; push_neg at hgt
      have h1 : 1137 * d ≤ t * d := Nat.mul_le_mul_right d hgt
      omega
    by_cases ht2 : t = 2
    · rw [ht2] at hle1 hlt1
      exact ⟨3, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨t, ⟨by omega, ht2⟩, by omega, by omega, by omega⟩

private theorem cover_list_ind {L : List ℕ} {lo baseSum x : ℕ}
    (hgap : ∀ i : ℕ, ∀ hi : i < L.length,
      2 * L[i] + lo + 3 ≤ 1136 * (baseSum + (L.take i).sum))
    (hxlo : lo ≤ x)
    (hxhi : x ≤ 1136 * (baseSum + L.sum) - 3) :
    ∃ (cs : List ℕ) (r : ℕ),
      cs.length = L.length ∧
      (∀ c ∈ cs, goodProp c) ∧
      lo ≤ r ∧ r ≤ 1136 * baseSum - 3 ∧
      x = r + (List.zipWith (· * ·) cs L).sum := by
  induction L using List.reverseRecOn generalizing x with
  | nil =>
    simp only [List.sum_nil, add_zero] at hxhi
    exact ⟨[], x, rfl, by simp, hxlo, hxhi, by simp⟩
  | append_singleton Ls d ih =>
    have hsum_app : (Ls ++ [d]).sum = Ls.sum + d := by simp
    rw [hsum_app] at hxhi
    have hstep : 2 * d + lo + 3 ≤ 1136 * (baseSum + Ls.sum) := by
      have hi : Ls.length < (Ls ++ [d]).length := by simp
      have hg := hgap Ls.length hi
      have hget : (Ls ++ [d])[Ls.length]'hi = d := by simp
      have htake : (Ls ++ [d]).take Ls.length = Ls := by simp
      rw [hget, htake] at hg
      exact hg
    have hmul : 1136 * (baseSum + (Ls.sum + d)) = 1136 * (baseSum + Ls.sum) + 1136 * d := by ring
    rw [hmul] at hxhi
    obtain ⟨c, hc, hcdx, hrlo, hrhi⟩ := cover_add_div hstep hxlo hxhi
    have hgap' : ∀ i : ℕ, ∀ hi : i < Ls.length,
        2 * Ls[i] + lo + 3 ≤ 1136 * (baseSum + (Ls.take i).sum) := by
      intro i hi
      have hi' : i < (Ls ++ [d]).length := by simp; omega
      have hg := hgap i hi'
      have hget : (Ls ++ [d])[i]'hi' = Ls[i] := List.getElem_append_left hi
      have htake : (Ls ++ [d]).take i = Ls.take i := List.take_append_of_le_length hi.le
      rw [hget, htake] at hg
      exact hg
    obtain ⟨cs, r, hlen, hcs, hr_lo, hr_hi, hxeq⟩ := ih hgap' hrlo hrhi
    refine ⟨cs ++ [c], r, by simp [hlen], ?_, hr_lo, hr_hi, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hcs z hz
      · simpa using (List.mem_singleton.mp hz) ▸ hc
    · rw [List.zipWith_append (by simp [hlen])]
      simp [hxeq]; omega

/-! ### Exact divisor-gap inequality -/

private theorem div_sum_ge {M d : ℕ} (hdM : d ≤ M) (S : Finset ℕ)
    (hsub : ∀ s ∈ S, s ∣ M ∧ s < d) :
    ∑ s ∈ S, s ≤ ∑ x ∈ M.properDivisors.filter (· < d), x := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro s hs
  obtain ⟨hdvd, hlt⟩ := hsub s hs
  exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hdvd, lt_of_lt_of_le hlt hdM⟩, hlt⟩

private theorem pair_dvd_factor {q1 q2 q3 q4 e1 e2 e3 e4 d : ℕ}
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hd : d ∣ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :
    ∃ a1 a2 a3 a4 : ℕ, a1 ≤ e1 ∧ a2 ≤ e2 ∧ a3 ≤ e3 ∧ a4 ≤ e4 ∧
      d = q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 := by
  have hM_ne : q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 ≠ 0 := by
    have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity
  have hd_pos : d ≠ 0 := fun h0 => hM_ne (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))
  have hle_fac : ∀ p : ℕ, d.factorization p ≤ (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).factorization p :=
    fun p => (Nat.factorization_le_iff_dvd hd_pos hM_ne).mpr hd p
  have hfacM : ∀ p : ℕ, p.Prime →
      (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).factorization p =
        (if p = q1 then e1 else 0) + (if p = q2 then e2 else 0) +
        (if p = q3 then e3 else 0) + (if p = q4 then e4 else 0) := by
    intro p _
    have hn1 : q1 ^ e1 ≠ 0 := by have := hp1.pos; positivity
    have hn2 : q2 ^ e2 ≠ 0 := by have := hp2.pos; positivity
    have hn3 : q3 ^ e3 ≠ 0 := by have := hp3.pos; positivity
    have hn4 : q4 ^ e4 ≠ 0 := by have := hp4.pos; positivity
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hn1 hn2) hn3) hn4,
      Nat.factorization_mul (mul_ne_zero hn1 hn2) hn3,
      Nat.factorization_mul hn1 hn2]
    simp only [Finsupp.coe_add, Pi.add_apply, hp1.factorization_pow, hp2.factorization_pow,
      hp3.factorization_pow, hp4.factorization_pow, Finsupp.single_apply, eq_comm]
  set a1 := d.factorization q1
  set a2 := d.factorization q2
  set a3 := d.factorization q3
  set a4 := d.factorization q4
  refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, ?_, ?_⟩
  · have := hle_fac q1; rw [hfacM q1 hp1] at this
    simpa [a1, h12.ne, show q1 ≠ q3 by omega, show q1 ≠ q4 by omega] using this
  · have := hle_fac q2; rw [hfacM q2 hp2] at this
    simpa [a2, h12.ne', h23.ne, show q2 ≠ q4 by omega] using this
  · have := hle_fac q3; rw [hfacM q3 hp3] at this
    simpa [a3, show q3 ≠ q1 by omega, h23.ne', h34.ne] using this
  · have := hle_fac q4; rw [hfacM q4 hp4] at this
    simpa [a4, show q4 ≠ q1 by omega, show q4 ≠ q2 by omega, h34.ne'] using this
  · have ha1 : q1 ^ a1 ≠ 0 := by have := hp1.pos; positivity
    have ha2 : q2 ^ a2 ≠ 0 := by have := hp2.pos; positivity
    have ha3 : q3 ^ a3 ≠ 0 := by have := hp3.pos; positivity
    have ha4 : q4 ^ a4 ≠ 0 := by have := hp4.pos; positivity
    apply Nat.eq_of_factorization_eq hd_pos (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha2) ha3) ha4)
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha1 ha2) ha3) ha4,
        Nat.factorization_mul (mul_ne_zero ha1 ha2) ha3,
        Nat.factorization_mul ha1 ha2]
      simp only [Finsupp.coe_add, Pi.add_apply, hp1.factorization_pow, hp2.factorization_pow,
        hp3.factorization_pow, hp4.factorization_pow, Finsupp.single_apply]
      by_cases h1 : p = q1
      · subst h1; simp [a1, h12.ne', show q2 ≠ p by omega, show q3 ≠ p by omega, show q4 ≠ p by omega]
      by_cases h2 : p = q2
      · subst h2; simp [a2, show q1 ≠ p by omega, show q3 ≠ p by omega, show q4 ≠ p by omega]
      by_cases h3 : p = q3
      · subst h3; simp [a3, show q1 ≠ p by omega, show q2 ≠ p by omega, show q4 ≠ p by omega]
      by_cases h4 : p = q4
      · subst h4; simp [a4, Ne.symm h1, Ne.symm h2, Ne.symm h3]
      have h0 : d.factorization p ≤ 0 := by
        have := hle_fac p; rw [hfacM p hp] at this; simpa [h1, h2, h3, h4] using this
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]; omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem div_gap_4_pos {q1 q2 q3 q4 e1 e2 e3 e4 a1 a2 a3 a4 d : ℕ}
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (ha1 : a1 ≤ e1) (ha2 : a2 ≤ e2) (ha3 : a3 ≤ e3) (ha4 : a4 ≤ e4)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hq1lo : 1223 ≤ q1) (hq1hi : q1 ≤ 1439)
    (h12 : q1 < q2) (h23 : q2 < q3)
    (hq2hi : q2 ≤ 1683) (hq3hi : q3 ≤ 2064)
    (hdlt : d < q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
    (hdeq : d = q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4)
    (hlo_le : 4 * q2 + 6 * q3 + 6 ≤ 19122) :
    2 * d + (4 * q2 + 6 * q3 + 6) ≤
      1136 * ∑ x ∈ (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors.filter (· < d), x := by
  set M := q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
  have dvd_of_le : ∀ {b1 b2 b3 b4 : ℕ}, b1 ≤ e1 → b2 ≤ e2 → b3 ≤ e3 → b4 ≤ e4 →
      q1 ^ b1 * q2 ^ b2 * q3 ^ b3 * q4 ^ b4 ∣ M :=
    fun {b1 b2 b3 b4} h1 h2 h3 h4 =>
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.pow_dvd_pow q1 h1) (Nat.pow_dvd_pow q2 h2))
        (Nat.pow_dvd_pow q3 h3)) (Nat.pow_dvd_pow q4 h4)
  set s1 := q1 ^ (a1 - 1) * q2 ^ a2 * q3 ^ a3 * q4 ^ a4
  set s2 := q1 ^ a1 * q2 ^ (a2 - 1) * q3 ^ a3 * q4 ^ a4
  set s3 := q1 ^ a1 * q2 ^ a2 * q3 ^ (a3 - 1) * q4 ^ a4
  have hs1d : s1 * q1 = d := by
    rw [hdeq]; dsimp only [s1]
    have : q1 ^ a1 = q1 ^ (a1 - 1) * q1 := by cases a1 with | zero => omega | succ k => simp [pow_succ]
    rw [this]; ac_rfl
  have hs2d : s2 * q2 = d := by
    rw [hdeq]; dsimp only [s2]
    have : q2 ^ a2 = q2 ^ (a2 - 1) * q2 := by cases a2 with | zero => omega | succ k => simp [pow_succ]
    rw [this]; ac_rfl
  have hs3d : s3 * q3 = d := by
    rw [hdeq]; dsimp only [s3]
    have : q3 ^ a3 = q3 ^ (a3 - 1) * q3 := by cases a3 with | zero => omega | succ k => simp [pow_succ]
    rw [this]; ac_rfl
  have hd_pos : 0 < d := by
    rw [hdeq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
  have hs3_lt_s2 : s3 < s2 := by
    have e1 : s3 * (q2 * q3) = d * q2 := by
      calc s3 * (q2 * q3) = (s3 * q3) * q2 := by ac_rfl
        _ = d * q2 := by rw [hs3d]
    have e2 : s2 * (q2 * q3) = d * q3 := by
      calc s2 * (q2 * q3) = (s2 * q2) * q3 := by ac_rfl
        _ = d * q3 := by rw [hs2d]
    exact Nat.lt_of_mul_lt_mul_right (by rw [e1, e2]; exact Nat.mul_lt_mul_of_pos_left h23 hd_pos)
  have hs2_lt_s1 : s2 < s1 := by
    have e1 : s2 * (q1 * q2) = d * q1 := by
      calc s2 * (q1 * q2) = (s2 * q2) * q1 := by ac_rfl
        _ = d * q1 := by rw [hs2d]
    have e2 : s1 * (q1 * q2) = d * q2 := by
      calc s1 * (q1 * q2) = (s1 * q1) * q2 := by ac_rfl
        _ = d * q2 := by rw [hs1d]
    exact Nat.lt_of_mul_lt_mul_right (by rw [e1, e2]; exact Nat.mul_lt_mul_of_pos_left h12 hd_pos)
  have hs1_lt_d : s1 < d := by
    rw [← hs1d]; exact lt_mul_of_one_lt_right (Nat.pos_of_mul_pos_right (hs1d.symm ▸ hd_pos)) (by omega)
  have hsub : ∑ s ∈ ({s1, s2, s3} : Finset ℕ), s ≤ ∑ x ∈ M.properDivisors.filter (· < d), x :=
    div_sum_ge hdlt.le {s1, s2, s3} (by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨dvd_of_le (b1 := a1 - 1) (b2 := a2) (b3 := a3) (b4 := a4) (by omega) ha2 ha3 ha4, hs1_lt_d⟩
      · exact ⟨dvd_of_le (b1 := a1) (b2 := a2 - 1) (b3 := a3) (b4 := a4) ha1 (by omega) ha3 ha4, lt_trans hs2_lt_s1 hs1_lt_d⟩
      · exact ⟨dvd_of_le (b1 := a1) (b2 := a2) (b3 := a3 - 1) (b4 := a4) ha1 ha2 (by omega) ha4, lt_trans (lt_trans hs3_lt_s2 hs2_lt_s1) hs1_lt_d⟩)
  have hcards : ∑ s ∈ ({s1, s2, s3} : Finset ℕ), s = s1 + s2 + s3 := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]; omega
  have hkey : (2 * d + 19122) * (q1 * q2 * q3) ≤ 1136 * (s1 + s2 + s3) * (q1 * q2 * q3) := by
    have hsum_mul : (s1 + s2 + s3) * (q1 * q2 * q3) = d * (q2 * q3 + q1 * q3 + q1 * q2) := by
      have e1 : s1 * (q1 * q2 * q3) = d * (q2 * q3) := by
        calc s1 * (q1 * q2 * q3) = (s1 * q1) * (q2 * q3) := by ac_rfl
          _ = d * (q2 * q3) := by rw [hs1d]
      have e2 : s2 * (q1 * q2 * q3) = d * (q1 * q3) := by
        calc s2 * (q1 * q2 * q3) = (s2 * q2) * (q1 * q3) := by ac_rfl
          _ = d * (q1 * q3) := by rw [hs2d]
      have e3 : s3 * (q1 * q2 * q3) = d * (q1 * q2) := by
        calc s3 * (q1 * q2 * q3) = (s3 * q3) * (q1 * q2) := by ac_rfl
          _ = d * (q1 * q2) := by rw [hs3d]
      rw [add_mul, add_mul, e1, e2, e3, ← mul_add, ← mul_add]
    rw [mul_assoc 1136, hsum_mul]
    have hd_big : 1223 * 1223 * 1223 ≤ d := by
      rw [hdeq]
      have h1 : 1223 ≤ q1 ^ a1 := le_trans hq1lo (Nat.le_self_pow ha1_pos.ne' q1)
      have h2 : 1223 ≤ q2 ^ a2 := le_trans (by omega) (Nat.le_self_pow ha2_pos.ne' q2)
      have h3 : 1223 ≤ q3 ^ a3 := le_trans (by omega) (Nat.le_self_pow ha3_pos.ne' q3)
      have h4 : 1 ≤ q4 ^ a4 := pow_pos hp4.pos _
      calc 1223 * 1223 * 1223 = 1223 * 1223 * 1223 * 1 := by ring
        _ ≤ q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    have hrat : 2 * (q1 : ℚ) * q2 * q3 + 1 / 1000 * ((q1 : ℚ) * q2 * q3) ≤
        1136 * ((q2 : ℚ) * q3 + q1 * q3 + q1 * q2) := by
      have hq1r : (0 : ℚ) < q1 := Nat.cast_pos.mpr hp1.pos
      have hq2r : (0 : ℚ) < q2 := Nat.cast_pos.mpr hp2.pos
      have hq3r : (0 : ℚ) < q3 := Nat.cast_pos.mpr hp3.pos
      have hinv1 : (1 : ℚ) / 1439 ≤ 1 / q1 := div_le_div_of_nonneg_left (by norm_num) hq1r (by exact_mod_cast hq1hi)
      have hinv2 : (1 : ℚ) / 1683 ≤ 1 / q2 := div_le_div_of_nonneg_left (by norm_num) hq2r (by exact_mod_cast hq2hi)
      have hinv3 : (1 : ℚ) / 2064 ≤ 1 / q3 := div_le_div_of_nonneg_left (by norm_num) hq3r (by exact_mod_cast hq3hi)
      have hsum_inv : (2001 / 1000 : ℚ) ≤ 1136 * (1 / q1 + 1 / q2 + 1 / q3) := by linarith
      have := mul_le_mul_of_nonneg_right hsum_inv (by positivity : (0 : ℚ) ≤ (q1 : ℚ) * q2 * q3)
      have hrhs : 1136 * (1 / (q1 : ℚ) + 1 / q2 + 1 / q3) * (q1 * q2 * q3) =
          1136 * (q2 * q3 + q1 * q3 + q1 * q2) := by field_simp
      rw [hrhs] at this; linarith
    have hnat : (2001 : ℕ) * (q1 * q2 * q3) ≤ 1000 * (1136 * (q2 * q3 + q1 * q3 + q1 * q2)) := by
      have hq : ((2001 * (q1 * q2 * q3) : ℕ) : ℚ) ≤
          ((1000 * (1136 * (q2 * q3 + q1 * q3 + q1 * q2)) : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
    have h1000 : 19122 * 1000 ≤ d := by omega
    have hmul_eq : 1000 * ((2 * d + 19122) * (q1 * q2 * q3)) ≤
        1000 * (1136 * (d * (q2 * q3 + q1 * q3 + q1 * q2))) :=
      calc 1000 * ((2 * d + 19122) * (q1 * q2 * q3))
          = (2000 * d + 19122000) * (q1 * q2 * q3) := by ring
        _ ≤ (2001 * d) * (q1 * q2 * q3) := Nat.mul_le_mul_right _ (by omega)
        _ = d * (2001 * (q1 * q2 * q3)) := by ring
        _ ≤ d * (1000 * (1136 * (q2 * q3 + q1 * q3 + q1 * q2))) := Nat.mul_le_mul_left d hnat
        _ = 1000 * (1136 * (d * (q2 * q3 + q1 * q3 + q1 * q2))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_eq (by norm_num)
  have hcancel : 2 * d + 19122 ≤ 1136 * (s1 + s2 + s3) :=
    le_of_mul_le_mul_right hkey (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos)
  have hle_mul : 1136 * (s1 + s2 + s3) ≤ 1136 * ∑ x ∈ M.properDivisors.filter (· < d), x :=
    Nat.mul_le_mul_left 1136 (hcards ▸ hsub)
  omega

private theorem div_gap_4 {q1 q2 q3 q4 e1 e2 e3 e4 d : ℕ}
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq1lo : 1223 ≤ q1) (hq1hi : q1 ≤ 1439)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hq2hi : q2 ≤ 1683) (hq3hi : q3 ≤ 2064) (hq4hi : q4 ≤ 6406)
    (hd : d ∈ (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors)
    (hd_ne : d ≠ 1 ∧ d ≠ q1 ∧ d ≠ q2 ∧ d ≠ q3) :
    2 * d + (4 * q2 + 6 * q3 + 6) ≤
      1136 * ∑ x ∈ (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors.filter (· < d), x := by
  set M := q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
  have ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  have hlo_le : 4 * q2 + 6 * q3 + 6 ≤ 19122 := by omega
  obtain ⟨a1, a2, a3, a4, ha1, ha2, ha3, ha4, hdeq⟩ :=
    pair_dvd_factor hp1 hp2 hp3 hp4 h12 h23 h34 hdvd
  have dvd_of_le : ∀ {b1 b2 b3 b4 : ℕ}, b1 ≤ e1 → b2 ≤ e2 → b3 ≤ e3 → b4 ≤ e4 →
      q1 ^ b1 * q2 ^ b2 * q3 ^ b3 * q4 ^ b4 ∣ M :=
    fun {b1 b2 b3 b4} h1 h2 h3 h4 =>
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.pow_dvd_pow q1 h1) (Nat.pow_dvd_pow q2 h2))
        (Nat.pow_dvd_pow q3 h3)) (Nat.pow_dvd_pow q4 h4)
  have hsum_single : ∀ s : ℕ, s ∣ M → s < d → 2 * d + 19122 ≤ 1136 * s →
      2 * d + (4 * q2 + 6 * q3 + 6) ≤ 1136 * ∑ x ∈ M.properDivisors.filter (· < d), x := by
    intro s hs hslt hbound
    have hle := div_sum_ge hdlt.le {s} (by intro z hz; rw [Finset.mem_singleton.mp hz]; exact ⟨hs, hslt⟩)
    simp only [Finset.sum_singleton] at hle
    have := le_trans hbound (Nat.mul_le_mul_left 1136 hle)
    omega
  by_cases hdq4 : d = q4
  · subst hdq4
    have hsub : ∑ s ∈ ({1, q1, q2, q3} : Finset ℕ), s ≤ ∑ x ∈ M.properDivisors.filter (· < d), x :=
      div_sum_ge hdlt.le {1, q1, q2, q3} (by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨one_dvd M, by omega⟩
        · exact ⟨by simpa using dvd_of_le (b1 := 1) (b2 := 0) (b3 := 0) (b4 := 0) he1 (by omega) (by omega) (by omega), by omega⟩
        · exact ⟨by simpa using dvd_of_le (b1 := 0) (b2 := 1) (b3 := 0) (b4 := 0) (by omega) he2 (by omega) (by omega), by omega⟩
        · exact ⟨by simpa using dvd_of_le (b1 := 0) (b2 := 0) (b3 := 1) (b4 := 0) (by omega) (by omega) he3 (by omega), by omega⟩)
    have hcards : ∑ s ∈ ({1, q1, q2, q3} : Finset ℕ), s = 1 + q1 + q2 + q3 := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]; omega
    have hsum' : 1 + q1 + q2 + q3 ≤ ∑ x ∈ M.properDivisors.filter (· < d), x := hcards ▸ hsub
    nlinarith
  by_cases hc2 : a1 = 0 ∧ 0 < a2
  · set s := q1 ^ 1 * q2 ^ (a2 - 1) * q3 ^ a3 * q4 ^ a4
    set t := q2 ^ (a2 - 1) * q3 ^ a3 * q4 ^ a4
    have hq2sp : q2 ^ a2 = q2 * q2 ^ (a2 - 1) := by cases a2 with | zero => omega | succ k => simp [pow_succ']
    have hpos : 0 < t := Nat.mul_pos (Nat.mul_pos (pow_pos hp2.pos _) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
    have hdeq_t : d = q2 * t := by rw [hdeq, hc2.1, hq2sp]; dsimp [t]; ring
    have hs_t : s = q1 * t := by dsimp [s, t]; ring
    have hslt : s < d := by rw [hs_t, hdeq_t]; exact Nat.mul_lt_mul_of_pos_right h12 hpos
    have hrat : d ≤ 2 * s := by
      rw [hdeq_t, hs_t]
      calc q2 * t ≤ (2 * q1) * t := Nat.mul_le_mul_right t (by omega)
        _ = 2 * (q1 * t) := by ring
    have hsge : q1 ≤ s := by rw [hs_t]; exact Nat.le_mul_of_pos_right q1 hpos
    exact hsum_single s (dvd_of_le he1 (by omega) ha3 ha4) hslt (by omega)
  by_cases hc3 : a1 = 0 ∧ 0 < a3
  · set s := q1 ^ 1 * q2 ^ a2 * q3 ^ (a3 - 1) * q4 ^ a4
    set t := q2 ^ a2 * q3 ^ (a3 - 1) * q4 ^ a4
    have hq3sp : q3 ^ a3 = q3 * q3 ^ (a3 - 1) := by cases a3 with | zero => omega | succ k => simp [pow_succ']
    have hpos : 0 < t := Nat.mul_pos (Nat.mul_pos (pow_pos hp2.pos _) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
    have hdeq_t : d = q3 * t := by rw [hdeq, hc3.1, hq3sp]; dsimp [t]; ring
    have hs_t : s = q1 * t := by dsimp [s, t]; ring
    have hslt : s < d := by rw [hs_t, hdeq_t]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have hrat : d ≤ 2 * s := by
      rw [hdeq_t, hs_t]
      calc q3 * t ≤ (2 * q1) * t := Nat.mul_le_mul_right t (by omega)
        _ = 2 * (q1 * t) := by ring
    have hsge : q1 ≤ s := by rw [hs_t]; exact Nat.le_mul_of_pos_right q1 hpos
    exact hsum_single s (dvd_of_le he1 ha2 (by omega) ha4) hslt (by omega)
  by_cases hc4 : a1 = 0 ∧ 0 < a4
  · set s := q1 ^ 1 * q2 ^ a2 * q3 ^ a3 * q4 ^ (a4 - 1)
    set t := q2 ^ a2 * q3 ^ a3 * q4 ^ (a4 - 1)
    have hq4sp : q4 ^ a4 = q4 * q4 ^ (a4 - 1) := by cases a4 with | zero => omega | succ k => simp [pow_succ']
    have hpos : 0 < t := Nat.mul_pos (Nat.mul_pos (pow_pos hp2.pos _) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
    have hdeq_t : d = q4 * t := by rw [hdeq, hc4.1, hq4sp]; dsimp [t]; ring
    have hs_t : s = q1 * t := by dsimp [s, t]; ring
    have hslt : s < d := by rw [hs_t, hdeq_t]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have hrat : d ≤ 6 * s := by
      rw [hdeq_t, hs_t]
      calc q4 * t ≤ (6 * q1) * t := Nat.mul_le_mul_right t (by omega)
        _ = 6 * (q1 * t) := by ring
    have hsge : q1 ≤ s := by rw [hs_t]; exact Nat.le_mul_of_pos_right q1 hpos
    exact hsum_single s (dvd_of_le he1 ha2 ha3 (by omega)) hslt (by omega)
  have ha1_pos : 0 < a1 := by
    by_contra h0
    have h1 : a1 = 0 := by omega
    have h2 : a2 = 0 := by omega
    have h3 : a3 = 0 := by omega
    have h4 : a4 = 0 := by omega
    rw [h1, h2, h3, h4] at hdeq
    simp at hdeq
    exact hd_ne.1 hdeq
  by_cases hc3b : a2 = 0 ∧ 0 < a3
  · set s := q1 ^ a1 * q2 ^ 1 * q3 ^ (a3 - 1) * q4 ^ a4
    set t := q1 ^ a1 * q3 ^ (a3 - 1) * q4 ^ a4
    have hq3sp : q3 ^ a3 = q3 * q3 ^ (a3 - 1) := by cases a3 with | zero => omega | succ k => simp [pow_succ']
    have hpos : 0 < t := Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
    have hdeq_t : d = q3 * t := by rw [hdeq, hc3b.1, hq3sp]; dsimp [t]; ring
    have hs_t : s = q2 * t := by dsimp [s, t]; ring
    have hslt : s < d := by rw [hs_t, hdeq_t]; exact Nat.mul_lt_mul_of_pos_right h23 hpos
    have hrat : d ≤ 2 * s := by
      rw [hdeq_t, hs_t]
      calc q3 * t ≤ (2 * q2) * t := Nat.mul_le_mul_right t (by omega)
        _ = 2 * (q2 * t) := by ring
    have hsge : q1 ≤ s := by
      rw [hs_t]; calc q1 ≤ q2 := by omega
        _ ≤ q2 * t := Nat.le_mul_of_pos_right q2 hpos
    exact hsum_single s (dvd_of_le ha1 he2 (by omega) ha4) hslt (by omega)
  by_cases hc4b : a2 = 0 ∧ 0 < a4
  · set s := q1 ^ a1 * q2 ^ 1 * q3 ^ a3 * q4 ^ (a4 - 1)
    set t := q1 ^ a1 * q3 ^ a3 * q4 ^ (a4 - 1)
    have hq4sp : q4 ^ a4 = q4 * q4 ^ (a4 - 1) := by cases a4 with | zero => omega | succ k => simp [pow_succ']
    have hpos : 0 < t := Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp3.pos _)) (pow_pos hp4.pos _)
    have hdeq_t : d = q4 * t := by rw [hdeq, hc4b.1, hq4sp]; dsimp [t]; ring
    have hs_t : s = q2 * t := by dsimp [s, t]; ring
    have hslt : s < d := by rw [hs_t, hdeq_t]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have hrat : d ≤ 6 * s := by
      rw [hdeq_t, hs_t]
      calc q4 * t ≤ (6 * q2) * t := Nat.mul_le_mul_right t (by omega)
        _ = 6 * (q2 * t) := by ring
    have hsge : q1 ≤ s := by
      rw [hs_t]; calc q1 ≤ q2 := by omega
        _ ≤ q2 * t := Nat.le_mul_of_pos_right q2 hpos
    exact hsum_single s (dvd_of_le ha1 he2 ha3 (by omega)) hslt (by omega)
  by_cases hc_q1pow : a2 = 0 ∧ a3 = 0 ∧ a4 = 0
  · have ha1_2 : 2 ≤ a1 := by
      by_contra hlt2; have : a1 = 1 := by omega
      rw [this, hc_q1pow.1, hc_q1pow.2.1, hc_q1pow.2.2] at hdeq; simp at hdeq; exact hd_ne.2.1 hdeq
    set t := q1 ^ (a1 - 2)
    have hdeq' : d = t * q1 ^ 2 := by
      rw [hdeq, hc_q1pow.1, hc_q1pow.2.1, hc_q1pow.2.2]; simp only [mul_one, pow_zero]
      have : a1 = (a1 - 2) + 2 := by omega
      rw [this, pow_add]
    have htpos : 0 < t := pow_pos hp1.pos _
    set s1 := t * q1; set s2 := t * q2; set s3 := t * q3; set s4 := t * q4
    have hq_sq : q4 < q1 ^ 2 := by nlinarith
    have hs1_dvd : s1 ∣ M := by
      have : s1 = q1 ^ (a1 - 1) * q2 ^ 0 * q3 ^ 0 * q4 ^ 0 := by
        dsimp [s1, t]; simp only [mul_one, pow_zero]; rw [← pow_succ]; congr 1; omega
      rw [this]; exact dvd_of_le (b1 := a1 - 1) (b2 := 0) (b3 := 0) (b4 := 0) (by omega) (by omega) (by omega) (by omega)
    have hsub : ∑ s ∈ ({s1, s2, s3, s4} : Finset ℕ), s ≤ ∑ x ∈ M.properDivisors.filter (· < d), x :=
      div_sum_ge hdlt.le {s1, s2, s3, s4} (by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨hs1_dvd, by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left (by omega) htpos⟩
        · exact ⟨by simpa [s2, t] using dvd_of_le (b1 := a1 - 2) (b2 := 1) (b3 := 0) (b4 := 0) (by omega) he2 (by omega) (by omega),
            by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left (by omega) htpos⟩
        · exact ⟨by simpa [s3, t] using dvd_of_le (b1 := a1 - 2) (b2 := 0) (b3 := 1) (b4 := 0) (by omega) (by omega) he3 (by omega),
            by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left (by omega) htpos⟩
        · exact ⟨by simpa [s4, t] using dvd_of_le (b1 := a1 - 2) (b2 := 0) (b3 := 0) (b4 := 1) (by omega) (by omega) (by omega) he4,
            by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left hq_sq htpos⟩)
    have hcards : ∑ s ∈ ({s1, s2, s3, s4} : Finset ℕ), s = s1 + s2 + s3 + s4 := by
      have hs12 : s1 < s2 := Nat.mul_lt_mul_of_pos_left h12 htpos
      have hs23 : s2 < s3 := Nat.mul_lt_mul_of_pos_left h23 htpos
      have hs34 : s3 < s4 := Nat.mul_lt_mul_of_pos_left h34 htpos
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]; omega
    have hge_s : 4 * (t * q1) ≤ s1 + s2 + s3 + s4 := by dsimp [s1, s2, s3, s4]; nlinarith
    have h1 : 2 * d + 19122 ≤ 1136 * (4 * (t * q1)) := by
      have htq : 1223 ≤ t * q1 := calc 1223 ≤ q1 := hq1lo
        _ = 1 * q1 := by ring
        _ ≤ t * q1 := Nat.mul_le_mul_right q1 htpos
      have h2q : q1 ≤ 1439 := hq1hi
      rw [hdeq']
      have hd_eq : t * q1 ^ 2 = (t * q1) * q1 := by ring
      rw [hd_eq]
      have hmul : (t * q1) * q1 ≤ (t * q1) * 1439 := Nat.mul_le_mul_left _ h2q
      omega
    have := le_trans h1 (Nat.mul_le_mul_left 1136 (le_trans hge_s (hcards ▸ hsub)))
    omega
  have ha2_pos : 0 < a2 := by omega
  by_cases hc4c : a3 = 0 ∧ 0 < a4
  · set s := q1 ^ a1 * q2 ^ a2 * q3 ^ 1 * q4 ^ (a4 - 1)
    set t := q1 ^ a1 * q2 ^ a2 * q4 ^ (a4 - 1)
    have hq4sp : q4 ^ a4 = q4 * q4 ^ (a4 - 1) := by cases a4 with | zero => omega | succ k => simp [pow_succ']
    have hpos : 0 < t := Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)) (pow_pos hp4.pos _)
    have hdeq_t : d = q4 * t := by rw [hdeq, hc4c.1, hq4sp]; dsimp [t]; ring
    have hs_t : s = q3 * t := by dsimp [s, t]; ring
    have hslt : s < d := by rw [hs_t, hdeq_t]; exact Nat.mul_lt_mul_of_pos_right h34 hpos
    have hrat : d ≤ 6 * s := by
      rw [hdeq_t, hs_t]
      calc q4 * t ≤ (6 * q3) * t := Nat.mul_le_mul_right t (by omega)
        _ = 6 * (q3 * t) := by ring
    have hsge : q1 ≤ s := by
      rw [hs_t]; calc q1 ≤ q3 := by omega
        _ ≤ q3 * t := Nat.le_mul_of_pos_right q3 hpos
    exact hsum_single s (dvd_of_le ha1 ha2 he3 (by omega)) hslt (by omega)
  by_cases hc_12 : a3 = 0 ∧ a4 = 0
  · by_cases h11 : a1 = 1 ∧ a2 = 1
    · have hdeq' : d = q1 * q2 := by rw [hdeq, h11.1, h11.2, hc_12.1, hc_12.2]; simp
      have hq4_lt_p : q4 < q1 * q2 := calc q4 ≤ 6406 := hq4hi
        _ < 1223 * 1223 := by norm_num
        _ ≤ q1 * q2 := Nat.mul_le_mul hq1lo (by omega)
      have hsub : ∑ s ∈ ({1, q1, q2, q3, q4} : Finset ℕ), s ≤ ∑ x ∈ M.properDivisors.filter (· < d), x :=
        div_sum_ge hdlt.le {1, q1, q2, q3, q4} (by
          intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl
          · exact ⟨one_dvd M, by rw [hdeq']; omega⟩
          · exact ⟨by simpa using dvd_of_le (b1 := 1) (b2 := 0) (b3 := 0) (b4 := 0) he1 (by omega) (by omega) (by omega), by rw [hdeq']; omega⟩
          · exact ⟨by simpa using dvd_of_le (b1 := 0) (b2 := 1) (b3 := 0) (b4 := 0) (by omega) he2 (by omega) (by omega), by rw [hdeq']; omega⟩
          · exact ⟨by simpa using dvd_of_le (b1 := 0) (b2 := 0) (b3 := 1) (b4 := 0) (by omega) (by omega) he3 (by omega), by rw [hdeq']; omega⟩
          · exact ⟨by simpa using dvd_of_le (b1 := 0) (b2 := 0) (b3 := 0) (b4 := 1) (by omega) (by omega) (by omega) he4, by rw [hdeq']; exact hq4_lt_p⟩)
      have hcards : ∑ s ∈ ({1, q1, q2, q3, q4} : Finset ℕ), s = 1 + q1 + q2 + q3 + q4 := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_singleton]; omega
      have hq12_ub : q1 * q2 ≤ 1439 * 1683 := Nat.mul_le_mul hq1hi hq2hi
      have hbound : 2 * (q1 * q2) + 19122 ≤ 1136 * (1 + q1 + q2 + q3 + q4) := by omega
      rw [hdeq'] at hsub ⊢
      have hle_mul : 1136 * (1 + q1 + q2 + q3 + q4) ≤ 1136 * ∑ x ∈ M.properDivisors.filter (· < q1 * q2), x :=
        Nat.mul_le_mul_left 1136 (hcards ▸ hsub)
      omega
    · set t := q1 ^ (a1 - 1) * q2 ^ (a2 - 1)
      have hq1s : q1 ^ a1 = q1 ^ (a1 - 1) * q1 := by cases a1 with | zero => omega | succ k => simp [pow_succ]
      have hq2s : q2 ^ a2 = q2 ^ (a2 - 1) * q2 := by cases a2 with | zero => omega | succ k => simp [pow_succ]
      have hdeq' : d = t * (q1 * q2) := by rw [hdeq, hc_12.1, hc_12.2, hq1s, hq2s]; simp only [pow_zero, mul_one]; dsimp [t]; ring
      have htpos : 0 < t := Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
      have hq4_lt_p : q4 < q1 * q2 := calc q4 ≤ 6406 := hq4hi
        _ < 1223 * 1223 := by norm_num
        _ ≤ q1 * q2 := Nat.mul_le_mul hq1lo (by omega)
      set s1 := t * q1; set s2 := t * q2; set s3 := t * q3; set s4 := t * q4
      have hsub : ∑ s ∈ ({s1, s2, s3, s4} : Finset ℕ), s ≤ ∑ x ∈ M.properDivisors.filter (· < d), x :=
        div_sum_ge hdlt.le {s1, s2, s3, s4} (by
          intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl
          · exact ⟨by
              have : s1 = q1 ^ a1 * q2 ^ (a2 - 1) * q3 ^ 0 * q4 ^ 0 := by
                dsimp [s1, t]; simp only [pow_zero, mul_one]; rw [hq1s]; ring
              rw [this]; exact dvd_of_le (b1 := a1) (b2 := a2 - 1) (b3 := 0) (b4 := 0) ha1 (by omega) (by omega) (by omega),
              by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left (by omega) htpos⟩
          · exact ⟨by
              have : s2 = q1 ^ (a1 - 1) * q2 ^ a2 * q3 ^ 0 * q4 ^ 0 := by
                dsimp [s2, t]; simp only [pow_zero, mul_one]; rw [hq2s]; ring
              rw [this]; exact dvd_of_le (b1 := a1 - 1) (b2 := a2) (b3 := 0) (b4 := 0) (by omega) ha2 (by omega) (by omega),
              by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left (by omega) htpos⟩
          · exact ⟨by simpa [s3, t] using dvd_of_le (b1 := a1 - 1) (b2 := a2 - 1) (b3 := 1) (b4 := 0) (by omega) (by omega) he3 (by omega),
              by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left (by omega) htpos⟩
          · exact ⟨by simpa [s4, t] using dvd_of_le (b1 := a1 - 1) (b2 := a2 - 1) (b3 := 0) (b4 := 1) (by omega) (by omega) (by omega) he4,
              by rw [hdeq']; exact Nat.mul_lt_mul_of_pos_left hq4_lt_p htpos⟩)
      have hcards : ∑ s ∈ ({s1, s2, s3, s4} : Finset ℕ), s = s1 + s2 + s3 + s4 := by
        have hs12 : s1 < s2 := Nat.mul_lt_mul_of_pos_left h12 htpos
        have hs23 : s2 < s3 := Nat.mul_lt_mul_of_pos_left h23 htpos
        have hs34 : s3 < s4 := Nat.mul_lt_mul_of_pos_left h34 htpos
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega), Finset.sum_singleton]; omega
      have hge_s : 4 * (t * q1) ≤ s1 + s2 + s3 + s4 := by
        have : t * q1 ≤ t * q2 := Nat.mul_le_mul_left t h12.le
        have : t * q1 ≤ t * q3 := Nat.mul_le_mul_left t (by omega)
        have : t * q1 ≤ t * q4 := Nat.mul_le_mul_left t (by omega)
        dsimp [s1, s2, s3, s4]; omega
      have h1 : 2 * d + 19122 ≤ 1136 * (4 * (t * q1)) := by
        have htq : 1223 ≤ t * q1 := calc 1223 ≤ q1 := hq1lo
          _ = 1 * q1 := by ring
          _ ≤ t * q1 := Nat.mul_le_mul_right q1 htpos
        have hd_eq : d = (t * q1) * q2 := by rw [hdeq']; ring
        rw [hd_eq]
        have hmul : (t * q1) * q2 ≤ (t * q1) * 1683 := Nat.mul_le_mul_left _ hq2hi
        calc 2 * ((t * q1) * q2) + 19122
            ≤ 2 * ((t * q1) * 1683) + 19122 := by omega
          _ = 3366 * (t * q1) + 19122 := by ring
          _ ≤ 4544 * (t * q1) := by omega
          _ = 1136 * (4 * (t * q1)) := by ring
      have := le_trans h1 (Nat.mul_le_mul_left 1136 (le_trans hge_s (hcards ▸ hsub)))
      omega
  have ha3_pos : 0 < a3 := by omega
  exact div_gap_4_pos hp1 hp2 hp3 hp4 ha1 ha2 ha3 ha4 ha1_pos ha2_pos ha3_pos
    hq1lo hq1hi h12 h23 hq2hi hq3hi hdlt hdeq hlo_le

/-! ### Converting a coefficient assignment to `n.Pseudoperfect` -/

private theorem pseudoperfect_of_coeffs {M : ℕ} (hM : 0 < M) (hcop : Nat.Coprime 1155 M)
    (hAb : 2 * (1155 * M) < σ 1 (1155 * M))
    (coeff : ℕ → ℕ)
    (hgood : ∀ d ∈ M.properDivisors, goodFull (coeff d))
    (hsum : ∑ d ∈ M.properDivisors, coeff d * d = σ 1 (1155 * M) - 2 * (1155 * M)) :
    (1155 * M).Pseudoperfect := by
  classical
  have hsub_exists : ∀ d ∈ M.properDivisors, ∃ S : Finset ℕ, S ⊆ fullB.toFinset ∧ ∑ b ∈ S, b = coeff d :=
    fun d hd => goodFull_has_subset (hgood d hd)
  choose S hS_sub hS_sum using fun d : M.properDivisors => hsub_exists d.1 d.2
  let f : M.properDivisors → Finset ℕ := fun d => (S d).image (· * d.1)
  let T : Finset ℕ := Finset.univ.biUnion f
  have hT_sub : T ⊆ (1155 * M).properDivisors := by
    intro x hx
    obtain ⟨d, _, hxd⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxd
    have hb_dvd : b ∣ 1155 := fullB_dvd b (List.mem_toFinset.mp (hS_sub d hb))
    have ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp d.2
    refine Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hb_dvd hd_dvd, ?_⟩
    calc b * d.1 ≤ 1155 * d.1 := Nat.mul_le_mul_right d.1 (Nat.le_of_dvd (by norm_num) hb_dvd)
      _ < 1155 * M := Nat.mul_lt_mul_of_pos_left hd_lt (by norm_num)
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set M.properDivisors) f := by
    intro d1 _ d2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b2, hb2, heq⟩ := Finset.mem_image.mp hx2
    have h1d : b1 ∣ 1155 := fullB_dvd b1 (List.mem_toFinset.mp (hS_sub d1 hb1))
    have h2d : b2 ∣ 1155 := fullB_dvd b2 (List.mem_toFinset.mp (hS_sub d2 hb2))
    have hgcd_cancel : ∀ b d : ℕ, b ∣ 1155 → d ∣ M → Nat.gcd (b * d) M = d := by
      intro b d hbd hdm
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_left d b) hdm)
      have hcb : Nat.Coprime (Nat.gcd (b * d) M) b :=
        (hcop.coprime_dvd_left hbd).symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact hcb.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
    have hg1 := hgcd_cancel b1 d1.1 h1d (Nat.mem_properDivisors.mp d1.2).1
    have hg2 := hgcd_cancel b2 d2.1 h2d (Nat.mem_properDivisors.mp d2.2).1
    exact hne (Subtype.ext (by rw [← hg1, ← hg2, heq]))
  have hT_sum : ∑ x ∈ T, x = σ 1 (1155 * M) - 2 * (1155 * M) := by
    rw [Finset.sum_biUnion (fun a _ b _ hab => hdisj (Set.mem_univ a) (Set.mem_univ b) hab)]
    have hterm : ∀ d : M.properDivisors, ∑ x ∈ f d, x = coeff d.1 * d.1 := by
      intro d
      rw [Finset.sum_image (fun a _ b _ hab =>
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_properDivisors d.2) hab),
        ← Finset.sum_mul, hS_sum d]
    simp only [hterm]
    rw [Finset.sum_coe_sort M.properDivisors (fun d => coeff d * d), hsum]
  refine ⟨by omega, (1155 * M).properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsig_eq : ∑ x ∈ (1155 * M).properDivisors, x = σ 1 (1155 * M) - 1155 * M := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have hsplit := Finset.sum_sdiff hT_sub (f := id)
  dsimp only [id] at hsplit
  omega

private theorem close_1155_band {q1 q2 q3 q4 e1 e2 e3 e4 : ℕ}
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hq1lo : 1237 ≤ q1) (hq1hi : q1 ≤ 1319)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hodd3 : Odd q3) (hodd4 : Odd q4)
    (hlt : 1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < 10 ^ 21)
    (hw : (1155 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  set M := q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
  set n := 1155 * M
  have hcop : Nat.Coprime 1155 M := by
    have h1155p : ∀ p : ℕ, p.Prime → p ∣ 1155 → p ≤ 11 := by
      intro p hp hd
      have hfac : 1155 = 3 * 5 * 7 * 11 := by norm_num
      rw [hfac] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num
          · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num
      · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]
    have hcp : ∀ q : ℕ, q.Prime → 11 < q → Nat.Coprime 1155 q :=
      fun q hq hgt => (hq.coprime_iff_not_dvd.mpr (fun hd => by linarith [h1155p q hq hd])).symm
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      ((hcp q1 hq1p (by omega)).pow_right e1)
      ((hcp q2 hq2p (by omega)).pow_right e2))
      ((hcp q3 hq3p (by omega)).pow_right e3))
      ((hcp q4 hq4p (by omega)).pow_right e4)
  have hM_pos : 0 < M := by
    have := hq1p.pos; have := hq2p.pos; have := hq3p.pos; have := hq4p.pos; positivity
  have hsig1155 : σ 1 1155 = 2304 := by
    have h1 : σ 1 (3 * 5 * 7 * 11) = σ 1 3 * σ 1 5 * σ 1 7 * σ 1 11 := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    have h3 : σ 1 3 = 4 := by simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : (3 : ℕ).Prime) (i := 1)
    have h5 : σ 1 5 = 6 := by simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : (5 : ℕ).Prime) (i := 1)
    have h7 : σ 1 7 = 8 := by simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : (7 : ℕ).Prime) (i := 1)
    have h11 : σ 1 11 = 12 := by simpa using ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : (11 : ℕ).Prime) (i := 1)
    rw [show (1155 : ℕ) = 3 * 5 * 7 * 11 by norm_num, h1, h3, h5, h7, h11]
  have hsig_n : σ 1 n = 2304 * σ 1 M := by
    dsimp [n]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsig1155]
  have hAb : 2 * n < σ 1 n := by
    have h := hw.1
    unfold Nat.Abundant at h
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hAbQ : (2 : ℚ) < (2304 / 1155 : ℚ) * ((σ 1 M : ℚ) / (M : ℚ)) := by
    have h1 : (2 : ℚ) * (1155 * (M : ℚ)) < 2304 * (σ 1 M : ℚ) := by
      have : 2 * (1155 * M) < 2304 * σ 1 M := by rwa [← hsig_n]
      have hq : ((2 * (1155 * M) : ℕ) : ℚ) < ((2304 * σ 1 M : ℕ) : ℚ) := Nat.cast_lt.mpr this
      push_cast at hq; linarith
    have hMposQ : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
    rw [mul_div_assoc', lt_div_iff₀ hMposQ]
    linarith
  have hq2_ge : 1249 ≤ q2 := prim_gap_check 1238 1249 gap_q2 hq2p (by omega)
  have hq2_lt : q2 < 1675 := by
    by_contra hge; push Not at hge
    have hrat := sigma_4_lt (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4)
      hq1p hq2p hq3p hq4p h12 h23 h34
      (a1 := 1237) (a2 := 1675) (a3 := 1675) (a4 := 1675)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hq1lo hge (by omega) (by omega)
    have h2' : (2 : ℚ) < (2304 / 1155 : ℚ) *
        (((1237 : ℚ) / (1237 - 1)) * ((1675 : ℚ) / (1675 - 1)) *
         ((1675 : ℚ) / (1675 - 1)) * ((1675 : ℚ) / (1675 - 1))) :=
      lt_trans hAbQ (mul_lt_mul_of_pos_left hrat (by norm_num))
    norm_num at h2'
  have hq3_ge : 1259 ≤ q3 := prim_gap_check 1250 1259 gap_q3 hq3p (by omega)
  have hq3_lt : q3 < 2019 := by
    by_contra hge; push Not at hge
    have hrat := sigma_4_lt (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4)
      hq1p hq2p hq3p hq4p h12 h23 h34
      (a1 := 1237) (a2 := 1249) (a3 := 2019) (a4 := 2019)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hq1lo hq2_ge hge (by omega)
    have h2' : (2 : ℚ) < (2304 / 1155 : ℚ) *
        (((1237 : ℚ) / (1237 - 1)) * ((1249 : ℚ) / (1249 - 1)) *
         ((2019 : ℚ) / (2019 - 1)) * ((2019 : ℚ) / (2019 - 1))) :=
      lt_trans hAbQ (mul_lt_mul_of_pos_left hrat (by norm_num))
    norm_num at h2'
  have hq4_ge : 1277 ≤ q4 := prim_gap_check 1260 1277 gap_q4 hq4p (by omega)
  have hq4_lt : q4 < 5090 := by
    by_contra hge; push Not at hge
    have hrat := sigma_4_lt (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4)
      hq1p hq2p hq3p hq4p h12 h23 h34
      (a1 := 1237) (a2 := 1249) (a3 := 1259) (a4 := 5090)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hq1lo hq2_ge hq3_ge hge
    have h2' : (2 : ℚ) < (2304 / 1155 : ℚ) *
        (((1237 : ℚ) / (1237 - 1)) * ((1249 : ℚ) / (1249 - 1)) *
         ((1259 : ℚ) / (1259 - 1)) * ((5090 : ℚ) / (5090 - 1))) :=
      lt_trans hAbQ (mul_lt_mul_of_pos_left hrat (by norm_num))
    norm_num at h2'
  have hgap2 : q2 + 2 ≤ q3 := by obtain ⟨k2, hk2⟩ := hodd2; obtain ⟨k3, hk3⟩ := hodd3; omega
  set E := σ 1 n - 2 * n
  have hM_odd : Odd M :=
    Odd.mul (Odd.mul (Odd.mul hodd1.pow hodd2.pow) hodd3.pow) hodd4.pow
  have hE_eq : E = 6 * (384 * σ 1 M - 385 * M) := by
    have h1 : σ 1 n = 6 * (384 * σ 1 M) := by rw [hsig_n]; ring
    have h2 : 2 * n = 6 * (385 * M) := by dsimp [n]; ring
    dsimp [E]; omega
  have hE_mod : E % 12 = 6 := by
    rw [hE_eq]; obtain ⟨t, ht⟩ := hM_odd
    have hsub_ge : 385 * M ≤ 384 * σ 1 M := by omega
    have hpos_k : 0 < 384 * σ 1 M - 385 * M := by omega
    have : (384 * σ 1 M - 385 * M) % 2 = 1 := by omega
    omega
  have hE_ge6 : 6 ≤ E := by omega
  have hM_sum_div : ∑ d ∈ M.properDivisors, d = σ 1 M - M := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have hM_big : 1237 ≤ M := by
    have h1 : 1237 ≤ q1 ^ e1 := le_trans hq1lo (le_trans (by simp) (Nat.pow_le_pow_right hq1p.pos he1))
    have h2 : 1 ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq2p.pos _) (pow_pos hq3p.pos _)) (pow_pos hq4p.pos _)
    calc 1237 ≤ q1 ^ e1 := by omega
      _ = q1 ^ e1 * 1 := by ring
      _ ≤ q1 ^ e1 * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_left _ h2
      _ = M := by dsimp [M]; ring
  have h1d : q1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self q1 he1.ne') _) _) _
  have h2d : q2 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q2 he2.ne') _) _) _
  have h3d : q3 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q3 he3.ne') _) _
  have h4d : q4 ∣ M := dvd_mul_of_dvd_right (dvd_pow_self q4 he4.ne') _
  have hq4_le_M : q4 ≤ M := by
    have h1 : 1 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq1p.pos _) (pow_pos hq2p.pos _)) (pow_pos hq3p.pos _)
    have h4 : q4 ≤ q4 ^ e4 := le_trans (by simp) (Nat.pow_le_pow_right hq4p.pos he4)
    calc q4 ≤ q4 ^ e4 := h4
      _ = 1 * q4 ^ e4 := by ring
      _ ≤ (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 := Nat.mul_le_mul_right _ h1
  let baseSet : Finset ℕ := {1, q1, q2, q3}
  have hbase_sub : baseSet ⊆ M.properDivisors := by
    intro s hs; simp only [baseSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd M, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨h1d, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨h2d, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨h3d, by omega⟩
  by_cases hE_low : E ≤ 4 * q2 + 6 * q3 + 2
  · have hE_rep : ∃ c0 c1 c2 c3 c4 : ℕ, goodFull c0 ∧ goodProp c1 ∧ goodProp c2 ∧ goodProp c3 ∧
        goodProp c4 ∧ E = c0 + c1 * q1 + c2 * q2 + c3 * q3 + c4 * q4 := by
      by_cases hEs : E ≤ 1157
      · exact ⟨E, 0, 0, 0, 0, by unfold goodFull; omega, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
      · by_cases hgap : 12 ≤ q3 - q1
        · obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, heq⟩ :=
            cover_low_gap (by omega) (by omega) h12 h23 (by omega) (by omega) hgap (by omega) hE_low
          exact ⟨c0, c1, c2, c3, 0, hc0, hc1, hc2, hc3, ⟨by omega, by omega⟩, by omega⟩
        · exact close_dispatch_l4 hq1p hq2p hq3p hq4p he1 he2 he3 he4 hq1lo hq1hi h12 h23 h34 (by omega) hodd4 hlt hM_pos hsig_n hE_mod (show 1158 ≤ E by omega) hE_low
    obtain ⟨c0, c1, c2, c3, c4, hc0, hc1, hc2, hc3, hc4, hE_eq'⟩ := hE_rep
    let coeff : ℕ → ℕ := fun d =>
      if d = 1 then c0 else if d = q1 then c1 else if d = q2 then c2
      else if d = q3 then c3 else if d = q4 then c4 else 0
    have hq4_lt_M : q4 < M := by
      have h1 : q1 ≤ q1 ^ e1 := le_trans (by simp) (Nat.pow_le_pow_right hq1p.pos he1)
      have h2 : 1 ≤ q2 ^ e2 * q3 ^ e3 := Nat.mul_pos (pow_pos hq2p.pos _) (pow_pos hq3p.pos _)
      have h4 : q4 ≤ q4 ^ e4 := le_trans (by simp) (Nat.pow_le_pow_right hq4p.pos he4)
      have h123 : q1 ≤ q1 ^ e1 * (q2 ^ e2 * q3 ^ e3) :=
        calc q1 ≤ q1 ^ e1 := h1
          _ = q1 ^ e1 * 1 := by ring
          _ ≤ q1 ^ e1 * (q2 ^ e2 * q3 ^ e3) := Nat.mul_le_mul_left _ h2
      calc q4 = 1 * q4 := by ring
        _ < q1 * q4 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ ≤ (q1 ^ e1 * (q2 ^ e2 * q3 ^ e3)) * q4 ^ e4 := Nat.mul_le_mul h123 h4
        _ = M := by dsimp [M]; ring
    let bs5 : Finset ℕ := {1, q1, q2, q3, q4}
    have hbs5_sub : bs5 ⊆ M.properDivisors := by
      intro s hs; simp only [bs5, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd M, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨h1d, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨h2d, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨h3d, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨h4d, hq4_lt_M⟩
    refine hw.2 (pseudoperfect_of_coeffs hM_pos hcop hAb coeff (fun d _ => by
      dsimp [coeff]; split_ifs
      · exact hc0
      · exact goodProp_sub hc1
      · exact goodProp_sub hc2
      · exact goodProp_sub hc3
      · exact goodProp_sub hc4
      · unfold goodFull; omega) ?_)
    have hsplit := Finset.sum_sdiff hbs5_sub (f := fun d => coeff d * d)
    have hrest : ∑ d ∈ M.properDivisors \ bs5, coeff d * d = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hnb := (Finset.mem_sdiff.mp hd).2
        simp only [bs5, Finset.mem_insert, Finset.mem_singleton, not_or] at hnb
        simp [coeff, hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.1, hnb.2.2.2.2]
    have hb5 : ∑ d ∈ bs5, coeff d * d = c0 + c1 * q1 + c2 * q2 + c3 * q3 + c4 * q4 := by
      dsimp [bs5]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      simp [coeff, show q1 ≠ 1 by omega, show q2 ≠ 1 by omega, show q2 ≠ q1 by omega,
        show q3 ≠ 1 by omega, show q3 ≠ q1 by omega, show q3 ≠ q2 by omega,
        show q4 ≠ 1 by omega, show q4 ≠ q1 by omega, show q4 ≠ q2 by omega,
        show q4 ≠ q3 by omega]; ring
    rw [← hsplit, hrest, zero_add, hb5, ← hE_eq']
  have hE_high_lo : 4 * q2 + 6 * q3 + 3 ≤ E := by omega
  have hM_ratio_ub : (σ 1 M : ℚ) / (M : ℚ) < 201 / 200 := by
    have hrat := sigma_4_lt (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4)
      hq1p hq2p hq3p hq4p h12 h23 h34
      (a1 := 1237) (a2 := 1249) (a3 := 1259) (a4 := 1277)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hq1lo hq2_ge hq3_ge hq4_ge
    calc (σ 1 M : ℚ) / (M : ℚ) < _ := hrat
      _ < 201 / 200 := by norm_num
  have hE_ub : E ≤ 1136 * (σ 1 M - M) - 3 := by
    have hrat : (200 : ℚ) * (σ 1 M : ℚ) < 201 * (M : ℚ) := by
      have hMposQ : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
      have := (div_lt_iff₀ hMposQ).mp hM_ratio_ub; linarith
    have hnat : 200 * σ 1 M < 201 * M := by
      have hq : ((200 * σ 1 M : ℕ) : ℚ) < ((201 * M : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_lt.mp hq
    have hsig_ge : M ≤ σ 1 M := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      exact Nat.le_add_left _ _
    omega
  let extraSet : Finset ℕ := M.properDivisors \ baseSet
  let extraList : List ℕ := extraSet.sort (· ≤ ·)
  have hbase_sum : ∑ d ∈ baseSet, d = 1 + q1 + q2 + q3 := by
    dsimp [baseSet]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]; omega
  have hextra_nodup : extraList.Nodup := Finset.sort_nodup _ _
  have hextra_sum : extraList.sum = ∑ d ∈ extraSet, d := by
    have h1 := List.sum_toFinset id hextra_nodup
    rw [List.map_id] at h1
    have hset' : extraList.toFinset = extraSet := by
      ext x; exact List.mem_toFinset.trans (Finset.mem_sort (· ≤ ·))
    rw [← hset']; exact h1.symm
  have htotal_sum : (1 + q1 + q2 + q3) + extraList.sum = σ 1 M - M := by
    rw [← hbase_sum, hextra_sum, ← hM_sum_div, add_comm]
    simpa [extraSet] using Finset.sum_sdiff hbase_sub (f := id)
  have hextra_gap : ∀ i : ℕ, ∀ hi : i < extraList.length,
      2 * extraList[i] + (4 * q2 + 6 * q3 + 3) + 3 ≤
        1136 * ((1 + q1 + q2 + q3) + (extraList.take i).sum) := by
    intro i hi
    set d := extraList[i]
    have hd_mem_extra : d ∈ extraSet := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hd_prop : d ∈ M.properDivisors := (Finset.mem_sdiff.mp hd_mem_extra).1
    have hd_not_base : d ∉ baseSet := (Finset.mem_sdiff.mp hd_mem_extra).2
    have hd_ne : d ≠ 1 ∧ d ≠ q1 ∧ d ≠ q2 ∧ d ≠ q3 := by
      simp only [baseSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not_base
      exact hd_not_base
    have hdiv_g := div_gap_4 hq1p hq2p hq3p hq4p he1 he2 he3 he4
      (by omega) (by omega) h12 h23 h34 (by omega) (by omega) (by omega) hd_prop hd_ne
    have hpw_lt : extraList.Pairwise (· < ·) :=
      (hextra_nodup.and (Finset.pairwise_sort extraSet (· ≤ ·))).imp fun h => lt_of_le_of_ne h.2 h.1
    have hfilt_sub : M.properDivisors.filter (· < d) ⊆ baseSet ∪ (extraList.take i).toFinset := by
      intro x hx
      have ⟨hxp, hxlt⟩ := Finset.mem_filter.mp hx
      by_cases hxb : x ∈ baseSet
      · exact Finset.mem_union_left _ hxb
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        have hxe : x ∈ extraList := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨hxp, hxb⟩)
        obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hxe
        have hji : j < i := by
          by_contra hge; push_neg at hge
          by_cases heqji : j = i
          · subst heqji; exact absurd hxlt (by simp [d, hxj])
          · have hlt' := List.pairwise_iff_getElem.mp hpw_lt i j hi hj (by omega)
            rw [hxj] at hlt'; omega
        exact List.mem_take_iff_getElem.mpr ⟨j, by simp [hji]; omega, hxj⟩
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hfilt_sub (fun _ _ _ => Nat.zero_le _)
    have hdisj_u : Disjoint baseSet (extraList.take i).toFinset := by
      rw [Finset.disjoint_left]; intro x hxb hxt
      exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hxt)))).2 hxb
    have htake_sum : ∑ x ∈ (extraList.take i).toFinset, id x = (extraList.take i).sum := by
      have h1 := List.sum_toFinset id (l := extraList.take i) (hextra_nodup.take (i := i))
      simpa only [List.map_id] using h1
    rw [Finset.sum_union hdisj_u, show ∑ x ∈ baseSet, id x = 1 + q1 + q2 + q3 from hbase_sum,
      htake_sum] at hsum_le
    have := le_trans hdiv_g (Nat.mul_le_mul_left 1136 hsum_le)
    omega
  have hE_hi : E ≤ 1136 * ((1 + q1 + q2 + q3) + extraList.sum) - 3 := by rw [htotal_sum]; exact hE_ub
  obtain ⟨cs, r, hclen, hcs_good, hr_lo, hr_hi, hE_split⟩ :=
    cover_list_ind hextra_gap hE_high_lo hE_hi
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hr_eq⟩ :=
    cover_base3_high (by omega) (by omega) h12 h23 (by omega) (by omega) hgap2 hr_lo hr_hi
  let coeffExtra : ℕ → ℕ := fun d =>
    (List.zip extraList cs).find? (fun p => p.1 == d) |>.map Prod.snd |>.getD 0
  let coeff : ℕ → ℕ := fun d =>
    if d = 1 then c0 else if d = q1 then c1 else if d = q2 then c2
    else if d = q3 then c3 else coeffExtra d
  have hset : extraList.toFinset = extraSet := by ext x; simp [extraList]
  have hsum_zip : ∑ d ∈ extraSet, coeffExtra d * d = (List.zipWith (· * ·) cs extraList).sum := by
    have haux : ∀ (L C : List ℕ), L.Nodup → L.length = C.length →
        (∑ d ∈ L.toFinset, ((List.zip L C).find? (fun p => p.1 == d) |>.map Prod.snd |>.getD 0) * d) =
        (List.zipWith (· * ·) C L).sum := by
      intro L C hnd hlen
      induction L generalizing C with
      | nil => cases C <;> simp
      | cons a Ls ih =>
        cases C with
        | nil => simp at hlen
        | cons c Cs =>
          rw [List.nodup_cons] at hnd
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1])]
          have ha : ((List.zip (a :: Ls) (c :: Cs)).find? (fun p => p.1 == a) |>.map Prod.snd |>.getD 0) = c := by simp
          have hsum_rest : ∑ d ∈ Ls.toFinset,
              ((List.zip (a :: Ls) (c :: Cs)).find? (fun p => p.1 == d) |>.map Prod.snd |>.getD 0) * d =
              ∑ d ∈ Ls.toFinset,
              ((List.zip Ls Cs).find? (fun p => p.1 == d) |>.map Prod.snd |>.getD 0) * d :=
            Finset.sum_congr rfl fun d hd => by
              have hne : a ≠ d := fun h => hnd.1 (h ▸ List.mem_toFinset.mp hd)
              simp [hne]
          rw [ha, hsum_rest, ih Cs hnd.2 hlen]
          simp [List.zipWith_cons_cons]
    rw [← hset]; exact haux extraList cs hextra_nodup hclen.symm
  have hgood_extra : ∀ d ∈ extraSet, goodFull (coeffExtra d) := by
    have haux : ∀ (L C : List ℕ), L.Nodup → L.length = C.length → (∀ c ∈ C, goodProp c) →
        ∀ d ∈ L.toFinset, goodFull (((List.zip L C).find? (fun p => p.1 == d) |>.map Prod.snd |>.getD 0)) := by
      intro L C hnd hlen hcg
      induction L generalizing C with
      | nil => simp
      | cons a Ls ih =>
        cases C with
        | nil => simp at hlen
        | cons c Cs =>
          rw [List.nodup_cons] at hnd
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          intro d hd
          by_cases hda : d = a
          · subst hda; simp; exact goodProp_sub (hcg c (by simp))
          · simp only [List.zip_cons_cons, List.find?_cons, show (a == d) = false by simp [Ne.symm hda]]
            exact ih Cs hnd.2 hlen (fun z hz => hcg z (by simp [hz])) d
              ((Finset.mem_insert.mp (by rwa [List.toFinset_cons] at hd)).resolve_left hda)
    intro d hd; rw [← hset] at hd
    exact haux extraList cs hextra_nodup hclen.symm hcs_good d hd
  have hcoeff_good : ∀ d ∈ M.properDivisors, goodFull (coeff d) := by
    intro d hd; dsimp [coeff]; split_ifs with h1 h2 h3 h4
    · exact hc0
    · exact goodProp_sub hc1
    · exact goodProp_sub hc2
    · exact goodProp_sub hc3
    · exact hgood_extra d (Finset.mem_sdiff.mpr ⟨hd, by simp [baseSet, h1, h2, h3, h4]⟩)
  have hcoeff_sum : ∑ d ∈ M.properDivisors, coeff d * d = E := by
    have hsplit := Finset.sum_sdiff hbase_sub (f := fun d => coeff d * d)
    have hb : ∑ d ∈ baseSet, coeff d * d = c0 + c1 * q1 + c2 * q2 + c3 * q3 := by
      dsimp [baseSet]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      simp [coeff, show q1 ≠ 1 by omega, show q2 ≠ 1 by omega, show q2 ≠ q1 by omega,
        show q3 ≠ 1 by omega, show q3 ≠ q1 by omega, show q3 ≠ q2 by omega]; ring
    have he : ∑ d ∈ extraSet, coeff d * d = ∑ d ∈ extraSet, coeffExtra d * d :=
      Finset.sum_congr rfl fun d hd => by
        have hnb := (Finset.mem_sdiff.mp hd).2
        simp only [baseSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hnb
        simp [coeff, hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2]
    calc ∑ d ∈ M.properDivisors, coeff d * d
        = (∑ d ∈ extraSet, coeff d * d) + (∑ d ∈ baseSet, coeff d * d) := by simpa [extraSet] using hsplit.symm
      _ = (List.zipWith (· * ·) cs extraList).sum + r := by rw [he, hsum_zip, hb, ← hr_eq]
      _ = E := by omega
  exact hw.2 (pseudoperfect_of_coeffs hM_pos hcop hAb coeff hcoeff_good hcoeff_sum)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1.H2 := by
  intro xs ys hupper ⟨hs, ht, hlen⟩ ⟨hp, hpw⟩ n hlt hw hproper
  cases xs with
  | nil => simp at hs
  | cons x0 xs =>
    cases xs with
    | nil => simp at hs
    | cons x1 xs =>
      cases xs with
      | nil => simp at hs
      | cons x2 xs =>
        cases xs with
        | nil => simp at hs
        | cons x3 xs =>
          cases xs with
          | cons _ _ => simp at hs
          | nil =>
            cases ys with
            | nil => simp at hlen
            | cons y1 ys =>
              cases ys with
              | nil => simp at hlen
              | cons y2 ys =>
                cases ys with
                | nil => simp at hlen
                | cons y3 ys =>
                  cases ys with
                  | nil => simp at hlen
                  | cons y4 ys =>
                    cases ys with
                    | cons _ _ => simp at hlen
                    | nil =>
                      simp only [List.forall₂_cons, List.forall₂_nil_left_iff, true_implies] at hs
                      rcases hs with ⟨⟨_, h3, _, h3f⟩, ⟨_, h5, _, h5f⟩, ⟨_, h7, _, h7f⟩, ⟨_, h11, _, h11f⟩, _⟩
                      have hx0 : x0 = (3, 1) := Prod.ext h3.symm h3f.symm
                      have hx1 : x1 = (5, 1) := Prod.ext h5.symm h5f.symm
                      have hx2 : x2 = (7, 1) := Prod.ext h7.symm h7f.symm
                      have hx3 : x3 = (11, 1) := Prod.ext h11.symm h11f.symm
                      subst hx0 hx1 hx2 hx3
                      simp only [List.foldr_cons, List.foldr_nil, and_true] at ht
                      obtain ⟨hq1lo, _, hq1p, hodd1, he1, hq2lo, _, hq2p, hodd2, he2,
                        hq3lo, _, hq3p, hodd3, he3, hq4lo, _, hq4p, hodd4, he4⟩ := ht
                      have hq1_lt : y1.1 < 1321 := hupper.resolve_left (by decide) y1 (by simp)
                      have hn_eq : n = 1155 * (y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2) := by
                        dsimp only [n]
                        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                          List.prod_cons, List.prod_nil, mul_one]
                        ring
                      rw [hn_eq] at hlt hw
                      have hq1_min : 1237 ≤ y1.1 :=
                        prim_gap_check 1237 1237 gap_q1_lo hq1p hq1lo
                      have hq1_max : y1.1 ≤ 1319 := by
                        by_contra hgt; push_neg at hgt
                        exact gap_q1_hi y1.1 (by omega) hq1_lt hq1p
                      exact close_1155_band hq1p hq2p hq3p hq4p he1 he2 he3 he4
                        hq1_min hq1_max (by omega) (by omega) (by omega) hodd1 hodd2 hodd3 hodd4 hlt hw
