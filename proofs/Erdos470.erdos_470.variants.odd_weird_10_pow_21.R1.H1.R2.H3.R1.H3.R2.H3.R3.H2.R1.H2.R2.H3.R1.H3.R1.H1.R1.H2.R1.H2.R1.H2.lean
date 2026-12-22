import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R2.H3.R1.H4_R1_H4_R1_H4
-- Credit: @dr-jun
-- Proof: Subset-sum completeness for n = 1155 * R, R = 1327^e * q0^f0 * q1^f1 * q2^f2
-- (e, f0, f1, f2 >= 1, odd primes 1455 <= q0 < q1 < q2).
--   1. Primality forces 1459 <= q0, 1471 <= q1, 1481 <= q2; abundance (385*R < 384*sigma(R))
--      gives q0 <= 1622, q1 <= 1721, q2 <= 2078.
--   2. Excess E = sigma(n) - 2*n satisfies E >= 6, E % 12 = 6, and
--      E <= 1149 * (sigma(R) - R) - 10000.
--   3. Subset sums of 1155.properDivisors cover [0, 1149] \ {2, 1147}, and 1155.divisors
--      cover [0, 2304] \ {2, 1147, 1150, 1151, 1152, 1153, 1154, 1157, 2302}.
--      - If E <= 2304: E % 12 = 6 avoids all 9 missing sums of 1155.divisors.
--      - If 2305 <= E < 5311: 1155.divisors U 1327*pdivs(1155) U {q0, q1} covers [2305, 5310].
--      - If E >= 5311: 1155.divisors U 1327*pdivs(1155) U q0*pdivs(1155) covers
--        [5311, 1145*1327 + 1148*q0] >= [5311, 1149*(1 + 1327 + q0) - 10000].
--        Every proper divisor r | R with r > q0 satisfies r <= 570 * sum_{d|R, d<r} d, so
--        greedy folding with pdivs(1155)*r covers [5311, 1149*(sigma(R) - R) - 10000].
--   4. Thus n is pseudoperfect, contradicting n.Weird.

namespace Erdos470_1155_1327

private def SubSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ d ∈ T, d = x

private lemma subSum_zero (S : Finset ℕ) : SubSum S 0 :=
  ⟨∅, Finset.empty_subset S, Finset.sum_empty⟩

private lemma subSum_singleton {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : SubSum S a :=
  ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.sum_singleton id a⟩

private lemma subSum_symm {S : Finset ℕ} {x : ℕ} (h : SubSum S x) :
    SubSum S ((∑ d ∈ S, d) - x) := by
  rcases h with ⟨T, hT, rfl⟩
  refine ⟨S \ T, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hT (f := id)
  simp only [id_eq] at hadd
  omega

private lemma subSum_insert {S : Finset ℕ} {a x : ℕ} (_ha : a ∉ S) :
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

private lemma subSum_step_inner18 {S : Finset ℕ} {a b : ℕ} (ha : a ∉ S)
    (hS : ∀ y, 18 ≤ y → y ≤ b - 18 → SubSum S y)
    (ha_hi : a + 35 ≤ b) :
    ∀ y, 18 ≤ y → y ≤ b + a - 18 → SubSum (insert a S) y := by
  intro y hlo hhi
  by_cases hA : y ≤ b - 18
  · exact subSum_insert ha (hS y hlo hA)
  · have := subSum_insert_add ha (hS (y - a) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this

private def findSub : List ℕ → ℕ → Option (List ℕ)
  | _, 0 => some []
  | [], _ => none
  | a :: t, s =>
    match if a ≤ s then findSub t (s - a) else none with
    | some r => some (a :: r)
    | none => findSub t s

private lemma findSub_sound : ∀ {xs : List ℕ} {s : ℕ} {r : List ℕ},
    findSub xs s = some r → r.Sublist xs ∧ r.sum = s
  | _, 0, r, h => by
    unfold findSub at h
    cases h
    exact ⟨List.nil_sublist _, rfl⟩
  | [], _ + 1, _, h => by simp [findSub] at h
  | a :: t, s + 1, r, h => by
    simp only [findSub] at h
    by_cases hle : a ≤ s + 1
    · simp only [hle, ↓reduceIte] at h
      cases h' : findSub t (s + 1 - a) with
      | some r' =>
        simp only [h'] at h
        cases h
        obtain ⟨hs, hsum⟩ := findSub_sound h'
        exact ⟨List.Sublist.cons_cons a hs, by simp [hsum]; omega⟩
      | none =>
        simp only [h'] at h
        obtain ⟨hs, hsum⟩ := findSub_sound h
        exact ⟨List.Sublist.cons a hs, hsum⟩
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨hs, hsum⟩ := findSub_sound h
      exact ⟨List.Sublist.cons a hs, hsum⟩

private lemma subSum_of_findSub {xs : List ℕ} {s : ℕ} (hn : xs.Nodup)
    (h : (findSub xs s).isSome) : SubSum xs.toFinset s := by
  cases hf : findSub xs s with
  | none => simp [hf] at h
  | some r =>
    obtain ⟨hsub, hsum⟩ := findSub_sound hf
    have hrn : r.Nodup := hn.sublist hsub
    refine ⟨r.toFinset, ?_, ?_⟩
    · intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hsub.subset hx
    · rw [← hsum]
      clear h hf hsub hsum hn
      induction r with
      | nil => simp
      | cons a t ih =>
        have ⟨ha, ht⟩ := List.nodup_cons.mp hrn
        rw [List.toFinset_cons, Finset.sum_insert (by simp [ha]), ih ht, List.sum_cons]

private def pdivs1155 : Finset ℕ :=
  {1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385}

private lemma divs1155_eq : (1155 : ℕ).divisors = insert 1155 pdivs1155 := by
  ext d
  simp only [Nat.mem_divisors, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true]
  constructor
  · intro hd
    have hfactor : ∀ {p m : ℕ}, p.Prime → p.Coprime m → d ∣ p * m →
        ∃ a b, (a = 1 ∨ a = p) ∧ b ∣ m ∧ d = a * b := by
      intro p m hp hcop hpm
      by_cases hpd : p ∣ d
      · obtain ⟨b, rfl⟩ := hpd
        have hb : b ∣ m := (mul_dvd_mul_iff_left hp.ne_zero).mp hpm
        exact ⟨p, b, Or.inr rfl, hb, rfl⟩
      · have hcp : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
        exact ⟨1, d, Or.inl rfl, hcp.symm.dvd_of_dvd_mul_left hpm, (one_mul d).symm⟩
    have hd' : d ∣ 3 * (5 * (7 * 11)) := by convert hd using 1
    obtain ⟨a3, d1, h3, hd1, rfl⟩ := hfactor (by norm_num) (by decide) hd'
    obtain ⟨a5, d2, h5, hd2, rfl⟩ :=
      (by
        by_cases h : 5 ∣ d1
        · obtain ⟨b, rfl⟩ := h
          exact ⟨5, b, Or.inr rfl, (mul_dvd_mul_iff_left (by norm_num : (5 : ℕ) ≠ 0)).mp hd1, rfl⟩
        · exact ⟨1, d1, Or.inl rfl, ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd1, (one_mul d1).symm⟩ :
        ∃ a b, (a = 1 ∨ a = 5) ∧ b ∣ 7 * 11 ∧ d1 = a * b)
    obtain ⟨a7, d3, h7, hd3, rfl⟩ :=
      (by
        by_cases h : 7 ∣ d2
        · obtain ⟨b, rfl⟩ := h
          exact ⟨7, b, Or.inr rfl, (mul_dvd_mul_iff_left (by norm_num : (7 : ℕ) ≠ 0)).mp hd2, rfl⟩
        · exact ⟨1, d2, Or.inl rfl, ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd2, (one_mul d2).symm⟩ :
        ∃ a b, (a = 1 ∨ a = 7) ∧ b ∣ 11 ∧ d2 = a * b)
    have h11 : d3 = 1 ∨ d3 = 11 := (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hd3
    rcases h3 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h7 with rfl | rfl <;> rcases h11 with rfl | rfl <;> decide
  · intro hd
    have hall : ∀ x ∈ insert 1155 pdivs1155, x ∣ 1155 := by decide
    exact hall d hd

private lemma pdivs1155_eq : pdivs1155 = (1155 : ℕ).properDivisors := by
  have hpd : (1155 : ℕ).properDivisors = (1155 : ℕ).divisors.erase 1155 := by
    ext d; simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hlt⟩; exact ⟨ne_of_lt hlt, hd, by norm_num⟩
    · rintro ⟨hne, hd, _⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (by norm_num) hd) hne⟩
  rw [hpd, divs1155_eq]; decide

private lemma pdivs1155_sum : ∑ d ∈ pdivs1155, d = 1149 := by decide

private lemma subSum_pdivs1155 {x : ℕ} (hx : x ≤ 1149) (h2 : x ≠ 2) (h1147 : x ≠ 1147) :
    SubSum pdivs1155 x := by
  let S0L : List ℕ := [11, 7, 5, 3, 1]
  let S0 : Finset ℕ := S0L.toFinset
  have hS0 : ∀ y, y ≤ 27 → y ≠ 2 → y ≠ 25 → SubSum S0 y := by
    intro y hy h2' h25
    have hcov : ∀ z ≤ 27, z ≠ 2 → z ≠ 25 → (findSub S0L z).isSome := by decide
    exact subSum_of_findSub (by decide : S0L.Nodup) (hcov y hy h2' h25)
  have h1 := subSum_step_gap2 (S := S0) (a := 15) (b := 27) (by decide) hS0 (by omega) (by omega)
  have h2' := subSum_step_gap2 (S := insert 15 S0) (a := 21) (b := 42) (by decide) h1 (by omega) (by omega)
  have h3 := subSum_step_gap2 (S := insert 21 (insert 15 S0)) (a := 33) (b := 63) (by decide) h2' (by omega) (by omega)
  have h4 := subSum_step_gap2 (S := insert 33 (insert 21 (insert 15 S0))) (a := 35) (b := 96) (by decide) h3 (by omega) (by omega)
  have h5 := subSum_step_gap2 (S := insert 35 (insert 33 (insert 21 (insert 15 S0)))) (a := 55) (b := 131) (by decide) h4 (by omega) (by omega)
  have h6 := subSum_step_gap2 (S := insert 55 (insert 35 (insert 33 (insert 21 (insert 15 S0))))) (a := 77) (b := 186) (by decide) h5 (by omega) (by omega)
  have h7 := subSum_step_gap2 (S := insert 77 (insert 55 (insert 35 (insert 33 (insert 21 (insert 15 S0)))))) (a := 105) (b := 263) (by decide) h6 (by omega) (by omega)
  have h8 := subSum_step_gap2 (S := insert 105 (insert 77 (insert 55 (insert 35 (insert 33 (insert 21 (insert 15 S0))))))) (a := 165) (b := 368) (by decide) h7 (by omega) (by omega)
  have h9 := subSum_step_gap2 (S := insert 165 (insert 105 (insert 77 (insert 55 (insert 35 (insert 33 (insert 21 (insert 15 S0)))))))) (a := 231) (b := 533) (by decide) h8 (by omega) (by omega)
  have h10 := subSum_step_gap2 (S := insert 231 (insert 165 (insert 105 (insert 77 (insert 55 (insert 35 (insert 33 (insert 21 (insert 15 S0))))))))) (a := 385) (b := 764) (by decide) h9 (by omega) (by omega)
  have hset : insert 385 (insert 231 (insert 165 (insert 105 (insert 77 (insert 55 (insert 35 (insert 33 (insert 21 (insert 15 S0))))))))) = pdivs1155 := by decide
  rw [← hset]
  exact h10 x hx h2 h1147

private lemma subSum_divs1155 {x : ℕ} (hx : x ≤ 2304)
    (h2 : x ≠ 2) (h1147 : x ≠ 1147) (h1150 : x ≠ 1150) (h1151 : x ≠ 1151)
    (h1152 : x ≠ 1152) (h1153 : x ≠ 1153) (h1154 : x ≠ 1154) (h1157 : x ≠ 1157)
    (h2302 : x ≠ 2302) : SubSum (1155 : ℕ).divisors x := by
  rw [divs1155_eq]
  have hnot : (1155 : ℕ) ∉ pdivs1155 := by decide
  by_cases hle : x ≤ 1149
  · exact subSum_insert hnot (subSum_pdivs1155 hle h2 h1147)
  · have hge : 1155 ≤ x := by omega
    have := subSum_insert_add hnot (subSum_pdivs1155 (x := x - 1155) (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel hge] at this

private lemma subSum_divs1155_mod12 {x : ℕ} (hx : x ≤ 2304) (hmod : x % 12 = 6) :
    SubSum (1155 : ℕ).divisors x :=
  subSum_divs1155 hx (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma subSum_pdivs1155_ne1 {m : ℕ} (hm_lo : 3 ≤ m) (hm_hi : m ≤ 1148)
    (h4 : m ≠ 4) (h6 : m ≠ 6) (h9 : m ≠ 9) (h13 : m ≠ 13) (h17 : m ≠ 17)
    (h1131 : m ≠ 1131) (h1135 : m ≠ 1135) (h1139 : m ≠ 1139) (h1142 : m ≠ 1142)
    (h1144 : m ≠ 1144) (h1146 : m ≠ 1146) (h1147 : m ≠ 1147) :
    SubSum (pdivs1155.erase 1) m := by
  let S0L : List ℕ := [33, 21, 15, 11, 7, 5, 3]
  let S0 : Finset ℕ := S0L.toFinset
  have hS0_sub : S0 ⊆ pdivs1155.erase 1 := by decide
  have hS0_inner : ∀ y, 18 ≤ y → y ≤ 77 → SubSum S0 y := by
    intro y hlo hhi
    have hcov : ∀ z, 18 ≤ z → z ≤ 77 → (findSub S0L z).isSome := by decide
    exact subSum_of_findSub (by decide : S0L.Nodup) (hcov y hlo hhi)
  have h1 := subSum_step_inner18 (S := S0) (a := 35) (b := 95) (by decide) hS0_inner (by omega)
  have h2 := subSum_step_inner18 (S := insert 35 S0) (a := 55) (b := 130) (by decide) h1 (by omega)
  have h3 := subSum_step_inner18 (S := insert 55 (insert 35 S0)) (a := 77) (b := 185) (by decide) h2 (by omega)
  have h4' := subSum_step_inner18 (S := insert 77 (insert 55 (insert 35 S0))) (a := 105) (b := 262) (by decide) h3 (by omega)
  have h5 := subSum_step_inner18 (S := insert 105 (insert 77 (insert 55 (insert 35 S0)))) (a := 165) (b := 367) (by decide) h4' (by omega)
  have h6' := subSum_step_inner18 (S := insert 165 (insert 105 (insert 77 (insert 55 (insert 35 S0))))) (a := 231) (b := 532) (by decide) h5 (by omega)
  have h7 := subSum_step_inner18 (S := insert 231 (insert 165 (insert 105 (insert 77 (insert 55 (insert 35 S0)))))) (a := 385) (b := 763) (by decide) h6' (by omega)
  have hset : insert 385 (insert 231 (insert 165 (insert 105 (insert 77 (insert 55 (insert 35 S0)))))) = pdivs1155.erase 1 := by decide
  have hmid : ∀ y, 18 ≤ y → y ≤ 1130 → SubSum (pdivs1155.erase 1) y := by
    intro y hlo hhi; rw [← hset]; exact h7 y hlo hhi
  have hlo_fn : ∀ y, y ≤ 17 → y ≠ 1 → y ≠ 2 → y ≠ 4 → y ≠ 6 → y ≠ 9 → y ≠ 13 → y ≠ 17 →
      SubSum (pdivs1155.erase 1) y := by
    intro y hy h1' h2' h4'' h6'' h9' h13' h17'
    have hcases : y = 0 ∨ y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 8 ∨ y = 10 ∨
        y = 11 ∨ y = 12 ∨ y = 14 ∨ y = 15 ∨ y = 16 := by omega
    have hnodup : S0L.Nodup := by decide
    have hsub : SubSum S0 y := by
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact subSum_of_findSub hnodup (by decide)
    obtain ⟨T, hT, hsum⟩ := hsub
    exact ⟨T, hT.trans hS0_sub, hsum⟩
  by_cases hA : m ≤ 17
  · exact hlo_fn m hA (by omega) (by omega) h4 h6 h9 h13 h17
  · by_cases hB : m ≤ 1130
    · exact hmid m (by omega) hB
    · have hsum_ne1 : ∑ d ∈ pdivs1155.erase 1, d = 1148 := by decide
      have hsub := hlo_fn (1148 - m) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hsym := subSum_symm hsub
      rw [hsum_ne1] at hsym
      rwa [Nat.sub_sub_self hm_hi] at hsym

private lemma shift_ne1 {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 1148) :
    ∃ m, t ≤ m ∧ m ≤ t + 2 ∧ SubSum (pdivs1155.erase 1) m := by
  by_cases h1 : t ≤ 2
  · exact ⟨3, by omega, by omega, subSum_pdivs1155_ne1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h2 : 1146 ≤ t
  · exact ⟨1148, by omega, by omega, subSum_pdivs1155_ne1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  by_cases h3 : t = 4 ∨ t = 6 ∨ t = 9 ∨ t = 13 ∨ t = 17 ∨
      t = 1131 ∨ t = 1135 ∨ t = 1139 ∨ t = 1142 ∨ t = 1144
  · exact ⟨t + 1, by omega, by omega, subSum_pdivs1155_ne1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨t, le_rfl, by omega, subSum_pdivs1155_ne1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

private lemma fold_pdivs1155_step {D : Finset ℕ} {T r x : ℕ}
    (hr : 0 < r)
    (hgap : 2 * r + 15311 ≤ T)
    (hcov : ∀ y, 5311 ≤ y → y ≤ T - 10000 → SubSum D y)
    (hd : Disjoint D (pdivs1155.image (· * r)))
    (hx_lo : 5311 ≤ x) (hx_hi : x ≤ T + 1149 * r - 10000) :
    SubSum (D ∪ pdivs1155.image (· * r)) x := by
  have use_s : ∀ s : ℕ, s ≤ 1149 → s ≠ 2 → s ≠ 1147 →
      s * r + 5311 ≤ x → x ≤ s * r + (T - 10000) →
      SubSum (D ∪ pdivs1155.image (· * r)) x := by
    intro s hs h2 h1147 hlo hhi
    have hy := hcov (x - s * r) (by omega) (by omega)
    have hsD := subSum_image_mul hr (subSum_pdivs1155 hs h2 h1147)
    have hadd := subSum_union_add hd hy hsD
    rwa [Nat.sub_add_cancel (by omega)] at hadd
  by_cases h0 : x ≤ T - 10000
  · exact use_s 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : x ≤ r + (T - 10000)
  · exact use_s 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : x ≤ 3 * r + (T - 10000)
  · exact use_s 3 (by omega) (by omega) (by omega) (by omega) h3
  · set t := (x - 5311) / r
    have ht_lo : t * r ≤ x - 5311 := Nat.div_mul_le_self (x - 5311) r
    have ht_hi : x - 5311 < (t + 1) * r := by
      simpa only [mul_comm] using Nat.lt_mul_div_succ (x - 5311) hr
    have hrem : x - 5311 < t * r + r := by rwa [add_mul, one_mul] at ht_hi
    have ht_ge3 : 3 ≤ t := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    by_cases ht_hi_bd : t ≤ 1148
    · by_cases ht1147 : t = 1147
      · rw [ht1147] at ht_lo hrem
        exact use_s 1146 (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact use_s t (by omega) (by omega) ht1147 (by omega) (by omega)
    · have h1149 : 1149 * r ≤ x - 5311 :=
        (Nat.mul_le_mul_right r (by omega : 1149 ≤ t)).trans ht_lo
      exact use_s 1149 le_rfl (by omega) (by omega) (by omega) (by omega)

private lemma fold_sorted_pdivs1155 (base : Finset ℕ) (rs : List ℕ) (accSum T : ℕ)
    (hpos : ∀ r ∈ rs, 0 < r)
    (hpair : rs.Pairwise (· < ·))
    (hacc_lo : 2483 ≤ accSum)
    (hT_ge : 1149 * accSum ≤ T)
    (hdisj_base : ∀ r ∈ rs, Disjoint base (pdivs1155.image (· * r)))
    (hdisj_rs : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ →
      Disjoint (pdivs1155.image (· * r₁)) (pdivs1155.image (· * r₂)))
    (hstep : ∀ i (hi : i < rs.length),
      rs[i] ≤ 570 * (accSum + (rs.take i).sum))
    (hcov : ∀ y, 5311 ≤ y → y ≤ T - 10000 → SubSum base y) :
    ∀ y, 5311 ≤ y → y ≤ 1149 * (accSum + rs.sum) - 10000 →
      SubSum (base ∪ rs.foldr (fun r D => pdivs1155.image (· * r) ∪ D) ∅) y := by
  induction rs generalizing base accSum T with
  | nil =>
    intro y hy1 hy2
    simp only [List.sum_nil, add_zero, List.foldr_nil, Finset.union_empty] at hy2 ⊢
    exact hcov y hy1 (le_trans hy2 (Nat.sub_le_sub_right hT_ge 10000))
  | cons r rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hpos hdisj_base
    have hstep0 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.sum_nil, add_zero] at hstep0
    have hgap : 2 * r + 15311 ≤ T := by omega
    have hcov1 : ∀ y, 5311 ≤ y → y ≤ (T + 1149 * r) - 10000 →
        SubSum (base ∪ pdivs1155.image (· * r)) y := fun y hy1 hy2 =>
      fold_pdivs1155_step hpos.1 hgap hcov hdisj_base.1 hy1 hy2
    have hr_not_rest : ∀ r' ∈ rest, r' ≠ r := fun r' hr' =>
      ne_of_gt ((List.pairwise_cons.mp hpair).1 r' hr')
    have hdisj1 : ∀ r' ∈ rest,
        Disjoint (base ∪ pdivs1155.image (· * r)) (pdivs1155.image (· * r')) := fun r' hr' =>
      Finset.disjoint_union_left.mpr
        ⟨hdisj_base.2 r' hr', hdisj_rs r (by simp) r' (by simp [hr']) (hr_not_rest r' hr').symm⟩
    have hdisj_rest : ∀ r₁ ∈ rest, ∀ r₂ ∈ rest, r₁ ≠ r₂ →
        Disjoint (pdivs1155.image (· * r₁)) (pdivs1155.image (· * r₂)) :=
      fun r₁ h1 r₂ h2 hne => hdisj_rs r₁ (by simp [h1]) r₂ (by simp [h2]) hne
    have hstep_rest : ∀ i (hi : i < rest.length),
        rest[i] ≤ 570 * ((accSum + r) + (rest.take i).sum) := by
      intro i hi
      have h := hstep (i + 1) (by simp [hi])
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at h
      linarith
    have hres := ih (base ∪ pdivs1155.image (· * r)) (accSum + r) (T + 1149 * r)
      hpos.2 (List.pairwise_cons.mp hpair).2 (by omega) (by linarith) hdisj1 hdisj_rest hstep_rest hcov1
    intro y hy1 hy2
    have hbound : y ≤ 1149 * (accSum + r + rest.sum) - 10000 := by
      simp only [List.sum_cons] at hy2; rwa [add_assoc]
    obtain ⟨S, hS, rfl⟩ := hres y hy1 hbound
    refine ⟨S, hS.trans ?_, rfl⟩
    intro z hz
    simp only [List.foldr_cons, Finset.mem_union] at hz ⊢
    rcases hz with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private lemma coprime_disjoint_divs {r₁ r₂ : ℕ} (hcop1 : (1155 : ℕ).Coprime r₁)
    (hcop2 : (1155 : ℕ).Coprime r₂) (hne : r₁ ≠ r₂) (_hr₁ : 0 < r₁) (_hr₂ : 0 < r₂) :
    Disjoint ((1155 : ℕ).divisors.image (· * r₁)) ((1155 : ℕ).divisors.image (· * r₂)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨d2, hd2, heq⟩ := Finset.mem_image.mp hx2
  have hdvd1 : d1 ∣ 1155 := Nat.dvd_of_mem_divisors hd1
  have hdvd2 : d2 ∣ 1155 := Nat.dvd_of_mem_divisors hd2
  have h1 : d1 ∣ d2 := (hcop2.coprime_dvd_left hdvd1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d1 r₁)
  have h2 : d2 ∣ d1 := (hcop1.coprime_dvd_left hdvd2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right d2 r₂)
  have hdeq : d1 = d2 := Nat.dvd_antisymm h1 h2
  subst hdeq
  exact hne (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd1) heq.symm)

private lemma pdivs_subset_divs : pdivs1155 ⊆ (1155 : ℕ).divisors := by
  rw [divs1155_eq]; exact Finset.subset_insert _ _

private lemma sigma_1155_mul_R {R : ℕ} (hcop : (1155 : ℕ).Coprime R) :
    ∑ d ∈ (1155 * R).divisors, d = 2304 * ∑ d ∈ R.divisors, d := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have h1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
    rw [ArithmeticFunction.sigma_one_apply, divs1155_eq]; decide
  simp only [ArithmeticFunction.sigma_one_apply] at hm h1155 ⊢
  rw [hm, h1155]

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

private lemma factor_R {e f0 f1 f2 q0 q1 q2 d : ℕ}
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 1459 ≤ q0) (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hdvd : d ∣ 1327 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2) :
    ∃ a b c m : ℕ, a ≤ e ∧ b ≤ f0 ∧ c ≤ f1 ∧ m ≤ f2 ∧
      d = 1327 ^ a * q0 ^ b * q1 ^ c * q2 ^ m := by
  set R := 1327 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hp1327 : Nat.Prime 1327 := by norm_num
  have hq0_pos : 0 < q0 := by omega
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hRpos : 0 < R := by positivity
  have hd0 : d ≠ 0 := fun h => by subst h; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) hRpos.ne'
  have hle_fac := (Nat.factorization_le_iff_dvd hd0 hRpos.ne').mpr hdvd
  have h1327_ne : (1327 : ℕ) ≠ 0 := by norm_num
  have hRf : ∀ p, R.factorization p =
      (if p = 1327 then e else 0) + (if p = q0 then f0 else 0) +
      (if p = q1 then f1 else 0) + (if p = q2 then f2 else 0) := by
    intro p
    have he0 : (1327 : ℕ) ^ e ≠ 0 := pow_ne_zero e h1327_ne
    have hf00 : q0 ^ f0 ≠ 0 := pow_ne_zero f0 hq0_pos.ne'
    have hf10 : q1 ^ f1 ≠ 0 := pow_ne_zero f1 hq1_pos.ne'
    have hf20 : q2 ^ f2 ≠ 0 := pow_ne_zero f2 hq2_pos.ne'
    have h1 := Nat.factorization_mul (mul_ne_zero (mul_ne_zero he0 hf00) hf10) hf20
    have h2 := Nat.factorization_mul (mul_ne_zero he0 hf00) hf10
    have h3 := Nat.factorization_mul he0 hf00
    simp only [R, h1, h2, h3, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, hp1327.factorization, hq0p.factorization, hq1p.factorization, hq2p.factorization,
      Finsupp.single_apply]
    split_ifs <;> omega
  let a := d.factorization 1327
  let b := d.factorization q0
  let c := d.factorization q1
  let m := d.factorization q2
  have ha : a ≤ e := by have := hle_fac 1327; rw [hRf] at this; dsimp [a]; split_ifs at this <;> omega
  have hb : b ≤ f0 := by have := hle_fac q0; rw [hRf] at this; dsimp [b]; split_ifs at this <;> omega
  have hc : c ≤ f1 := by have := hle_fac q1; rw [hRf] at this; dsimp [c]; split_ifs at this <;> omega
  have hm : m ≤ f2 := by have := hle_fac q2; rw [hRf] at this; dsimp [m]; split_ifs at this <;> omega
  refine ⟨a, b, c, m, ha, hb, hc, hm, ?_⟩
  set rhs := 1327 ^ a * q0 ^ b * q1 ^ c * q2 ^ m
  have hrhs0 : rhs ≠ 0 := by positivity
  apply Nat.eq_of_factorization_eq hd0 hrhs0
  intro p
  have ha0 : (1327 : ℕ) ^ a ≠ 0 := pow_ne_zero a h1327_ne
  have hb0 : q0 ^ b ≠ 0 := pow_ne_zero b hq0_pos.ne'
  have hc0 : q1 ^ c ≠ 0 := pow_ne_zero c hq1_pos.ne'
  have hm0 : q2 ^ m ≠ 0 := pow_ne_zero m hq2_pos.ne'
  have h1 := Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hm0
  have h2 := Nat.factorization_mul (mul_ne_zero ha0 hb0) hc0
  have h3 := Nat.factorization_mul ha0 hb0
  simp only [rhs, h1, h2, h3, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, hp1327.factorization, hq0p.factorization, hq1p.factorization, hq2p.factorization,
    Finsupp.single_apply]
  by_cases h1327 : p = 1327
  · subst h1327; dsimp [a]; split_ifs <;> omega
  by_cases hpq0 : p = q0
  · subst hpq0; dsimp [b]; split_ifs <;> omega
  by_cases hpq1 : p = q1
  · subst hpq1; dsimp [c]; split_ifs <;> omega
  by_cases hpq2 : p = q2
  · subst hpq2; dsimp [m]; split_ifs <;> omega
  · have := hle_fac p; rw [hRf] at this
    simp only [h1327, hpq0, hpq1, hpq2, Ne.symm h1327, Ne.symm hpq0, Ne.symm hpq1, Ne.symm hpq2,
      ↓reduceIte] at this ⊢
    omega

private lemma divisors_le_q0 {e f0 f1 f2 q0 q1 q2 d : ℕ}
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 1459 ≤ q0) (hq0_hi : q0 ≤ 1622) (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hdvd : d ∣ 1327 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2) (hle : d ≤ q0) :
    d = 1 ∨ d = 1327 ∨ d = q0 := by
  obtain ⟨a, b, c, m, _, _, _, _, rfl⟩ := factor_R hq0p hq1p hq2p hq0_lo hq01 hq12 hdvd
  have hq0_pos : 0 < q0 := by omega
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hc0 : c = 0 := by
    by_contra hc
    have hq1_le : q1 ≤ 1327 ^ a * q0 ^ b * q1 ^ c * q2 ^ m :=
      le_trans (le_self_pow₀ (by omega : 1 ≤ q1) hc)
        (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_right _ (by positivity)))
    omega
  have hm0 : m = 0 := by
    by_contra hm
    have hq2_le : q2 ≤ 1327 ^ a * q0 ^ b * q1 ^ c * q2 ^ m :=
      le_trans (le_self_pow₀ (by omega : 1 ≤ q2) hm) (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  subst hc0; subst hm0
  simp only [pow_zero, mul_one] at hle ⊢
  have hb_le : b ≤ 1 := by
    by_contra hb
    have hsq : q0 * q0 ≤ q0 ^ b := by
      calc q0 * q0 = q0 ^ 2 := by ring
        _ ≤ q0 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    have hq0sq_le : q0 * q0 ≤ 1327 ^ a * q0 ^ b :=
      le_trans hsq (Nat.le_mul_of_pos_left _ (by positivity))
    nlinarith
  have ha_le : a ≤ 1 := by
    by_contra ha
    have hsq : 1327 * 1327 ≤ 1327 ^ a := by
      calc 1327 * 1327 = 1327 ^ 2 := by ring
        _ ≤ 1327 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle' : 1327 * 1327 ≤ 1327 ^ a * q0 ^ b :=
      le_trans hsq (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  interval_cases a <;> interval_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (by ring))
  · exact Or.inr (Or.inl (by ring))
  · exfalso; simp only [pow_one] at hle; nlinarith

private lemma R_div_gap570 {e f0 f1 f2 q0 q1 q2 r : ℕ}
    (he : 1 ≤ e) (hf0 : 1 ≤ f0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 1459 ≤ q0) (hq0_hi : q0 ≤ 1622)
    (hq1_lo : 1471 ≤ q1) (hq1_hi : q1 ≤ 1721)
    (hq2_lo : 1481 ≤ q2) (hq2_hi : q2 ≤ 2078)
    (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hdvd : r ∣ 1327 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2)
    (hgt : q0 < r) :
    r ≤ 570 * ∑ d ∈ (1327 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2).divisors.filter (· < r), d := by
  set R := 1327 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  set S := R.divisors.filter (· < r)
  have hRpos : 0 < R := by positivity
  have hmem : ∀ d, d ∣ R → d < r → d ∈ S := fun d hd hlt =>
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hRpos.ne'⟩, hlt⟩
  have h1 : ∀ d, d ∣ R → d < r → r ≤ 570 * d → r ≤ 570 * ∑ x ∈ S, x := fun d hd hlt hle =>
    hle.trans (Nat.mul_le_mul_left 570 (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (hmem d hd hlt)))
  have h3 : ∀ d1 d2 d3, d1 < d2 → d2 < d3 → d3 < r →
      d1 ∣ R → d2 ∣ R → d3 ∣ R → r ≤ 570 * (d1 + d2 + d3) → r ≤ 570 * ∑ x ∈ S, x := by
    intro d1 d2 d3 h12 h23 h3r hd1 hd2 hd3 hle
    have hsub : ({d1, d2, d3} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem x hd1 (by omega)
      · exact hmem x hd2 (by omega)
      · exact hmem x hd3 h3r
    have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
    simp only [id_eq] at hsum
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsum
    exact hle.trans (Nat.mul_le_mul_left 570 (by omega))
  have h4 : ∀ d1 d2 d3 d4, d1 < d2 → d2 < d3 → d3 < d4 → d4 < r →
      d1 ∣ R → d2 ∣ R → d3 ∣ R → d4 ∣ R → r ≤ 570 * (d1 + d2 + d3 + d4) → r ≤ 570 * ∑ x ∈ S, x := by
    intro d1 d2 d3 d4 h12 h23 h34 h4r hd1 hd2 hd3 hd4 hle
    have hsub : ({d1, d2, d3, d4} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem x hd1 (by omega)
      · exact hmem x hd2 (by omega)
      · exact hmem x hd3 (by omega)
      · exact hmem x hd4 h4r
    have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
    simp only [id_eq] at hsum
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsum
    exact hle.trans (Nat.mul_le_mul_left 570 (by omega))
  have hdvd_pow : ∀ a b c m, a ≤ e → b ≤ f0 → c ≤ f1 → m ≤ f2 →
      1327 ^ a * q0 ^ b * q1 ^ c * q2 ^ m ∣ R := fun a b c m ha hb hc hm =>
    mul_dvd_mul
      (mul_dvd_mul
        (mul_dvd_mul (Nat.pow_dvd_pow 1327 ha) (Nat.pow_dvd_pow q0 hb))
        (Nat.pow_dvd_pow q1 hc))
      (Nat.pow_dvd_pow q2 hm)
  have htriple_ineq : 1327 * q0 * q1 ≤ 570 * (q0 * q1 + 1327 * q1 + 1327 * q0) := by
    nlinarith
  obtain ⟨a, b, c, m, ha, hb, hc, hm, hr_eq⟩ := factor_R hq0p hq1p hq2p hq0_lo hq01 hq12 hdvd
  subst hr_eq
  by_cases hm1 : 1 ≤ m
  · by_cases hb0 : b = 0
    · subst hb0
      set u := 1327 ^ a * q1 ^ c * q2 ^ (m - 1)
      have hupos : 0 < u := by positivity
      refine h1 (u * q0) ?_ ?_ ?_
      · convert hdvd_pow a 1 c (m - 1) ha hf0 hc (by omega) using 1; dsimp [u]; ring
      · have : 1327 ^ a * q0 ^ 0 * q1 ^ c * q2 ^ m = u * q2 := by
          dsimp [u]; rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, Nat.sub_add_cancel hm1]]; ring
        rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
      · have : 1327 ^ a * q0 ^ 0 * q1 ^ c * q2 ^ m = u * q2 := by
          dsimp [u]; rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, Nat.sub_add_cancel hm1]]; ring
        rw [this]; have := Nat.mul_le_mul_left u (by omega : q2 ≤ 570 * q0); linarith only [this]
    · by_cases hc0 : c = 0
      · subst hc0
        set u := 1327 ^ a * q0 ^ b * q2 ^ (m - 1)
        have hupos : 0 < u := by positivity
        refine h1 (u * q1) ?_ ?_ ?_
        · convert hdvd_pow a b 1 (m - 1) ha hb hf1 (by omega) using 1; dsimp [u]; ring
        · have : 1327 ^ a * q0 ^ b * q1 ^ 0 * q2 ^ m = u * q2 := by
            dsimp [u]; rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, Nat.sub_add_cancel hm1]]; ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
        · have : 1327 ^ a * q0 ^ b * q1 ^ 0 * q2 ^ m = u * q2 := by
            dsimp [u]; rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, Nat.sub_add_cancel hm1]]; ring
          rw [this]; have := Nat.mul_le_mul_left u (by omega : q2 ≤ 570 * q1); linarith only [this]
      · by_cases ha0 : a = 0
        · subst ha0
          set u := q0 ^ b * q1 ^ c * q2 ^ (m - 1)
          have hupos : 0 < u := by positivity
          refine h1 (u * 1327) ?_ ?_ ?_
          · convert hdvd_pow 1 b c (m - 1) he hb hc (by omega) using 1; dsimp [u]; ring
          · have : 1327 ^ 0 * q0 ^ b * q1 ^ c * q2 ^ m = u * q2 := by
              dsimp [u]; rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, Nat.sub_add_cancel hm1]]; ring
            rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
          · have : 1327 ^ 0 * q0 ^ b * q1 ^ c * q2 ^ m = u * q2 := by
              dsimp [u]; rw [show q2 ^ m = q2 ^ (m - 1) * q2 by rw [← pow_succ, Nat.sub_add_cancel hm1]]; ring
            rw [this]; have := Nat.mul_le_mul_left u (by omega : q2 ≤ 570 * 1327); linarith only [this]
        · set u := 1327 ^ (a - 1) * q0 ^ (b - 1) * q1 ^ (c - 1) * q2 ^ m
          have hupos : 0 < u := by positivity
          have hr_u : 1327 ^ a * q0 ^ b * q1 ^ c * q2 ^ m = u * (1327 * q0 * q1) := by
            dsimp [u]
            rw [show 1327 ^ a = 1327 ^ (a - 1) * 1327 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
            ring
          refine h3 (u * (1327 * q0)) (u * (1327 * q1)) (u * (q0 * q1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hupos
          · exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hupos
          · rw [hr_u]; exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hupos
          · convert hdvd_pow a b (c - 1) m ha hb (by omega) hm using 1
            dsimp [u]
            rw [show 1327 ^ a = 1327 ^ (a - 1) * 1327 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
          · convert hdvd_pow a (b - 1) c m ha (by omega) hc hm using 1
            dsimp [u]
            rw [show 1327 ^ a = 1327 ^ (a - 1) * 1327 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
          · convert hdvd_pow (a - 1) b c m (by omega) hb hc hm using 1
            dsimp [u]
            rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
          · rw [hr_u]
            have hstep := Nat.mul_le_mul_left u htriple_ineq
            calc u * (1327 * q0 * q1)
                ≤ u * (570 * (q0 * q1 + 1327 * q1 + 1327 * q0)) := hstep
              _ = 570 * (u * (1327 * q0) + u * (1327 * q1) + u * (q0 * q1)) := by ring
  · have hm0 : m = 0 := by omega
    subst hm0
    by_cases hc1 : 1 ≤ c
    · by_cases ha0 : a = 0
      · subst ha0
        set u := q0 ^ b * q1 ^ (c - 1)
        have hupos : 0 < u := by positivity
        refine h1 (u * 1327) ?_ ?_ ?_
        · convert hdvd_pow 1 b (c - 1) 0 he hb (by omega) (Nat.zero_le _) using 1; dsimp [u]; ring
        · have : 1327 ^ 0 * q0 ^ b * q1 ^ c * q2 ^ 0 = u * q1 := by
            dsimp [u]; rw [show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel hc1]]; ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
        · have : 1327 ^ 0 * q0 ^ b * q1 ^ c * q2 ^ 0 = u * q1 := by
            dsimp [u]; rw [show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel hc1]]; ring
          rw [this]; have := Nat.mul_le_mul_left u (by omega : q1 ≤ 570 * 1327); linarith only [this]
      · by_cases hb0 : b = 0
        · subst hb0
          set u := 1327 ^ a * q1 ^ (c - 1)
          have hupos : 0 < u := by positivity
          refine h1 (u * q0) ?_ ?_ ?_
          · convert hdvd_pow a 1 (c - 1) 0 ha hf0 (by omega) (Nat.zero_le _) using 1; dsimp [u]; ring
          · have : 1327 ^ a * q0 ^ 0 * q1 ^ c * q2 ^ 0 = u * q1 := by
              dsimp [u]; rw [show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel hc1]]; ring
            rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
          · have : 1327 ^ a * q0 ^ 0 * q1 ^ c * q2 ^ 0 = u * q1 := by
              dsimp [u]; rw [show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel hc1]]; ring
            rw [this]; have := Nat.mul_le_mul_left u (by omega : q1 ≤ 570 * q0); linarith only [this]
        · set u := 1327 ^ (a - 1) * q0 ^ (b - 1) * q1 ^ (c - 1)
          have hupos : 0 < u := by positivity
          have hr_u : 1327 ^ a * q0 ^ b * q1 ^ c * q2 ^ 0 = u * (1327 * q0 * q1) := by
            dsimp [u]
            rw [show 1327 ^ a = 1327 ^ (a - 1) * 1327 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel hc1]]
            ring
          refine h3 (u * (1327 * q0)) (u * (1327 * q1)) (u * (q0 * q1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hupos
          · exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hupos
          · rw [hr_u]; exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hupos
          · convert hdvd_pow a b (c - 1) 0 ha hb (by omega) (Nat.zero_le _) using 1
            dsimp [u]
            rw [show 1327 ^ a = 1327 ^ (a - 1) * 1327 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
          · convert hdvd_pow a (b - 1) c 0 ha (by omega) hc (Nat.zero_le _) using 1
            dsimp [u]
            rw [show 1327 ^ a = 1327 ^ (a - 1) * 1327 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel hc1]]; ring
          · convert hdvd_pow (a - 1) b c 0 (by omega) hb hc (Nat.zero_le _) using 1
            dsimp [u]
            rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
                show q1 ^ c = q1 ^ (c - 1) * q1 by rw [← pow_succ, Nat.sub_add_cancel hc1]]; ring
          · rw [hr_u]
            have hstep := Nat.mul_le_mul_left u htriple_ineq
            calc u * (1327 * q0 * q1)
                ≤ u * (570 * (q0 * q1 + 1327 * q1 + 1327 * q0)) := hstep
              _ = 570 * (u * (1327 * q0) + u * (1327 * q1) + u * (q0 * q1)) := by ring
    · have hc0 : c = 0 := by omega
      subst hc0
      by_cases hb1 : 1 ≤ b
      · by_cases ha0 : a = 0
        · subst ha0
          set u := q0 ^ (b - 1)
          have hupos : 0 < u := by positivity
          refine h1 (u * 1327) ?_ ?_ ?_
          · convert hdvd_pow 1 (b - 1) 0 0 he (by omega) (Nat.zero_le _) (Nat.zero_le _) using 1; dsimp [u]; ring
          · have : 1327 ^ 0 * q0 ^ b * q1 ^ 0 * q2 ^ 0 = u * q0 := by
              dsimp [u]; rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel hb1]]; ring
            rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
          · have : 1327 ^ 0 * q0 ^ b * q1 ^ 0 * q2 ^ 0 = u * q0 := by
              dsimp [u]; rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel hb1]]; ring
            rw [this]; have := Nat.mul_le_mul_left u (by omega : q0 ≤ 570 * 1327); linarith only [this]
        · by_cases ha2 : 2 ≤ a
          · set u := 1327 ^ (a - 2) * q0 ^ (b - 1)
            have hupos : 0 < u := by positivity
            have hr_u : 1327 ^ a * q0 ^ b * q1 ^ 0 * q2 ^ 0 = u * (1327 * 1327 * q0) := by
              dsimp [u]
              rw [show 1327 ^ a = 1327 ^ (a - 2) * (1327 * 1327) by
                    have : a = (a - 2) + 2 := by omega
                    conv_lhs => rw [this]
                    rw [pow_add, pow_two],
                  show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel hb1]]
              ring
            refine h4 (u * (1327 * 1327)) (u * (1327 * q0)) (u * (1327 * q1)) (u * (q0 * q1))
              ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)) hupos
            · exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq01 (by norm_num)) hupos
            · exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) hupos
            · rw [hr_u]
              exact Nat.mul_lt_mul_of_pos_left
                (lt_of_eq_of_lt (mul_comm q0 q1) (Nat.mul_lt_mul_of_pos_right (by omega : q1 < 1327 * 1327) (by omega))) hupos
            · convert hdvd_pow a (b - 1) 0 0 ha (by omega) (Nat.zero_le _) (Nat.zero_le _) using 1
              dsimp [u]
              rw [show 1327 ^ a = 1327 ^ (a - 2) * (1327 * 1327) by
                    have : a = (a - 2) + 2 := by omega
                    conv_lhs => rw [this]
                    rw [pow_add, pow_two]]; ring
            · convert hdvd_pow (a - 1) b 0 0 (by omega) hb (Nat.zero_le _) (Nat.zero_le _) using 1
              dsimp [u]
              rw [show 1327 ^ (a - 1) = 1327 ^ (a - 2) * 1327 by
                    have : a - 1 = (a - 2) + 1 := by omega
                    conv_lhs => rw [this]; rw [pow_succ],
                  show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel hb1]]; ring
            · convert hdvd_pow (a - 1) (b - 1) 1 0 (by omega) (by omega) hf1 (Nat.zero_le _) using 1
              dsimp [u]
              rw [show 1327 ^ (a - 1) = 1327 ^ (a - 2) * 1327 by
                    have : a - 1 = (a - 2) + 1 := by omega
                    conv_lhs => rw [this]; rw [pow_succ]]; ring
            · convert hdvd_pow (a - 2) b 1 0 (by omega) hb hf1 (Nat.zero_le _) using 1
              dsimp [u]
              rw [show q0 ^ b = q0 ^ (b - 1) * q0 by rw [← pow_succ, Nat.sub_add_cancel hb1]]; ring
            · rw [hr_u]
              have hc' : 1327 * 1327 * q0 ≤ 570 * (1327 * 1327 + 1327 * q0 + 1327 * q1 + q0 * q1) := by
                have h1 : 1327 * 1327 * q0 ≤ 1327 * 1327 * 1622 := Nat.mul_le_mul_left _ hq0_hi
                have h2 : 1327 * 1327 + 1327 * 1459 + 1327 * 1471 + 1459 * 1471 ≤
                    1327 * 1327 + 1327 * q0 + 1327 * q1 + q0 * q1 := by
                  have hmul := Nat.mul_le_mul hq0_lo hq1_lo
                  have hq0m := Nat.mul_le_mul_left 1327 hq0_lo
                  have hq1m := Nat.mul_le_mul_left 1327 hq1_lo
                  omega
                have h3' := Nat.mul_le_mul_left 570 h2
                have h4' : 1327 * 1327 * 1622 ≤
                    570 * (1327 * 1327 + 1327 * 1459 + 1327 * 1471 + 1459 * 1471) := by norm_num
                exact le_trans h1 (le_trans h4' h3')
              have hstep := Nat.mul_le_mul_left u hc'
              calc u * (1327 * 1327 * q0)
                  ≤ u * (570 * (1327 * 1327 + 1327 * q0 + 1327 * q1 + q0 * q1)) := hstep
                _ = 570 * (u * (1327 * 1327) + u * (1327 * q0) + u * (1327 * q1) + u * (q0 * q1)) := by ring
          · have ha1 : a = 1 := by omega
            subst ha1
            by_cases hb2 : 2 ≤ b
            · set u := q0 ^ (b - 2)
              have hupos : 0 < u := by positivity
              have hr_u : 1327 ^ 1 * q0 ^ b * q1 ^ 0 * q2 ^ 0 = u * (1327 * q0 * q0) := by
                dsimp [u]
                rw [show q0 ^ b = q0 ^ (b - 2) * (q0 * q0) by
                      have : b = (b - 2) + 2 := by omega
                      conv_lhs => rw [this]
                      rw [pow_add, pow_two]]
                ring
              refine h3 (u * (1327 * q0)) (u * (q0 * q0)) (u * (q0 * q1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) hupos
              · exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq01 (by omega)) hupos
              · rw [hr_u]
                exact Nat.mul_lt_mul_of_pos_left
                  (lt_of_eq_of_lt (mul_comm q0 q1) (Nat.mul_lt_mul_of_pos_right (by omega : q1 < 1327 * q0) (by omega))) hupos
              · convert hdvd_pow 1 (b - 1) 0 0 he (by omega) (Nat.zero_le _) (Nat.zero_le _) using 1
                dsimp [u]
                rw [show q0 ^ (b - 1) = q0 ^ (b - 2) * q0 by
                      have : b - 1 = (b - 2) + 1 := by omega
                      conv_lhs => rw [this]; rw [pow_succ]]; ring
              · convert hdvd_pow 0 b 0 0 (Nat.zero_le _) hb (Nat.zero_le _) (Nat.zero_le _) using 1
                dsimp [u]
                rw [show q0 ^ b = q0 ^ (b - 2) * (q0 * q0) by
                      have : b = (b - 2) + 2 := by omega
                      conv_lhs => rw [this]
                      rw [pow_add, pow_two]]; ring
              · convert hdvd_pow 0 (b - 1) 1 0 (Nat.zero_le _) (by omega) hf1 (Nat.zero_le _) using 1
                dsimp [u]
                rw [show q0 ^ (b - 1) = q0 ^ (b - 2) * q0 by
                      have : b - 1 = (b - 2) + 1 := by omega
                      conv_lhs => rw [this]; rw [pow_succ]]; ring
              · rw [hr_u]
                have hc' : 1327 * q0 * q0 ≤ 570 * (1327 * q0 + q0 * q0 + q0 * q1) := by
                  have hstep0 := Nat.mul_le_mul_right q0 (by omega : 1327 * q0 ≤ 570 * (1327 + q0 + q1))
                  calc 1327 * q0 * q0
                      ≤ 570 * (1327 + q0 + q1) * q0 := hstep0
                    _ = 570 * (1327 * q0 + q0 * q0 + q0 * q1) := by ring
                have hstep := Nat.mul_le_mul_left u hc'
                calc u * (1327 * q0 * q0)
                    ≤ u * (570 * (1327 * q0 + q0 * q0 + q0 * q1)) := hstep
                  _ = 570 * (u * (1327 * q0) + u * (q0 * q0) + u * (q0 * q1)) := by ring
            · have hb_eq1 : b = 1 := by omega
              subst hb_eq1
              rw [show 1327 ^ 1 * q0 ^ 1 * q1 ^ 0 * q2 ^ 0 = 1327 * q0 by ring] at h4 ⊢
              refine h4 1 1327 q0 q1 (by omega) (by omega) hq01 (by omega) ?_ ?_ ?_ ?_ (by omega)
              · exact one_dvd R
              · convert hdvd_pow 1 0 0 0 he (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) using 1; ring
              · convert hdvd_pow 0 1 0 0 (Nat.zero_le _) hf0 (Nat.zero_le _) (Nat.zero_le _) using 1; ring
              · convert hdvd_pow 0 0 1 0 (Nat.zero_le _) (Nat.zero_le _) hf1 (Nat.zero_le _) using 1; ring
      · have hb0 : b = 0 := by omega
        subst hb0
        have ha2 : 2 ≤ a := by
          by_contra hlt2
          interval_cases a <;> (simp only [pow_zero, pow_one, mul_one] at hgt; omega)
        set u := 1327 ^ (a - 2)
        have hupos : 0 < u := by positivity
        have hr_u : 1327 ^ a * q0 ^ 0 * q1 ^ 0 * q2 ^ 0 = u * (1327 * 1327) := by
          dsimp [u]
          rw [show 1327 ^ a = 1327 ^ (a - 2) * (1327 * 1327) by
                have : a = (a - 2) + 2 := by omega
                conv_lhs => rw [this]
                rw [pow_add, pow_two]]
          ring
        refine h3 (u * 1327) (u * q0) (u * q1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
        · exact Nat.mul_lt_mul_of_pos_left hq01 hupos
        · rw [hr_u]; exact Nat.mul_lt_mul_of_pos_left (by omega) hupos
        · convert hdvd_pow (a - 1) 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) using 1
          dsimp [u]
          rw [show 1327 ^ (a - 1) = 1327 ^ (a - 2) * 1327 by
                have : a - 1 = (a - 2) + 1 := by omega
                conv_lhs => rw [this]; rw [pow_succ]]; ring
        · convert hdvd_pow (a - 2) 1 0 0 (by omega) hf0 (Nat.zero_le _) (Nat.zero_le _) using 1
          dsimp [u]; ring
        · convert hdvd_pow (a - 2) 0 1 0 (by omega) (Nat.zero_le _) hf1 (Nat.zero_le _) using 1
          dsimp [u]; ring
        · rw [hr_u]
          have hc' : 1327 * 1327 ≤ 570 * (1327 + q0 + q1) := by omega
          have := Nat.mul_le_mul_left u hc'; linarith only [this]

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

private lemma cover_2305_5310 {q0 q1 y : ℕ} (hq0_lo : 1459 ≤ q0) (hq0_hi : q0 ≤ 1622)
    (hq1_lo : 1471 ≤ q1) (hq1_hi : q1 ≤ 1721)
    (hy_lo : 2305 ≤ y) (hy_hi : y < 5311)
    (hdisj_1_1327 : Disjoint (1155 : ℕ).divisors (pdivs1155.image (· * 1327)))
    (hq0_not_D1 : q0 ∉ ((1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327)))
    (hq1_not_D1q0 : q1 ∉ insert q0 ((1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327))) :
    SubSum (insert q1 (insert q0 ((1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327)))) y := by
  set D1 := (1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327)
  have huse_q0 : ∀ z, SubSum (1155 : ℕ).divisors (z - q0) → q0 ≤ z → SubSum (insert q1 (insert q0 D1)) z := by
    intro z hz hle
    have h1 := subSum_insert_add hq0_not_D1 (subSum_union_add hdisj_1_1327 hz (by
      simpa using subSum_zero (pdivs1155.image (· * 1327))))
    rw [add_zero, Nat.sub_add_cancel hle] at h1
    exact subSum_insert hq1_not_D1q0 h1
  have huse_k : ∀ k z, k ≤ 1149 → k ≠ 2 → k ≠ 1147 → k * 1327 ≤ z →
      SubSum (1155 : ℕ).divisors (z - k * 1327) → SubSum (insert q1 (insert q0 D1)) z := by
    intro k z hk h2 h1147 hle hz
    have h1 := subSum_insert hq0_not_D1
      (subSum_union_add hdisj_1_1327 hz (subSum_image_mul (by norm_num) (subSum_pdivs1155 hk h2 h1147)))
    rw [Nat.sub_add_cancel hle] at h1
    exact subSum_insert hq1_not_D1q0 h1
  by_cases h1 : y ≤ 2473
  · exact huse_k 1 y (by omega) (by omega) (by omega) (by omega)
      (subSum_divs1155 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  by_cases h2 : y ≤ 2484
  · exact huse_q0 y (subSum_divs1155 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)
  by_cases h3 : y ≤ 3628
  · exact huse_k 1 y (by omega) (by omega) (by omega) (by omega)
      (subSum_divs1155 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  by_cases h4 : y ≤ 3760
  · exact huse_q0 y (subSum_divs1155 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega)
  by_cases h5 : y ≤ 3920
  · have hy := subSum_divs1155 (x := y - 1327 - q0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd := subSum_insert hq1_not_D1q0 (subSum_insert_add hq0_not_D1
      (subSum_union_add hdisj_1_1327 hy
        (subSum_image_mul (by norm_num) (subSum_pdivs1155 (x := 1) (by omega) (by omega) (by omega)))))
    rwa [show y - 1327 - q0 + 1 * 1327 + q0 = y by omega] at hadd
  by_cases h6 : y ≤ 3983
  · have hy := subSum_divs1155 (x := y - q0 - q1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h0 := subSum_union_add hdisj_1_1327 hy (by simpa using subSum_zero (pdivs1155.image (· * 1327)))
    rw [add_zero] at h0
    have hadd := subSum_insert_add hq1_not_D1q0 (subSum_insert_add hq0_not_D1 h0)
    rwa [show y - q0 - q1 + q0 + q1 = y by omega] at hadd
  by_cases h7 : y ≤ 5127
  · exact huse_k 3 y (by omega) (by omega) (by omega) (by omega)
      (subSum_divs1155 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  · have hy := subSum_divs1155 (x := y - 1327 - q0 - q1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd := subSum_insert_add hq1_not_D1q0 (subSum_insert_add hq0_not_D1
      (subSum_union_add hdisj_1_1327 hy
        (subSum_image_mul (by norm_num) (subSum_pdivs1155 (x := 1) (by omega) (by omega) (by omega)))))
    rwa [show y - 1327 - q0 - q1 + 1 * 1327 + q0 + q1 = y by omega] at hadd

private lemma base0_cover {q0 y : ℕ} (hq0_lo : 1459 ≤ q0) (hq0_hi : q0 ≤ 1622)
    (hy_lo : 5311 ≤ y) (hy_hi : y ≤ 1145 * 1327)
    (hdisj_1_1327 : Disjoint (1155 : ℕ).divisors (pdivs1155.image (· * 1327)))
    (hq0_not_D1 : q0 ∉ ((1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327))) :
    SubSum (insert q0 ((1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327))) y := by
  set k := (y - 3) / 1327
  have hk_lo : k * 1327 ≤ y - 3 := Nat.div_mul_le_self (y - 3) 1327
  have hk_hi : y - 3 < (k + 1) * 1327 := by
    simpa only [mul_comm] using Nat.lt_mul_div_succ (y - 3) (by norm_num : 0 < 1327)
  have hrem : y - 3 < k * 1327 + 1327 := by rwa [add_mul, one_mul] at hk_hi
  have hk_ge4 : 4 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 1327)).mpr
    (Nat.le_sub_of_add_le (le_trans (by norm_num : 4 * 1327 + 3 ≤ 5311) hy_lo))
  have hk_le : k ≤ 1144 := by
    have hlt : y - 3 < 1327 * 1145 :=
      lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le (by norm_num : 0 < 5311) hy_lo) (by norm_num))
        (by linarith only [hy_hi])
    have := Nat.div_lt_of_lt_mul hlt
    omega
  set r := y - k * 1327
  by_cases hgood : r ≤ 1146 ∨ 1158 ≤ r
  · have hyr := subSum_divs1155 (x := r)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd := subSum_insert hq0_not_D1
      (subSum_union_add hdisj_1_1327 hyr
        (subSum_image_mul (by norm_num) (subSum_pdivs1155 (x := k) (by omega) (by omega) (by omega))))
    rwa [Nat.sub_add_cancel (by omega)] at hadd
  · have hyr := subSum_divs1155 (x := r + 1327 - q0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd := subSum_insert_add hq0_not_D1
      (subSum_union_add hdisj_1_1327 hyr
        (subSum_image_mul (by norm_num) (subSum_pdivs1155 (x := k - 1) (by omega) (by omega) (by omega))))
    rwa [show r + 1327 - q0 + (k - 1) * 1327 + q0 = y by
      have hk1 : (k - 1) * 1327 + 1327 = k * 1327 := by
        rw [show k * 1327 = ((k - 1) + 1) * 1327 by rw [Nat.sub_add_cancel (by omega)], add_mul, one_mul]
      omega] at hadd

private lemma base_cover {q0 y : ℕ} (hq0_lo : 1459 ≤ q0) (hq0_hi : q0 ≤ 1622)
    (hy_lo : 5311 ≤ y) (hy_hi : y ≤ 1149 * (1 + 1327 + q0) - 10000)
    (hdisj_1_1327 : Disjoint (1155 : ℕ).divisors (pdivs1155.image (· * 1327)))
    (hdisj_1_q0 : Disjoint (1155 : ℕ).divisors (pdivs1155.image (· * q0)))
    (hdisj_1327_q0 : Disjoint (pdivs1155.image (· * 1327)) (pdivs1155.image (· * q0))) :
    SubSum (((1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327)) ∪ pdivs1155.image (· * q0)) y := by
  set D1 := (1155 : ℕ).divisors ∪ pdivs1155.image (· * 1327)
  set Dbase0 := insert q0 D1
  set Qrest := (pdivs1155.erase 1).image (· * q0)
  have hq0_in_im : q0 ∈ pdivs1155.image (· * q0) :=
    Finset.mem_image.mpr ⟨1, by decide, one_mul q0⟩
  have hq0_not_D1 : q0 ∉ D1 :=
    Finset.disjoint_right.mp (Finset.disjoint_union_left.mpr ⟨hdisj_1_q0, hdisj_1327_q0⟩) hq0_in_im
  have hDbase_eq : D1 ∪ pdivs1155.image (· * q0) = Dbase0 ∪ Qrest := by
    ext z
    simp only [Dbase0, Qrest, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (h | ⟨m, hm, rfl⟩)
      · exact Or.inl (Or.inr h)
      · by_cases hm1 : m = 1
        · subst hm1; exact Or.inl (Or.inl (by ring))
        · exact Or.inr ⟨m, ⟨hm1, hm⟩, rfl⟩
    · rintro ((rfl | h) | ⟨m, ⟨_, hm⟩, rfl⟩)
      · exact Or.inr ⟨1, by decide, by rw [one_mul]⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, hm, rfl⟩
  have hdisj_base0_Qrest : Disjoint Dbase0 Qrest := by
    have hd_D1 : Disjoint D1 Qrest :=
      (Finset.disjoint_union_left.mpr ⟨hdisj_1_q0, hdisj_1327_q0⟩).mono le_rfl
        (Finset.image_subset_image (Finset.erase_subset 1 _))
    refine Finset.disjoint_insert_left.mpr ⟨?_, hd_D1⟩
    intro hq
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hq
    have h1 : m = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q0) (by linarith)
    exact (Finset.mem_erase.mp hm).1 h1
  rw [hDbase_eq]
  by_cases hlow : y ≤ 1145 * 1327
  · obtain ⟨T, hT, hsum⟩ := base0_cover hq0_lo hq0_hi hy_lo hlow hdisj_1_1327 hq0_not_D1
    exact ⟨T, hT.trans Finset.subset_union_left, hsum⟩
  · have hy_hi' : y ≤ 1145 * 1327 + 1148 * q0 := by omega
    set q := (y - 1145 * 1327 - 1) / q0
    set t := q + 1
    have ht_lo : q * q0 ≤ y - 1145 * 1327 - 1 := Nat.div_mul_le_self _ q0
    have ht_hi : y - 1145 * 1327 - 1 < t * q0 := by
      simpa only [mul_comm, q, t] using Nat.lt_mul_div_succ (y - 1145 * 1327 - 1) (by omega : 0 < q0)
    have ht_le : t ≤ 1148 := by
      have hlt : y - 1145 * 1327 - 1 < q0 * 1148 := by omega
      have := Nat.div_lt_of_lt_mul hlt
      omega
    obtain ⟨m, hm_lo, hm_hi, hm_ss⟩ := shift_ne1 (Nat.succ_pos q) ht_le
    have hmq_le : m * q0 ≤ (q + 3) * q0 := Nat.mul_le_mul_right q0 (by omega)
    have htm_le : t * q0 ≤ m * q0 := Nat.mul_le_mul_right q0 hm_lo
    have hq3_eq : (q + 3) * q0 = q * q0 + 3 * q0 := by ring
    have hbase_y := base0_cover hq0_lo hq0_hi (y := y - m * q0) (by omega) (by omega) hdisj_1_1327 hq0_not_D1
    have hQ_m := subSum_image_mul (by omega : 0 < q0) hm_ss
    have hadd := subSum_union_add hdisj_base0_Qrest hbase_y hQ_m
    rwa [Nat.sub_add_cancel (by omega)] at hadd

end Erdos470_1155_1327

set_option maxHeartbeats 1600000 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ _n hn hweird _hprim
  rcases hxs with _ | ⟨hx0, hxs⟩
  rcases hxs with _ | ⟨hx1, hxs⟩
  rcases hxs with _ | ⟨hx2, hxs⟩
  rcases hxs with _ | ⟨hx3, hxs⟩
  rcases hxs with _ | ⟨hx4, hxs⟩
  cases hxs
  rename_i x0 x1 x2 x3 x4 _
  rcases x0 with ⟨p0, e0⟩; rcases x1 with ⟨p1, e1⟩; rcases x2 with ⟨p2, e2⟩
  rcases x3 with ⟨p3, e3⟩; rcases x4 with ⟨p4, e4⟩
  have hp0 : p0 = 3 := hx0.2.1.symm
  have he0 : e0 = 1 := (hx0.2.2.2 rfl).symm
  have hp1 : p1 = 5 := hx1.2.1.symm
  have he1 : e1 = 1 := (hx1.2.2.2 rfl).symm
  have hp2 : p2 = 7 := hx2.2.1.symm
  have he2 : e2 = 1 := (hx2.2.2.2 rfl).symm
  have hp3 : p3 = 11 := hx3.2.1.symm
  have he3 : e3 = 1 := (hx3.2.2.2 rfl).symm
  have hp4 : p4 = 1327 := hx4.2.1.symm
  have he4 : 1 ≤ e4 := hx4.2.2.1
  subst hp0; subst he0; subst hp1; subst he1; subst hp2; subst he2; subst hp3; subst he3; subst hp4
  rcases ys with _ | ⟨y0, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  cases ys; swap; · simp at hlen
  rcases y0 with ⟨q0, f0⟩; rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hq0_ge, _, hq0p, hq0odd, hf0, hq1_ge, _, hq1p, hq1odd, hf1, hq2_ge, _, hq2p, hq2odd, hf2, _⟩ := hys
  have hq0_lo : 1459 ≤ q0 := by
    by_contra h
    interval_cases q0 <;> first | omega | (norm_num at hq0p)
  have hq1_lo : 1471 ≤ q1 := by
    by_contra h
    interval_cases q1 <;> first | omega | (norm_num at hq1p)
  have hq2_lo : 1481 ≤ q2 := by
    by_contra h
    interval_cases q2 <;> first | omega | (norm_num at hq2p)
  have hq01 : q0 < q1 := by omega
  have hq12 : q1 < q2 := by omega
  have hp1327 : Nat.Prime 1327 := by norm_num
  set R := 1327 ^ e4 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hn_eq : _n = 1155 * R := by
    simp only [_n, R, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]; ring
  rw [hn_eq] at hn hweird
  have hab : (1155 * R).Abundant := hweird.1
  have hnotpp : ¬ (1155 * R).Pseudoperfect := hweird.2
  have hRpos : 0 < R := by positivity
  have hcop1155_p : ∀ p, p.Prime → 13 ≤ p → (1155 : ℕ).Coprime p := by
    intro p hp hgt
    rw [show (1155 : ℕ) = 3 * 5 * 7 * 11 by norm_num]
    refine ((Nat.Coprime.mul_left ?_ ?_).mul_left ?_).mul_left ?_
    · exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    · exact (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
    · exact (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
    · exact (by norm_num : Nat.Prime 11).coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
  have hcop1155 : (1155 : ℕ).Coprime R :=
    ((((hcop1155_p 1327 hp1327 (by omega)).pow_right e4).mul_right
      ((hcop1155_p q0 hq0p (by omega)).pow_right f0)).mul_right
      ((hcop1155_p q1 hq1p (by omega)).pow_right f1)).mul_right
      ((hcop1155_p q2 hq2p (by omega)).pow_right f2)
  have hsig_n : ∑ d ∈ (1155 * R).divisors, d = 2304 * ∑ d ∈ R.divisors, d :=
    Erdos470_1155_1327.sigma_1155_mul_R hcop1155
  have hsigR_eq : ArithmeticFunction.sigma 1 R =
      ArithmeticFunction.sigma 1 (1327 ^ e4) * ArithmeticFunction.sigma 1 (q0 ^ f0) *
      ArithmeticFunction.sigma 1 (q1 ^ f1) * ArithmeticFunction.sigma 1 (q2 ^ f2) := by
    have c0 : (1327 ^ e4).Coprime (q0 ^ f0) :=
      ((hp1327.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp1327 hq0p).mp h; omega).pow_left e4).pow_right f0
    have c1 : (1327 ^ e4 * q0 ^ f0).Coprime (q1 ^ f1) :=
      Nat.Coprime.mul_left
        (((hp1327.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp1327 hq1p).mp h; omega).pow_left e4).pow_right f1)
        (((hq0p.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hq0p hq1p).mp h; omega).pow_left f0).pow_right f1)
    have c2 : (1327 ^ e4 * q0 ^ f0 * q1 ^ f1).Coprime (q2 ^ f2) :=
      Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (((hp1327.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq hp1327 hq2p).mp h; omega).pow_left e4).pow_right f2)
          (((hq0p.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq hq0p hq2p).mp h; omega).pow_left f0).pow_right f2))
        (((hq1p.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hq1p hq2p).mp h; omega).pow_left f1).pow_right f2)
    dsimp only [R]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c1,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c0]
  have hsig_gt : 2 * (1155 * R) < ∑ d ∈ (1155 * R).divisors, d := by
    have hpd : ∑ d ∈ (1155 * R).properDivisors, d > 1155 * R := hab
    have hsum := Erdos470_1155_1327.sum_proper_R_eq (by positivity : 0 < 1155 * R)
    omega
  have habR : 385 * R < 384 * ∑ d ∈ R.divisors, d := by
    rw [hsig_n] at hsig_gt; omega
  -- Upper bound on sigma(R) from prime powers
  have hsp_lt : (1326 : ℕ) * ArithmeticFunction.sigma 1 (1327 ^ e4) < 1327 * 1327 ^ e4 :=
    Erdos470_1155_1327.sigma_pp_lt hp1327
  have hs0_lt := Erdos470_1155_1327.sigma_pp_lt (p := q0) (k := f0) hq0p
  have hs1_lt := Erdos470_1155_1327.sigma_pp_lt (p := q1) (k := f1) hq1p
  have hs2_lt := Erdos470_1155_1327.sigma_pp_lt (p := q2) (k := f2) hq2p
  have hsig_prod_lt :
      1326 * (q0 - 1) * (q1 - 1) * (q2 - 1) * ∑ d ∈ R.divisors, d <
      1327 * q0 * q1 * q2 * R := by
    have hs_pos : ∀ p k, p.Prime → 0 < (p - 1) * ArithmeticFunction.sigma 1 (p ^ k) := fun p k hp =>
      Nat.mul_pos (by have := hp.two_le; omega)
        (by rw [ArithmeticFunction.sigma_one_apply]
            exact Finset.sum_pos (fun _ hx => Nat.pos_of_mem_divisors hx)
              ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero k hp.ne_zero)⟩)
    have m1 := Nat.mul_lt_mul_of_pos_right hsp_lt (hs_pos q0 f0 hq0p)
    have m2 := Nat.mul_lt_mul_of_pos_left hs0_lt (by positivity : 0 < 1327 * 1327 ^ e4)
    have m12 : (1326 * ArithmeticFunction.sigma 1 (1327 ^ e4)) * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) <
        (1327 * 1327 ^ e4) * (q0 * q0 ^ f0) := lt_trans m1 m2
    have m3 := Nat.mul_lt_mul_of_pos_right m12 (hs_pos q1 f1 hq1p)
    have m4 := Nat.mul_lt_mul_of_pos_left hs1_lt (by positivity : 0 < (1327 * 1327 ^ e4) * (q0 * q0 ^ f0))
    have m123 := lt_trans m3 m4
    have m5 := Nat.mul_lt_mul_of_pos_right m123 (hs_pos q2 f2 hq2p)
    have m6 := Nat.mul_lt_mul_of_pos_left hs2_lt (by positivity : 0 < (1327 * 1327 ^ e4) * (q0 * q0 ^ f0) * (q1 * q1 ^ f1))
    have m1234 := lt_trans m5 m6
    rw [← ArithmeticFunction.sigma_one_apply, hsigR_eq]
    calc 1326 * (q0 - 1) * (q1 - 1) * (q2 - 1) *
            (ArithmeticFunction.sigma 1 (1327 ^ e4) * ArithmeticFunction.sigma 1 (q0 ^ f0) *
              ArithmeticFunction.sigma 1 (q1 ^ f1) * ArithmeticFunction.sigma 1 (q2 ^ f2))
        = ((1326 * ArithmeticFunction.sigma 1 (1327 ^ e4)) * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
            ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1))) * ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)) := by ring
      _ < ((1327 * 1327 ^ e4) * (q0 * q0 ^ f0) * (q1 * q1 ^ f1)) * (q2 * q2 ^ f2) := m1234
      _ = 1327 * q0 * q1 * q2 * R := by dsimp only [R]; ring
  have hmain_ab : 385 * 1326 * (q0 - 1) * (q1 - 1) * (q2 - 1) < 384 * 1327 * q0 * q1 * q2 := by
    have hpos_m : 0 < 1326 * (q0 - 1) * (q1 - 1) * (q2 - 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
    have h1 := Nat.mul_lt_mul_of_pos_left habR hpos_m
    have h2 := Nat.mul_lt_mul_of_pos_left hsig_prod_lt (by norm_num : 0 < 384)
    have hltR : (385 * 1326 * (q0 - 1) * (q1 - 1) * (q2 - 1)) * R < (384 * 1327 * q0 * q1 * q2) * R := by
      linarith only [h1, h2]
    exact Nat.lt_of_mul_lt_mul_right hltR
  -- Abundance upper bounds on q0, q1, q2
  have hq0_hi : q0 ≤ 1622 := by
    by_contra h
    have hq0_ge : 1623 ≤ q0 := by omega
    have hm1 : q1 * (q0 + 1) ≤ (q0 + 2) * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; nlinarith
    have hm2 : q2 * (q0 + 3) ≤ (q0 + 4) * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; nlinarith
    have hmono : (q0 + 1) * (q0 + 3) * (q0 * q1 * q2) ≤
        q0 * (q0 + 2) * (q0 + 4) * ((q1 - 1) * (q2 - 1)) := by
      have p0 := Nat.mul_le_mul_left q0 (Nat.mul_le_mul hm1 hm2)
      linarith only [p0]
    have hconst : 384 * 1327 * (q0 * (q0 + 2) * (q0 + 4)) ≤ 385 * 1326 * ((q0 - 1) * (q0 + 1) * (q0 + 3)) := by
      zify [show 1 ≤ q0 by omega]
      have hd : 1623 ≤ (q0 : ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show (0 : ℤ) ≤ q0 ^ 2 by positivity)]
    have h1 := Nat.mul_le_mul_left (384 * 1327) hmono
    have h2 := Nat.mul_lt_mul_of_pos_right hmain_ab (by positivity : 0 < (q0 + 1) * (q0 + 3))
    have h3 := Nat.mul_le_mul_right ((q1 - 1) * (q2 - 1)) hconst
    linarith only [h1, h2, h3]
  have hq1_hi : q1 ≤ 1721 := by
    by_contra h
    have hq1_ge : 1722 ≤ q1 := by omega
    have hm0 : q0 * 1458 ≤ 1459 * (q0 - 1) := by zify [show 1 ≤ q0 by omega]; linarith
    have hm1 : q1 * 1721 ≤ 1722 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
    have hm2 : q2 * 1723 ≤ 1724 * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; linarith
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul hm0 hm1) hm2
    have hc : 384 * 1327 * (1459 * 1722 * 1724) ≤ 385 * 1326 * (1458 * 1721 * 1723) := by norm_num
    have h1 := Nat.mul_le_mul_left (384 * 1327) hprod
    have h2 := Nat.mul_lt_mul_of_pos_right hmain_ab (by norm_num : 0 < 1458 * 1721 * 1723)
    have h3 := Nat.mul_le_mul_right ((q0 - 1) * (q1 - 1) * (q2 - 1)) hc
    linarith only [h1, h2, h3]
  have hq2_hi : q2 ≤ 2078 := by
    by_contra h
    have hq2_ge : 2079 ≤ q2 := by omega
    have hm0 : q0 * 1458 ≤ 1459 * (q0 - 1) := by zify [show 1 ≤ q0 by omega]; linarith
    have hm1 : q1 * 1470 ≤ 1471 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
    have hm2 : q2 * 2078 ≤ 2079 * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; linarith
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul hm0 hm1) hm2
    have hc : 384 * 1327 * (1459 * 1471 * 2079) ≤ 385 * 1326 * (1458 * 1470 * 2078) := by norm_num
    have h1 := Nat.mul_le_mul_left (384 * 1327) hprod
    have h2 := Nat.mul_lt_mul_of_pos_right hmain_ab (by norm_num : 0 < 1458 * 1470 * 2078)
    have h3 := Nat.mul_le_mul_right ((q0 - 1) * (q1 - 1) * (q2 - 1)) hc
    linarith only [h1, h2, h3]
  -- Excess properties
  set sigR := ∑ d ∈ R.divisors, d
  set SR := ∑ d ∈ R.properDivisors, d
  have hsigR_SR : SR + R = sigR := Erdos470_1155_1327.sum_proper_R_eq hRpos
  set E := (∑ d ∈ (1155 * R).divisors, d) - 2 * (1155 * R)
  have hE_eq : E = 2304 * sigR - 2310 * R := by dsimp only [E]; rw [hsig_n]; omega
  have hR_odd : R % 2 = 1 := by
    have h1327 : (1327 ^ e4) % 2 = 1 := Nat.pow_mod 1327 e4 2 ▸ by simp
    have hq0m : (q0 ^ f0) % 2 = 1 := by
      have : q0 % 2 = 1 := Nat.odd_iff.mp hq0odd
      rw [Nat.pow_mod, this]; simp
    have hq1m : (q1 ^ f1) % 2 = 1 := by
      have : q1 % 2 = 1 := Nat.odd_iff.mp hq1odd
      rw [Nat.pow_mod, this]; simp
    have hq2m : (q2 ^ f2) % 2 = 1 := by
      have : q2 % 2 = 1 := Nat.odd_iff.mp hq2odd
      rw [Nat.pow_mod, this]; simp
    simp [R, Nat.mul_mod, h1327, hq0m, hq1m, hq2m]
  have hE_mod : E % 12 = 6 := by omega
  have hE_ge6 : 6 ≤ E := by omega
  -- Upper bound: 1155 * sigR + 10000 <= 1161 * R, hence E <= 1149 * SR - 10000
  have hE_hi : E ≤ 1149 * SR - 10000 := by
    have hm0 : q0 * 1458 ≤ 1459 * (q0 - 1) := by zify [show 1 ≤ q0 by omega]; linarith
    have hm1 : q1 * 1470 ≤ 1471 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
    have hm2 : q2 * 1480 ≤ 1481 * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; linarith
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul hm0 hm1) hm2
    have h1 := Nat.mul_lt_mul_of_pos_left hsig_prod_lt (by norm_num : 0 < 1155 * (1458 * 1470 * 1480))
    have h2 : 1155 * (1327 * q0 * q1 * q2) * (1458 * 1470 * 1480) ≤
        1155 * (1327 * 1459 * 1471 * 1481) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) := by
      have := Nat.mul_le_mul_left (1155 * 1327) hprod; linarith only [this]
    have hsig_upper : 1155 * sigR + 10000 ≤ 1161 * R := by
      set den := 1326 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (1458 * 1470 * 1480)
      have hden_pos : 0 < den :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)) (by norm_num)
      have hmul : den * (1155 * sigR + 10000) ≤ den * (1161 * R) := by
        have ht1 : den * (1155 * sigR) <
            (1155 * (1327 * 1459 * 1471 * 1481)) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) * R := by
          have := Nat.mul_le_mul_right R h2
          dsimp only [den]; linarith only [h1, this]
        have hgap_tight : 1155 * (1327 * 1459 * 1471 * 1481) + 1326 * 1458 * 1470 * 1480 ≤
            1161 * (1326 * 1458 * 1470 * 1480) := by norm_num
        have hden_R : den * 10000 ≤ (1326 * 1458 * 1470 * 1480) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) * R := by
          have h10k : 10000 ≤ R := by
            have : 1327 * 1459 ≤ R := by
              calc 1327 * 1459 ≤ 1327 ^ e4 * q0 ^ f0 :=
                    Nat.mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
                      (le_trans (by omega : 1459 ≤ q0) (le_self_pow₀ (by omega) (by omega)))
                _ ≤ R := Nat.le_trans (Nat.le_mul_of_pos_right _ (by positivity))
                    (Nat.le_mul_of_pos_right _ (by positivity))
            omega
          dsimp only [den]
          calc 1326 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (1458 * 1470 * 1480) * 10000
              ≤ 1326 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (1458 * 1470 * 1480) * R :=
                Nat.mul_le_mul_left _ h10k
            _ = (1326 * 1458 * 1470 * 1480) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) * R := by ring
        calc den * (1155 * sigR + 10000)
            = den * (1155 * sigR) + den * 10000 := mul_add _ _ _
          _ ≤ (1155 * (1327 * 1459 * 1471 * 1481)) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) * R +
              (1326 * 1458 * 1470 * 1480) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) * R :=
                Nat.add_le_add (le_of_lt ht1) hden_R
          _ = (1155 * (1327 * 1459 * 1471 * 1481) + 1326 * 1458 * 1470 * 1480) *
              ((q0 - 1) * (q1 - 1) * (q2 - 1)) * R := by ring
          _ ≤ (1161 * (1326 * 1458 * 1470 * 1480)) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) * R :=
                Nat.mul_le_mul_right R (Nat.mul_le_mul_right _ hgap_tight)
          _ = den * (1161 * R) := by dsimp only [den]; ring
      exact Nat.le_of_mul_le_mul_left hmul hden_pos
    omega
  -- Common divisor helpers
  have h1_dvd : 1 ∣ R := one_dvd R
  have h1327_dvd : 1327 ∣ R :=
    (show 1327 ∣ 1327 ^ e4 from dvd_pow_self 1327 (by omega)).trans
      ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hq0_dvd : q0 ∣ R :=
    (show q0 ∣ q0 ^ f0 from dvd_pow_self q0 (by omega)).trans
      (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h1327q0_le_R : 1327 * q0 ≤ R := by
    calc 1327 * q0 ≤ 1327 ^ e4 * q0 ^ f0 :=
          Nat.mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) (le_self_pow₀ (by omega) (by omega))
      _ ≤ 1327 ^ e4 * q0 ^ f0 * q1 ^ f1 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
  have hcop_div : ∀ r, r ∣ R → (1155 : ℕ).Coprime r := fun r hr => hcop1155.coprime_dvd_right hr
  have hsub_divs_1155 : (1155 : ℕ).divisors ⊆ (1155 * R).properDivisors := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hd_le := Nat.le_of_dvd (by norm_num) hdvd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans (dvd_mul_right 1155 R),
      lt_of_le_of_lt hd_le (lt_mul_of_one_lt_right (by norm_num) (by linarith only [h1327q0_le_R, hq0_lo] : 1 < R))⟩
  have hsub_pdivs_r : ∀ r ∈ R.properDivisors,
      Erdos470_1155_1327.pdivs1155.image (· * r) ⊆ (1155 * R).properDivisors := by
    intro r hr x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    have hddvd := Nat.dvd_of_mem_divisors (Erdos470_1155_1327.pdivs_subset_divs hd)
    have hd_lt : d < 1155 := (Nat.mem_properDivisors.mp (Erdos470_1155_1327.pdivs1155_eq ▸ hd)).2
    have hrr := Nat.mem_properDivisors.mp hr
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul hddvd hrr.1,
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd_lt (Nat.pos_of_mem_properDivisors hr))
        (Nat.mul_le_mul_left 1155 (le_of_lt hrr.2))⟩
  have hfold_sub : ∀ rs : List ℕ, (∀ r ∈ rs, r ∈ R.properDivisors) →
      rs.foldr (fun r D => Erdos470_1155_1327.pdivs1155.image (· * r) ∪ D) ∅ ⊆
        (1155 * R).properDivisors := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r t ih =>
      simp only [List.foldr_cons]
      exact Finset.union_subset (hsub_pdivs_r r (hrs r (by simp))) (ih (fun x hx => hrs x (by simp [hx])))
  have h1327_pdiv : 1327 ∈ R.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨h1327_dvd, by linarith only [h1327q0_le_R, hq0_lo]⟩
  have hq0_pdiv : q0 ∈ R.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hq0_dvd, by linarith only [h1327q0_le_R, hq0_lo]⟩
  have hdisj_1_1327 : Disjoint (1155 : ℕ).divisors (Erdos470_1155_1327.pdivs1155.image (· * 1327)) := by
    have h := Erdos470_1155_1327.coprime_disjoint_divs (r₁ := 1) (r₂ := 1327)
      (by decide) (by decide) (by omega) (by norm_num) (by norm_num)
    refine h.mono ?_ (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
    intro x hx; exact Finset.mem_image.mpr ⟨x, hx, mul_one x⟩
  have hdisj_1_q0 : Disjoint (1155 : ℕ).divisors (Erdos470_1155_1327.pdivs1155.image (· * q0)) := by
    have h := Erdos470_1155_1327.coprime_disjoint_divs (r₁ := 1) (r₂ := q0)
      (by decide) (hcop_div q0 hq0_dvd) (by omega) (by norm_num) (by omega)
    refine h.mono ?_ (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
    intro x hx; exact Finset.mem_image.mpr ⟨x, hx, mul_one x⟩
  have hdisj_1327_q0 : Disjoint (Erdos470_1155_1327.pdivs1155.image (· * 1327))
      (Erdos470_1155_1327.pdivs1155.image (· * q0)) :=
    (Erdos470_1155_1327.coprime_disjoint_divs (r₁ := 1327) (r₂ := q0)
      (by decide) (hcop_div q0 hq0_dvd) (by omega) (by norm_num) (by omega)).mono
      (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
      (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
  set D1 := (1155 : ℕ).divisors ∪ Erdos470_1155_1327.pdivs1155.image (· * 1327)
  have hD1_sub : D1 ⊆ (1155 * R).properDivisors :=
    Finset.union_subset hsub_divs_1155 (hsub_pdivs_r 1327 h1327_pdiv)
  have hT_exists : ∃ T ⊆ (1155 * R).properDivisors, ∑ d ∈ T, d = E := by
    by_cases hE_le1 : E ≤ 2304
    · obtain ⟨T, hT, hsum⟩ := Erdos470_1155_1327.subSum_divs1155_mod12 hE_le1 hE_mod
      exact ⟨T, hT.trans hsub_divs_1155, hsum⟩
    by_cases hE_le2 : E < 5311
    · have hq0_in_im : q0 ∈ Erdos470_1155_1327.pdivs1155.image (· * q0) :=
        Finset.mem_image.mpr ⟨1, by decide, one_mul q0⟩
      have hq0_not_D1 : q0 ∉ D1 :=
        Finset.disjoint_right.mp (Finset.disjoint_union_left.mpr ⟨hdisj_1_q0, hdisj_1327_q0⟩) hq0_in_im
      have hq1_dvd : q1 ∣ R :=
        (show q1 ∣ q1 ^ f1 from dvd_pow_self q1 (by omega)).trans
          ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
      have h1327q0_lt_R : 1327 * q0 < R := by
        calc 1327 * q0 ≤ 1327 ^ e4 * q0 ^ f0 :=
              Nat.mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
                (le_self_pow₀ (by omega) (by omega))
          _ < 1327 ^ e4 * q0 ^ f0 * q1 ^ f1 :=
              lt_mul_of_one_lt_right (by positivity)
                (lt_of_lt_of_le (by omega : 1 < q1) (le_self_pow₀ (by omega) (by omega)))
          _ ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
      have hq1_pdiv : q1 ∈ R.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨hq1_dvd, by linarith only [h1327q0_lt_R, hq0_lo, hq1_hi]⟩
      have hq1_in_im : q1 ∈ Erdos470_1155_1327.pdivs1155.image (· * q1) :=
        Finset.mem_image.mpr ⟨1, by decide, one_mul q1⟩
      have hdisj_1_q1 : Disjoint (1155 : ℕ).divisors (Erdos470_1155_1327.pdivs1155.image (· * q1)) := by
        have h := Erdos470_1155_1327.coprime_disjoint_divs (r₁ := 1) (r₂ := q1)
          (by norm_num) (hcop1155_p q1 hq1p (by omega)) (by omega) (by norm_num) (by omega)
        refine h.mono ?_ (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
        simp
      have hdisj_1327_q1 : Disjoint (Erdos470_1155_1327.pdivs1155.image (· * 1327))
          (Erdos470_1155_1327.pdivs1155.image (· * q1)) :=
        (Erdos470_1155_1327.coprime_disjoint_divs (r₁ := 1327) (r₂ := q1)
          (hcop1155_p 1327 hp1327 (by omega)) (hcop1155_p q1 hq1p (by omega)) (by omega) (by norm_num) (by omega)).mono
          (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
          (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
      have hq1_not_D1 : q1 ∉ D1 :=
        Finset.disjoint_right.mp (Finset.disjoint_union_left.mpr ⟨hdisj_1_q1, hdisj_1327_q1⟩) hq1_in_im
      have hq1_not_D1q0 : q1 ∉ insert q0 D1 := by
        simp only [Finset.mem_insert, not_or]; exact ⟨by omega, hq1_not_D1⟩
      have hD1q0_sub : insert q0 D1 ⊆ (1155 * R).properDivisors :=
        Finset.insert_subset (hsub_pdivs_r q0 hq0_pdiv hq0_in_im) hD1_sub
      have hD1q0q1_sub : insert q1 (insert q0 D1) ⊆ (1155 * R).properDivisors :=
        Finset.insert_subset (hsub_pdivs_r q1 hq1_pdiv hq1_in_im) hD1q0_sub
      obtain ⟨T, hT, hsum⟩ := Erdos470_1155_1327.cover_2305_5310 hq0_lo hq0_hi hq1_lo hq1_hi
        (by omega) hE_le2 hdisj_1_1327 hq0_not_D1 hq1_not_D1q0
      exact ⟨T, hT.trans hD1q0q1_sub, hsum⟩
    · -- E >= 5311: base coverage via Dbase = D1 U q0*pdivs1155, then fold r > q0
      set Dbase := D1 ∪ Erdos470_1155_1327.pdivs1155.image (· * q0)
      have hbase_cov : ∀ y, 5311 ≤ y → y ≤ 1149 * (1 + 1327 + q0) - 10000 →
          Erdos470_1155_1327.SubSum Dbase y := fun y hy1 hy2 =>
        Erdos470_1155_1327.base_cover hq0_lo hq0_hi hy1 hy2 hdisj_1_1327 hdisj_1_q0 hdisj_1327_q0
      have hbase_sub : Dbase ⊆ (1155 * R).properDivisors :=
        Finset.union_subset hD1_sub (hsub_pdivs_r q0 hq0_pdiv)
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
      have hR_low : R.properDivisors.filter (· ≤ q0) = {1, 1327, q0} := by
        ext d; simp only [Finset.mem_filter, Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hdle⟩
          exact Erdos470_1155_1327.divisors_le_q0 hq0p hq1p hq2p hq0_lo hq0_hi hq01 hq12 hdvd hdle
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨h1_dvd, by linarith only [h1327q0_le_R, hq0_lo]⟩, by linarith only [hq0_lo]⟩
          · exact ⟨⟨h1327_dvd, by linarith only [h1327q0_le_R, hq0_lo]⟩, by linarith only [hq0_lo]⟩
          · exact ⟨⟨hq0_dvd, by linarith only [h1327q0_le_R, hq0_lo]⟩, le_rfl⟩
      have hbase_sum_eq : (1 + 1327 + q0) + rs.sum = SR := by
        have h1 : rs.sum = ∑ d ∈ Rrest, d := by
          rw [← Erdos470_1155_1327.list_sum_eq_toFinset_sum rs hrs_nodup]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp only [List.mem_toFinset, hrs_mem]
        have hsp := Finset.sum_filter_add_sum_filter_not R.properDivisors (· ≤ q0) id
        simp only [id_eq, not_le] at hsp
        rw [hR_low, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_singleton] at hsp
        dsimp only [Rrest, SR] at h1 ⊢
        omega
      have hstep_all : ∀ i (hi : i < rs.length),
          rs[i] ≤ 570 * ((1 + 1327 + q0) + (rs.take i).sum) := by
        intro i hi
        have hmem_i := (hrs_mem _).mp (List.getElem_mem hi)
        obtain ⟨⟨hdvd_i, hlt_i⟩, hgt_i⟩ := by
          simpa only [Rrest, Finset.mem_filter, Nat.mem_properDivisors] using hmem_i
        have hgap_i := Erdos470_1155_1327.R_div_gap570 he4 hf0 hf1 hf2 hq0p hq1p hq2p
          hq0_lo hq0_hi hq1_lo hq1_hi hq2_lo hq2_hi hq01 hq12 hdvd_i hgt_i
        have hsub_f : R.divisors.filter (· < rs[i]) ⊆ {1, 1327, q0} ∪ (rs.take i).toFinset := by
          intro x hx; obtain ⟨hxR, hxlt⟩ := Finset.mem_filter.mp hx
          have hxdvd := Nat.dvd_of_mem_divisors hxR
          by_cases hxq0 : x ≤ q0
          · apply Finset.mem_union_left
            simpa using Erdos470_1155_1327.divisors_le_q0 hq0p hq1p hq2p hq0_lo hq0_hi hq01 hq12 hxdvd hxq0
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
            rw [List.mem_toFinset, List.mem_iff_getElem]
            exact ⟨j, by simp; omega, by simp [List.getElem_take, hxj]⟩
        have hsum_le := Finset.sum_le_sum_of_subset (f := id) hsub_f
        simp only [id_eq] at hsum_le
        have hdisj_l : Disjoint ({1, 1327, q0} : Finset ℕ) (rs.take i).toFinset := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; rw [List.mem_toFinset] at hx2
          have := (Finset.mem_filter.mp ((hrs_mem x).mp (List.mem_of_mem_take hx2))).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1; omega
        rw [Finset.sum_union hdisj_l, Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega), Finset.sum_singleton,
            Erdos470_1155_1327.list_sum_eq_toFinset_sum _ hrs_nodup.take] at hsum_le
        exact hgap_i.trans (Nat.mul_le_mul_left 570 (by linarith))
      have hrs_in_R : ∀ r ∈ rs, r ∈ R.properDivisors := fun r hr =>
        (Finset.mem_filter.mp ((hrs_mem r).mp hr)).1
      have hres := Erdos470_1155_1327.fold_sorted_pdivs1155 Dbase rs (1 + 1327 + q0)
        (1149 * (1 + 1327 + q0))
        (fun r hr => Nat.pos_of_mem_properDivisors (hrs_in_R r hr))
        hrs_strict (by omega) le_rfl
        (fun r hr => by
          have hrr := Nat.mem_properDivisors.mp (hrs_in_R r hr)
          have hgt := (Finset.mem_filter.mp ((hrs_mem r).mp hr)).2
          have hdisj_1_r : Disjoint (1155 : ℕ).divisors (Erdos470_1155_1327.pdivs1155.image (· * r)) := by
            have h := Erdos470_1155_1327.coprime_disjoint_divs (r₁ := 1) (r₂ := r)
              (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega)
            refine h.mono ?_ (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
            intro x hx; exact Finset.mem_image.mpr ⟨x, hx, mul_one x⟩
          have hdisj_1327_r : Disjoint (Erdos470_1155_1327.pdivs1155.image (· * 1327))
              (Erdos470_1155_1327.pdivs1155.image (· * r)) :=
            (Erdos470_1155_1327.coprime_disjoint_divs (r₁ := 1327) (r₂ := r)
              (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega)).mono
              (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
              (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
          have hdisj_q0_r : Disjoint (Erdos470_1155_1327.pdivs1155.image (· * q0))
              (Erdos470_1155_1327.pdivs1155.image (· * r)) :=
            (Erdos470_1155_1327.coprime_disjoint_divs (r₁ := q0) (r₂ := r)
              (hcop_div q0 hq0_dvd) (hcop_div r hrr.1) (by omega) (by omega) (by omega)).mono
              (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
              (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
          exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_1_r, hdisj_1327_r⟩, hdisj_q0_r⟩)
        (fun r1 h1 r2 h2 hne => by
          have hr1 := Nat.mem_properDivisors.mp (hrs_in_R r1 h1)
          have hr2 := Nat.mem_properDivisors.mp (hrs_in_R r2 h2)
          exact (Erdos470_1155_1327.coprime_disjoint_divs (hcop_div r1 hr1.1) (hcop_div r2 hr2.1) hne
            (Nat.pos_of_mem_properDivisors (hrs_in_R r1 h1)) (Nat.pos_of_mem_properDivisors (hrs_in_R r2 h2))).mono
            (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs)
            (Finset.image_subset_image Erdos470_1155_1327.pdivs_subset_divs))
        hstep_all hbase_cov E (by omega) (by rwa [hbase_sum_eq])
      obtain ⟨T, hT, hTsum⟩ := hres
      exact ⟨T, hT.trans (Finset.union_subset hbase_sub (hfold_sub rs hrs_in_R)), hTsum⟩
  exact hnotpp (Erdos470_1155_1327.is_pseudoperfect_of_excess_sum (by positivity) hab hT_exists)
