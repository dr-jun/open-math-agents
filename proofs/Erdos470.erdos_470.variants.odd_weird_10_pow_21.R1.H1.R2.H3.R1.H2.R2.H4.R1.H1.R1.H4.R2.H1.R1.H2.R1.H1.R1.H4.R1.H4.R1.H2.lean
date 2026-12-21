import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2
-- Credit: @dr-jun
-- Proof: Universal divisor-sum completeness for n = 315 * R with R = 313^e * q0^f0 * q1^f1 * q2^f2 < 10^21/315,
-- q0 in {317, 331, 337}, q0 < q1 < q2 primes.
-- Using S315 = [0, 624] \ {2, 307, 310..314, 317, 622}, we prove:
--   1. Primitivity forces q1 <= 622 and q2 <= 5430 (and n < 10^21 forces some exponent odd, so 3 | E and E % 4 = 2).
--   2. Base layer S315 + 313*S315 + q0*S315 covers [650, 624*(1+313+q0) - 650] and all x < 650 with 3 | x, x % 4 = 2.
--   3. Every subsequent proper divisor d of R satisfies d + 217 <= 104 * sum_{r | R, r < d} r (i.e. 6*d <= T - 2*650),
--      so greedy folding with S315 (max gap 6) covers E = sigma(n) - 2*n, proving n.Pseudoperfect.

namespace Erdos470_315_313_315_339

private def S315Good (s : ℕ) : Prop :=
  s ≤ 624 ∧ s ≠ 2 ∧ s ≠ 307 ∧ s ≠ 310 ∧ s ≠ 311 ∧ s ≠ 312 ∧ s ≠ 313 ∧ s ≠ 314 ∧ s ≠ 317 ∧ s ≠ 622

private lemma S315Good_symm {s : ℕ} (h : S315Good s) : S315Good (624 - s) := by
  unfold S315Good at *; omega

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

private def pair315 (y : ℕ) : Prop :=
  ∃ s0 s1 : ℕ, S315Good s0 ∧ S315Good s1 ∧ s0 + 313 * s1 = y

private lemma pair315_of_div {y : ℕ}
    (h : (y % 313 ≠ 2 ∧ y % 313 ≠ 307 ∧ y % 313 ≠ 310 ∧ y % 313 ≠ 311 ∧ y % 313 ≠ 312 ∧
          S315Good (y / 313)) ∨
         (y % 313 ≤ 311 ∧ S315Good (y % 313 + 313) ∧ 1 ≤ y / 313 ∧ S315Good (y / 313 - 1))) :
    pair315 y := by
  rcases h with ⟨h1, h2, h3, h4, h5, hq⟩ | ⟨hr, hs0, hq1, hs1⟩
  · refine ⟨y % 313, y / 313, ?_, hq, by omega⟩
    unfold S315Good; omega
  · refine ⟨y % 313 + 313, y / 313 - 1, hs0, hs1, by omega⟩

private lemma pair315_mid {y : ℕ}
    (hq : (4 ≤ y / 313 ∧ y / 313 ≤ 306) ∨ (319 ≤ y / 313 ∧ y / 313 ≤ 621))
    (hr : y % 313 ≠ 312) : pair315 y := by
  apply pair315_of_div
  by_cases hbad : y % 313 = 2 ∨ y % 313 = 307 ∨ y % 313 = 310 ∨ y % 313 = 311
  · right
    refine ⟨by omega, ?_, by omega, ?_⟩
    · unfold S315Good; rcases hbad with h | h | h | h <;> omega
    · unfold S315Good; rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · left
    refine ⟨by omega, by omega, by omega, by omega, hr, ?_⟩
    unfold S315Good; rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private def base315 (q0 x : ℕ) : Prop :=
  ∃ s0 s1 s2 : ℕ, S315Good s0 ∧ S315Good s1 ∧ S315Good s2 ∧ s0 + 313 * s1 + q0 * s2 = x

private lemma base315_symm {q0 x : ℕ} (h : base315 q0 x) :
    base315 q0 (624 * (1 + 313 + q0) - x) := by
  rcases h with ⟨s0, s1, s2, h0, h1, h2, heq⟩
  have hle0 := h0.1; have hle1 := h1.1; have hle2 := h2.1
  have htot : x ≤ 624 * (1 + 313 + q0) := by
    calc x = s0 + 313 * s1 + q0 * s2 := heq.symm
      _ ≤ 624 + 313 * 624 + q0 * 624 := by
        exact Nat.add_le_add (Nat.add_le_add hle0 (Nat.mul_le_mul_left 313 hle1)) (Nat.mul_le_mul_left q0 hle2)
      _ = 624 * (1 + 313 + q0) := by ring
  refine ⟨624 - s0, 624 - s1, 624 - s2, S315Good_symm h0, S315Good_symm h1, S315Good_symm h2, ?_⟩
  zify [hle0, hle1, hle2, htot]
  have heqZ : (s0 : ℤ) + 313 * s1 + q0 * s2 = x := by exact_mod_cast heq
  linarith

private lemma base315_small_q0 {q0 x : ℕ} (hq0 : q0 = 317 ∨ q0 = 331 ∨ q0 = 337)
    (hx : x ≤ 2287) (hbad : x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 311 ∧ x ≠ 312 ∧ x ≠ 627 ∧ x ≠ 629) :
    base315 q0 x := by
  have try_s2 : ∀ s2, S315Good s2 → s2 * q0 ≤ x → pair315 (x - s2 * q0) → base315 q0 x := by
    intro s2 hs2 hle ⟨s0, s1, h0, h1, heq⟩
    exact ⟨s0, s1, s2, h0, h1, hs2, by rw [mul_comm q0 s2]; omega⟩
  by_cases hs0 : pair315 x
  · exact try_s2 0 (by unfold S315Good; omega) (by omega) (by simpa using hs0)
  · by_cases hx1 : q0 ≤ x ∧ pair315 (x - q0)
    · exact try_s2 1 (by unfold S315Good; omega) (by omega) (by simpa using hx1.2)
    · have hpair_miss : ∀ y, y ≤ 2287 → ¬ pair315 y →
          y = 2 ∨ y = 307 ∨ y = 310 ∨ y = 311 ∨ y = 312 ∨
          y = 625 ∨ y = 626 ∨ y = 627 ∨ y = 630 ∨ y = 935 ∨ y = 938 ∨ y = 941 ∨
          y = 1246 ∨ y = 1249 ∨ y = 1250 ∨ y = 1251 ∨ y = 1564 ∨ y = 1877 ∨ y = 2190 := by
        intro y hy hnp
        by_contra hc
        apply hnp
        apply pair315_of_div
        have hqle : y / 313 ≤ 7 := by omega
        by_cases hq2 : y / 313 = 2
        · by_cases hr_lt : y % 313 ≤ 311 ∧ y % 313 ≠ 0 ∧ y % 313 ≠ 1 ∧ y % 313 ≠ 4 ∧ y % 313 ≠ 309
          · right; refine ⟨by omega, ?_, by omega, ?_⟩ <;> (unfold S315Good; omega)
          · exfalso; omega
        · by_cases hq3 : y / 313 = 3
          · by_cases hr_ok : y % 313 ≠ 2 ∧ y % 313 ≠ 307 ∧ y % 313 ≠ 310 ∧ y % 313 ≠ 311 ∧ y % 313 ≠ 312
            · left; refine ⟨hr_ok.1, hr_ok.2.1, hr_ok.2.2.1, hr_ok.2.2.2.1, hr_ok.2.2.2.2, ?_⟩; unfold S315Good; omega
            · exfalso; omega
          · by_cases hr312 : y % 313 = 312
            · exfalso; omega
            · by_cases hr_bad : y % 313 = 2 ∨ y % 313 = 307 ∨ y % 313 = 310 ∨ y % 313 = 311
              · right; refine ⟨by omega, ?_, by omega, ?_⟩ <;> (unfold S315Good; rcases hr_bad with h | h | h | h <;> omega)
              · left; refine ⟨by omega, by omega, by omega, by omega, hr312, ?_⟩; unfold S315Good; omega
      have hmx := hpair_miss x hx hs0
      by_cases hqle : q0 ≤ x
      · have hnp1 : ¬ pair315 (x - q0) := fun hp => hx1 ⟨hqle, hp⟩
        have hmx1 := hpair_miss (x - q0) (by omega) hnp1
        exfalso
        rcases hq0 with rfl | rfl | rfl <;>
          rcases hmx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hmx1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
          omega
      · exfalso
        rcases hq0 with rfl | rfl | rfl <;>
          rcases hmx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          omega

private lemma base315_cover {q0 x : ℕ} (hq0 : q0 = 317 ∨ q0 = 331 ∨ q0 = 337)
    (hx_hi : x ≤ 624 * (1 + 313 + q0))
    (hlo : 650 ≤ x ∨ (x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 311 ∧ x ≠ 312 ∧ x ≠ 627 ∧ x ≠ 629))
    (hhi : x ≤ 624 * (1 + 313 + q0) - 650) : base315 q0 x := by
  have half : ∀ y, y ≤ 624 * (1 + 313 + q0) / 2 →
      (650 ≤ y ∨ (y ≠ 2 ∧ y ≠ 307 ∧ y ≠ 310 ∧ y ≠ 311 ∧ y ≠ 312 ∧ y ≠ 627 ∧ y ≠ 629)) →
      base315 q0 y := by
    intro y hy hyok
    by_cases h1 : y ≤ 2287
    · exact base315_small_q0 hq0 h1 (by omega)
    · by_cases h2 : y ≤ 300 * 313
      · by_cases hr : y % 313 ≠ 312
        · obtain ⟨s0, s1, h0, h1', heq⟩ := pair315_mid (Or.inl ⟨by omega, by omega⟩) hr
          exact ⟨s0, s1, 0, h0, h1', by unfold S315Good; omega, by omega⟩
        · have hr1 : (y - q0) % 313 ≠ 312 := by rcases hq0 with rfl | rfl | rfl <;> omega
          have hyq : q0 ≤ y := by rcases hq0 with rfl | rfl | rfl <;> omega
          obtain ⟨s0, s1, h0, h1', heq⟩ := pair315_mid (Or.inl ⟨by rcases hq0 with rfl | rfl | rfl <;> omega, by omega⟩) hr1
          exact ⟨s0, s1, 1, h0, h1', by unfold S315Good; omega, by omega⟩
      · set k := (y - 200 * 313) / q0
        set s2a := if 306 ≤ k ∧ k ≤ 318 then k - 15 else k
        have hka : S315Good s2a ∧ S315Good (s2a + 1) := by
          rcases hq0 with rfl | rfl | rfl <;> (unfold S315Good; dsimp only [s2a, k]; split_ifs <;> omega)
        have hya : s2a * q0 ≤ y ∧ (s2a + 1) * q0 ≤ y := by
          rcases hq0 with rfl | rfl | rfl <;> (dsimp only [s2a, k]; split_ifs <;> omega)
        have hqa : (4 ≤ (y - s2a * q0) / 313 ∧ (y - s2a * q0) / 313 ≤ 306) ∧
                   (4 ≤ (y - (s2a + 1) * q0) / 313 ∧ (y - (s2a + 1) * q0) / 313 ≤ 306) := by
          rcases hq0 with rfl | rfl | rfl <;> (dsimp only [s2a, k]; split_ifs <;> omega)
        by_cases hr : (y - s2a * q0) % 313 ≠ 312
        · obtain ⟨s0, s1, h0, h1', heq⟩ := pair315_mid (Or.inl hqa.1) hr
          exact ⟨s0, s1, s2a, h0, h1', hka.1, by rw [mul_comm q0 s2a]; omega⟩
        · have hr1 : (y - (s2a + 1) * q0) % 313 ≠ 312 := by
            rcases hq0 with rfl | rfl | rfl <;> omega
          obtain ⟨s0, s1, h0, h1', heq⟩ := pair315_mid (Or.inl hqa.2) hr1
          exact ⟨s0, s1, s2a + 1, h0, h1', hka.2, by rw [mul_comm q0 (s2a + 1)]; omega⟩
  by_cases hle : x ≤ 624 * (1 + 313 + q0) / 2
  · exact half x hle hlo
  · have hcomp := half (624 * (1 + 313 + q0) - x) (by omega) (Or.inl (by omega))
    have hback := base315_symm hcomp
    rwa [Nat.sub_sub_self hx_hi] at hback

private lemma s315_floor (t : ℕ) (ht : t ≤ 624) :
    ∃ s : ℕ, S315Good s ∧ s ≤ t ∧ t - s ≤ 5 := by
  by_cases h2 : t = 2
  · exact ⟨1, by unfold S315Good; omega, by omega, by omega⟩
  by_cases h307 : t = 307
  · exact ⟨306, by unfold S315Good; omega, by omega, by omega⟩
  by_cases h310 : 310 ≤ t ∧ t ≤ 314
  · exact ⟨309, by unfold S315Good; omega, by omega, by omega⟩
  by_cases h317 : t = 317
  · exact ⟨316, by unfold S315Good; omega, by omega, by omega⟩
  by_cases h622 : t = 622
  · exact ⟨621, by unfold S315Good; omega, by omega, by omega⟩
  · exact ⟨t, by unfold S315Good; omega, le_rfl, by omega⟩

private lemma fold_gap_step {D : Finset ℕ} {T r x : ℕ}
    (hr : 0 < r)
    (hgap : 6 * r + 1300 ≤ T)
    (hcov : ∀ y, 650 ≤ y → y ≤ T - 650 → SubSum D y)
    (hd : Disjoint D ((315 : ℕ).divisors.image (· * r)))
    (hx_lo : 650 ≤ x) (hx_hi : x ≤ T + 624 * r - 650) :
    SubSum (D ∪ (315 : ℕ).divisors.image (· * r)) x := by
  set t := (x - 650) / r
  by_cases hbig : t ≤ 624
  · obtain ⟨s, hs, hst, hdiff⟩ := s315_floor t hbig
    have hlo : 650 ≤ x - s * r := by
      have : s * r ≤ t * r := Nat.mul_le_mul_right r hst
      have : t * r ≤ x - 650 := Nat.div_mul_le_self (x - 650) r
      omega
    have hhi : x - s * r ≤ T - 650 := by
      have h1 : x - 650 < (t + 1) * r := by
        simpa only [mul_comm] using Nat.lt_mul_div_succ (x - 650) hr
      have h2 : (t + 1 - s) * r ≤ 6 * r := Nat.mul_le_mul_right r (by omega)
      have h3 : (t + 1) * r = s * r + (t + 1 - s) * r := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hy := hcov (x - s * r) hlo hhi
    have hsD := subSum_image_mul hr (subSum_315_of_good hs)
    have hadd := subSum_union_add hd hy hsD
    have heq : x - s * r + s * r = x := Nat.sub_add_cancel (by omega)
    rwa [heq] at hadd
  · have h624 : 624 * r ≤ x - 650 := by
      have h1 : 624 * r ≤ t * r := Nat.mul_le_mul_right r (by omega)
      exact h1.trans (Nat.div_mul_le_self (x - 650) r)
    have hy := hcov (x - 624 * r) (by omega) (by omega)
    have hsD := subSum_image_mul hr (subSum_315_of_good (s := 624) (by unfold S315Good; omega))
    have hadd := subSum_union_add hd hy hsD
    have heq : x - 624 * r + 624 * r = x := Nat.sub_add_cancel (by omega)
    rwa [heq] at hadd

private lemma fold_sorted_divs (base : Finset ℕ) (rs : List ℕ) (accSum : ℕ)
    (hpos : ∀ r ∈ rs, 0 < r)
    (hpair : rs.Pairwise (· < ·))
    (hdisj_base : ∀ r ∈ rs, Disjoint base ((315 : ℕ).divisors.image (· * r)))
    (hdisj_rs : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ →
      Disjoint ((315 : ℕ).divisors.image (· * r₁)) ((315 : ℕ).divisors.image (· * r₂)))
    (hstep : ∀ i (hi : i < rs.length),
      rs[i] + 217 ≤ 104 * (accSum + (rs.take i).sum))
    (hcov : ∀ y, 650 ≤ y → y ≤ 624 * accSum - 650 → SubSum base y) :
    ∀ y, 650 ≤ y → y ≤ 624 * (accSum + rs.sum) - 650 →
      SubSum (base ∪ rs.foldr (fun r D => (315 : ℕ).divisors.image (· * r) ∪ D) ∅) y := by
  induction rs generalizing base accSum with
  | nil =>
    intro y hy1 hy2
    simp only [List.sum_nil, add_zero, List.foldr_nil, Finset.union_empty] at hy2 ⊢
    exact hcov y hy1 hy2
  | cons r rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hpos hdisj_base
    have hstep0 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.sum_nil, add_zero] at hstep0
    have hgap : 6 * r + 1300 ≤ 624 * accSum := by omega
    have hcov1 : ∀ y, 650 ≤ y → y ≤ 624 * (accSum + r) - 650 →
        SubSum (base ∪ (315 : ℕ).divisors.image (· * r)) y := by
      intro y hy1 hy2
      apply fold_gap_step hpos.1 hgap hcov hdisj_base.1 hy1
      rwa [mul_add] at hy2
    have hr_not_rest : ∀ r' ∈ rest, r' ≠ r := by
      intro r' hr'
      exact ne_of_gt ((List.pairwise_cons.mp hpair).1 r' hr')
    have hdisj1 : ∀ r' ∈ rest,
        Disjoint (base ∪ (315 : ℕ).divisors.image (· * r)) ((315 : ℕ).divisors.image (· * r')) := by
      intro r' hr'
      refine Finset.disjoint_union_left.mpr ⟨hdisj_base.2 r' hr', ?_⟩
      exact hdisj_rs r (by simp) r' (by simp [hr']) (hr_not_rest r' hr').symm
    have hdisj_rest : ∀ r₁ ∈ rest, ∀ r₂ ∈ rest, r₁ ≠ r₂ →
        Disjoint ((315 : ℕ).divisors.image (· * r₁)) ((315 : ℕ).divisors.image (· * r₂)) :=
      fun r₁ h1 r₂ h2 hne => hdisj_rs r₁ (by simp [h1]) r₂ (by simp [h2]) hne
    have hstep_rest : ∀ i (hi : i < rest.length),
        rest[i] + 217 ≤ 104 * ((accSum + r) + (rest.take i).sum) := by
      intro i hi
      have h := hstep (i + 1) (by simp [hi])
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at h
      linarith
    have hres := ih (base ∪ (315 : ℕ).divisors.image (· * r)) (accSum + r)
      hpos.2 (List.pairwise_cons.mp hpair).2 hdisj1 hdisj_rest hstep_rest hcov1
    intro y hy1 hy2
    have hbound : y ≤ 624 * (accSum + r + rest.sum) - 650 := by
      simp only [List.sum_cons] at hy2
      rwa [add_assoc]
    obtain ⟨T, hT, rfl⟩ := hres y hy1 hbound
    refine ⟨T, hT.trans ?_, rfl⟩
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
  have hd1pos : 0 < d1 := Nat.pos_of_mem_divisors hd1
  exact hne (Nat.eq_of_mul_eq_mul_left hd1pos heq.symm)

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
  rw [hpd]
  exact Finset.sum_erase_add _ _ hmem

private lemma R_div_gap_pow {e f0 f1 f2 q0 q1 q2 : ℕ}
    (hf0 : 1 ≤ f0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq0_lo : 317 ≤ q0) (hq0_hi : q0 ≤ 337) (hq1_lo : 331 ≤ q1) (hq2_lo : 337 ≤ q2)
    (hq01 : q0 < q1) (hq12 : q1 < q2) (hq1_hi : q1 ≤ 622) (hq2_hi : q2 ≤ 5430)
    (hq0p : q0.Prime) (hp313 : Nat.Prime 313) (hq1p : q1.Prime) (k : ℕ) (hk : 2 ≤ k) (hke : k ≤ e) :
    313 ^ k + 217 ≤ 104 * ∑ y ∈ (313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2).divisors.filter (· < 313 ^ k), y := by
  set R := 313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hRpos : 0 < R := by
    have : 0 < q0 := by omega
    have : 0 < q1 := by omega
    have : 0 < q2 := by omega
    positivity
  have hle_sum : ∀ {bd : ℕ} (S : Finset ℕ), (∀ x ∈ S, x ∣ R ∧ x < bd) →
      ∑ x ∈ S, x ≤ ∑ x ∈ R.divisors.filter (· < bd), x := by
    intro bd S hS
    apply Finset.sum_le_sum_of_subset
    intro x hx
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hS x hx).1, hRpos.ne'⟩, (hS x hx).2⟩
  have mk_dvd : ∀ a' b' c' m', a' ≤ e → b' ≤ f0 → c' ≤ f1 → m' ≤ f2 →
      313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' ∣ R := by
    intro a' b' c' m' ha' hb' hc' hm'
    refine Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ ?_) ?_) ?_ <;>
      exact Nat.pow_dvd_pow _ (by assumption)
  let M := 313 ^ (k - 2)
  have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hMeq : 313 ^ k = M * (313 * 313) := by
    calc 313 ^ k = 313 ^ (k - 2 + 2) := by congr 1; omega
      _ = M * (313 * 313) := by rw [pow_add]; ring
  let S : Finset ℕ := {M * 313, M * q0, M * q1, M * q2}
  have hS_sub : ∀ x ∈ S, x ∣ R ∧ x < 313 ^ k := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * 313 = 313 ^ (k - 1) * q0 ^ 0 * q1 ^ 0 * q2 ^ 0 := by
        simp only [pow_zero, mul_one]; rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * q0 = 313 ^ (k - 2) * q0 ^ 1 * q1 ^ 0 * q2 ^ 0 := by simp [M]
      rw [this]; exact mk_dvd _ _ _ _ (by omega) hf0 (by omega) (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * q1 = 313 ^ (k - 2) * q0 ^ 0 * q1 ^ 1 * q2 ^ 0 := by simp [M]
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) hf1 (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * q2 = 313 ^ (k - 2) * q0 ^ 0 * q1 ^ 0 * q2 ^ 1 := by simp [M]
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) hf2
  have hSsum : ∑ x ∈ S, x = M * (313 + q0 + q1 + q2) := by
    have hne1 : M * 313 ≠ M * q0 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne2 : M * 313 ≠ M * q1 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne3 : M * 313 ≠ M * q2 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne4 : M * q0 ≠ M * q1 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne5 : M * q0 ≠ M * q2 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne6 : M * q1 ≠ M * q2 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    simp only [S]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne1, hne2, hne3⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne4, hne5⟩),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne6), Finset.sum_singleton]
    ring
  have hle := hle_sum S hS_sub
  rw [hSsum] at hle
  have hconst : 313 * 313 + 217 ≤ 104 * (313 + q0 + q1 + q2) := by omega
  calc 313 ^ k + 217 = M * (313 * 313) + 217 := by rw [hMeq]
    _ ≤ M * (313 * 313) + M * 217 := Nat.add_le_add_left (Nat.le_mul_of_pos_left 217 hMpos) _
    _ = M * (313 * 313 + 217) := by ring
    _ ≤ M * (104 * (313 + q0 + q1 + q2)) := Nat.mul_le_mul_left M hconst
    _ = 104 * (M * (313 + q0 + q1 + q2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 104 hle

private lemma R_div_gap_pair {e f0 f1 f2 q0 q1 q2 : ℕ}
    (hf0 : 1 ≤ f0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq0_lo : 317 ≤ q0) (hq0_hi : q0 ≤ 337) (hq1_lo : 331 ≤ q1) (hq2_lo : 337 ≤ q2)
    (hq01 : q0 < q1) (hq12 : q1 < q2) (hq1_hi : q1 ≤ 622) (hq2_hi : q2 ≤ 5430)
    (hq0p : q0.Prime) (hp313 : Nat.Prime 313) (hq1p : q1.Prime) (a' b' : ℕ) (ha1 : 1 ≤ a') (hae : a' ≤ e) (hb1 : 1 ≤ b') (hbf : b' ≤ f0) :
    313 ^ a' * q0 ^ b' + 217 ≤
      104 * ∑ y ∈ (313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2).divisors.filter (· < 313 ^ a' * q0 ^ b'), y := by
  set R := 313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hRpos : 0 < R := by
    have : 0 < q0 := by omega
    have : 0 < q1 := by omega
    have : 0 < q2 := by omega
    positivity
  have hle_sum : ∀ {bd : ℕ} (S : Finset ℕ), (∀ x ∈ S, x ∣ R ∧ x < bd) →
      ∑ x ∈ S, x ≤ ∑ x ∈ R.divisors.filter (· < bd), x := by
    intro bd S hS
    apply Finset.sum_le_sum_of_subset
    intro x hx
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hS x hx).1, hRpos.ne'⟩, (hS x hx).2⟩
  have mk_dvd : ∀ a' b' c' m', a' ≤ e → b' ≤ f0 → c' ≤ f1 → m' ≤ f2 →
      313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' ∣ R := by
    intro a' b' c' m' ha' hb' hc' hm'
    refine Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ ?_) ?_) ?_ <;>
      exact Nat.pow_dvd_pow _ (by assumption)
  let M := 313 ^ (a' - 1) * q0 ^ (b' - 1)
  have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMeq : 313 ^ a' * q0 ^ b' = M * (313 * q0) := by
    calc 313 ^ a' * q0 ^ b'
        = (313 ^ (a' - 1) * 313) * (q0 ^ (b' - 1) * q0) := by
            rw [← pow_succ, ← pow_succ, show a' - 1 + 1 = a' by omega, show b' - 1 + 1 = b' by omega]
      _ = M * (313 * q0) := by ring
  let S : Finset ℕ := {M * 313, M * q0, M * q1, M * q2}
  have hS_sub : ∀ x ∈ S, x ∣ R ∧ x < 313 ^ a' * q0 ^ b' := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * 313 = 313 ^ a' * q0 ^ (b' - 1) * q1 ^ 0 * q2 ^ 0 := by
        simp only [pow_zero, mul_one, M]
        have hp : 313 ^ a' = 313 ^ (a' - 1) * 313 := by rw [← pow_succ, show a' - 1 + 1 = a' by omega]
        rw [hp]; ring
      rw [this]; exact mk_dvd _ _ _ _ hae (by omega) (by omega) (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * q0 = 313 ^ (a' - 1) * q0 ^ b' * q1 ^ 0 * q2 ^ 0 := by
        simp only [pow_zero, mul_one, M]
        have hp : q0 ^ b' = q0 ^ (b' - 1) * q0 := by rw [← pow_succ, show b' - 1 + 1 = b' by omega]
        rw [hp]; ring
      rw [this]; exact mk_dvd _ _ _ _ (by omega) hbf (by omega) (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * q1 = 313 ^ (a' - 1) * q0 ^ (b' - 1) * q1 ^ 1 * q2 ^ 0 := by simp [M]
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) hf1 (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * q2 = 313 ^ (a' - 1) * q0 ^ (b' - 1) * q1 ^ 0 * q2 ^ 1 := by simp [M]
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) (by omega) hf2
  have hSsum : ∑ x ∈ S, x = M * (313 + q0 + q1 + q2) := by
    have hne1 : M * 313 ≠ M * q0 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne2 : M * 313 ≠ M * q1 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne3 : M * 313 ≠ M * q2 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne4 : M * q0 ≠ M * q1 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne5 : M * q0 ≠ M * q2 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    have hne6 : M * q1 ≠ M * q2 := fun h => by have := Nat.eq_of_mul_eq_mul_left hMpos h; omega
    simp only [S]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne1, hne2, hne3⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne4, hne5⟩),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne6), Finset.sum_singleton]
    ring
  have hle := hle_sum S hS_sub
  rw [hSsum] at hle
  have hconst : 313 * q0 + 217 ≤ 104 * (313 + q0 + q1 + q2) := by nlinarith
  calc 313 ^ a' * q0 ^ b' + 217 = M * (313 * q0) + 217 := by rw [hMeq]
    _ ≤ M * (313 * q0) + M * 217 := Nat.add_le_add_left (Nat.le_mul_of_pos_left 217 hMpos) _
    _ = M * (313 * q0 + 217) := by ring
    _ ≤ M * (104 * (313 + q0 + q1 + q2)) := Nat.mul_le_mul_left M hconst
    _ = 104 * (M * (313 + q0 + q1 + q2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 104 hle

private lemma R_div_gap_six {e f0 f1 f2 q0 q1 q2 : ℕ}
    (hf0 : 1 ≤ f0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq0_lo : 317 ≤ q0) (hq0_hi : q0 ≤ 337) (hq1_lo : 331 ≤ q1) (hq2_lo : 337 ≤ q2)
    (hq01 : q0 < q1) (hq12 : q1 < q2) (hq1_hi : q1 ≤ 622) (hq2_hi : q2 ≤ 5430)
    (hq0p : q0.Prime) (hp313 : Nat.Prime 313) (hq1p : q1.Prime) (a' b' c' m' : ℕ)
    (ha1 : 1 ≤ a') (hae : a' ≤ e) (hb1 : 1 ≤ b') (hbf : b' ≤ f0) (hc1 : 1 ≤ c') (hcf : c' ≤ f1) (hm' : m' < f2) :
    313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' + 217 ≤
      104 * ∑ y ∈ (313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2).divisors.filter (· < 313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m'), y := by
  set R := 313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hRpos : 0 < R := by
    have : 0 < q0 := by omega
    have : 0 < q1 := by omega
    have : 0 < q2 := by omega
    positivity
  have hle_sum : ∀ {bd : ℕ} (S : Finset ℕ), (∀ x ∈ S, x ∣ R ∧ x < bd) →
      ∑ x ∈ S, x ≤ ∑ x ∈ R.divisors.filter (· < bd), x := by
    intro bd S hS
    apply Finset.sum_le_sum_of_subset
    intro x hx
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hS x hx).1, hRpos.ne'⟩, (hS x hx).2⟩
  have mk_dvd : ∀ a' b' c' m', a' ≤ e → b' ≤ f0 → c' ≤ f1 → m' ≤ f2 →
      313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' ∣ R := by
    intro a' b' c' m' ha' hb' hc' hm'
    refine Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ ?_) ?_) ?_ <;>
      exact Nat.pow_dvd_pow _ (by assumption)
  let M := 313 ^ (a' - 1) * q0 ^ (b' - 1) * q1 ^ (c' - 1) * q2 ^ m'
  have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMeq : 313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' = M * (313 * q0 * q1) := by
    calc 313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m'
        = (313 ^ (a' - 1) * 313) * (q0 ^ (b' - 1) * q0) * (q1 ^ (c' - 1) * q1) * q2 ^ m' := by
            rw [← pow_succ, ← pow_succ, ← pow_succ,
                show a' - 1 + 1 = a' by omega, show b' - 1 + 1 = b' by omega, show c' - 1 + 1 = c' by omega]
      _ = M * (313 * q0 * q1) := by ring
  let S : Finset ℕ := {M * (313 * q0), M * (313 * q1), M * (q0 * q1), M * (313 * q2), M * (q0 * q2), M * (q1 * q2)}
  have h12 : 313 * q0 < 313 * q1 := Nat.mul_lt_mul_of_pos_left hq01 (by norm_num)
  have h23 : 313 * q1 < q0 * q1 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h14 : 313 * q0 < 313 * q2 := Nat.mul_lt_mul_of_pos_left (lt_trans hq01 hq12) (by norm_num)
  have h24 : 313 * q1 < 313 * q2 := Nat.mul_lt_mul_of_pos_left hq12 (by norm_num)
  have h35 : q0 * q1 < q0 * q2 := Nat.mul_lt_mul_of_pos_left hq12 (by omega)
  have h45 : 313 * q2 < q0 * q2 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h56 : q0 * q2 < q1 * q2 := Nat.mul_lt_mul_of_pos_right hq01 (by omega)
  have h6_lt : q1 * q2 < 313 * q0 * q1 := by
    have hq2_lt : q2 < 313 * q0 := by omega
    calc q1 * q2 = q2 * q1 := mul_comm _ _
      _ < (313 * q0) * q1 := Nat.mul_lt_mul_of_pos_right hq2_lt (by omega)
  have hS_sub : ∀ x ∈ S, x ∣ R ∧ x < 313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos⟩
      have : M * (313 * q0) = 313 ^ a' * q0 ^ b' * q1 ^ (c' - 1) * q2 ^ m' := by
        simp only [M]
        have hpa : 313 ^ a' = 313 ^ (a' - 1) * 313 := by rw [← pow_succ, show a' - 1 + 1 = a' by omega]
        have hpb : q0 ^ b' = q0 ^ (b' - 1) * q0 := by rw [← pow_succ, show b' - 1 + 1 = b' by omega]
        rw [hpa, hpb]; ring
      rw [this]; exact mk_dvd _ _ _ _ hae hbf (by omega) (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (lt_trans (lt_trans h23 h35) (lt_trans h56 h6_lt)) hMpos⟩
      have : M * (313 * q1) = 313 ^ a' * q0 ^ (b' - 1) * q1 ^ c' * q2 ^ m' := by
        simp only [M]
        have hpa : 313 ^ a' = 313 ^ (a' - 1) * 313 := by rw [← pow_succ, show a' - 1 + 1 = a' by omega]
        have hpc : q1 ^ c' = q1 ^ (c' - 1) * q1 := by rw [← pow_succ, show c' - 1 + 1 = c' by omega]
        rw [hpa, hpc]; ring
      rw [this]; exact mk_dvd _ _ _ _ hae (by omega) hcf (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (lt_trans h35 (lt_trans h56 h6_lt)) hMpos⟩
      have : M * (q0 * q1) = 313 ^ (a' - 1) * q0 ^ b' * q1 ^ c' * q2 ^ m' := by
        simp only [M]
        have hpb : q0 ^ b' = q0 ^ (b' - 1) * q0 := by rw [← pow_succ, show b' - 1 + 1 = b' by omega]
        have hpc : q1 ^ c' = q1 ^ (c' - 1) * q1 := by rw [← pow_succ, show c' - 1 + 1 = c' by omega]
        rw [hpb, hpc]; ring
      rw [this]; exact mk_dvd _ _ _ _ (by omega) hbf hcf (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (lt_trans h45 (lt_trans h56 h6_lt)) hMpos⟩
      have : M * (313 * q2) = 313 ^ a' * q0 ^ (b' - 1) * q1 ^ (c' - 1) * q2 ^ (m' + 1) := by
        simp only [M]
        have hpa : 313 ^ a' = 313 ^ (a' - 1) * 313 := by rw [← pow_succ, show a' - 1 + 1 = a' by omega]
        rw [hpa, pow_succ]; ring
      rw [this]; exact mk_dvd _ _ _ _ hae (by omega) (by omega) (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left (lt_trans h56 h6_lt) hMpos⟩
      have : M * (q0 * q2) = 313 ^ (a' - 1) * q0 ^ b' * q1 ^ (c' - 1) * q2 ^ (m' + 1) := by
        simp only [M]
        have hpb : q0 ^ b' = q0 ^ (b' - 1) * q0 := by rw [← pow_succ, show b' - 1 + 1 = b' by omega]
        rw [hpb, pow_succ]; ring
      rw [this]; exact mk_dvd _ _ _ _ (by omega) hbf (by omega) (by omega)
    · refine ⟨?_, by rw [hMeq]; exact Nat.mul_lt_mul_of_pos_left h6_lt hMpos⟩
      have : M * (q1 * q2) = 313 ^ (a' - 1) * q0 ^ (b' - 1) * q1 ^ c' * q2 ^ (m' + 1) := by
        simp only [M]
        have hpc : q1 ^ c' = q1 ^ (c' - 1) * q1 := by rw [← pow_succ, show c' - 1 + 1 = c' by omega]
        rw [hpc, pow_succ]; ring
      rw [this]; exact mk_dvd _ _ _ _ (by omega) (by omega) hcf (by omega)
  have hSsum : ∑ x ∈ S, x = M * (313 * q0 + 313 * q1 + q0 * q1 + 313 * q2 + q0 * q2 + q1 * q2) := by
    have hne : ∀ u v : ℕ, u ≠ v → M * u ≠ M * v := fun u v h heq => h (Nat.eq_of_mul_eq_mul_left hMpos heq)
    have h13 : 313 * q0 < q0 * q1 := lt_trans h12 h23
    have h15 : 313 * q0 < q0 * q2 := lt_trans h14 h45
    have h16 : 313 * q0 < q1 * q2 := lt_trans h15 h56
    have h25 : 313 * q1 < q0 * q2 := lt_trans h24 h45
    have h26 : 313 * q1 < q1 * q2 := lt_trans h25 h56
    have h36 : q0 * q1 < q1 * q2 := lt_trans h35 h56
    have h46 : 313 * q2 < q1 * q2 := lt_trans h45 h56
    have h34_ne : q0 * q1 ≠ 313 * q2 := by
      intro heq; have hq : 313 * q2 = q0 * q1 := heq.symm
      -- wait q0*q1 vs 313*q2 can be equal?! Check! q0=317, q1=331 => 317*331 = 104927 not div by 313!
      -- q0, q1, q2 are primes > 313! 313 ∤ q0 and 313 ∤ q1 => 313 ∤ q0*q1!!
      have hd313 : 313 ∣ q0 * q1 := ⟨q2, hq.symm⟩
      rcases hp313.dvd_mul.mp hd313 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp313 hq0p).mp h) (by omega)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp313 hq1p).mp h) (by omega)
    simp only [S]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
          ⟨hne _ _ (ne_of_lt h12), hne _ _ (ne_of_lt h13), hne _ _ (ne_of_lt h14), hne _ _ (ne_of_lt h15), hne _ _ (ne_of_lt h16)⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
          ⟨hne _ _ (ne_of_lt h23), hne _ _ (ne_of_lt h24), hne _ _ (ne_of_lt h25), hne _ _ (ne_of_lt h26)⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
          ⟨hne _ _ h34_ne, hne _ _ (ne_of_lt h35), hne _ _ (ne_of_lt h36)⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
          ⟨hne _ _ (ne_of_lt h45), hne _ _ (ne_of_lt h46)⟩),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne _ _ (ne_of_lt h56)), Finset.sum_singleton]
    ring
  have hle := hle_sum S hS_sub
  rw [hSsum] at hle
  have hconst : 313 * q0 * q1 + 217 ≤ 104 * (313 * q0 + 313 * q1 + q0 * q1 + 313 * q2 + q0 * q2 + q1 * q2) := by
    have s1 : 313 * q0 * q1 ≤ 622 * (313 * q0) := by
      calc 313 * q0 * q1 = q1 * (313 * q0) := by ring
        _ ≤ 622 * (313 * q0) := Nat.mul_le_mul_right _ hq1_hi
    have s2 : 6 * (313 * q0) + 217 ≤ 313 * q0 + 313 * q1 + q0 * q1 + 313 * q2 + q0 * q2 + q1 * q2 := by
      have : 217 ≤ 313 * q0 := by omega
      linarith
    linarith
  calc 313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' + 217 = M * (313 * q0 * q1) + 217 := by rw [hMeq]
    _ ≤ M * (313 * q0 * q1) + M * 217 := Nat.add_le_add_left (Nat.le_mul_of_pos_left 217 hMpos) _
    _ = M * (313 * q0 * q1 + 217) := by ring
    _ ≤ M * (104 * (313 * q0 + 313 * q1 + q0 * q1 + 313 * q2 + q0 * q2 + q1 * q2)) := Nat.mul_le_mul_left M hconst
    _ = 104 * (M * (313 * q0 + 313 * q1 + q0 * q1 + 313 * q2 + q0 * q2 + q1 * q2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 104 hle

private lemma R_div_gap {e f0 f1 f2 q0 q1 q2 d : ℕ}
    (he : 1 ≤ e) (hf0 : 1 ≤ f0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq0 : q0 = 317 ∨ q0 = 331 ∨ q0 = 337)
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hq1_hi : q1 ≤ 622) (hq2_hi : q2 ≤ 5430)
    (hdvd : d ∣ 313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2)
    (hd_gt : q0 < d) (hd_lt : d < 313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2) :
    d + 217 ≤ 104 * ∑ x ∈ (313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2).divisors.filter (· < d), x := by
  set R := 313 ^ e * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hRpos : 0 < R := by
    have : 0 < q0 := by omega
    have : 0 < q1 := by omega
    have : 0 < q2 := by omega
    positivity
  have hq0_lo : 317 ≤ q0 := by omega
  have hq0_hi : q0 ≤ 337 := by omega
  have hq1_lo : 331 ≤ q1 := by
    rcases hq0 with rfl | rfl | rfl
    · by_contra h; interval_cases q1 <;> (norm_num at hq1p)
    · omega
    · omega
  have hq2_lo : 337 ≤ q2 := by
    by_contra h; interval_cases q2 <;> first | omega | norm_num at hq2p
  have hp313 : Nat.Prime 313 := by norm_num
  have hpair_ne : (313 : ℕ) ≠ q0 ∧ (313 : ℕ) ≠ q1 ∧ (313 : ℕ) ≠ q2 ∧ q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 := by
    omega
  have hle_sum : ∀ {bd : ℕ} (S : Finset ℕ), (∀ x ∈ S, x ∣ R ∧ x < bd) →
      ∑ x ∈ S, x ≤ ∑ x ∈ R.divisors.filter (· < bd), x := by
    intro bd S hS
    apply Finset.sum_le_sum_of_subset
    intro x hx
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hS x hx).1, hRpos.ne'⟩, (hS x hx).2⟩
  -- Factor d = 313^a * q0^b * q1^c * q2^m
  have hex : ∃ a b c m : ℕ, a ≤ e ∧ b ≤ f0 ∧ c ≤ f1 ∧ m ≤ f2 ∧
      d = 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m := by
    have hd0 : d ≠ 0 := by omega
    have hR0 : R ≠ 0 := hRpos.ne'
    let a := d.factorization 313
    let b := d.factorization q0
    let c := d.factorization q1
    let m := d.factorization q2
    have hle_fac := Nat.factorization_le_iff_dvd hd0 hR0 |>.mpr hdvd
    have hRf : ∀ p, R.factorization p =
        (if p = 313 then e else 0) + (if p = q0 then f0 else 0) +
        (if p = q1 then f1 else 0) + (if p = q2 then f2 else 0) := by
      intro p
      simp only [R, Nat.factorization_mul (by positivity : 313 ^ e * q0 ^ f0 * q1 ^ f1 ≠ 0) (by positivity : q2 ^ f2 ≠ 0),
        Nat.factorization_mul (by positivity : 313 ^ e * q0 ^ f0 ≠ 0) (by positivity : q1 ^ f1 ≠ 0),
        Nat.factorization_mul (by positivity : 313 ^ e ≠ 0) (by positivity : q0 ^ f0 ≠ 0),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hp313.factorization, hq0p.factorization, hq1p.factorization, hq2p.factorization,
        Finsupp.single_apply]
      split_ifs <;> omega
    have ha : a ≤ e := by have := hle_fac 313; rw [hRf 313] at this; simp only [ite_true, show (313:ℕ) ≠ q0 by omega, show (313:ℕ) ≠ q1 by omega, show (313:ℕ) ≠ q2 by omega, ite_false] at this; omega
    have hb : b ≤ f0 := by have := hle_fac q0; rw [hRf q0] at this; simp only [ite_true, show q0 ≠ 313 by omega, show q0 ≠ q1 by omega, show q0 ≠ q2 by omega, ite_false] at this; omega
    have hc : c ≤ f1 := by have := hle_fac q1; rw [hRf q1] at this; simp only [ite_true, show q1 ≠ 313 by omega, show q1 ≠ q0 by omega, show q1 ≠ q2 by omega, ite_false] at this; omega
    have hm : m ≤ f2 := by have := hle_fac q2; rw [hRf q2] at this; simp only [ite_true, show q2 ≠ 313 by omega, show q2 ≠ q0 by omega, show q2 ≠ q1 by omega, ite_false] at this; omega
    have hdf : ∀ p, d.factorization p = (313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m).factorization p := by
      intro p
      have hsup : p ∈ d.factorization.support → p = 313 ∨ p = q0 ∨ p = q1 ∨ p = q2 := by
        intro hp
        have hposp : 0 < d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hRposp : 0 < R.factorization p := lt_of_lt_of_le hposp (hle_fac p)
        rw [hRf p] at hRposp
        by_contra hnone; push Not at hnone
        simp only [hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2, ite_false] at hRposp; omega
      simp only [Nat.factorization_mul (by positivity : 313 ^ a * q0 ^ b * q1 ^ c ≠ 0) (by positivity : q2 ^ m ≠ 0),
        Nat.factorization_mul (by positivity : 313 ^ a * q0 ^ b ≠ 0) (by positivity : q1 ^ c ≠ 0),
        Nat.factorization_mul (by positivity : 313 ^ a ≠ 0) (by positivity : q0 ^ b ≠ 0),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hp313.factorization, hq0p.factorization, hq1p.factorization, hq2p.factorization,
        Finsupp.single_apply]
      by_cases h1 : p = 313
      · subst h1; simp [a, hpair_ne.1.symm, hpair_ne.2.1.symm, hpair_ne.2.2.1.symm]
      by_cases h2 : p = q0
      · subst h2; simp [b, hpair_ne.1, hpair_ne.2.2.2.1.symm, hpair_ne.2.2.2.2.1.symm]
      by_cases h3 : p = q1
      · subst h3; simp [c, hpair_ne.2.1, hpair_ne.2.2.2.1, hpair_ne.2.2.2.2.2.symm]
      by_cases h4 : p = q2
      · subst h4; simp [m, hpair_ne.2.2.1, hpair_ne.2.2.2.2.1, hpair_ne.2.2.2.2.2]
      · simp only [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4),
          add_zero, mul_zero]
        by_contra hne0
        rcases hsup (Finsupp.mem_support_iff.mpr hne0) with h | h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
    have hdeq : d = 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m :=
      Nat.eq_of_factorization_eq hd0
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by omega))) (pow_ne_zero c (by omega))) (pow_ne_zero m (by omega))) hdf
    exact ⟨a, b, c, m, ha, hb, hc, hm, hdeq⟩
  obtain ⟨a, b, c, m, ha, hb, hc, hm, hdeq⟩ := hex
  subst hdeq
  have mk_dvd : ∀ a' b' c' m', a' ≤ e → b' ≤ f0 → c' ≤ f1 → m' ≤ f2 →
      313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' ∣ R := by
    intro a' b' c' m' ha' hb' hc' hm'
    refine Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ ?_) ?_) ?_ <;>
      exact Nat.pow_dvd_pow _ (by assumption)
  -- Helper for single-divisor lower bound
  have one_div : ∀ x, x ∣ R → x < 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m →
      313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m + 217 ≤ 104 * x →
      313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m + 217 ≤ 104 * ∑ y ∈ R.divisors.filter (· < 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m), y := by
    intro x hxd hxlt hbound
    have := hle_sum {x} (by simpa using ⟨hxd, hxlt⟩)
    simp only [Finset.sum_singleton] at this
    omega
  -- Helper for a = e, b = 0, c = 0, m = 0 (313^a with a >= 2)
  have pow313_case : ∀ k, 2 ≤ k → k ≤ e →
      313 ^ k + 217 ≤ 104 * ∑ y ∈ R.divisors.filter (· < 313 ^ k), y :=
    fun k hk hke => R_div_gap_pow hf0 hf1 hf2 hq0_lo hq0_hi hq1_lo hq2_lo hq01 hq12 hq1_hi hq2_hi hq0p hp313 hq1p k hk hke
  have pair_313_q0 : ∀ a' b', 1 ≤ a' → a' ≤ e → 1 ≤ b' → b' ≤ f0 →
      313 ^ a' * q0 ^ b' + 217 ≤ 104 * ∑ y ∈ R.divisors.filter (· < 313 ^ a' * q0 ^ b'), y :=
    fun a' b' ha1 hae hb1 hbf => R_div_gap_pair hf0 hf1 hf2 hq0_lo hq0_hi hq1_lo hq2_lo hq01 hq12 hq1_hi hq2_hi hq0p hp313 hq1p a' b' ha1 hae hb1 hbf
  have six_prods : ∀ a' b' c' m', 1 ≤ a' → a' ≤ e → 1 ≤ b' → b' ≤ f0 → 1 ≤ c' → c' ≤ f1 → m' < f2 →
      313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m' + 217 ≤
        104 * ∑ y ∈ R.divisors.filter (· < 313 ^ a' * q0 ^ b' * q1 ^ c' * q2 ^ m'), y :=
    fun a' b' c' m' ha1 hae hb1 hbf hc1 hcf hm' => R_div_gap_six hf0 hf1 hf2 hq0_lo hq0_hi hq1_lo hq2_lo hq01 hq12 hq1_hi hq2_hi hq0p hp313 hq1p a' b' c' m' ha1 hae hb1 hbf hc1 hcf hm'
  -- Now dispatch all (a, b, c, m)
  by_cases hbase : (b = 0 ∧ c = 0 ∧ m = 0)
  · rcases hbase with ⟨rfl, rfl, rfl⟩
    simp only [pow_zero, mul_one] at hd_gt ⊢
    have ha2 : 2 ≤ a := by
      by_contra hlt; interval_cases a <;> omega
    exact pow313_case a ha2 ha
  by_cases h1q1 : a = 0 ∧ b = 0 ∧ c = 1 ∧ m = 0
  · rcases h1q1 with ⟨rfl, rfl, rfl, rfl⟩
    simp only [pow_zero, pow_one, mul_one, one_mul]
    let S : Finset ℕ := {1, 313, q0}
    have hS_sub : ∀ x ∈ S, x ∣ R ∧ x < q1 := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨by have h := mk_dvd 1 0 0 0 he (by omega) (by omega) (by omega); simp only [pow_one, pow_zero, mul_one] at h; exact h, by omega⟩
      · exact ⟨by have h := mk_dvd 0 1 0 0 (by omega) hf0 (by omega) (by omega); simp only [pow_one, pow_zero, mul_one, one_mul] at h; exact h, hq01⟩
    have hSsum : ∑ x ∈ S, x = 1 + 313 + q0 := by
      simp only [S]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      omega
    have := hle_sum S hS_sub; rw [hSsum] at this; omega
  by_cases h1q2 : a = 0 ∧ b = 0 ∧ c = 0 ∧ m = 1
  · rcases h1q2 with ⟨rfl, rfl, rfl, rfl⟩
    simp only [pow_zero, pow_one, mul_one, one_mul]
    let S : Finset ℕ := {1, 313, q0, q1}
    have hS_sub : ∀ x ∈ S, x ∣ R ∧ x < q2 := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨by have h := mk_dvd 1 0 0 0 he (by omega) (by omega) (by omega); simp only [pow_one, pow_zero, mul_one] at h; exact h, by omega⟩
      · exact ⟨by have h := mk_dvd 0 1 0 0 (by omega) hf0 (by omega) (by omega); simp only [pow_one, pow_zero, mul_one, one_mul] at h; exact h, by omega⟩
      · exact ⟨by have h := mk_dvd 0 0 1 0 (by omega) (by omega) hf1 (by omega); simp only [pow_one, pow_zero, mul_one, one_mul] at h; exact h, hq12⟩
    have hSsum : ∑ x ∈ S, x = 1 + 313 + q0 + q1 := by
      simp only [S]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      omega
    have := hle_sum S hS_sub; rw [hSsum] at this; omega
  -- Helper for replacing one prime factor y with a smaller prime factor x
  have rep_lt : ∀ u x y : ℕ, 1 ≤ u → x < y → u * x < u * y :=
    fun u x y hu hxy => Nat.mul_lt_mul_of_pos_left hxy (by omega)
  have rep_gap : ∀ u x y : ℕ, 313 ≤ u → 313 ≤ x → y ≤ 5430 → u * y + 217 ≤ 104 * (u * x) := by
    intro u x y hu hx hy
    calc u * y + 217 ≤ u * y + u := Nat.add_le_add_left (by omega) _
      _ = u * (y + 1) := by ring
      _ ≤ u * (104 * x) := Nat.mul_le_mul_left u (by omega)
      _ = 104 * (u * x) := by ring
  -- If a < e and some of b, c, m is positive: replace one factor by 313!
  by_cases hae_lt : a < e
  · by_cases hm1 : 1 ≤ m
    · apply one_div (313 ^ (a + 1) * q0 ^ b * q1 ^ c * q2 ^ (m - 1))
        (mk_dvd _ _ _ _ (by omega) hb hc (by omega))
      · have hposu : 1 ≤ 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1) :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        have heq : 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * q2 := by
          have : q2 ^ m = q2 ^ (m - 1) * q2 := by rw [← pow_succ, show m - 1 + 1 = m by omega]
          rw [this]; ring
        have heq2 : 313 ^ (a + 1) * q0 ^ b * q1 ^ c * q2 ^ (m - 1) = (313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * 313 := by
          rw [pow_succ]; ring
        rw [heq, heq2]; exact rep_lt _ _ _ hposu (by omega)
      · have hgt313 : 313 ≤ 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1) := by
          by_contra hlt
          have : a = 0 ∧ b = 0 ∧ c = 0 ∧ m - 1 = 0 := by
            by_contra hn; push Not at hn
            by_cases ha' : 1 ≤ a
            · have : 313 ≤ 313 ^ a := Nat.le_self_pow (by omega) 313
              have : 313 ^ a ≤ 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1) := by
                calc 313 ^ a ≤ 313 ^ a * q0 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
                  _ ≤ 313 ^ a * q0 ^ b * q1 ^ c := Nat.le_mul_of_pos_right _ (by positivity)
                  _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
              omega
            by_cases hb' : 1 ≤ b
            · have : q0 ≤ q0 ^ b := Nat.le_self_pow (by omega) q0
              have : q0 ^ b ≤ 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1) := by
                calc q0 ^ b ≤ 313 ^ a * q0 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
                  _ ≤ 313 ^ a * q0 ^ b * q1 ^ c := Nat.le_mul_of_pos_right _ (by positivity)
                  _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
              omega
            by_cases hc' : 1 ≤ c
            · have : q1 ≤ q1 ^ c := Nat.le_self_pow (by omega) q1
              have : q1 ^ c ≤ 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1) := by
                calc q1 ^ c ≤ 313 ^ a * q0 ^ b * q1 ^ c := Nat.le_mul_of_pos_left _ (by positivity)
                  _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
              omega
            · have hm' : 1 ≤ m - 1 := by omega
              have : q2 ≤ q2 ^ (m - 1) := Nat.le_self_pow (by omega) q2
              have : q2 ^ (m - 1) ≤ 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1) := Nat.le_mul_of_pos_left _ (by positivity)
              omega
          exact h1q2 (by omega)
        have heq : 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * q2 := by
          have : q2 ^ m = q2 ^ (m - 1) * q2 := by rw [← pow_succ, show m - 1 + 1 = m by omega]
          rw [this]; ring
        have heq2 : 313 ^ (a + 1) * q0 ^ b * q1 ^ c * q2 ^ (m - 1) = (313 ^ a * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * 313 := by
          rw [pow_succ]; ring
        rw [heq, heq2]; exact rep_gap _ _ _ hgt313 le_rfl hq2_hi
    by_cases hc1 : 1 ≤ c
    · apply one_div (313 ^ (a + 1) * q0 ^ b * q1 ^ (c - 1) * q2 ^ m)
        (mk_dvd _ _ _ _ (by omega) hb (by omega) hm)
      · have hposu : 1 ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have heq : 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * q1 := by
          have : q1 ^ c = q1 ^ (c - 1) * q1 := by rw [← pow_succ, show c - 1 + 1 = c by omega]
          rw [this]; ring
        have heq2 : 313 ^ (a + 1) * q0 ^ b * q1 ^ (c - 1) * q2 ^ m = (313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * 313 := by
          rw [pow_succ]; ring
        rw [heq, heq2]; exact rep_lt _ _ _ hposu (by omega)
      · have hgt313 : 313 ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m := by
          by_contra hlt
          have hm0 : m = 0 := by omega
          by_cases ha' : 1 ≤ a
          · have : 313 ≤ 313 ^ a := Nat.le_self_pow (by omega) 313
            have : 313 ^ a ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m := by
              calc 313 ^ a ≤ 313 ^ a * q0 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
                _ ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) := Nat.le_mul_of_pos_right _ (by positivity)
                _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
            omega
          by_cases hb' : 1 ≤ b
          · have : q0 ≤ q0 ^ b := Nat.le_self_pow (by omega) q0
            have : q0 ^ b ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m := by
              calc q0 ^ b ≤ 313 ^ a * q0 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
                _ ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) := Nat.le_mul_of_pos_right _ (by positivity)
                _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
            omega
          by_cases hc' : 1 ≤ c - 1
          · have : q1 ≤ q1 ^ (c - 1) := Nat.le_self_pow (by omega) q1
            have : q1 ^ (c - 1) ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m := by
              calc q1 ^ (c - 1) ≤ 313 ^ a * q0 ^ b * q1 ^ (c - 1) := Nat.le_mul_of_pos_left _ (by positivity)
                _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
            omega
          exact h1q1 (by omega)
        have heq : 313 ^ a * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * q1 := by
          have : q1 ^ c = q1 ^ (c - 1) * q1 := by rw [← pow_succ, show c - 1 + 1 = c by omega]
          rw [this]; ring
        have heq2 : 313 ^ (a + 1) * q0 ^ b * q1 ^ (c - 1) * q2 ^ m = (313 ^ a * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * 313 := by
          rw [pow_succ]; ring
        rw [heq, heq2]; exact rep_gap _ _ _ hgt313 le_rfl (by omega)
    · -- m = 0, c = 0, so b >= 1; since d > q0, 313^a * q0^(b-1) >= 313!
      have hb1 : 1 ≤ b := by omega
      have hm0 : m = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hm0; subst hc0
      apply one_div (313 ^ (a + 1) * q0 ^ (b - 1) * q1 ^ 0 * q2 ^ 0)
        (mk_dvd _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · have hposu : 1 ≤ 313 ^ a * q0 ^ (b - 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        simp only [pow_zero, mul_one]
        have heq : 313 ^ a * q0 ^ b = (313 ^ a * q0 ^ (b - 1)) * q0 := by
          have : q0 ^ b = q0 ^ (b - 1) * q0 := by rw [← pow_succ, show b - 1 + 1 = b by omega]
          rw [this]; ring
        have heq2 : 313 ^ (a + 1) * q0 ^ (b - 1) = (313 ^ a * q0 ^ (b - 1)) * 313 := by
          rw [pow_succ]; ring
        rw [heq, heq2]; exact rep_lt _ _ _ hposu (by omega)
      · have hgt313 : 313 ≤ 313 ^ a * q0 ^ (b - 1) := by
          by_contra hlt
          by_cases ha' : 1 ≤ a
          · have := Nat.le_self_pow (by omega : a ≠ 0) 313
            have := Nat.le_mul_of_pos_right (313 ^ a) (by positivity : 0 < q0 ^ (b - 1))
            omega
          by_cases hb' : 1 ≤ b - 1
          · have := Nat.le_self_pow (by omega : b - 1 ≠ 0) q0
            have := Nat.le_mul_of_pos_left (q0 ^ (b - 1)) (by positivity : 0 < 313 ^ a)
            omega
          · have ha0 : a = 0 := by omega
            have hb_eq : b = 1 := by omega
            subst ha0; subst hb_eq; simp at hd_gt
        simp only [pow_zero, mul_one]
        have heq : 313 ^ a * q0 ^ b = (313 ^ a * q0 ^ (b - 1)) * q0 := by
          have : q0 ^ b = q0 ^ (b - 1) * q0 := by rw [← pow_succ, show b - 1 + 1 = b by omega]
          rw [this]; ring
        have heq2 : 313 ^ (a + 1) * q0 ^ (b - 1) = (313 ^ a * q0 ^ (b - 1)) * 313 := by
          rw [pow_succ]; ring
        rw [heq, heq2]; exact rep_gap _ _ _ hgt313 le_rfl (by omega)
  -- Now a = e!
  have ha_eq : a = e := by omega
  subst a
  -- If c < f1 and m >= 1: replace one q2 by q1!
  by_cases hcm : c < f1 ∧ 1 ≤ m
  · apply one_div (313 ^ e * q0 ^ b * q1 ^ (c + 1) * q2 ^ (m - 1))
      (mk_dvd _ _ _ _ le_rfl hb (by omega) (by omega))
    · have hposu : 1 ≤ 313 ^ e * q0 ^ b * q1 ^ c * q2 ^ (m - 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have heq : 313 ^ e * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ e * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * q2 := by
        have : q2 ^ m = q2 ^ (m - 1) * q2 := by rw [← pow_succ, show m - 1 + 1 = m by omega]
        rw [this]; ring
      have heq2 : 313 ^ e * q0 ^ b * q1 ^ (c + 1) * q2 ^ (m - 1) = (313 ^ e * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * q1 := by
        rw [pow_succ]; ring
      rw [heq, heq2]; exact rep_lt _ _ _ hposu hq12
    · have hgt313 : 313 ≤ 313 ^ e * q0 ^ b * q1 ^ c * q2 ^ (m - 1) := by
        have := Nat.le_self_pow (by omega : e ≠ 0) 313
        calc 313 ≤ 313 ^ e := this
          _ ≤ 313 ^ e * q0 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ 313 ^ e * q0 ^ b * q1 ^ c := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
      have heq : 313 ^ e * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ e * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * q2 := by
        have : q2 ^ m = q2 ^ (m - 1) * q2 := by rw [← pow_succ, show m - 1 + 1 = m by omega]
        rw [this]; ring
      have heq2 : 313 ^ e * q0 ^ b * q1 ^ (c + 1) * q2 ^ (m - 1) = (313 ^ e * q0 ^ b * q1 ^ c * q2 ^ (m - 1)) * q1 := by
        rw [pow_succ]; ring
      rw [heq, heq2]; exact rep_gap _ _ _ hgt313 (by omega) hq2_hi
  -- If b < f0 and c >= 1: replace one q1 by q0!
  by_cases hbc : b < f0 ∧ 1 ≤ c
  · apply one_div (313 ^ e * q0 ^ (b + 1) * q1 ^ (c - 1) * q2 ^ m)
      (mk_dvd _ _ _ _ le_rfl (by omega) (by omega) hm)
    · have hposu : 1 ≤ 313 ^ e * q0 ^ b * q1 ^ (c - 1) * q2 ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have heq : 313 ^ e * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ e * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * q1 := by
        have : q1 ^ c = q1 ^ (c - 1) * q1 := by rw [← pow_succ, show c - 1 + 1 = c by omega]
        rw [this]; ring
      have heq2 : 313 ^ e * q0 ^ (b + 1) * q1 ^ (c - 1) * q2 ^ m = (313 ^ e * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * q0 := by
        rw [pow_succ]; ring
      rw [heq, heq2]; exact rep_lt _ _ _ hposu hq01
    · have hgt313 : 313 ≤ 313 ^ e * q0 ^ b * q1 ^ (c - 1) * q2 ^ m := by
        have := Nat.le_self_pow (by omega : e ≠ 0) 313
        calc 313 ≤ 313 ^ e := this
          _ ≤ 313 ^ e * q0 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ 313 ^ e * q0 ^ b * q1 ^ (c - 1) := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
      have heq : 313 ^ e * q0 ^ b * q1 ^ c * q2 ^ m = (313 ^ e * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * q1 := by
        have : q1 ^ c = q1 ^ (c - 1) * q1 := by rw [← pow_succ, show c - 1 + 1 = c by omega]
        rw [this]; ring
      have heq2 : 313 ^ e * q0 ^ (b + 1) * q1 ^ (c - 1) * q2 ^ m = (313 ^ e * q0 ^ b * q1 ^ (c - 1) * q2 ^ m) * q0 := by
        rw [pow_succ]; ring
      rw [heq, heq2]; exact rep_gap _ _ _ hgt313 (by omega) (by omega)
  -- Remaining cases:
  -- 1) c = 0, m = 0, b >= 1: pair_313_q0
  -- 2) b = f0, c >= 1, m < f2: six_prods
  by_cases hcm0 : c = 0 ∧ m = 0
  · rcases hcm0 with ⟨rfl, rfl⟩
    simp only [pow_zero, mul_one]
    exact pair_313_q0 e b he le_rfl (by omega) hb
  · have hb_eq : b = f0 := by omega
    have hc_ge1 : 1 ≤ c := by omega
    have hm_lt : m < f2 := by
      by_cases hclt : c < f1
      · omega
      · have hc_eq : c = f1 := by omega
        by_contra hge
        have hm_eq : m = f2 := by omega
        subst b; subst c; subst m
        exact lt_irrefl _ hd_lt
    subst b
    exact six_prods e f0 c m he le_rfl hf0 le_rfl hc_ge1 hc hm_lt

private lemma sigma_pp_lt {p k : ℕ} (hp : p.Prime) :
    (p - 1) * (ArithmeticFunction.sigma 1 (p ^ k)) < p * p ^ k := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (k + 1)
  have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [h1] at h
  have h2 : (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + 1 = p ^ (k + 1) := by
    rw [mul_comm]; exact h
  have h3 : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
  omega

private lemma sigma_pp_ratio_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p + 1) * p ^ (k - 1) ≤ ArithmeticFunction.sigma 1 (p ^ k) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hsub : {k - 1, k} ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢; omega
  calc (p + 1) * p ^ (k - 1)
      = p ^ (k - 1) + p ^ k := by
          rw [show p ^ k = p * p ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega]]; ring
    _ = ∑ i ∈ ({k - 1, k} : Finset ℕ), p ^ i := by
          rw [Finset.sum_pair (by omega)]
    _ ≤ ∑ i ∈ Finset.range (k + 1), p ^ i := Finset.sum_le_sum_of_subset hsub

private lemma sigma_pp_even_of_odd {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : Odd k) :
    2 ∣ ArithmeticFunction.sigma 1 (p ^ k) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨m, rfl⟩ := hk
  have : ∑ i ∈ Finset.range (2 * m + 1 + 1), p ^ i =
      ∑ j ∈ Finset.range (m + 1), (p ^ (2 * j) + p ^ (2 * j + 1)) := by
    induction m with
    | zero => simp [Finset.sum_range_succ]
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1), ih]
      ring
  rw [this]
  apply Finset.dvd_sum
  intro j _
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have h1 : p ^ (2 * j) % 2 = 1 := by simp [Nat.pow_mod, hp2]
  have h2 : p ^ (2 * j + 1) % 2 = 1 := by simp [Nat.pow_mod, hp2]
  omega

private lemma list_sum_eq_toFinset_sum : ∀ (l : List ℕ), l.Nodup → l.sum = ∑ d ∈ l.toFinset, d
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    simp only [List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using h.1), list_sum_eq_toFinset_sum t h.2]

private lemma divisors_le_q0 {e3 f0 f1 f2 q0 q1 q2 d : ℕ}
    (he3 : 1 ≤ e3) (hf0 : 1 ≤ f0) (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 317 ≤ q0) (hq0_hi : q0 ≤ 337) (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hdvd : d ∣ 313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2) (hdle : d ≤ q0) :
    d = 1 ∨ d = 313 ∨ d = q0 := by
  have hp313 : Nat.Prime 313 := by norm_num
  have hRpos : 0 < 313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := by
    have : 0 < q0 := by omega
    have : 0 < q1 := by omega
    have : 0 < q2 := by omega
    positivity
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hRpos
  by_contra hne
  push Not at hne
  have hd_gt1 : 1 < d := by omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hpR := hpd.trans hdvd
  have hp_mem : p = 313 ∨ p = q0 ∨ p = q1 ∨ p = q2 := by
    rcases hp.dvd_mul.mp hpR with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp313).mp (hp.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq0p).mp (hp.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq1p).mp (hp.dvd_of_dvd_pow h))))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq2p).mp (hp.dvd_of_dvd_pow h))))
  have hpd_le : p ≤ d := Nat.le_of_dvd hdpos hpd
  rcases hp_mem with hpe | hpe | hpe | hpe
  · rw [hpe] at hpd
    obtain ⟨k, rfl⟩ := hpd
    have hk2 : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left 313 hk2; omega
  · rw [hpe] at hpd
    obtain ⟨k, rfl⟩ := hpd
    have hk2 : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left q0 hk2; omega
  · rw [hpe] at hpd_le; omega
  · rw [hpe] at hpd_le; omega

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
    simp only [id_eq] at this
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hT (f := id)
  simp only [id_eq] at hadd
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := by
    unfold Nat.Abundant at hab
    have : ∑ d ∈ n.properDivisors, d > n := hab
    omega
  omega

private lemma not_bad_of_dvd3_mod4 {E : ℕ} (h3 : 3 ∣ E) (h4 : E % 4 = 2) :
    E ≠ 2 ∧ E ≠ 307 ∧ E ≠ 310 ∧ E ≠ 311 ∧ E ≠ 312 ∧ E ≠ 627 ∧ E ≠ 629 := by
  obtain ⟨k, rfl⟩ := h3
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma not_weird_315_R {e3 f0 f1 f2 q0 q1 q2 : ℕ}
    (he3 : 1 ≤ e3) (hf0 : 1 ≤ f0) (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2)
    (hq0_cases : q0 = 317 ∨ q0 = 331 ∨ q0 = 337)
    (hq0p : q0.Prime) (hq1p : q1.Prime) (hq2p : q2.Prime)
    (hq0_lo : 317 ≤ q0) (hq0_hi : q0 ≤ 337) (hq01 : q0 < q1) (hq12 : q1 < q2)
    (hq1_hi : q1 ≤ 622) (hq2_hi : q2 ≤ 5430)
    (hcop315 : (315 : ℕ).Coprime (313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2))
    (hab : (315 * (313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2)).Abundant)
    (hsig_gt : 2 * (315 * (313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2)) <
      ArithmeticFunction.sigma 1 (315 * (313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2))) :
    (315 * (313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2)).Pseudoperfect := by
  set R := 313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hp313 : Nat.Prime 313 := by norm_num
  have hq0odd : Odd q0 := by rcases hq0_cases with rfl | rfl | rfl <;> decide
  have hRpos : 0 < R := by
    have : 0 < q0 := by omega
    have : 0 < q1 := by omega
    have : 0 < q2 := by omega
    positivity
  set E := (∑ d ∈ (315 * R).divisors, d) - 2 * (315 * R)
  have hE_eq : E = 624 * (∑ d ∈ R.divisors, d) - 630 * R := by
    have hsig := sigma_315_mul_R hcop315
    dsimp only [E]
    have h2n : 2 * (315 * R) = 630 * R := by ring
    rw [hsig, h2n]
  have hE_dvd3 : 3 ∣ E := by
    rw [hE_eq]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (by norm_num) _) (dvd_mul_of_dvd_left (by norm_num) _)
  have hR_odd : R % 2 = 1 := by
    have h313 : 313 % 2 = 1 := by decide
    have h0 : q0 % 2 = 1 := Nat.odd_iff.mp hq0odd
    have h1 : q1 % 2 = 1 := Nat.odd_iff.mp (hq1p.odd_of_ne_two (by omega))
    have h2 : q2 % 2 = 1 := Nat.odd_iff.mp (hq2p.odd_of_ne_two (by omega))
    simp [R, Nat.mul_mod, Nat.pow_mod, h313, h0, h1, h2]
  have hE_mod4 : E % 4 = 2 := by
    obtain ⟨k, hk⟩ : 4 ∣ 624 * ∑ d ∈ R.divisors, d := dvd_mul_of_dvd_left (by norm_num) _
    obtain ⟨m, hm⟩ : ∃ m, R = 2 * m + 1 := ⟨R / 2, by omega⟩
    have h630 : 630 * R = 4 * (315 * m + 157) + 2 := by rw [hm]; ring
    have hlt : 630 * R < 624 * ∑ d ∈ R.divisors, d := by
      have hsig := sigma_315_mul_R hcop315
      rw [ArithmeticFunction.sigma_one_apply] at hsig_gt
      have h2n : 2 * (315 * R) = 630 * R := by ring
      linarith
    rw [hE_eq, hk, h630]
    rw [hk, h630] at hlt
    omega
  let D315 := (315 : ℕ).divisors
  let Dbase : Finset ℕ := D315.image (· * 1) ∪ (D315.image (· * 313) ∪ D315.image (· * q0))
  have hcop_div : ∀ r, r ∣ R → (315 : ℕ).Coprime r := fun r hr => hcop315.coprime_dvd_right hr
  have h1_dvd : (1 : ℕ) ∣ R := one_dvd R
  have h313_dvd : (313 : ℕ) ∣ R :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 313 (by omega)) _) _) _
  have hq0_dvd : q0 ∣ R :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q0 (by omega)) _) _) _
  have h313q0_dvd : 313 * q0 ∣ R :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (dvd_pow_self 313 (by omega)) (dvd_pow_self q0 (by omega))) _) _
  have h313q0_le : 313 * q0 ≤ R := Nat.le_of_dvd hRpos h313q0_dvd
  have h1_lt_313q0 : 1 < 313 * q0 := by
    have : 313 * 1 ≤ 313 * q0 := Nat.mul_le_mul_left 313 (by omega); omega
  have h313_lt_313q0 : 313 < 313 * q0 := by
    have : 313 * 2 ≤ 313 * q0 := Nat.mul_le_mul_left 313 (by omega); omega
  have hq0_lt_313q0 : q0 < 313 * q0 := by
    have : 2 * q0 ≤ 313 * q0 := Nat.mul_le_mul_right q0 (by omega); omega
  have hd_1_313 : Disjoint (D315.image (· * 1)) (D315.image (· * 313)) :=
    coprime_disjoint_divs (by decide) (by decide) (by omega) (by norm_num) (by norm_num)
  have hd_1_q0 : Disjoint (D315.image (· * 1)) (D315.image (· * q0)) :=
    coprime_disjoint_divs (by decide) (hcop_div q0 hq0_dvd) (by omega) (by norm_num) (by omega)
  have hd_313_q0 : Disjoint (D315.image (· * 313)) (D315.image (· * q0)) :=
    coprime_disjoint_divs (by decide) (hcop_div q0 hq0_dvd) (by omega) (by norm_num) (by omega)
  have hmem_img : ∀ r, r ∣ R → r < R → ∀ x ∈ D315.image (· * r), x ∈ (315 * R).properDivisors := by
    intro r hr hlt x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hsd : s ∣ 315 := Nat.dvd_of_mem_divisors hs
    have hsle : s ≤ 315 := Nat.le_of_dvd (by decide) hsd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hsd hr,
      lt_of_le_of_lt (Nat.mul_le_mul_right r hsle) (Nat.mul_lt_mul_of_pos_left hlt (by decide))⟩
  have hbase_sub : Dbase ⊆ (315 * R).properDivisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h23
    · exact hmem_img 1 h1_dvd (lt_of_lt_of_le h1_lt_313q0 h313q0_le) x h1
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · exact hmem_img 313 h313_dvd (lt_of_lt_of_le h313_lt_313q0 h313q0_le) x h2
      · exact hmem_img q0 hq0_dvd (lt_of_lt_of_le hq0_lt_313q0 h313q0_le) x h3
  have hbase_cov : ∀ y, 650 ≤ y → y ≤ 624 * (1 + 313 + q0) - 650 → SubSum Dbase y := by
    intro y hy1 hy2
    obtain ⟨s0, s1, s2, h0, h1, h2, heq⟩ := base315_cover hq0_cases (by omega) (Or.inl hy1) hy2
    have u0 := subSum_image_mul (by norm_num : 0 < 1) (subSum_315_of_good h0)
    have u1 := subSum_image_mul (by norm_num : 0 < 313) (subSum_315_of_good h1)
    have u2 := subSum_image_mul (by omega : 0 < q0) (subSum_315_of_good h2)
    have u12 := subSum_union_add hd_313_q0 u1 u2
    have u012 := subSum_union_add (Finset.disjoint_union_right.mpr ⟨hd_1_313, hd_1_q0⟩) u0 u12
    rwa [show s0 * 1 + (s1 * 313 + s2 * q0) = y by linarith] at u012
  have hT_exists : ∃ T ⊆ (315 * R).properDivisors, ∑ d ∈ T, d = E := by
    by_cases hE_lo : 650 ≤ E
    · let Rrest : Finset ℕ := R.properDivisors.filter (q0 < ·)
      let rs : List ℕ := Rrest.sort (· ≤ ·)
      have hrs_mem : ∀ r, r ∈ rs ↔ r ∈ Rrest := fun r => Finset.mem_sort (· ≤ ·)
      have hrs_nodup : rs.Nodup := Finset.sort_nodup _ _
      have hrs_sorted : rs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hrs_strict : rs.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hle := (List.pairwise_iff_getElem.mp hrs_sorted) i j hi hj hij
        have hne : rs[i] ≠ rs[j] := fun heq => by
          have hfin : (⟨i, hi⟩ : Fin rs.length) = ⟨j, hj⟩ :=
            (List.nodup_iff_injective_getElem.mp hrs_nodup) heq
          exact absurd (Fin.mk.inj hfin) (Nat.ne_of_lt hij)
        exact lt_of_le_of_ne hle hne
      have hbase_sum_eq : 1 + 313 + q0 + rs.sum = ∑ d ∈ R.properDivisors, d := by
        have hrest_sum : rs.sum = ∑ d ∈ Rrest, d := by
          have h1 : rs.toFinset = Rrest := by ext x; simp [hrs_mem]
          rw [list_sum_eq_toFinset_sum rs hrs_nodup, h1]
        rw [hrest_sum]
        have hRlow : R.properDivisors.filter (· ≤ q0) = {1, 313, q0} := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hdle⟩
            exact divisors_le_q0 he3 hf0 hq0p hq1p hq2p hq0_lo hq0_hi hq01 hq12 hdvd hdle
          · rintro (rfl | rfl | rfl)
            · exact ⟨⟨h1_dvd, lt_of_lt_of_le h1_lt_313q0 h313q0_le⟩, by omega⟩
            · exact ⟨⟨h313_dvd, lt_of_lt_of_le h313_lt_313q0 h313q0_le⟩, by omega⟩
            · exact ⟨⟨hq0_dvd, lt_of_lt_of_le hq0_lt_313q0 h313q0_le⟩, le_rfl⟩
        have hsplit : ∑ d ∈ R.properDivisors.filter (· ≤ q0), d + ∑ d ∈ Rrest, d =
            ∑ d ∈ R.properDivisors, d := by
          have := Finset.sum_filter_add_sum_filter_not R.properDivisors (· ≤ q0) id
          simp only [id_eq, not_le] at this
          exact this
        rw [hRlow] at hsplit
        have hlow_sum : ∑ d ∈ ({1, 313, q0} : Finset ℕ), d = 1 + 313 + q0 := by
          rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
          omega
        linarith
      have hE_hi : E ≤ 624 * (1 + 313 + q0 + rs.sum) - 650 := by
        rw [hbase_sum_eq]
        have hpdR := sum_proper_R_eq hRpos
        have hRbig : 109 ≤ R := le_trans (by norm_num : 109 ≤ 313) (Nat.le_of_dvd hRpos h313_dvd)
        have h1 : E = 624 * (∑ d ∈ R.properDivisors, d + R) - 630 * R := by rw [hpdR]; exact hE_eq
        rw [h1, show 624 * (∑ d ∈ R.properDivisors, d + R) = 624 * ∑ d ∈ R.properDivisors, d + 624 * R by ring,
            show 630 * R = 624 * R + 6 * R by ring, ← Nat.sub_sub, Nat.add_sub_cancel]
        exact Nat.sub_le_sub_left (le_trans (by norm_num : 650 ≤ 6 * 109) (Nat.mul_le_mul_left 6 hRbig)) _
      have hstep_all : ∀ i (hi : i < rs.length),
          rs[i] + 217 ≤ 104 * ((1 + 313 + q0) + (rs.take i).sum) := by
        intro i hi
        have hmem_i : rs[i] ∈ Rrest := (hrs_mem _).mp (List.getElem_mem hi)
        obtain ⟨⟨hdvd_i, hlt_i⟩, hgt_i⟩ := by
          simpa only [Rrest, Finset.mem_filter, Nat.mem_properDivisors] using hmem_i
        have hgap_i := R_div_gap he3 hf0 hf1 hf2 hq0_cases
          hq0p hq1p hq2p hq01 hq12 hq1_hi hq2_hi hdvd_i hgt_i hlt_i
        have hfilt_eq : ∑ x ∈ R.divisors.filter (· < rs[i]), x ≤ (1 + 313 + q0) + (rs.take i).sum := by
          have hsub_f : R.divisors.filter (· < rs[i]) ⊆ {1, 313, q0} ∪ (rs.take i).toFinset := by
            intro x hx
            obtain ⟨hxR, hxlt⟩ := Finset.mem_filter.mp hx
            have hxdvd := Nat.dvd_of_mem_divisors hxR
            by_cases hxq0 : x ≤ q0
            · apply Finset.mem_union_left
              simpa only [Finset.mem_insert, Finset.mem_singleton] using
                divisors_le_q0 he3 hf0 hq0p hq1p hq2p hq0_lo hq0_hi hq01 hq12 hxdvd hxq0
            · apply Finset.mem_union_right
              have hx_rest : x ∈ rs := (hrs_mem x).mpr (Finset.mem_filter.mpr
                ⟨Nat.mem_properDivisors.mpr ⟨hxdvd, lt_trans hxlt hlt_i⟩, by omega⟩)
              obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx_rest
              have hji : j < i := by
                by_contra hge
                have hle : rs[i] ≤ rs[j] := by
                  by_cases heq : i = j
                  · subst heq; exact le_rfl
                  · exact (List.pairwise_iff_getElem.mp hrs_sorted) i j hi hj (by omega)
                omega
              rw [List.mem_toFinset]
              have : rs[j] ∈ rs.take i := by
                rw [List.mem_iff_getElem]
                exact ⟨j, by simp; omega, by simp [List.getElem_take]⟩
              rwa [hxj] at this
          have hsum_le := Finset.sum_le_sum_of_subset (f := id) hsub_f
          simp only [id_eq] at hsum_le
          have htake_sum : ∑ x ∈ (rs.take i).toFinset, x = (rs.take i).sum :=
            (list_sum_eq_toFinset_sum (rs.take i) hrs_nodup.take).symm
          have hlow_sum : ∑ x ∈ ({1, 313, q0} : Finset ℕ), x = 1 + 313 + q0 := by
            rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
            omega
          have hdisj_low : Disjoint ({1, 313, q0} : Finset ℕ) (rs.take i).toFinset := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [List.mem_toFinset] at hx2
            have hxgt : q0 < x := (Finset.mem_filter.mp ((hrs_mem x).mp (List.mem_of_mem_take hx2))).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
            omega
          rw [Finset.sum_union hdisj_low, hlow_sum, htake_sum] at hsum_le
          exact hsum_le
        exact hgap_i.trans (Nat.mul_le_mul_left 104 hfilt_eq)
      have hsub_full : ∀ x ∈ Dbase ∪ rs.foldr (fun r D => D315.image (· * r) ∪ D) ∅,
          x ∈ (315 * R).properDivisors := by
        intro x hx
        rcases Finset.mem_union.mp hx with hb | hrest
        · exact hbase_sub hb
        · have : ∀ l : List ℕ, (∀ r ∈ l, r ∈ Rrest) →
              ∀ y ∈ l.foldr (fun r D => D315.image (· * r) ∪ D) ∅, y ∈ (315 * R).properDivisors := by
            intro l hl
            induction l with
            | nil => simp
            | cons r l ih =>
              intro y hy
              simp only [List.foldr_cons, Finset.mem_union] at hy
              rcases hy with h | h
              · have hrr := Nat.mem_properDivisors.mp (Finset.mem_filter.mp (hl r (by simp))).1
                exact hmem_img r hrr.1 hrr.2 y h
              · exact ih (fun r' hr' => hl r' (by simp [hr'])) y h
          exact this rs (fun r hr => (hrs_mem r).mp hr) x hrest
      have hres := fold_sorted_divs Dbase rs (1 + 313 + q0)
        (fun r hr => by have := (Finset.mem_filter.mp ((hrs_mem r).mp hr)).2; omega)
        hrs_strict
        (fun r hr => by
          have hrr := Nat.mem_properDivisors.mp (Finset.mem_filter.mp ((hrs_mem r).mp hr)).1
          have hgt := (Finset.mem_filter.mp ((hrs_mem r).mp hr)).2
          refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩
          · exact coprime_disjoint_divs (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega)
          · exact coprime_disjoint_divs (by decide) (hcop_div r hrr.1) (by omega) (by norm_num) (by omega)
          · exact coprime_disjoint_divs (hcop_div q0 hq0_dvd) (hcop_div r hrr.1) (by omega) (by omega) (by omega))
        (fun r1 h1 r2 h2 hne => by
          have hr1 := Nat.mem_properDivisors.mp (Finset.mem_filter.mp ((hrs_mem r1).mp h1)).1
          have hr2 := Nat.mem_properDivisors.mp (Finset.mem_filter.mp ((hrs_mem r2).mp h2)).1
          have hp1' := (Finset.mem_filter.mp ((hrs_mem r1).mp h1)).2
          have hp2' := (Finset.mem_filter.mp ((hrs_mem r2).mp h2)).2
          exact coprime_disjoint_divs (hcop_div r1 hr1.1) (hcop_div r2 hr2.1) hne (by omega) (by omega))
        hstep_all hbase_cov E hE_lo hE_hi
      obtain ⟨T, hT, hTsum⟩ := hres
      exact ⟨T, hT.trans hsub_full, hTsum⟩
    · have hbad := not_bad_of_dvd3_mod4 hE_dvd3 hE_mod4
      have hM2_lo : 393744 ≤ 624 * (1 + 313 + q0) := by
        rcases hq0_cases with rfl | rfl | rfl <;> norm_num
      have hE_lt650 : E < 650 := Nat.lt_of_not_ge hE_lo
      obtain ⟨s0, s1, s2, h0, h1, h2, heq⟩ :=
        base315_cover hq0_cases
          (le_trans hE_lt650.le (le_trans (by norm_num : 650 ≤ 393744) hM2_lo))
          (Or.inr hbad)
          (le_trans hE_lt650.le (Nat.le_sub_of_add_le (le_trans (by norm_num : 650 + 650 ≤ 393744) hM2_lo)))
      have u0 := subSum_image_mul (by norm_num : 0 < 1) (subSum_315_of_good h0)
      have u1 := subSum_image_mul (by norm_num : 0 < 313) (subSum_315_of_good h1)
      have u2 := subSum_image_mul (by omega : 0 < q0) (subSum_315_of_good h2)
      have u12 := subSum_union_add hd_313_q0 u1 u2
      have u012 := subSum_union_add (Finset.disjoint_union_right.mpr ⟨hd_1_313, hd_1_q0⟩) u0 u12
      rw [show s0 * 1 + (s1 * 313 + s2 * q0) = E by linarith] at u012
      obtain ⟨T, hT, hTsum⟩ := u012
      exact ⟨T, hT.trans hbase_sub, hTsum⟩
  exact is_pseudoperfect_of_excess_sum (by positivity) hab hT_exists

end Erdos470_315_313_315_339

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro xs ys hupper ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ _n hn hweird hprim
  -- Extract xs = [(3,2), (5,1), (7,1), (313,e)] and ys = [(q0,f0), (q1,f1), (q2,f2)]
  rcases hxs with _ | ⟨hx0, hxs⟩
  rcases hxs with _ | ⟨hx1, hxs⟩
  rcases hxs with _ | ⟨hx2, hxs⟩
  rcases hxs with _ | ⟨hx3, hxs⟩
  cases hxs
  rename_i x0 x1 x2 x3
  rcases x0 with ⟨p0, e0⟩; rcases x1 with ⟨p1, e1⟩; rcases x2 with ⟨p2, e2⟩; rcases x3 with ⟨p3, e3⟩
  have hp0 : p0 = 3 := hx0.2.1.symm
  have he0 : e0 = 2 := (hx0.2.2.2 rfl).symm
  have hp1 : p1 = 5 := hx1.2.1.symm
  have he1 : e1 = 1 := (hx1.2.2.2 rfl).symm
  have hp2 : p2 = 7 := hx2.2.1.symm
  have he2 : e2 = 1 := (hx2.2.2.2 rfl).symm
  have hp3 : p3 = 313 := hx3.2.1.symm
  have he3 : 1 ≤ e3 := hx3.2.2.1
  subst hp0; subst he0; subst hp1; subst he1; subst hp2; subst he2; subst hp3
  rcases ys with _ | ⟨y0, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  cases ys; swap; · simp at hlen
  rcases y0 with ⟨q0, f0⟩; rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hq0_lo, _, hq0p, hq0odd, hf0, hq1_lo, _, hq1p, _, hf1, hq2_lo, _, hq2p, _, hf2, _⟩ := hys
  have hq0_lt : q0 < 339 := by
    rcases hupper with h | h
    · omega
    · exact h (q0, f0) (by simp)
  have hq0_cases : q0 = 317 ∨ q0 = 331 ∨ q0 = 337 := by
    by_contra hc
    interval_cases q0 <;> (try omega) <;> norm_num at hq0p
  have hq01 : q0 < q1 := by omega
  have hq12 : q1 < q2 := by omega
  set R := 313 ^ e3 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2
  have hn_eq : _n = 315 * R := by
    simp only [_n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, R]
    ring
  rw [hn_eq] at hn hweird hprim
  have hp313 : Nat.Prime 313 := by norm_num
  have hRpos : 0 < R := by
    have : 0 < q0 := by omega
    have : 0 < q1 := by omega
    have : 0 < q2 := by omega
    positivity
  have hcop315 : (315 : ℕ).Coprime R := by
    have h3 : ∀ p, p.Prime → 315 < p → Nat.Coprime 315 p := by
      intro p hp hgt
      have h315eq : (315 : ℕ) = 3 ^ 2 * 5 * 7 := by norm_num
      rw [h315eq]
      refine (Nat.Coprime.mul_left ?_ ?_).mul_left ?_
      · exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega).pow_left 2
      · exact (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
      · exact (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
    have c0 : Nat.Coprime 315 313 := by norm_num
    have c1 : Nat.Coprime 315 q0 := by rcases hq0_cases with rfl | rfl | rfl <;> norm_num
    have c2 : Nat.Coprime 315 q1 := h3 q1 hq1p (by omega)
    have c3 : Nat.Coprime 315 q2 := h3 q2 hq2p (by omega)
    exact ((c0.pow_right e3).mul_right (c1.pow_right f0)).mul_right (c2.pow_right f1) |>.mul_right (c3.pow_right f2)
  -- Helper: sigma(315 * R) = 624 * sigma(313^e3) * sigma(q0^f0) * sigma(q1^f1) * sigma(q2^f2)
  have hsig_fac : ArithmeticFunction.sigma 1 (315 * R) =
      624 * ArithmeticFunction.sigma 1 (313 ^ e3) * ArithmeticFunction.sigma 1 (q0 ^ f0) *
        ArithmeticFunction.sigma 1 (q1 ^ f1) * ArithmeticFunction.sigma 1 (q2 ^ f2) := by
    have hcop01 : (313 ^ e3).Coprime (q0 ^ f0) :=
      ((hp313.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.prime_dvd_prime_iff_eq hp313 hq0p |>.mp h; omega).pow_left e3).pow_right f0
    have hcop012 : (313 ^ e3 * q0 ^ f0).Coprime (q1 ^ f1) :=
      Nat.Coprime.mul_left
        (((hp313.coprime_iff_not_dvd.mpr fun h => by have := Nat.prime_dvd_prime_iff_eq hp313 hq1p |>.mp h; omega).pow_left e3).pow_right f1)
        (((hq0p.coprime_iff_not_dvd.mpr fun h => by have := Nat.prime_dvd_prime_iff_eq hq0p hq1p |>.mp h; omega).pow_left f0).pow_right f1)
    have hcop0123 : (313 ^ e3 * q0 ^ f0 * q1 ^ f1).Coprime (q2 ^ f2) :=
      Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (((hp313.coprime_iff_not_dvd.mpr fun h => by have := Nat.prime_dvd_prime_iff_eq hp313 hq2p |>.mp h; omega).pow_left e3).pow_right f2)
          (((hq0p.coprime_iff_not_dvd.mpr fun h => by have := Nat.prime_dvd_prime_iff_eq hq0p hq2p |>.mp h; omega).pow_left f0).pow_right f2))
        (((hq1p.coprime_iff_not_dvd.mpr fun h => by have := Nat.prime_dvd_prime_iff_eq hq1p hq2p |>.mp h; omega).pow_left f1).pow_right f2)
    have h315 : ArithmeticFunction.sigma 1 315 = 624 := by rw [ArithmeticFunction.sigma_one_apply]; decide
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop315, h315]
    simp only [R]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop0123,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop012,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop01]
    ring
  have hab : (315 * R).Abundant := hweird.1
  have hsig_gt : 2 * (315 * R) < ArithmeticFunction.sigma 1 (315 * R) := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hmem : 315 * R ∈ (315 * R).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
    have hpd : (315 * R).properDivisors = (315 * R).divisors.erase (315 * R) := by
      ext d; simp [Nat.mem_properDivisors, Nat.mem_divisors, (by positivity : 315 * R ≠ 0)]
      constructor
      · rintro ⟨hd, hlt⟩; exact ⟨ne_of_lt hlt, hd⟩
      · rintro ⟨hne, hd⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hd) hne⟩
    have := Finset.sum_erase_add (315 * R).divisors id hmem
    simp only [id_eq] at this
    rw [← hpd] at this
    have : 315 * R < ∑ d ∈ (315 * R).properDivisors, d := hab
    omega
  -- Step 1: prove q1 <= 622 and q2 <= 5430
  have s0_lt := Erdos470_315_313_315_339.sigma_pp_lt (p := 313) (k := e3) hp313
  have s1_lt := Erdos470_315_313_315_339.sigma_pp_lt (p := q0) (k := f0) hq0p
  have s2_lt := Erdos470_315_313_315_339.sigma_pp_lt (p := q1) (k := f1) hq1p
  have s3_lt := Erdos470_315_313_315_339.sigma_pp_lt (p := q2) (k := f2) hq2p
  have hmul_gt : 2 * (315 * R) * (312 * (q0 - 1) * (q1 - 1) * (q2 - 1)) <
      624 * (313 * 313 ^ e3) * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) := by
    have hA : ArithmeticFunction.sigma 1 (315 * R) * (312 * (q0 - 1) * (q1 - 1) * (q2 - 1)) =
        624 * (312 * ArithmeticFunction.sigma 1 (313 ^ e3)) * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
          ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) * ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)) := by
      rw [hsig_fac]; ring
    have hpos_d : 0 < 312 * (q0 - 1) * (q1 - 1) * (q2 - 1) := by
      have : 0 < q0 - 1 := by omega
      have : 0 < q1 - 1 := by omega
      have : 0 < q2 - 1 := by omega
      positivity
    calc 2 * (315 * R) * (312 * (q0 - 1) * (q1 - 1) * (q2 - 1))
        < ArithmeticFunction.sigma 1 (315 * R) * (312 * (q0 - 1) * (q1 - 1) * (q2 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hsig_gt hpos_d
      _ = 624 * (312 * ArithmeticFunction.sigma 1 (313 ^ e3)) * ((q0 - 1) * ArithmeticFunction.sigma 1 (q0 ^ f0)) *
          ((q1 - 1) * ArithmeticFunction.sigma 1 (q1 ^ f1)) * ((q2 - 1) * ArithmeticFunction.sigma 1 (q2 ^ f2)) := hA
      _ < 624 * (313 * 313 ^ e3) * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) := by
          gcongr
  have hratio_gt : 2 * 315 * 312 * (q0 - 1) * (q1 - 1) * (q2 - 1) < 624 * 313 * q0 * q1 * q2 := by
    have hL : 2 * (315 * R) * (312 * (q0 - 1) * (q1 - 1) * (q2 - 1)) =
        R * (2 * 315 * 312 * (q0 - 1) * (q1 - 1) * (q2 - 1)) := by ring
    have hR' : 624 * (313 * 313 ^ e3) * (q0 * q0 ^ f0) * (q1 * q1 ^ f1) * (q2 * q2 ^ f2) =
        R * (624 * 313 * q0 * q1 * q2) := by simp only [R]; ring
    rw [hL, hR'] at hmul_gt
    exact Nat.lt_of_mul_lt_mul_left hmul_gt
  have hq0_lo : 317 ≤ q0 := by omega
  have hq1_lo : 331 ≤ q1 := by rcases hq0_cases with rfl | rfl | rfl <;> (try omega); by_contra h; interval_cases q1 <;> norm_num at hq1p
  have hq1_hi : q1 ≤ 622 := by
    by_contra h
    have hq1ge : 623 ≤ q1 := by omega
    have hq2ge : 625 ≤ q2 := by omega
    -- q0/(q0-1) <= 317/316, q1/(q1-1) <= 623/622, q2/(q2-1) <= 625/624
    have hq0b : q0 * 316 ≤ 317 * (q0 - 1) := by zify [show 1 ≤ q0 by omega]; linarith
    have hq1b : q1 * 622 ≤ 623 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
    have hq2b : q2 * 624 ≤ 625 * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; linarith
    have h1 : 624 * 313 * q0 * q1 * q2 * (316 * 622 * 624) ≤
        624 * 313 * (317 * (q0 - 1)) * (623 * (q1 - 1)) * (625 * (q2 - 1)) := by
      have : 624 * 313 * q0 * q1 * q2 * (316 * 622 * 624) =
          624 * 313 * (q0 * 316) * (q1 * 622) * (q2 * 624) := by ring
      rw [this]; gcongr
    have h2 : 2 * 315 * 312 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (316 * 622 * 624) <
        624 * 313 * q0 * q1 * q2 * (316 * 622 * 624) :=
      Nat.mul_lt_mul_of_pos_right hratio_gt (by norm_num)
    have h3 : 624 * 313 * 317 * 623 * 625 ≤ 2 * 315 * 312 * 316 * 622 * 624 := by norm_num
    have h4 : 624 * 313 * (317 * (q0 - 1)) * (623 * (q1 - 1)) * (625 * (q2 - 1)) ≤
        2 * 315 * 312 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (316 * 622 * 624) := by
      calc _ = (624 * 313 * 317 * 623 * 625) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) := by ring
        _ ≤ (2 * 315 * 312 * 316 * 622 * 624) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) := Nat.mul_le_mul_right _ h3
        _ = _ := by ring
    omega
  have hq2_hi : q2 ≤ 5430 := by
    by_contra h
    have hq2ge : 5431 ≤ q2 := by omega
    have hq0b : q0 * 316 ≤ 317 * (q0 - 1) := by zify [show 1 ≤ q0 by omega]; linarith
    have hq1b : q1 * 330 ≤ 331 * (q1 - 1) := by zify [show 1 ≤ q1 by omega]; linarith
    have hq2b : q2 * 5430 ≤ 5431 * (q2 - 1) := by zify [show 1 ≤ q2 by omega]; linarith
    have h1 : 624 * 313 * q0 * q1 * q2 * (316 * 330 * 5430) ≤
        624 * 313 * (317 * (q0 - 1)) * (331 * (q1 - 1)) * (5431 * (q2 - 1)) := by
      have : 624 * 313 * q0 * q1 * q2 * (316 * 330 * 5430) =
          624 * 313 * (q0 * 316) * (q1 * 330) * (q2 * 5430) := by ring
      rw [this]; gcongr
    have h2 : 2 * 315 * 312 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (316 * 330 * 5430) <
        624 * 313 * q0 * q1 * q2 * (316 * 330 * 5430) :=
      Nat.mul_lt_mul_of_pos_right hratio_gt (by norm_num)
    have h3 : 624 * 313 * 317 * 331 * 5431 ≤ 2 * 315 * 312 * 316 * 330 * 5430 := by norm_num
    have h4 : 624 * 313 * (317 * (q0 - 1)) * (331 * (q1 - 1)) * (5431 * (q2 - 1)) ≤
        2 * 315 * 312 * (q0 - 1) * (q1 - 1) * (q2 - 1) * (316 * 330 * 5430) := by
      calc _ = (624 * 313 * 317 * 331 * 5431) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) := by ring
        _ ≤ (2 * 315 * 312 * 316 * 330 * 5430) * ((q0 - 1) * (q1 - 1) * (q2 - 1)) := Nat.mul_le_mul_right _ h3
        _ = _ := by ring
    omega
  exact hweird.2 (Erdos470_315_313_315_339.not_weird_315_R he3 hf0 hf1 hf2 hq0_cases
    hq0p hq1p hq2p hq0_lo (by omega) hq01 hq12 hq1_hi hq2_hi hcop315 hab hsig_gt)
