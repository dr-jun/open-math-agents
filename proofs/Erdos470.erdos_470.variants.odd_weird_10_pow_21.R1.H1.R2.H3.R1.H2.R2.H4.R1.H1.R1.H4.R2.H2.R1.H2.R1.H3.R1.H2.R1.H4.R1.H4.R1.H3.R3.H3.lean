import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.R3.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.R3
-- Credit: @dr-jun
-- H3 := closes [(3, 5, true), (5, 2, false), (17, 2, true)] 99 4 (10 ^ 21)

namespace ProofH3

open Finset
open scoped BigOperators


open Finset
open scoped BigOperators

/-- `x` is the sum of a subset of `S`. -/
def IsSubSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ i ∈ T, i = x

/-- `x` is a subset sum of the proper divisors of `m`. -/
def ProperSS (m x : ℕ) : Prop :=
  IsSubSum m.properDivisors x

/-- Sum of proper divisors of `m`. -/
def spd (m : ℕ) : ℕ :=
  ∑ i ∈ m.properDivisors, i

/-- Sum of all divisors of `m`. -/
def sig (m : ℕ) : ℕ :=
  ∑ i ∈ m.divisors, i

private lemma spd_add_self (m : ℕ) : spd m + m = sig m := by
  unfold spd sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma properSS_zero (m : ℕ) : ProperSS m 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma properSS_spd (m : ℕ) : ProperSS m (spd m) :=
  ⟨m.properDivisors, Finset.Subset.refl _, rfl⟩

private lemma properSS_sub {m x : ℕ} (hx : ProperSS m x) : ProperSS m (spd m - x) := by
  rcases hx with ⟨T, hT, rfl⟩
  refine ⟨m.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h := Finset.sum_sdiff hT (f := id)
  change ∑ i ∈ m.properDivisors \ T, i + ∑ i ∈ T, i = spd m at h
  omega

private lemma isSubSum_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) {x : ℕ} (hx : IsSubSum S₁ x) :
    IsSubSum S₂ x := by
  rcases hx with ⟨T, hT, rfl⟩
  exact ⟨T, hT.trans h, rfl⟩

private lemma properSS_mono_dvd {m n x : ℕ} (hd : m ∣ n) (hn : 0 < n) (hx : ProperSS m x) :
    ProperSS n x := by
  apply isSubSum_mono _ hx
  intro d hd_m
  rw [Nat.mem_properDivisors] at hd_m ⊢
  exact ⟨hd_m.1.trans hd, lt_of_lt_of_le hd_m.2 (Nat.le_of_dvd hn hd)⟩

private lemma isSubSum_insert_of_mem {S : Finset ℕ} {d x : ℕ} (hx : IsSubSum S x) :
    IsSubSum (insert d S) x :=
  isSubSum_mono (Finset.subset_insert d S) hx

private lemma isSubSum_insert_add {S : Finset ℕ} {d x : ℕ} (hd : d ∉ S) (hx : IsSubSum S x) :
    IsSubSum (insert d S) (x + d) := by
  rcases hx with ⟨T, hT, rfl⟩
  refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
  rw [Finset.sum_insert (fun h => hd (hT h)), add_comm]

private lemma isSubSum_insert_interval {S : Finset ℕ} {d a b : ℕ} (hd : d ∉ S)
    (hcov : ∀ x, a ≤ x → x ≤ b → IsSubSum S x) (hlink : a + d ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + d → IsSubSum (insert d S) x := by
  intro x hxa hxb
  by_cases h : x ≤ b
  · exact isSubSum_insert_of_mem (hcov x hxa h)
  · have hxd : a ≤ x - d ∧ x - d ≤ b := by omega
    have hsum := isSubSum_insert_add hd (hcov (x - d) hxd.1 hxd.2)
    rwa [Nat.sub_add_cancel (by omega)] at hsum

private def smallList : List ℕ :=
  [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

private def baseList6075 : List ℕ :=
  [1, 3, 5, 9, 15, 25, 27, 45, 75, 81, 135, 225, 243, 405, 675, 1215, 2025]

private def canSubSum : List ℕ → ℕ → Bool
  | [], x => x == 0
  | d :: ds, x => canSubSum ds x || (d ≤ x && canSubSum ds (x - d))

private lemma isSubSum_of_canSubSum : ∀ (ds : List ℕ) (x : ℕ),
    ds.Nodup → canSubSum ds x = true → IsSubSum ds.toFinset x
  | [], x, _, h => by
    simp [canSubSum] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | d :: ds, x, hnd, h => by
    rw [List.nodup_cons] at hnd
    have hmem : d ∉ ds.toFinset := by simpa using hnd.1
    simp only [List.toFinset_cons]
    simp only [canSubSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h1 | ⟨hdx, h2⟩
    · exact isSubSum_insert_of_mem (isSubSum_of_canSubSum ds x hnd.2 h1)
    · have := isSubSum_insert_add hmem (isSubSum_of_canSubSum ds (x - d) hnd.2 h2)
      rwa [Nat.sub_add_cancel hdx] at this

private lemma small_in_S7 : ∀ x ∈ smallList, IsSubSum ([1, 3, 5, 9, 15, 25, 27] : List ℕ).toFinset x := by
  intro x hx
  have hcheck : smallList.all (canSubSum [1, 3, 5, 9, 15, 25, 27]) = true := by decide
  rw [List.all_eq_true] at hcheck
  exact isSubSum_of_canSubSum _ _ (by decide) (hcheck x hx)

private def subSumMask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := subSumMask ds; m ||| (m <<< d)

private lemma isSubSum_of_mask : ∀ (ds : List ℕ) (x : ℕ),
    ds.Nodup → (subSumMask ds).testBit x = true → IsSubSum ds.toFinset x
  | [], x, _, h => by
    cases x with
    | zero => exact ⟨∅, Finset.empty_subset _, rfl⟩
    | succ k => simp [subSumMask, Nat.testBit_succ] at h
  | d :: ds, x, hnd, h => by
    rw [List.nodup_cons] at hnd
    have hmem : d ∉ ds.toFinset := by simpa using hnd.1
    simp only [List.toFinset_cons]
    simp only [subSumMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h1 | ⟨hdx, h2⟩
    · exact isSubSum_insert_of_mem (isSubSum_of_mask ds x hnd.2 h1)
    · have := isSubSum_insert_add hmem (isSubSum_of_mask ds (x - d) hnd.2 h2)
      rwa [Nat.sub_add_cancel hdx] at this

private lemma interval_in_S8 : ∀ x, 23 ≤ x → x ≤ 107 →
    IsSubSum ([1, 3, 5, 9, 15, 25, 27, 45] : List ℕ).toFinset x := by
  intro x h1 h2
  have hmask : ∀ y, 23 ≤ y → y ≤ 107 → (subSumMask [1, 3, 5, 9, 15, 25, 27, 45]).testBit y = true := by
    intro y hy1 hy2
    have hc : (List.range' 23 85).all (fun z => (subSumMask [1, 3, 5, 9, 15, 25, 27, 45]).testBit z) = true := by
      decide
    exact List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 23, by omega, by omega⟩)
  exact isSubSum_of_mask _ x (by decide) (hmask x h1 h2)

private lemma baseList6075_subset : baseList6075.toFinset ⊆ (6075 : ℕ).properDivisors := by
  intro d hd
  have hcheck : baseList6075.all (fun d => d < 6075 && 6075 % d == 0) = true := by decide
  rw [List.all_eq_true] at hcheck
  have h := hcheck d (by simpa using hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [Nat.mem_properDivisors]
  exact ⟨Nat.dvd_of_mod_eq_zero h.2, h.1⟩

private lemma properSS_6075_small : ∀ x ∈ smallList, ProperSS 6075 x := by
  intro x hx
  apply isSubSum_mono _ (small_in_S7 x hx)
  intro d hd
  apply baseList6075_subset
  simp only [List.mem_toFinset, baseList6075] at hd ⊢
  simp [List.mem_cons] at hd ⊢
  tauto

private lemma properSS_6075_interval : ∀ x, 23 ≤ x → x ≤ 5186 → ProperSS 6075 x := by
  have step : ∀ (ds : List ℕ) (d b : ℕ),
      d ∉ ds → (∀ x, 23 ≤ x → x ≤ b → IsSubSum ds.toFinset x) → 23 + d ≤ b + 1 →
      ∀ x, 23 ≤ x → x ≤ b + d → IsSubSum (d :: ds).toFinset x := by
    intro ds d b hnd hcov hlink
    simp only [List.toFinset_cons]
    exact isSubSum_insert_interval (by simpa using hnd) hcov hlink
  have h8 := interval_in_S8
  have h9 := step _ 75 107 (by decide) h8 (by omega)
  have h10 := step _ 81 (107 + 75) (by decide) h9 (by omega)
  have h11 := step _ 135 (107 + 75 + 81) (by decide) h10 (by omega)
  have h12 := step _ 225 (107 + 75 + 81 + 135) (by decide) h11 (by omega)
  have h13 := step _ 243 (107 + 75 + 81 + 135 + 225) (by decide) h12 (by omega)
  have h14 := step _ 405 (107 + 75 + 81 + 135 + 225 + 243) (by decide) h13 (by omega)
  have h15 := step _ 675 (107 + 75 + 81 + 135 + 225 + 243 + 405) (by decide) h14 (by omega)
  have h16 := step _ 1215 (107 + 75 + 81 + 135 + 225 + 243 + 405 + 675) (by decide) h15 (by omega)
  have h17 := step _ 2025 (107 + 75 + 81 + 135 + 225 + 243 + 405 + 675 + 1215) (by decide) h16 (by omega)
  intro x h1 h2
  apply isSubSum_mono _ (h17 x h1 (by change x ≤ 5186 at h2; omega))
  intro d hd
  apply baseList6075_subset
  have hmem : ∀ d ∈ ([2025, 1215, 675, 405, 243, 225, 135, 81, 75, 1, 3, 5, 9, 15, 25, 27, 45] : List ℕ),
      d ∈ baseList6075 := by decide
  exact List.mem_toFinset.mpr (hmem d (List.mem_toFinset.mp hd))

private lemma sig_prime_pow (p e : ℕ) (hp : p.Prime) :
    sig (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  rw [sig, Nat.divisors_prime_pow hp]
  simp

private lemma sig_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : sig (a * b) = sig a * sig b := by
  unfold sig
  rw [Nat.divisors_mul, Finset.sum_mul_sum]
  open scoped Pointwise in
  rw [show a.divisors * b.divisors = (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) by
    ext z
    simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
  · intro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
    simp only [Finset.mem_coe, Finset.mem_product] at hxy hxy'
    simp only at heq
    have hx_a : x ∣ a := Nat.dvd_of_mem_divisors hxy.1
    have hx'_a : x' ∣ a := Nat.dvd_of_mem_divisors hxy'.1
    have hy_b : y ∣ b := Nat.dvd_of_mem_divisors hxy.2
    have hy'_b : y' ∣ b := Nat.dvd_of_mem_divisors hxy'.2
    have h1 : x ∣ x' := ((h.coprime_dvd_left hx_a).coprime_dvd_right hy'_b).dvd_of_dvd_mul_right ⟨y, heq.symm⟩
    have h2 : x' ∣ x := ((h.coprime_dvd_left hx'_a).coprime_dvd_right hy_b).dvd_of_dvd_mul_right ⟨y', heq⟩
    have hxx : x = x' := Nat.dvd_antisymm h1 h2
    have hpos : 0 < x' := Nat.pos_of_mem_divisors hxy'.1
    have hyy : y = y' := Nat.eq_of_mul_eq_mul_left hpos (by rw [hxx] at heq; exact heq)
    exact Prod.ext hxx hyy

private lemma sig_6075 : sig 6075 = 11284 := by
  have h3 : sig (3 ^ 5) = 364 := by
    rw [sig_prime_pow 3 5 (by decide)]; simp [Finset.sum_range_succ]
  have h5 : sig (5 ^ 2) = 31 := by
    rw [sig_prime_pow 5 2 (by decide)]; simp [Finset.sum_range_succ]
  have heq : (6075 : ℕ) = 3 ^ 5 * 5 ^ 2 := by norm_num
  have hcop : Nat.Coprime (3 ^ 5) (5 ^ 2) :=
    ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow 5 2
  rw [heq, sig_mul_coprime hcop, h3, h5]

private lemma spd_6075 : spd 6075 = 5209 := by
  have h : spd 6075 + 6075 = 5209 + 6075 := by
    rw [spd_add_self, sig_6075]
  exact Nat.add_right_cancel h

private lemma sig_ge_of_dvd {d m : ℕ} (hd : d ∣ m) (hm : 0 < m) :
    (m / d) * sig d ≤ sig m := by
  rcases hd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_right hm
  rw [Nat.mul_div_cancel_left k hd_pos, sig, sig, Finset.mul_sum]
  calc ∑ x ∈ d.divisors, k * x
      = ∑ y ∈ d.divisors.image (k * ·), y := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h)]
    _ ≤ ∑ y ∈ (d * k).divisors, y := by
        apply Finset.sum_le_sum_of_subset
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rw [Nat.mem_divisors] at hx ⊢
        exact ⟨by rw [mul_comm d k]; exact Nat.mul_dvd_mul_left k hx.1, ne_of_gt hm⟩

private lemma three_mul_le_two_sig {m : ℕ} (hd : 6075 ∣ m) (hm : 0 < m) :
    3 * m ≤ 2 * sig m := by
  have h1 := sig_ge_of_dvd hd hm
  rw [sig_6075] at h1
  have hq : 6075 * (m / 6075) = m := Nat.mul_div_cancel' hd
  omega

/-- Coverage invariant: `[23, spd m - 23]` is in `ProperSS m`, and `smallList ⊆ ProperSS m`. -/
def Cov (m : ℕ) : Prop :=
  (∀ x, 23 ≤ x → x ≤ spd m - 23 → ProperSS m x) ∧
  (∀ x ∈ smallList, ProperSS m x)

private lemma small_gap2 {x : ℕ} (hx : x ≤ 21) :
    x ∈ smallList ∨ x + 1 ∈ smallList := by
  interval_cases x <;> decide

private lemma cov_gap2' {m x : ℕ} (hcov : Cov m) (hspd : 46 ≤ spd m) (hx : x ≤ spd m) :
    ProperSS m x ∨ (x < spd m ∧ ProperSS m (x + 1)) := by
  by_cases h1 : x ≤ 21
  · rcases small_gap2 h1 with hs | hs
    · exact Or.inl (hcov.2 x hs)
    · exact Or.inr ⟨by omega, hcov.2 (x + 1) hs⟩
  · by_cases h2 : x = 22
    · exact Or.inr ⟨by omega, by rw [h2]; exact hcov.1 23 le_rfl (by omega)⟩
    · by_cases h3 : x ≤ spd m - 23
      · exact Or.inl (hcov.1 x (by omega) h3)
      · by_cases htop : x = spd m
        · exact Or.inl (htop ▸ properSS_spd m)
        · have hsub : spd m - x ≤ 22 := by omega
          have hpred : ∀ t, 1 ≤ t → t ≤ 22 → t ∈ smallList ∨ t - 1 ∈ smallList := by
            intro t ht1 ht2; interval_cases t <;> decide
          rcases hpred (spd m - x) (by omega) hsub with hs | hs
          · left
            have := properSS_sub (hcov.2 (spd m - x) hs)
            rwa [Nat.sub_sub_self hx] at this
          · right
            refine ⟨by omega, ?_⟩
            have := properSS_sub (hcov.2 (spd m - x - 1) hs)
            have heq : spd m - (spd m - x - 1) = x + 1 := by omega
            rwa [heq] at this

private lemma cov_6075 : Cov 6075 := by
  refine ⟨fun x h1 h2 => properSS_6075_interval x h1 (by rw [spd_6075] at h2; omega),
    properSS_6075_small⟩

private lemma sumset_mul_step {A B : ℕ → Prop} {U M q : ℕ}
    (hA : ∀ x, 23 ≤ x → x ≤ U → A x)
    (hB : ∀ b, b ≤ M → B b ∨ (b < M ∧ B (b + 1)))
    (hB0 : B 0)
    (hU : 23 ≤ U) (hq : 2 * q ≤ U - 22) (hqpos : 0 < q) :
    ∀ z, 23 ≤ z → z ≤ q * M + U → ∃ a b, A a ∧ B b ∧ a + q * b = z := by
  intro z hz1 hz2
  by_cases hzu : z ≤ U
  · exact ⟨z, 0, hA z hz1 hzu, hB0, by simp⟩
  · let b0 := (z - U + q - 1) / q
    have hdiv := Nat.div_add_mod (z - U + q - 1) q
    have hmod : (z - U + q - 1) % q < q := Nat.mod_lt _ hqpos
    have hb0_lo : z - U ≤ q * b0 := by
      change q * b0 + (z - U + q - 1) % q = z - U + q - 1 at hdiv
      omega
    have hb0_hi : q * b0 < z - U + q := by
      change q * b0 + (z - U + q - 1) % q = z - U + q - 1 at hdiv
      omega
    have hb0_le : b0 ≤ M := by
      by_contra hgt
      have hM : M + 1 ≤ b0 := by omega
      have : q * (M + 1) ≤ q * b0 := Nat.mul_le_mul_left q hM
      rw [mul_add, mul_one] at this
      omega
    rcases hB b0 hb0_le with hb | ⟨_, hb⟩
    · refine ⟨z - q * b0, b0, hA _ ?_ ?_, hb, ?_⟩ <;> omega
    · have hqb1 : q * (b0 + 1) = q * b0 + q := by ring
      refine ⟨z - q * (b0 + 1), b0 + 1, hA _ ?_ ?_, hb, ?_⟩ <;> omega

private def IsSumPow (m p : ℕ) : ℕ → ℕ → Prop
  | 0, x => ProperSS m x
  | k + 1, x => ∃ a b, IsSumPow m p k a ∧ ProperSS m b ∧ a + p ^ (k + 1) * b = x

private lemma isSumPow_to_finset {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    ∀ k ≤ e, ∀ x, IsSumPow m p k x →
      ∃ T ⊆ (Finset.range (k + 1)).biUnion (fun j => m.properDivisors.image (p ^ j * ·)),
        ∑ i ∈ T, i = x
  | 0, _, x, hx => by
    rcases hx with ⟨T, hT, rfl⟩
    refine ⟨T, ?_, rfl⟩
    simpa using hT
  | k + 1, hk, x, ⟨a, b, ha, hb, hab⟩ => by
    obtain ⟨Ta, hTa, hsuma⟩ := isSumPow_to_finset hp hnd k (Nat.le_of_succ_le hk) a ha
    rcases hb with ⟨Tb, hTb, hsumb⟩
    let Tb' := Tb.image (p ^ (k + 1) * ·)
    have hdisj : Disjoint Ta Tb' := by
      rw [Finset.disjoint_left]
      intro y hya hyb
      have h1 := hTa hya
      rw [Finset.mem_biUnion] at h1
      rcases h1 with ⟨j, hj, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨d1, hd1, rfl⟩
      rcases Finset.mem_image.mp hyb with ⟨d2, hd2, heq⟩
      have hd1_m : d1 ∣ m := Nat.dvd_of_mem_divisors (Nat.properDivisors_subset_divisors hd1)
      have hnot_d1 : ¬ p ∣ d1 := fun hd => hnd (hd.trans hd1_m)
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hpow_dvd : p ^ (j + 1) ∣ p ^ (k + 1) := Nat.pow_dvd_pow p (by omega)
      have : p ^ (j + 1) ∣ p ^ j * d1 := by
        rw [← heq]
        exact hpow_dvd.trans (dvd_mul_right _ _)
      rw [pow_succ] at this
      have hp_pos : 0 < p ^ j := Nat.pow_pos hp.pos
      exact hnot_d1 (Nat.dvd_of_mul_dvd_mul_left hp_pos this)
    refine ⟨Ta ∪ Tb', ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_union] at hy
      rcases hy with hya | hyb
      · have := hTa hya
        rw [Finset.mem_biUnion] at this ⊢
        rcases this with ⟨j, hj, h'⟩
        exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), h'⟩
      · rcases Finset.mem_image.mp hyb with ⟨d, hd, rfl⟩
        rw [Finset.mem_biUnion]
        exact ⟨k + 1, Finset.mem_range.mpr (by omega), Finset.mem_image_of_mem _ (hTb hd)⟩
    · rw [Finset.sum_union hdisj, hsuma, ← hab]
      congr 1
      rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h)]
      rw [← Finset.mul_sum, hsumb]

private lemma properSS_of_isSumPow {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m)
    {x : ℕ} (hx : IsSumPow m p e x) : ProperSS (m * p ^ e) x := by
  obtain ⟨T, hT, hsum⟩ := isSumPow_to_finset hp hnd e le_rfl x hx
  refine ⟨T, hT.trans ?_, hsum⟩
  intro y hy
  rw [Finset.mem_biUnion] at hy
  rcases hy with ⟨j, hj, hy'⟩
  rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
  rw [Nat.mem_properDivisors] at hd ⊢
  have hjle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨by rw [mul_comm (p ^ j) d]; exact mul_dvd_mul hd.1 (Nat.pow_dvd_pow p hjle), ?_⟩
  have h1 : p ^ j * d < p ^ j * m := Nat.mul_lt_mul_of_pos_left hd.2 (Nat.pow_pos hp.pos)
  have h2 : p ^ j * m ≤ p ^ e * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hp.pos hjle)
  linarith

private lemma spd_mul_prime_pow {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    spd (m * p ^ e) = sig m * (∑ j ∈ Finset.range e, p ^ j) + p ^ e * spd m := by
  have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
  have h1 := spd_add_self (m * p ^ e)
  have h2 : sig (m * p ^ e) = sig m * ∑ j ∈ Finset.range (e + 1), p ^ j := by
    rw [sig_mul_coprime hcop, sig_prime_pow p e hp]
  rw [h2, Finset.sum_range_succ, mul_add] at h1
  have h3 := spd_add_self m
  have h4 : sig m * p ^ e = p ^ e * spd m + m * p ^ e := by
    rw [← h3]; ring
  rw [h4] at h1
  linarith

private lemma nat_geom_sum_mul (p e : ℕ) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.range e, p ^ j) * (p - 1) + 1 = p ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    have h1 : p ^ k * (p - 1) + p ^ k = p ^ k * p := by
      have := Nat.sub_add_cancel hp
      calc p ^ k * (p - 1) + p ^ k = p ^ k * ((p - 1) + 1) := by rw [mul_add, mul_one]
        _ = p ^ k * p := by rw [this]
    omega

private lemma cov_mul_prime_pow {m p e : ℕ} (hcov : Cov m) (h6075 : 6075 ∣ m)
    (hp : p.Prime) (hnd : ¬ p ∣ m) (hp3 : 3 ≤ p) (he : 0 < e) (hbound : 2 * p ≤ spd m - 45) :
    Cov (m * p ^ e) := by
  have hm : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    simp [spd] at hbound
    omega
  have hspd_m : 5209 ≤ spd m := by
    have h1 := sig_ge_of_dvd h6075 hm
    have hsm := spd_add_self m
    have hq : 6075 * (m / 6075) = m := Nat.mul_div_cancel' h6075
    have hpos_q : 1 ≤ m / 6075 := by
      rcases Nat.eq_zero_or_pos (m / 6075) with h0 | hpos
      · rw [h0] at hq; omega
      · exact hpos
    rw [sig_6075] at h1
    omega
  have hsmall : ∀ x ∈ smallList, ProperSS (m * p ^ e) x := fun x hx =>
    properSS_mono_dvd (dvd_mul_right m (p ^ e)) (Nat.mul_pos hm (Nat.pow_pos hp.pos)) (hcov.2 x hx)
  have hind : ∀ k, ∀ x, 23 ≤ x → x ≤ (∑ j ∈ Finset.range (k + 1), p ^ j) * spd m - 23 →
      IsSumPow m p k x := by
    intro k
    induction k with
    | zero =>
      intro x hx1 hx2
      simp at hx2
      exact hcov.1 x hx1 hx2
    | succ k ih =>
      set S := ∑ j ∈ Finset.range (k + 1), p ^ j with hS_def
      have hS_ge : p ^ k ≤ S :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hS_pos : 1 ≤ S := le_trans (Nat.one_le_pow k p (by omega)) hS_ge
      have hS_spd : 5209 ≤ S * spd m := Nat.mul_le_mul hS_pos hspd_m
      have hU_ge : 23 ≤ S * spd m - 23 := by omega
      have hq_le : 2 * p ^ (k + 1) ≤ (S * spd m - 23) - 22 := by
        have h1 : 2 * p + 45 ≤ spd m := by omega
        have h2 : p ^ k * (2 * p + 45) ≤ S * spd m := Nat.mul_le_mul hS_ge h1
        have h3 : 45 ≤ 45 * p ^ k := by
          have := Nat.one_le_pow k p (by omega)
          nlinarith
        have h4 : p ^ (k + 1) = p ^ k * p := pow_succ p k
        have h5 : p ^ k * (2 * p + 45) = 2 * p ^ (k + 1) + 45 * p ^ k := by rw [h4]; ring
        omega
      have hstep := sumset_mul_step (A := IsSumPow m p k) (B := ProperSS m)
        (U := S * spd m - 23) (M := spd m) (q := p ^ (k + 1))
        ih (fun b hb => cov_gap2' hcov (by omega) hb) (properSS_zero m)
        hU_ge hq_le (Nat.pow_pos hp.pos)
      intro z hz1 hz2
      apply hstep z hz1
      rw [Finset.sum_range_succ, ← hS_def, add_mul] at hz2
      omega
  have hhalf : spd (m * p ^ e) ≤ 2 * ((∑ j ∈ Finset.range (e + 1), p ^ j) * spd m - 23) := by
    rw [spd_mul_prime_pow hp hnd, Finset.sum_range_succ]
    have h3m := three_mul_le_two_sig h6075 hm
    have hsm := spd_add_self m
    have hsig_le : sig m ≤ 3 * spd m := by omega
    set T := ∑ j ∈ Finset.range e, p ^ j
    have hgeom : T * (p - 1) + 1 = p ^ e := nat_geom_sum_mul p e (by omega)
    have hsum_le : 2 * T ≤ p ^ e := by
      have h2p : 2 ≤ p - 1 := by omega
      have hmul : T * 2 ≤ T * (p - 1) := Nat.mul_le_mul_left T h2p
      omega
    have hpe_ge : 3 ≤ p ^ e := by
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    have hbig : 46 ≤ p ^ e * spd m := by nlinarith
    have h1 : sig m * T ≤ 3 * spd m * T := Nat.mul_le_mul_right T hsig_le
    have h2 : 2 * (spd m * T) ≤ p ^ e * spd m := by nlinarith
    have h3 : 23 ≤ (T + p ^ e) * spd m := by nlinarith
    have h5 : 2 * (T + p ^ e) * spd m = 2 * (spd m * T) + 2 * (p ^ e * spd m) := by ring
    have h6 : 3 * spd m * T = 2 * (spd m * T) + spd m * T := by ring
    have h7 : 2 * ((T + p ^ e) * spd m - 23) = 2 * ((T + p ^ e) * spd m) - 46 := by omega
    rw [h7]
    have h8 : 2 * ((T + p ^ e) * spd m) = 2 * (T + p ^ e) * spd m := by ring
    rw [h8, h5]
    have h9 : sig m * T + p ^ e * spd m + 46 ≤ 2 * (spd m * T) + 2 * (p ^ e * spd m) := by nlinarith
    omega
  refine ⟨?_, hsmall⟩
  intro x hx1 hx2
  by_cases hmid : x ≤ (∑ j ∈ Finset.range (e + 1), p ^ j) * spd m - 23
  · exact properSS_of_isSumPow hp hnd (hind e x hx1 hmid)
  · have hsym : 23 ≤ spd (m * p ^ e) - x ∧
        spd (m * p ^ e) - x ≤ (∑ j ∈ Finset.range (e + 1), p ^ j) * spd m - 23 := by omega
    have h := properSS_of_isSumPow hp hnd (hind e (spd (m * p ^ e) - x) hsym.1 hsym.2)
    have hsub := properSS_sub h
    rwa [Nat.sub_sub_self (by omega)] at hsub


/- ## Prime lists covering `[101, 14051]` -/

private def okBad (s : ℕ) : Bool :=
  s % 3 != 0 && s % 5 != 0 && s % 17 != 0

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private def isPrimeB (p : ℕ) : Bool :=
  smallPrimes.all fun d => d * d > p || p % d != 0

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  rw [isPrimeB, List.all_eq_true]
  intro d hd
  have hd2 : 2 ≤ d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases h2 : d * d > p
  · exact Or.inl h2
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
    · omega
    · nlinarith

private def noPrimeIn : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => !isPrimeB lo && noPrimeIn (lo + 1) len

private lemma noPrimeIn_spec : ∀ len lo q, noPrimeIn lo len = true →
    lo ≤ q → q < lo + len → q.Prime → False
  | 0, _, _, _, h1, h2, _ => by omega
  | len + 1, lo, q, h, h1, h2, hq => by
    simp only [noPrimeIn, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases heq : q = lo
    · subst heq; have := isPrimeB_of_prime hq; simp [this] at h
    · exact noPrimeIn_spec len (lo + 1) q h.2 (by omega) (by omega) hq

private def coversGaps (hi : ℕ) : ℕ → List ℕ → Bool
  | cur, [] => noPrimeIn cur (hi + 1 - cur)
  | cur, p :: rest => cur ≤ p && noPrimeIn cur (p - cur) && coversGaps hi (p + 1) rest

private lemma coversGaps_spec : ∀ (hi cur : ℕ) (ps : List ℕ),
    coversGaps hi cur ps = true → ∀ q, q.Prime → cur ≤ q → q ≤ hi → q ∈ ps
  | hi, cur, [], h, q, hq, hlo, hhi => by
    simp only [coversGaps] at h
    exact (noPrimeIn_spec (hi + 1 - cur) cur q h hlo (by omega) hq).elim
  | hi, cur, p :: rest, h, q, hq, hlo, hhi => by
    simp only [coversGaps, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hlt : q < p
    · exact (noPrimeIn_spec (p - cur) cur q h.1.2 hlo (by omega) hq).elim
    · by_cases heq : q = p
      · exact heq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem p (coversGaps_spec hi (p + 1) rest h.2 q hq (by omega) hhi)

private lemma coversGaps_head_lt : ∀ (hi cur : ℕ) (ps : List ℕ),
    coversGaps hi cur ps = true → ∀ x ∈ ps, cur ≤ x
  | _, _, [], _, _, hx => by simp at hx
  | hi, cur, p :: rest, h, x, hx => by
    simp only [coversGaps, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1.1
    · have := coversGaps_head_lt hi (p + 1) rest h.2 x hx'; omega

private lemma coversGaps_pairwise : ∀ (hi cur : ℕ) (ps : List ℕ),
    coversGaps hi cur ps = true → ps.Pairwise (· < ·)
  | _, _, [], _ => List.Pairwise.nil
  | hi, cur, p :: rest, h => by
    simp only [coversGaps, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.pairwise_cons.mpr ⟨?_, coversGaps_pairwise hi (p + 1) rest h.2⟩
    intro x hx; have := coversGaps_head_lt hi (p + 1) rest h.2 x hx; omega

private def pChunk0 : List ℕ := [
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
  443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691
]
private def pChunk1 : List ℕ := [
  701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
  983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
  1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259,
  1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427
]
private def pChunk2 : List ℕ := [
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
  1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697,
  1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
  1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
  2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153
]
private def pChunk3 : List ℕ := [
  2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
  2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
  2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
  2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
  2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953
]
private def pChunk4 : List ℕ := [
  2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
  3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
  3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463,
  3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613,
  3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769
]
private def pChunk5 : List ℕ := [
  3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
  3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099,
  4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
  4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451,
  4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637
]
private def pChunk6 : List ℕ := [
  4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793,
  4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969,
  4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119,
  5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323,
  5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483
]
private def pChunk7 : List ℕ := [
  5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
  5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
  5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011,
  6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197,
  6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337
]
private def pChunk8 : List ℕ := [
  6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547,
  6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
  6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871,
  6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039,
  7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237
]
private def pChunk9 : List ℕ := [
  7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
  7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591,
  7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759,
  7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951,
  7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167
]
private def pChunk10 : List ℕ := [
  8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329,
  8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539,
  8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707,
  8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863,
  8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049
]
private def pChunk11 : List ℕ := [
  9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239,
  9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419,
  9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601,
  9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769,
  9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931
]
private def pChunk12 : List ℕ := [
  9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
  10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313,
  10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501,
  10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709,
  10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891
]
private def pChunk13 : List ℕ := [
  10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093,
  11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287,
  11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489,
  11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701,
  11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897
]
private def pChunk14 : List ℕ := [
  11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071,
  12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253,
  12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437,
  12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601,
  12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791
]
private def pChunk15 : List ℕ := [
  12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973,
  12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159,
  13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339,
  13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567,
  13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729
]
private def pChunk16 : List ℕ := [
  13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913,
  13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051
]

private lemma cov_pChunk0 : coversGaps 691 101 pChunk0 = true := by
  decide +kernel
private lemma cov_pChunk1 : coversGaps 1427 692 pChunk1 = true := by
  decide +kernel
private lemma cov_pChunk2 : coversGaps 2153 1428 pChunk2 = true := by
  decide +kernel
private lemma cov_pChunk3 : coversGaps 2953 2154 pChunk3 = true := by
  decide +kernel
private lemma cov_pChunk4 : coversGaps 3769 2954 pChunk4 = true := by
  decide +kernel
private lemma cov_pChunk5 : coversGaps 4637 3770 pChunk5 = true := by
  decide +kernel
private lemma cov_pChunk6 : coversGaps 5483 4638 pChunk6 = true := by
  decide +kernel
private lemma cov_pChunk7 : coversGaps 6337 5484 pChunk7 = true := by
  decide +kernel
private lemma cov_pChunk8 : coversGaps 7237 6338 pChunk8 = true := by
  decide +kernel
private lemma cov_pChunk9 : coversGaps 8167 7238 pChunk9 = true := by
  decide +kernel
private lemma cov_pChunk10 : coversGaps 9049 8168 pChunk10 = true := by
  decide +kernel
private lemma cov_pChunk11 : coversGaps 9931 9050 pChunk11 = true := by
  decide +kernel
private lemma cov_pChunk12 : coversGaps 10891 9932 pChunk12 = true := by
  decide +kernel
private lemma cov_pChunk13 : coversGaps 11897 10892 pChunk13 = true := by
  decide +kernel
private lemma cov_pChunk14 : coversGaps 12791 11898 pChunk14 = true := by
  decide +kernel
private lemma cov_pChunk15 : coversGaps 13729 12792 pChunk15 = true := by
  decide +kernel
private lemma cov_pChunk16 : coversGaps 14051 13730 pChunk16 = true := by
  decide +kernel

private def primesAll : List ℕ :=
  pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14 ++ pChunk15 ++ pChunk16

private lemma mem_primesAll {q : ℕ} (hq : q.Prime) (hlo : 101 ≤ q) (hhi : q ≤ 14051) :
    q ∈ primesAll := by
  by_cases h0 : q ≤ 691
  · have hm := coversGaps_spec 691 101 pChunk0 cov_pChunk0 q hq (by omega) h0
    simp [primesAll, hm]
  ·
    by_cases h1 : q ≤ 1427
    · have hm := coversGaps_spec 1427 692 pChunk1 cov_pChunk1 q hq (by omega) h1
      simp [primesAll, hm]
    ·
      by_cases h2 : q ≤ 2153
      · have hm := coversGaps_spec 2153 1428 pChunk2 cov_pChunk2 q hq (by omega) h2
        simp [primesAll, hm]
      ·
        by_cases h3 : q ≤ 2953
        · have hm := coversGaps_spec 2953 2154 pChunk3 cov_pChunk3 q hq (by omega) h3
          simp [primesAll, hm]
        ·
          by_cases h4 : q ≤ 3769
          · have hm := coversGaps_spec 3769 2954 pChunk4 cov_pChunk4 q hq (by omega) h4
            simp [primesAll, hm]
          ·
            by_cases h5 : q ≤ 4637
            · have hm := coversGaps_spec 4637 3770 pChunk5 cov_pChunk5 q hq (by omega) h5
              simp [primesAll, hm]
            ·
              by_cases h6 : q ≤ 5483
              · have hm := coversGaps_spec 5483 4638 pChunk6 cov_pChunk6 q hq (by omega) h6
                simp [primesAll, hm]
              ·
                by_cases h7 : q ≤ 6337
                · have hm := coversGaps_spec 6337 5484 pChunk7 cov_pChunk7 q hq (by omega) h7
                  simp [primesAll, hm]
                ·
                  by_cases h8 : q ≤ 7237
                  · have hm := coversGaps_spec 7237 6338 pChunk8 cov_pChunk8 q hq (by omega) h8
                    simp [primesAll, hm]
                  ·
                    by_cases h9 : q ≤ 8167
                    · have hm := coversGaps_spec 8167 7238 pChunk9 cov_pChunk9 q hq (by omega) h9
                      simp [primesAll, hm]
                    ·
                      by_cases h10 : q ≤ 9049
                      · have hm := coversGaps_spec 9049 8168 pChunk10 cov_pChunk10 q hq (by omega) h10
                        simp [primesAll, hm]
                      ·
                        by_cases h11 : q ≤ 9931
                        · have hm := coversGaps_spec 9931 9050 pChunk11 cov_pChunk11 q hq (by omega) h11
                          simp [primesAll, hm]
                        ·
                          by_cases h12 : q ≤ 10891
                          · have hm := coversGaps_spec 10891 9932 pChunk12 cov_pChunk12 q hq (by omega) h12
                            simp [primesAll, hm]
                          ·
                            by_cases h13 : q ≤ 11897
                            · have hm := coversGaps_spec 11897 10892 pChunk13 cov_pChunk13 q hq (by omega) h13
                              simp [primesAll, hm]
                            ·
                              by_cases h14 : q ≤ 12791
                              · have hm := coversGaps_spec 12791 11898 pChunk14 cov_pChunk14 q hq (by omega) h14
                                simp [primesAll, hm]
                              ·
                                by_cases h15 : q ≤ 13729
                                · have hm := coversGaps_spec 13729 12792 pChunk15 cov_pChunk15 q hq (by omega) h15
                                  simp [primesAll, hm]
                                ·
                                  by_cases h16 : q ≤ 14051
                                  · have hm := coversGaps_spec 14051 13730 pChunk16 cov_pChunk16 q hq (by omega) h16
                                    simp [primesAll, hm]
                                  · omega

private def listLe (hi : ℕ) (ps : List ℕ) : Bool := ps.all (· ≤ hi)
private lemma listLe_spec {hi : ℕ} {ps : List ℕ} (h : listLe hi ps = true) :
    ∀ x ∈ ps, x ≤ hi := by
  intro x hx; rw [listLe, List.all_eq_true] at h; exact of_decide_eq_true (h x hx)

private def listGe (lo : ℕ) (ps : List ℕ) : Bool := ps.all (lo ≤ ·)
private lemma listGe_spec {lo : ℕ} {ps : List ℕ} (h : listGe lo ps = true) :
    ∀ x ∈ ps, lo ≤ x := by
  intro x hx; rw [listGe, List.all_eq_true] at h; exact of_decide_eq_true (h x hx)

private lemma mem_primesAll_le {x : ℕ} (hx : x ∈ primesAll) : x ≤ 14051 := by
  have h : listLe 14051 primesAll = true := by decide +kernel
  exact listLe_spec h x hx

private lemma mem_primesAll_ge {x : ℕ} (hx : x ∈ primesAll) : 2 ≤ x := by
  have h : listGe 2 primesAll = true := by decide +kernel
  exact listGe_spec h x hx

private lemma pairwise_primesAll : primesAll.Pairwise (· < ·) := by
  have hchain : ∀ (a b : List ℕ) (m : ℕ), a.Pairwise (· < ·) → b.Pairwise (· < ·) →
      (∀ x ∈ a, x < m) → (∀ y ∈ b, m ≤ y) → (a ++ b).Pairwise (· < ·) := by
    intro a b m ha hb hxa hyb
    rw [List.pairwise_append]
    exact ⟨ha, hb, fun x hx y hy => lt_of_lt_of_le (hxa x hx) (hyb y hy)⟩
  have hp0 : pChunk0.Pairwise (· < ·) := coversGaps_pairwise 691 101 pChunk0 cov_pChunk0
  have hlo0 : ∀ x ∈ pChunk0, 101 ≤ x := listGe_spec (by decide +kernel : listGe 101 pChunk0 = true)
  have hhi0 : ∀ x ∈ pChunk0, x ≤ 691 := listLe_spec (by decide +kernel : listLe 691 pChunk0 = true)
  have hp1 : pChunk1.Pairwise (· < ·) := coversGaps_pairwise 1427 692 pChunk1 cov_pChunk1
  have hlo1 : ∀ x ∈ pChunk1, 701 ≤ x := listGe_spec (by decide +kernel : listGe 701 pChunk1 = true)
  have hhi1 : ∀ x ∈ pChunk1, x ≤ 1427 := listLe_spec (by decide +kernel : listLe 1427 pChunk1 = true)
  have hp2 : pChunk2.Pairwise (· < ·) := coversGaps_pairwise 2153 1428 pChunk2 cov_pChunk2
  have hlo2 : ∀ x ∈ pChunk2, 1429 ≤ x := listGe_spec (by decide +kernel : listGe 1429 pChunk2 = true)
  have hhi2 : ∀ x ∈ pChunk2, x ≤ 2153 := listLe_spec (by decide +kernel : listLe 2153 pChunk2 = true)
  have hp3 : pChunk3.Pairwise (· < ·) := coversGaps_pairwise 2953 2154 pChunk3 cov_pChunk3
  have hlo3 : ∀ x ∈ pChunk3, 2161 ≤ x := listGe_spec (by decide +kernel : listGe 2161 pChunk3 = true)
  have hhi3 : ∀ x ∈ pChunk3, x ≤ 2953 := listLe_spec (by decide +kernel : listLe 2953 pChunk3 = true)
  have hp4 : pChunk4.Pairwise (· < ·) := coversGaps_pairwise 3769 2954 pChunk4 cov_pChunk4
  have hlo4 : ∀ x ∈ pChunk4, 2957 ≤ x := listGe_spec (by decide +kernel : listGe 2957 pChunk4 = true)
  have hhi4 : ∀ x ∈ pChunk4, x ≤ 3769 := listLe_spec (by decide +kernel : listLe 3769 pChunk4 = true)
  have hp5 : pChunk5.Pairwise (· < ·) := coversGaps_pairwise 4637 3770 pChunk5 cov_pChunk5
  have hlo5 : ∀ x ∈ pChunk5, 3779 ≤ x := listGe_spec (by decide +kernel : listGe 3779 pChunk5 = true)
  have hhi5 : ∀ x ∈ pChunk5, x ≤ 4637 := listLe_spec (by decide +kernel : listLe 4637 pChunk5 = true)
  have hp6 : pChunk6.Pairwise (· < ·) := coversGaps_pairwise 5483 4638 pChunk6 cov_pChunk6
  have hlo6 : ∀ x ∈ pChunk6, 4639 ≤ x := listGe_spec (by decide +kernel : listGe 4639 pChunk6 = true)
  have hhi6 : ∀ x ∈ pChunk6, x ≤ 5483 := listLe_spec (by decide +kernel : listLe 5483 pChunk6 = true)
  have hp7 : pChunk7.Pairwise (· < ·) := coversGaps_pairwise 6337 5484 pChunk7 cov_pChunk7
  have hlo7 : ∀ x ∈ pChunk7, 5501 ≤ x := listGe_spec (by decide +kernel : listGe 5501 pChunk7 = true)
  have hhi7 : ∀ x ∈ pChunk7, x ≤ 6337 := listLe_spec (by decide +kernel : listLe 6337 pChunk7 = true)
  have hp8 : pChunk8.Pairwise (· < ·) := coversGaps_pairwise 7237 6338 pChunk8 cov_pChunk8
  have hlo8 : ∀ x ∈ pChunk8, 6343 ≤ x := listGe_spec (by decide +kernel : listGe 6343 pChunk8 = true)
  have hhi8 : ∀ x ∈ pChunk8, x ≤ 7237 := listLe_spec (by decide +kernel : listLe 7237 pChunk8 = true)
  have hp9 : pChunk9.Pairwise (· < ·) := coversGaps_pairwise 8167 7238 pChunk9 cov_pChunk9
  have hlo9 : ∀ x ∈ pChunk9, 7243 ≤ x := listGe_spec (by decide +kernel : listGe 7243 pChunk9 = true)
  have hhi9 : ∀ x ∈ pChunk9, x ≤ 8167 := listLe_spec (by decide +kernel : listLe 8167 pChunk9 = true)
  have hp10 : pChunk10.Pairwise (· < ·) := coversGaps_pairwise 9049 8168 pChunk10 cov_pChunk10
  have hlo10 : ∀ x ∈ pChunk10, 8171 ≤ x := listGe_spec (by decide +kernel : listGe 8171 pChunk10 = true)
  have hhi10 : ∀ x ∈ pChunk10, x ≤ 9049 := listLe_spec (by decide +kernel : listLe 9049 pChunk10 = true)
  have hp11 : pChunk11.Pairwise (· < ·) := coversGaps_pairwise 9931 9050 pChunk11 cov_pChunk11
  have hlo11 : ∀ x ∈ pChunk11, 9059 ≤ x := listGe_spec (by decide +kernel : listGe 9059 pChunk11 = true)
  have hhi11 : ∀ x ∈ pChunk11, x ≤ 9931 := listLe_spec (by decide +kernel : listLe 9931 pChunk11 = true)
  have hp12 : pChunk12.Pairwise (· < ·) := coversGaps_pairwise 10891 9932 pChunk12 cov_pChunk12
  have hlo12 : ∀ x ∈ pChunk12, 9941 ≤ x := listGe_spec (by decide +kernel : listGe 9941 pChunk12 = true)
  have hhi12 : ∀ x ∈ pChunk12, x ≤ 10891 := listLe_spec (by decide +kernel : listLe 10891 pChunk12 = true)
  have hp13 : pChunk13.Pairwise (· < ·) := coversGaps_pairwise 11897 10892 pChunk13 cov_pChunk13
  have hlo13 : ∀ x ∈ pChunk13, 10903 ≤ x := listGe_spec (by decide +kernel : listGe 10903 pChunk13 = true)
  have hhi13 : ∀ x ∈ pChunk13, x ≤ 11897 := listLe_spec (by decide +kernel : listLe 11897 pChunk13 = true)
  have hp14 : pChunk14.Pairwise (· < ·) := coversGaps_pairwise 12791 11898 pChunk14 cov_pChunk14
  have hlo14 : ∀ x ∈ pChunk14, 11903 ≤ x := listGe_spec (by decide +kernel : listGe 11903 pChunk14 = true)
  have hhi14 : ∀ x ∈ pChunk14, x ≤ 12791 := listLe_spec (by decide +kernel : listLe 12791 pChunk14 = true)
  have hp15 : pChunk15.Pairwise (· < ·) := coversGaps_pairwise 13729 12792 pChunk15 cov_pChunk15
  have hlo15 : ∀ x ∈ pChunk15, 12799 ≤ x := listGe_spec (by decide +kernel : listGe 12799 pChunk15 = true)
  have hhi15 : ∀ x ∈ pChunk15, x ≤ 13729 := listLe_spec (by decide +kernel : listLe 13729 pChunk15 = true)
  have hp16 : pChunk16.Pairwise (· < ·) := coversGaps_pairwise 14051 13730 pChunk16 cov_pChunk16
  have hlo16 : ∀ x ∈ pChunk16, 13751 ≤ x := listGe_spec (by decide +kernel : listGe 13751 pChunk16 = true)
  have hhi16 : ∀ x ∈ pChunk16, x ≤ 14051 := listLe_spec (by decide +kernel : listLe 14051 pChunk16 = true)
  have hs16 : pChunk16.Pairwise (· < ·) := hp16
  have hm16 : ∀ x ∈ pChunk16, 13751 ≤ x := hlo16
  have hs15 : (pChunk15 ++ pChunk16).Pairwise (· < ·) :=
    hchain pChunk15 pChunk16 13751 hp15 hs16 (fun x hx => by have := hhi15 x hx; omega) hm16
  have hm15 : ∀ x ∈ (pChunk15 ++ pChunk16), 12799 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo15 x h
    · have := hm16 x h; omega
  have hs14 : (pChunk14 ++ (pChunk15 ++ pChunk16)).Pairwise (· < ·) :=
    hchain pChunk14 (pChunk15 ++ pChunk16) 12799 hp14 hs15 (fun x hx => by have := hhi14 x hx; omega) hm15
  have hm14 : ∀ x ∈ (pChunk14 ++ (pChunk15 ++ pChunk16)), 11903 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo14 x h
    · have := hm15 x h; omega
  have hs13 : (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))).Pairwise (· < ·) :=
    hchain pChunk13 (pChunk14 ++ (pChunk15 ++ pChunk16)) 11903 hp13 hs14 (fun x hx => by have := hhi13 x hx; omega) hm14
  have hm13 : ∀ x ∈ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))), 10903 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo13 x h
    · have := hm14 x h; omega
  have hs12 : (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))).Pairwise (· < ·) :=
    hchain pChunk12 (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))) 10903 hp12 hs13 (fun x hx => by have := hhi12 x hx; omega) hm13
  have hm12 : ∀ x ∈ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))), 9941 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo12 x h
    · have := hm13 x h; omega
  have hs11 : (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))).Pairwise (· < ·) :=
    hchain pChunk11 (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))) 9941 hp11 hs12 (fun x hx => by have := hhi11 x hx; omega) hm12
  have hm11 : ∀ x ∈ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))), 9059 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo11 x h
    · have := hm12 x h; omega
  have hs10 : (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))).Pairwise (· < ·) :=
    hchain pChunk10 (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))) 9059 hp10 hs11 (fun x hx => by have := hhi10 x hx; omega) hm11
  have hm10 : ∀ x ∈ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))), 8171 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo10 x h
    · have := hm11 x h; omega
  have hs9 : (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))).Pairwise (· < ·) :=
    hchain pChunk9 (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))) 8171 hp9 hs10 (fun x hx => by have := hhi9 x hx; omega) hm10
  have hm9 : ∀ x ∈ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))), 7243 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo9 x h
    · have := hm10 x h; omega
  have hs8 : (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))).Pairwise (· < ·) :=
    hchain pChunk8 (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))) 7243 hp8 hs9 (fun x hx => by have := hhi8 x hx; omega) hm9
  have hm8 : ∀ x ∈ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))), 6343 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo8 x h
    · have := hm9 x h; omega
  have hs7 : (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))).Pairwise (· < ·) :=
    hchain pChunk7 (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))) 6343 hp7 hs8 (fun x hx => by have := hhi7 x hx; omega) hm8
  have hm7 : ∀ x ∈ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))), 5501 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo7 x h
    · have := hm8 x h; omega
  have hs6 : (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))).Pairwise (· < ·) :=
    hchain pChunk6 (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))) 5501 hp6 hs7 (fun x hx => by have := hhi6 x hx; omega) hm7
  have hm6 : ∀ x ∈ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))), 4639 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo6 x h
    · have := hm7 x h; omega
  have hs5 : (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))).Pairwise (· < ·) :=
    hchain pChunk5 (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))) 4639 hp5 hs6 (fun x hx => by have := hhi5 x hx; omega) hm6
  have hm5 : ∀ x ∈ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))), 3779 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo5 x h
    · have := hm6 x h; omega
  have hs4 : (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))).Pairwise (· < ·) :=
    hchain pChunk4 (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))) 3779 hp4 hs5 (fun x hx => by have := hhi4 x hx; omega) hm5
  have hm4 : ∀ x ∈ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))), 2957 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo4 x h
    · have := hm5 x h; omega
  have hs3 : (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))))).Pairwise (· < ·) :=
    hchain pChunk3 (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))) 2957 hp3 hs4 (fun x hx => by have := hhi3 x hx; omega) hm4
  have hm3 : ∀ x ∈ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))))), 2161 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo3 x h
    · have := hm4 x h; omega
  have hs2 : (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))))).Pairwise (· < ·) :=
    hchain pChunk2 (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))))) 2161 hp2 hs3 (fun x hx => by have := hhi2 x hx; omega) hm3
  have hm2 : ∀ x ∈ (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))))), 1429 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo2 x h
    · have := hm3 x h; omega
  have hs1 : (pChunk1 ++ (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))))))).Pairwise (· < ·) :=
    hchain pChunk1 (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))))) 1429 hp1 hs2 (fun x hx => by have := hhi1 x hx; omega) hm2
  have hm1 : ∀ x ∈ (pChunk1 ++ (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))))))), 701 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo1 x h
    · have := hm2 x h; omega
  have hs0 : (pChunk0 ++ (pChunk1 ++ (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))))))).Pairwise (· < ·) :=
    hchain pChunk0 (pChunk1 ++ (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16))))))))))))))) 701 hp0 hs1 (fun x hx => by have := hhi0 x hx; omega) hm1
  have hm0 : ∀ x ∈ (pChunk0 ++ (pChunk1 ++ (pChunk2 ++ (pChunk3 ++ (pChunk4 ++ (pChunk5 ++ (pChunk6 ++ (pChunk7 ++ (pChunk8 ++ (pChunk9 ++ (pChunk10 ++ (pChunk11 ++ (pChunk12 ++ (pChunk13 ++ (pChunk14 ++ (pChunk15 ++ pChunk16)))))))))))))))), 101 ≤ x := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hlo0 x h
    · have := hm1 x h; omega
  simpa [primesAll, List.append_assoc] using hs0

private def pGood : List ℕ := [
  103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 277, 283, 307, 313, 331, 337, 367, 397, 421, 433,
  457, 463, 487, 523, 541, 547, 571, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787,
  811, 823, 853, 877, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1093, 1117, 1123, 1153, 1171, 1201, 1213,
  1231, 1237, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1621, 1627, 1657, 1663, 1693,
  1723, 1741, 1747, 1753, 1777, 1783, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131,
  2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551,
  2557, 2593, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971,
  3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3343, 3361, 3373, 3391, 3457, 3463,
  3511, 3517, 3541, 3547, 3571, 3583, 3607, 3613, 3631, 3643, 3673, 3691, 3697, 3727, 3733, 3793, 3823, 3847, 3853, 3877,
  3907, 3931, 3967, 4003, 4021, 4027, 4051, 4057, 4093, 4111, 4153, 4177, 4201, 4231, 4243, 4261, 4273, 4297, 4327, 4357,
  4363, 4423, 4441, 4447, 4483, 4507, 4513, 4561, 4567, 4591, 4597, 4603, 4621, 4651, 4663, 4723, 4783, 4801, 4813, 4831,
  4903, 4933, 4951, 4957, 4987, 4993, 5011, 5023, 5077, 5101, 5107, 5113, 5197, 5227, 5233, 5281, 5323, 5347, 5407, 5413,
  5431, 5437, 5443, 5503, 5521, 5527, 5557, 5563, 5581, 5623, 5641, 5647, 5653, 5683, 5701, 5737, 5743, 5791, 5821, 5827,
  5851, 5857, 5923, 5953, 6007, 6037, 6043, 6067, 6073, 6091, 6121, 6133, 6151, 6163, 6211, 6217, 6247, 6271, 6277, 6301,
  6337, 6343, 6361, 6367, 6373, 6397, 6421, 6427, 6451, 6481, 6547, 6553, 6571, 6577, 6607, 6637, 6661, 6673, 6691, 6703,
  6733, 6763, 6781, 6793, 6823, 6841, 6871, 6883, 6907, 6961, 6967, 6991, 6997, 7027, 7057, 7177, 7213, 7237, 7243, 7297,
  7321, 7333, 7351, 7393, 7417, 7477, 7507, 7537, 7561, 7573, 7591, 7603, 7621, 7681, 7687, 7723, 7741, 7753, 7867, 7873,
  7927, 7933, 7951, 7963, 7993, 8011, 8017, 8053, 8101, 8161, 8167, 8191, 8221, 8233, 8263, 8287, 8293, 8311, 8317, 8353,
  8377, 8443, 8461, 8467, 8521, 8527, 8563, 8581, 8623, 8641, 8647, 8677, 8707, 8713, 8731, 8761, 8803, 8821, 8863, 8887,
  8893, 8923, 8971, 9001, 9007, 9013, 9067, 9091, 9103, 9127, 9133, 9151, 9157, 9181, 9187, 9241, 9277, 9283, 9337, 9343,
  9391, 9397, 9403, 9421, 9433, 9463, 9511, 9547, 9601, 9613, 9631, 9643, 9661, 9697, 9721, 9733, 9781, 9787, 9811, 9817,
  9871, 9883, 9901, 9907, 9931, 9967, 9973, 10093, 10111, 10141, 10177, 10243, 10273, 10303, 10321, 10333, 10357, 10453, 10477, 10501,
  10513, 10531, 10567, 10597, 10627, 10651, 10657, 10663, 10687, 10711, 10723, 10753, 10771, 10831, 10837, 10861, 10867, 10891, 10903, 10957,
  10987, 10993, 11047, 11071, 11113, 11131, 11161, 11173, 11197, 11251, 11257, 11311, 11317, 11353, 11383, 11437, 11443, 11467, 11497, 11503,
  11527, 11551, 11587, 11617, 11677, 11701, 11731, 11743, 11821, 11827, 11833, 11863, 11887, 11923, 11941, 11953, 11971, 12007, 12037, 12043,
  12073, 12097, 12157, 12163, 12211, 12241, 12253, 12277, 12301, 12343, 12373, 12391, 12421, 12433, 12451, 12457, 12487, 12517, 12541, 12547,
  12553, 12577, 12583, 12601, 12637, 12697, 12703, 12721, 12757, 12763, 12781, 12823, 12841, 12853, 12907, 12967, 12973, 13003, 13033, 13063,
  13093, 13147, 13171, 13177, 13183, 13267, 13291, 13297, 13381, 13411, 13417, 13441, 13477, 13513, 13537, 13567, 13591, 13597, 13627, 13681,
  13687, 13693, 13711, 13723, 13807, 13831, 13873, 13903, 13921, 13933, 13963, 14011
]

private lemma pGood_eq : primesAll.filter (fun p => okBad (p + 1)) = pGood := by
  decide +kernel

private lemma mem_pGood {q : ℕ} (hq : q.Prime) (hlo : 101 ≤ q) (hhi : q ≤ 14051)
    (hok : okBad (q + 1) = true) : q ∈ pGood := by
  rw [← pGood_eq, List.mem_filter]
  exact ⟨mem_primesAll hq hlo hhi, hok⟩

private lemma pairwise_pGood : pGood.Pairwise (· < ·) := by
  rw [← pGood_eq]
  exact pairwise_primesAll.filter _

private lemma mem_pGood_le {x : ℕ} (hx : x ∈ pGood) : x ≤ 14051 := by
  rw [← pGood_eq, List.mem_filter] at hx
  exact mem_primesAll_le hx.1

/- ## Fast finite checker for `sig n = 2n + 2` or `2n + 22` -/

private def BOUND21 : ℕ := 1000000000000000000000

private def checkA4Pow (n3 s3 p4 pe4 sp4 : ℕ) : ℕ → Bool
  | 0 => BOUND21 ≤ n3 * pe4
  | fuel + 1 =>
    if BOUND21 ≤ n3 * pe4 then true
    else s3 * sp4 != 2 * n3 * pe4 + 2 && s3 * sp4 != 2 * n3 * pe4 + 22 &&
         checkA4Pow n3 s3 p4 (pe4 * p4) (sp4 * p4 + 1) fuel

private def checkA4Ge3 (n3 s3 p4 : ℕ) : ℕ → Bool
  | 0 => BOUND21 ≤ n3 * p4 * p4 * p4
  | fuel + 1 =>
    if BOUND21 ≤ n3 * p4 * p4 * p4 then true
    else checkA4Pow n3 s3 p4 (p4 * p4 * p4) (1 + p4 + p4 * p4 + p4 * p4 * p4) 6 &&
         checkA4Ge3 n3 s3 (p4 + 2) fuel

private def checkOne1 (n3 s3 rem p3 : ℕ) : Bool :=
  let ok1 (d : ℕ) :=
    let sd := s3 - d
    !(sd % rem == 0 && p3 < sd / rem && n3 * (sd / rem) < BOUND21)
  if BOUND21 ≤ n3 * (p3 + 2) * (p3 + 2) then
    ok1 2 && ok1 22
  else
    let ok2 (d : ℕ) :=
      let rt := Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))
      let p4 := (s3 + rt) / (2 * rem)
      !(p3 < p4 && n3 * p4 * p4 < BOUND21 && s3 * (1 + p4 + p4 * p4) == 2 * n3 * p4 * p4 + d)
    ok1 2 && ok1 22 && ok2 2 && ok2 22 && checkA4Ge3 n3 s3 (p3 + 2) 80

private def checkP3_a1 (n2 s2 D p2 : ℕ) : List ℕ → Bool
  | [] => BOUND21 ≤ n2 * 14053 * 14055 || D * 14053 ≥ 2 * s2
  | p3 :: rest =>
    if p3 ≤ p2 then checkP3_a1 n2 s2 D p2 rest
    else if BOUND21 ≤ n2 * p3 * (p3 + 2) || D * p3 ≥ 2 * s2 then true
    else
      let Dp := D * p3
      if Dp ≤ s2 then checkP3_a1 n2 s2 D p2 rest
      else
        checkOne1 (n2 * p3) (s2 * (p3 + 1)) (Dp - s2) p3 &&
        checkP3_a1 n2 s2 D p2 rest

private def checkA3_ge (n2 s2 p3 pe3 sp3 : ℕ) : ℕ → Bool
  | 0 => BOUND21 ≤ n2 * pe3 * (p3 + 2)
  | fuel + 1 =>
    let n3 := n2 * pe3
    if BOUND21 ≤ n3 * (p3 + 2) then true
    else
      let s3 := s2 * sp3
      let twoN3 := 2 * n3
      if twoN3 ≤ s3 then true
      else if !okBad sp3 || s3 * (p3 + 2) ≤ twoN3 * (p3 + 1) then
        checkA3_ge n2 s2 p3 (pe3 * p3) (sp3 * p3 + 1) fuel
      else
        checkOne1 n3 s3 (twoN3 - s3) p3 &&
        checkA3_ge n2 s2 p3 (pe3 * p3) (sp3 * p3 + 1) fuel

private def checkP3_ge2 (n2 s2 : ℕ) : List ℕ → Bool
  | [] => BOUND21 ≤ n2 * 14053 * 14053 * 14055 || s2 * 14053 * 14055 ≤ 2 * n2 * 14052 * 14054
  | p3 :: rest =>
    if BOUND21 ≤ n2 * p3 * p3 * (p3 + 2) || s2 * p3 * (p3 + 2) ≤ 2 * n2 * (p3 - 1) * (p3 + 1) then true
    else checkA3_ge n2 s2 p3 (p3 * p3) (1 + p3 + p3 * p3) 8 &&
         checkP3_ge2 n2 s2 rest

private def checkA2 (n1 s1 p2 pe2 sp2 : ℕ) (ps2 : List ℕ) : ℕ → Bool
  | 0 => BOUND21 ≤ n1 * pe2 * (p2 + 2) * (p2 + 4)
  | fuel + 1 =>
    let n2 := n1 * pe2
    if BOUND21 ≤ n2 * (p2 + 2) * (p2 + 4) then true
    else
      let s2 := s1 * sp2
      let twoN2 := 2 * n2
      if twoN2 ≤ s2 then true
      else if !okBad sp2 || s2 * (p2 + 2) * (p2 + 4) ≤ twoN2 * (p2 + 1) * (p2 + 3) then
        checkA2 n1 s1 p2 (pe2 * p2) (sp2 * p2 + 1) ps2 fuel
      else
        checkP3_a1 n2 s2 (twoN2 - s2) p2 pGood &&
        (if n2 * (p2 + 2) * (p2 + 2) * (p2 + 4) < BOUND21 then checkP3_ge2 n2 s2 ps2 else true) &&
        checkA2 n1 s1 p2 (pe2 * p2) (sp2 * p2 + 1) ps2 fuel

private def checkP2 (n1 s1 : ℕ) : List ℕ → Bool
  | [] => BOUND21 ≤ n1 * 14053 * 14055 * 14057 || s1 * 14053 * 14055 * 14057 ≤ 2 * n1 * 14052 * 14054 * 14056
  | p2 :: ps2 =>
    if BOUND21 ≤ n1 * p2 * (p2 + 2) * (p2 + 4) ||
       s1 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * n1 * (p2 - 1) * (p2 + 1) * (p2 + 3) then true
    else checkA2 n1 s1 p2 p2 (1 + p2) ps2 8 && checkP2 n1 s1 ps2

private def checkA1 (n0 s0 p1 pe1 sp1 : ℕ) (ps1 : List ℕ) : ℕ → Bool
  | 0 => BOUND21 ≤ n0 * pe1 * (p1 + 2) * (p1 + 4) * (p1 + 6)
  | fuel + 1 =>
    let n1 := n0 * pe1
    if BOUND21 ≤ n1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else
      let s1 := s0 * sp1
      if 2 * n1 ≤ s1 then true
      else if !okBad sp1 || s1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * n1 * (p1 + 1) * (p1 + 3) * (p1 + 5) then
        checkA1 n0 s0 p1 (pe1 * p1) (sp1 * p1 + 1) ps1 fuel
      else
        checkP2 n1 s1 ps1 &&
        checkA1 n0 s0 p1 (pe1 * p1) (sp1 * p1 + 1) ps1 fuel

private def checkP1 (n0 s0 : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: ps1 =>
    if BOUND21 ≤ n0 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ||
       s0 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * n0 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
    else checkA1 n0 s0 p1 p1 (1 + p1) ps1 8 && checkP1 n0 s0 ps1

private lemma checkP1_e2 : checkP1 1755675 3464188 primesAll = true := by
  decide +kernel

private lemma checkP1_e4 : checkP1 43891875 87275188 primesAll = true := by
  decide +kernel

private lemma checkP1_e6 : checkP1 1097296875 2182550188 primesAll = true := by
  decide +kernel

private lemma checkP1_e8 : checkP1 27432421875 54564425188 primesAll = true := by
  decide +kernel

private lemma checkP1_e10 : checkP1 685810546875 1364111300188 primesAll = true := by
  decide +kernel

/- ## Soundness lemmas -/

private lemma sig_pp_ge_one (p a : ℕ) (hp : p.Prime) : 1 ≤ sig (p ^ a) := by
  rw [sig_prime_pow p a hp]
  have := Finset.single_le_sum (f := fun j => p ^ j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.zero_lt_succ a))
  simpa using this

private lemma sig_pp_one {p : ℕ} (hp : p.Prime) : sig (p ^ 1) = 1 + p := by
  rw [sig_prime_pow p 1 hp]; simp [Finset.sum_range_succ]

private lemma sig_pp_two {p : ℕ} (hp : p.Prime) : sig (p ^ 2) = 1 + p + p * p := by
  rw [sig_prime_pow p 2 hp]; simp [Finset.sum_range_succ]; ring

private lemma sig_pp_succ {p k : ℕ} (hp : p.Prime) :
    sig (p ^ (k + 1)) = sig (p ^ k) * p + 1 := by
  rw [sig_prime_pow p (k + 1) hp, sig_prime_pow p k hp, Finset.sum_range_succ', pow_zero,
    Finset.sum_mul]
  simp only [pow_succ]

private lemma sig_pp_ratio_mono {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b) :
    sig (p ^ a) * p ^ b ≤ sig (p ^ b) * p ^ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih =>
    have hs := sig_pp_succ (k := k) hp
    calc sig (p ^ a) * p ^ (k + 1)
        = sig (p ^ a) * p ^ k * p := by rw [pow_succ]; ring
      _ ≤ sig (p ^ k) * p ^ a * p := Nat.mul_le_mul_right p ih
      _ = sig (p ^ k) * p * p ^ a := by ring
      _ ≤ (sig (p ^ k) * p + 1) * p ^ a := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = sig (p ^ (k + 1)) * p ^ a := by rw [hs]

private lemma sig_pp_mul_le {p a q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hqp : q ≤ p) :
    sig (p ^ a) * (q - 1) ≤ p ^ a * q := by
  rw [sig_prime_pow p a hp]
  have hgeom := nat_geom_sum_mul p a hp.pos
  have hmul : (∑ j ∈ Finset.range (a + 1), p ^ j) * (p - 1) + 1 = p ^ (a + 1) := by
    rw [Finset.sum_range_succ, add_mul, add_right_comm, hgeom]
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    calc p ^ a + p ^ a * (p - 1) = p ^ a * (1 + (p - 1)) := by ring
      _ = p ^ a * p := by congr 1; omega
      _ = p ^ (a + 1) := (pow_succ p a).symm
  have h1 : (∑ j ∈ Finset.range (a + 1), p ^ j) * (p - 1) ≤ p ^ a * p := by
    rw [← pow_succ]; omega
  have h2 : p * (q - 1) ≤ q * (p - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ p by have := hp.two_le; omega]; nlinarith
  have h3 : (∑ j ∈ Finset.range (a + 1), p ^ j) * (q - 1) * (p - 1) ≤ p ^ a * q * (p - 1) := by
    calc _ = (∑ j ∈ Finset.range (a + 1), p ^ j) * (p - 1) * (q - 1) := by ring
      _ ≤ p ^ a * p * (q - 1) := Nat.mul_le_mul_right _ h1
      _ = p ^ a * (p * (q - 1)) := by ring
      _ ≤ p ^ a * (q * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = p ^ a * q * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by have := hp.two_le; omega)

private lemma checkA4Pow_spec : ∀ fuel {n3 s3 p4 k},
    checkA4Pow n3 s3 p4 (p4 ^ k) (sig (p4 ^ k)) fuel = true →
    p4.Prime → 1 ≤ k →
    ∀ a, k ≤ a → n3 * p4 ^ a < BOUND21 →
    s3 * sig (p4 ^ a) = 2 * n3 * p4 ^ a + 2 ∨ s3 * sig (p4 ^ a) = 2 * n3 * p4 ^ a + 22 → False
  | 0, n3, s3, p4, k, h, hp, _, a, hka, hb, _ => by
    simp only [checkA4Pow, decide_eq_true_eq] at h
    have : n3 * p4 ^ k ≤ n3 * p4 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hka)
    omega
  | fuel + 1, n3, s3, p4, k, h, hp, hk, a, hka, hb, hsig => by
    simp only [checkA4Pow] at h
    split_ifs at h with hge
    · have : n3 * p4 ^ k ≤ n3 * p4 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hka)
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne] at h
      by_cases heq : a = k
      · subst heq; rcases hsig with h2 | h22
        · exact h.1.1 h2
        · exact h.1.2 h22
      · have hrec := h.2
        rw [← pow_succ, ← sig_pp_succ hp] at hrec
        exact checkA4Pow_spec fuel hrec hp (by omega) a (by omega) hb hsig

private lemma checkA4Ge3_spec : ∀ fuel {n3 s3 p4_0},
    checkA4Ge3 n3 s3 p4_0 fuel = true → Odd p4_0 →
    ∀ p4 a4, p4.Prime → Odd p4 → p4_0 ≤ p4 → 3 ≤ a4 →
    n3 * p4 ^ a4 < BOUND21 →
    s3 * sig (p4 ^ a4) = 2 * n3 * p4 ^ a4 + 2 ∨ s3 * sig (p4 ^ a4) = 2 * n3 * p4 ^ a4 + 22 → False
  | 0, n3, s3, p4_0, h, _, p4, a4, hp, _, hlo, ha, hb, _ => by
    simp only [checkA4Ge3, decide_eq_true_eq] at h
    have hpow : p4_0 * p4_0 * p4_0 ≤ p4 ^ a4 := by
      calc _ = p4_0 ^ 3 := by ring
        _ ≤ p4 ^ 3 := Nat.pow_le_pow_left hlo 3
        _ ≤ p4 ^ a4 := Nat.pow_le_pow_right hp.pos ha
    have : n3 * p4_0 * p4_0 * p4_0 ≤ n3 * p4 ^ a4 := by
      calc _ = n3 * (p4_0 * p4_0 * p4_0) := by ring
        _ ≤ n3 * p4 ^ a4 := Nat.mul_le_mul_left _ hpow
    omega
  | fuel + 1, n3, s3, p4_0, h, h0o, p4, a4, hp, hodd, hlo, ha, hb, hsig => by
    simp only [checkA4Ge3] at h
    split_ifs at h with hge
    · have hpow : p4_0 * p4_0 * p4_0 ≤ p4 ^ a4 := by
        calc _ = p4_0 ^ 3 := by ring
          _ ≤ p4 ^ 3 := Nat.pow_le_pow_left hlo 3
          _ ≤ p4 ^ a4 := Nat.pow_le_pow_right hp.pos ha
      have : n3 * p4_0 * p4_0 * p4_0 ≤ n3 * p4 ^ a4 := by
        calc _ = n3 * (p4_0 * p4_0 * p4_0) := by ring
          _ ≤ n3 * p4 ^ a4 := Nat.mul_le_mul_left _ hpow
      omega
    · simp only [Bool.and_eq_true] at h
      by_cases heq : p4 = p4_0
      · subst heq
        have hs3 : 1 + p4 + p4 * p4 + p4 * p4 * p4 = sig (p4 ^ 3) := by
          rw [sig_prime_pow p4 3 hp]; simp [Finset.sum_range_succ]; ring
        have hp3 : p4 * p4 * p4 = p4 ^ 3 := by ring
        have h1 := h.1; rw [hs3, hp3] at h1
        exact checkA4Pow_spec 6 h1 hp (by omega) a4 ha hb hsig
      · have hle : p4_0 + 2 ≤ p4 := by rcases h0o with ⟨u, hu⟩; rcases hodd with ⟨v, hv⟩; omega
        have h0o' : Odd (p4_0 + 2) := by rcases h0o with ⟨u, hu⟩; exact ⟨u + 1, by omega⟩
        exact checkA4Ge3_spec fuel h.2 h0o' p4 a4 hp hodd hle ha hb hsig

private lemma checkOne1_spec {n3 s3 p3 p4 a4}
    (hchk : checkOne1 n3 s3 (2 * n3 - s3) p3 = true)
    (hs_lt : s3 < 2 * n3) (h22 : 22 < s3)
    (hp3_odd : Odd p3) (hp4 : p4.Prime) (hp4_odd : Odd p4)
    (h34 : p3 < p4) (ha4 : 0 < a4) (hb : n3 * p4 ^ a4 < BOUND21)
    (hd : s3 * sig (p4 ^ a4) = 2 * n3 * p4 ^ a4 + 2 ∨ s3 * sig (p4 ^ a4) = 2 * n3 * p4 ^ a4 + 22) :
    False := by
  have hstep : p3 + 2 ≤ p4 := by rcases hp3_odd with ⟨u, hu⟩; rcases hp4_odd with ⟨v, hv⟩; omega
  set rem := 2 * n3 - s3
  have hrem_pos : 0 < rem := by omega
  have hok1_both :
      (!((s3 - 2) % rem == 0 && p3 < (s3 - 2) / rem && n3 * ((s3 - 2) / rem) < BOUND21)) = true ∧
      (!((s3 - 22) % rem == 0 && p3 < (s3 - 22) / rem && n3 * ((s3 - 22) / rem) < BOUND21)) = true := by
    unfold checkOne1 at hchk
    split_ifs at hchk
    · exact Bool.and_eq_true _ _ |>.mp hchk
    · simp only [Bool.and_eq_true] at hchk
      exact ⟨hchk.1.1.1.1, hchk.1.1.1.2⟩
  rcases (show a4 = 1 ∨ a4 = 2 ∨ 3 ≤ a4 by omega) with rfl | rfl | ha3
  · rw [sig_pp_one hp4, pow_one] at hd
    have kill1 : ∀ d, (d = 2 ∨ d = 22) → s3 * (1 + p4) = 2 * n3 * p4 + d →
        (!((s3 - d) % rem == 0 && p3 < (s3 - d) / rem && n3 * ((s3 - d) / rem) < BOUND21)) = true →
        False := by
      intro d hd_eq heq hok
      have hds : d < s3 := by rcases hd_eq with rfl | rfl <;> omega
      have heq_mul : s3 - d = rem * p4 := by
        have h2n : 2 * n3 = s3 + rem := by omega
        have : 2 * n3 * p4 = s3 * p4 + rem * p4 := by nlinarith
        have : s3 * (1 + p4) = s3 + s3 * p4 := by ring
        omega
      have hmod : (s3 - d) % rem = 0 := by rw [heq_mul, Nat.mul_mod_right]
      have hdiv : (s3 - d) / rem = p4 := by rw [heq_mul, Nat.mul_div_right p4 hrem_pos]
      have hb1 : n3 * p4 < BOUND21 := by simpa using hb
      simp [hmod, hdiv, h34, hb1] at hok
    rcases hd with h2 | h22
    · exact kill1 2 (Or.inl rfl) h2 hok1_both.1
    · exact kill1 22 (Or.inr rfl) h22 hok1_both.2
  · unfold checkOne1 at hchk
    split_ifs at hchk with hbnd2
    · have hpow : (p3 + 2) * (p3 + 2) ≤ p4 ^ 2 := by
        calc _ = (p3 + 2) ^ 2 := by ring
          _ ≤ p4 ^ 2 := Nat.pow_le_pow_left hstep 2
      have : n3 * (p3 + 2) * (p3 + 2) ≤ n3 * p4 ^ 2 := by
        calc _ = n3 * ((p3 + 2) * (p3 + 2)) := by ring
          _ ≤ n3 * p4 ^ 2 := Nat.mul_le_mul_left _ hpow
      omega
    · simp only [Bool.and_eq_true] at hchk
      rw [sig_pp_two hp4] at hd; rw [sq p4] at hb hd
      have kill2 : ∀ d, (d = 2 ∨ d = 22) → s3 * (1 + p4 + p4 * p4) = 2 * n3 * (p4 * p4) + d →
          (!(p3 < (s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem) &&
             n3 * ((s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem)) *
               ((s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem)) < BOUND21 &&
             s3 * (1 + (s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem) +
               ((s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem)) *
               ((s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem))) ==
             2 * n3 * ((s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem)) *
               ((s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem)) + d)) = true →
          False := by
        intro d hd_eq heq hok
        have hds : d < s3 := by rcases hd_eq with rfl | rfl <;> omega
        have hquad : rem * (p4 * p4) + d = s3 * p4 + s3 := by
          have : 2 * n3 = s3 + rem := by omega
          nlinarith
        have hbig : s3 < 2 * rem * p4 := by
          have : s3 * p4 < rem * (p4 * p4) := by omega
          nlinarith [hp4.pos]
        have hdisc : (2 * rem * p4 - s3) * (2 * rem * p4 - s3) = s3 * s3 + 4 * rem * (s3 - d) := by
          zify [show s3 ≤ 2 * rem * p4 by omega, show d ≤ s3 by omega] at hquad ⊢
          nlinarith
        have hrt : Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d)) = 2 * rem * p4 - s3 := by
          rw [← hdisc]; exact Nat.sqrt_eq (2 * rem * p4 - s3)
        have hp4_eq : (s3 + Nat.sqrt (s3 * s3 + 4 * rem * (s3 - d))) / (2 * rem) = p4 := by
          rw [hrt, show s3 + (2 * rem * p4 - s3) = 2 * rem * p4 by omega]
          exact Nat.mul_div_right p4 (by omega)
        rw [hp4_eq] at hok
        simp [h34, show n3 * p4 * p4 < BOUND21 by nlinarith,
              show s3 * (1 + p4 + p4 * p4) = 2 * n3 * p4 * p4 + d by nlinarith] at hok
      rcases hd with h2 | h22
      · exact kill2 2 (Or.inl rfl) h2 hchk.1.1.2
      · exact kill2 22 (Or.inr rfl) h22 hchk.1.2
  · unfold checkOne1 at hchk
    split_ifs at hchk with hbnd2
    · have hpow : (p3 + 2) * (p3 + 2) ≤ p4 ^ a4 := by
        calc _ = (p3 + 2) ^ 2 := by ring
          _ ≤ p4 ^ 2 := Nat.pow_le_pow_left hstep 2
          _ ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4.pos (by omega)
      have : n3 * (p3 + 2) * (p3 + 2) ≤ n3 * p4 ^ a4 := by
        calc _ = n3 * ((p3 + 2) * (p3 + 2)) := by ring
          _ ≤ n3 * p4 ^ a4 := Nat.mul_le_mul_left _ hpow
      omega
    · simp only [Bool.and_eq_true] at hchk
      have hp32o : Odd (p3 + 2) := by rcases hp3_odd with ⟨u, hu⟩; exact ⟨u + 1, by omega⟩
      exact checkA4Ge3_spec 80 hchk.2 hp32o p4 a4 hp4 hp4_odd hstep ha3 hb hd

private lemma checkP3_a1_spec {n2 s2 p2 p3 p4 a4} :
    ∀ (ps : List ℕ),
    checkP3_a1 n2 s2 (2 * n2 - s2) p2 ps = true →
    ps.Pairwise (· < ·) → (∀ x ∈ ps, x ≤ 14051) →
    (p3 ∈ ps ∨ 14053 ≤ p3) →
    s2 < 2 * n2 → 22 < s2 →
    p2 < p3 → p3.Prime → Odd p3 → p4.Prime → Odd p4 → p3 < p4 → 0 < a4 →
    n2 * p3 * p4 ^ a4 < BOUND21 →
    s2 * sig (p3 ^ 1) * sig (p4 ^ a4) = 2 * (n2 * p3 * p4 ^ a4) + 2 ∨
    s2 * sig (p3 ^ 1) * sig (p4 ^ a4) = 2 * (n2 * p3 * p4 ^ a4) + 22 →
    s2 * sig (p3 ^ 1) < 2 * (n2 * p3) → False
  | [], h, _, _, hor, hdef2, _, _, hp3, hp3o, hp4, hp4o, h34, ha4, hb, hsig, _ => by
    simp only [checkP3_a1, Bool.or_eq_true, decide_eq_true_eq] at h
    have hge3 : 14053 ≤ p3 := by rcases hor with hm | hg; exact absurd hm (by simp); exact hg
    have hge4 : 14055 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
    rcases h with hbnd | hrat
    · have : n2 * 14053 * 14055 ≤ n2 * p3 * p4 ^ a4 := by
        calc _ = n2 * (14053 * 14055) := by ring
          _ ≤ n2 * (p3 * p4 ^ a4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hge3 (le_trans hge4 hpa4))
          _ = _ := by ring
      omega
    · have hD : 2 * n2 = s2 + (2 * n2 - s2) := by omega
      have hs2_le : s2 * (p3 + 2) ≤ 2 * n2 * p3 := by
        have h1 : 2 * s2 ≤ (2 * n2 - s2) * p3 := by nlinarith
        nlinarith
      have h4 := sig_pp_mul_le hp4 (a := a4) (by omega) hge4
      have hmul : s2 * sig (p3 ^ 1) * sig (p4 ^ a4) * 14054 ≤ 2 * (n2 * p3 * p4 ^ a4) * 14054 := by
        rw [sig_pp_one hp3]
        have h4' : sig (p4 ^ a4) * (p3 + 1) ≤ p4 ^ a4 * (p3 + 2) :=
          sig_pp_mul_le hp4 (a := a4) (q := p3 + 2) (by have := hp3.two_le; omega) (by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega)
        have hstep : s2 * (1 + p3) * sig (p4 ^ a4) * (p3 + 1) ≤ 2 * (n2 * p3 * p4 ^ a4) * (p3 + 1) := by
          calc _ = s2 * (1 + p3) * (sig (p4 ^ a4) * (p3 + 1)) := by ring
            _ ≤ s2 * (1 + p3) * (p4 ^ a4 * (p3 + 2)) := Nat.mul_le_mul_left _ h4'
            _ = (s2 * (p3 + 2)) * (p4 ^ a4 * (p3 + 1)) := by ring
            _ ≤ (2 * n2 * p3) * (p4 ^ a4 * (p3 + 1)) := Nat.mul_le_mul_right _ hs2_le
            _ = _ := by ring
        have := Nat.le_of_mul_le_mul_right hstep (by omega)
        exact Nat.mul_le_mul_right _ this
      have := Nat.le_of_mul_le_mul_right hmul (by norm_num)
      omega
  | q3 :: rest, h, hpw, hle, hor, hdef2, hs2_22, h23, hp3, hp3o, hp4, hp4o, h34, ha4, hb, hsig, hdef3 => by
    rw [List.pairwise_cons] at hpw
    have hle' : ∀ x ∈ rest, x ≤ 14051 := fun x hx => hle x (List.mem_cons_of_mem q3 hx)
    simp only [checkP3_a1] at h
    split_ifs at h with hskip_p2 hstop hskip_d
    · have hor' : p3 ∈ rest ∨ 14053 ≤ p3 := by
        rcases hor with hm | hg
        · exact Or.inl ((List.mem_cons.mp hm).resolve_left (by omega))
        · exact Or.inr hg
      exact checkP3_a1_spec rest h hpw.2 hle' hor' hdef2 hs2_22 h23 hp3 hp3o hp4 hp4o h34 ha4 hb hsig hdef3
    · have hq_le : q3 ≤ p3 := by
        rcases hor with hm | hg
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact le_refl _
          · exact le_of_lt (hpw.1 p3 hm')
        · have := hle q3 List.mem_cons_self; omega
      have hstep : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
      have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hbnd | hrat
      · have : n2 * q3 * (q3 + 2) ≤ n2 * p3 * p4 ^ a4 := by
          calc _ = n2 * (q3 * (q3 + 2)) := by ring
            _ ≤ n2 * (p3 * p4 ^ a4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_le (by omega))
            _ = _ := by ring
        omega
      · have hs2_le : s2 * (p3 + 2) ≤ 2 * n2 * p3 := by
          have h1 : 2 * s2 ≤ (2 * n2 - s2) * p3 := le_trans hrat (Nat.mul_le_mul_left _ hq_le)
          have hD : 2 * n2 = s2 + (2 * n2 - s2) := by omega
          nlinarith
        have h4' : sig (p4 ^ a4) * (p3 + 1) ≤ p4 ^ a4 * (p3 + 2) := sig_pp_mul_le hp4 (a := a4) (by omega) hstep
        have hmul : s2 * sig (p3 ^ 1) * sig (p4 ^ a4) * (p3 + 1) ≤ 2 * (n2 * p3 * p4 ^ a4) * (p3 + 1) := by
          rw [sig_pp_one hp3]
          calc _ = s2 * (1 + p3) * (sig (p4 ^ a4) * (p3 + 1)) := by ring
            _ ≤ s2 * (1 + p3) * (p4 ^ a4 * (p3 + 2)) := Nat.mul_le_mul_left _ h4'
            _ = (s2 * (p3 + 2)) * (p4 ^ a4 * (p3 + 1)) := by ring
            _ ≤ (2 * n2 * p3) * (p4 ^ a4 * (p3 + 1)) := Nat.mul_le_mul_right _ hs2_le
            _ = _ := by ring
        have := Nat.le_of_mul_le_mul_right hmul (by omega)
        omega
    · by_cases heq : p3 = q3
      · subst heq
        rw [sig_pp_one hp3] at hdef3
        have : 2 * n2 = s2 + (2 * n2 - s2) := by omega
        nlinarith
      · have hor' : p3 ∈ rest ∨ 14053 ≤ p3 := by
          rcases hor with hm | hg
          · exact Or.inl ((List.mem_cons.mp hm).resolve_left heq)
          · exact Or.inr hg
        exact checkP3_a1_spec rest h hpw.2 hle' hor' hdef2 hs2_22 h23 hp3 hp3o hp4 hp4o h34 ha4 hb hsig hdef3
    · simp only [Bool.and_eq_true] at h
      by_cases heq : p3 = q3
      · subst heq
        have h1 := h.1
        rw [sig_pp_one hp3] at hdef3 hsig
        have hrem_eq : (2 * n2 - s2) * p3 - s2 = 2 * (n2 * p3) - s2 * (p3 + 1) := by
          have h2n : (2 * n2 - s2) * p3 + s2 * p3 = 2 * n2 * p3 := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef2)]
          have hsp : s2 * (p3 + 1) = s2 * p3 + s2 := by ring
          have hnp : 2 * (n2 * p3) = 2 * n2 * p3 := by ring
          omega
        rw [hrem_eq] at h1
        have hsig' : s2 * (p3 + 1) * sig (p4 ^ a4) = 2 * (n2 * p3) * p4 ^ a4 + 2 ∨
                     s2 * (p3 + 1) * sig (p4 ^ a4) = 2 * (n2 * p3) * p4 ^ a4 + 22 := by
          rcases hsig with h2 | h22
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        exact checkOne1_spec h1 (by linarith) (by nlinarith) hp3o hp4 hp4o h34 ha4 (by nlinarith) hsig'
      · have hor' : p3 ∈ rest ∨ 14053 ≤ p3 := by
          rcases hor with hm | hg
          · exact Or.inl ((List.mem_cons.mp hm).resolve_left heq)
          · exact Or.inr hg
        exact checkP3_a1_spec rest h.2 hpw.2 hle' hor' hdef2 hs2_22 h23 hp3 hp3o hp4 hp4o h34 ha4 hb hsig hdef3

private lemma checkA3_ge_spec : ∀ fuel {n2 s2 p3 k p4 a4},
    checkA3_ge n2 s2 p3 (p3 ^ k) (sig (p3 ^ k)) fuel = true →
    p3.Prime → Odd p3 → p4.Prime → Odd p4 → p3 < p4 → 0 < a4 →
    ∀ a3, k ≤ a3 → n2 * p3 ^ a3 * p4 ^ a4 < BOUND21 →
    s2 * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
    s2 * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n2 * p3 ^ a3 * p4 ^ a4) + 22 →
    s2 * sig (p3 ^ a3) < 2 * (n2 * p3 ^ a3) → 22 < s2 → okBad (sig (p3 ^ a3)) = true → False
  | 0, n2, s2, p3, k, p4, a4, h, hp3, hp3o, hp4, hp4o, h34, ha4, a3, hka, hb, _, _, _, _ => by
    simp only [checkA3_ge, decide_eq_true_eq] at h
    have hstep : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa4 : p3 + 2 ≤ p4 ^ a4 := le_trans hstep (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4))
    have : n2 * p3 ^ k * (p3 + 2) ≤ n2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3.pos hka)) hpa4
    omega
  | fuel + 1, n2, s2, p3, k, p4, a4, h, hp3, hp3o, hp4, hp4o, h34, ha4, a3, hka, hb, hsig, hdef3, hs2_22, hok3 => by
    have hstep : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa4 : p3 + 2 ≤ p4 ^ a4 := le_trans hstep (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4))
    simp only [checkA3_ge] at h
    split_ifs at h with hbnd h2le hskip
    · have : n2 * p3 ^ k * (p3 + 2) ≤ n2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3.pos hka)) hpa4
      omega
    · have hrm := sig_pp_ratio_mono hp3 hka
      have : s2 * sig (p3 ^ k) * p3 ^ a3 ≤ s2 * sig (p3 ^ a3) * p3 ^ k := by
        calc _ = s2 * (sig (p3 ^ k) * p3 ^ a3) := by ring
          _ ≤ s2 * (sig (p3 ^ a3) * p3 ^ k) := Nat.mul_le_mul_left _ hrm
          _ = _ := by ring
      have : 2 * (n2 * p3 ^ a3) * p3 ^ k ≤ s2 * sig (p3 ^ a3) * p3 ^ k := by
        calc 2 * (n2 * p3 ^ a3) * p3 ^ k = 2 * (n2 * p3 ^ k) * p3 ^ a3 := by ring
          _ ≤ s2 * sig (p3 ^ k) * p3 ^ a3 := Nat.mul_le_mul_right _ h2le
          _ ≤ s2 * sig (p3 ^ a3) * p3 ^ k := by assumption
      have := Nat.le_of_mul_le_mul_right this (Nat.pow_pos hp3.pos)
      omega
    · by_cases heq : a3 = k
      · subst heq
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hskip
        rcases hskip with hbad | hrat
        · rw [hok3] at hbad; exact absurd hbad (by decide)
        · have hle4 := sig_pp_mul_le hp4 (a := a4) (by have := hp3.two_le; omega) hstep
          have hmul : s2 * sig (p3 ^ a3) * sig (p4 ^ a4) * (p3 + 1) ≤ 2 * (n2 * p3 ^ a3 * p4 ^ a4) * (p3 + 1) := by
            calc _ = s2 * sig (p3 ^ a3) * (sig (p4 ^ a4) * (p3 + 1)) := by ring
              _ ≤ s2 * sig (p3 ^ a3) * (p4 ^ a4 * (p3 + 2)) := Nat.mul_le_mul_left _ hle4
              _ = s2 * sig (p3 ^ a3) * (p3 + 2) * p4 ^ a4 := by ring
              _ ≤ 2 * (n2 * p3 ^ a3) * (p3 + 1) * p4 ^ a4 := Nat.mul_le_mul_right _ hrat
              _ = _ := by ring
          have := Nat.le_of_mul_le_mul_right hmul (by omega)
          omega
      · rw [← pow_succ, ← sig_pp_succ hp3] at h
        exact checkA3_ge_spec fuel h hp3 hp3o hp4 hp4o h34 ha4 a3 (by omega) hb hsig hdef3 hs2_22 hok3
    · simp only [Bool.and_eq_true] at h
      by_cases heq : a3 = k
      · subst heq
        have hs3_22 : 22 < s2 * sig (p3 ^ a3) := lt_of_lt_of_le hs2_22 (Nat.le_mul_of_pos_right s2 (sig_pp_ge_one p3 a3 hp3))
        have hsig' : s2 * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n2 * p3 ^ a3) * p4 ^ a4 + 2 ∨
                     s2 * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n2 * p3 ^ a3) * p4 ^ a4 + 22 := by
          rcases hsig with h2 | h22
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        exact checkOne1_spec h.1 hdef3 hs3_22 hp3o hp4 hp4o h34 ha4 (by nlinarith) hsig'
      · have hrec := h.2
        rw [← pow_succ, ← sig_pp_succ hp3] at hrec
        exact checkA3_ge_spec fuel hrec hp3 hp3o hp4 hp4o h34 ha4 a3 (by omega) hb hsig hdef3 hs2_22 hok3

private lemma checkP3_ge2_spec {n2 s2 p3 a3 p4 a4} :
    ∀ (ps3 : List ℕ),
    checkP3_ge2 n2 s2 ps3 = true →
    ps3.Pairwise (· < ·) → (∀ x ∈ ps3, 2 ≤ x) → (∀ x ∈ ps3, x ≤ 14051) →
    (p3 ∈ ps3 ∨ 14053 ≤ p3) →
    p3.Prime → Odd p3 → p4.Prime → Odd p4 → p3 < p4 → 2 ≤ a3 → 0 < a4 →
    n2 * p3 ^ a3 * p4 ^ a4 < BOUND21 →
    s2 * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
    s2 * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n2 * p3 ^ a3 * p4 ^ a4) + 22 →
    s2 * sig (p3 ^ a3) < 2 * (n2 * p3 ^ a3) → 22 < s2 → okBad (sig (p3 ^ a3)) = true → False
  | [], h, _, _, _, hor, hp3, hp3o, hp4, hp4o, h34, ha3, ha4, hb, hsig, _, _, _ => by
    simp only [checkP3_ge2, Bool.or_eq_true, decide_eq_true_eq] at h
    have hge3 : 14053 ≤ p3 := by rcases hor with hm | hg; exact absurd hm (by simp); exact hg
    have hge4 : 14055 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa3 : p3 * p3 ≤ p3 ^ a3 := by rw [← sq]; exact Nat.pow_le_pow_right hp3.pos ha3
    have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
    rcases h with hbnd | hrat
    · have : n2 * 14053 * 14053 * 14055 ≤ n2 * p3 ^ a3 * p4 ^ a4 := by
        calc _ = n2 * ((14053 * 14053) * 14055) := by ring
          _ ≤ n2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans (by nlinarith) hpa3) (le_trans hge4 hpa4))
          _ = _ := by ring
      omega
    · have h3 := sig_pp_mul_le hp3 (a := a3) (by omega) hge3
      have h4 := sig_pp_mul_le hp4 (a := a4) (by omega) hge4
      have hmul : s2 * sig (p3 ^ a3) * sig (p4 ^ a4) * (14052 * 14054) ≤ 2 * (n2 * p3 ^ a3 * p4 ^ a4) * (14052 * 14054) := by
        calc _ = s2 * (sig (p3 ^ a3) * 14052) * (sig (p4 ^ a4) * 14054) := by ring
          _ ≤ s2 * (p3 ^ a3 * 14053) * (p4 ^ a4 * 14055) := by gcongr
          _ = s2 * 14053 * 14055 * (p3 ^ a3 * p4 ^ a4) := by ring
          _ ≤ 2 * n2 * 14052 * 14054 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hrat
          _ = _ := by ring
      have := Nat.le_of_mul_le_mul_right hmul (by norm_num)
      omega
  | q3 :: rest, h, hpw, hge2, hle, hor, hp3, hp3o, hp4, hp4o, h34, ha3, ha4, hb, hsig, hdef3, hs2_22, hok3 => by
    rw [List.pairwise_cons] at hpw
    have hq_le : q3 ≤ p3 := by
      rcases hor with hm | hg
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact le_refl _
        · exact le_of_lt (hpw.1 p3 hm')
      · have := hle q3 List.mem_cons_self; omega
    simp only [checkP3_ge2] at h
    split_ifs at h with hstop
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      have hstep : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
      have hpa3 : p3 * p3 ≤ p3 ^ a3 := by rw [← sq]; exact Nat.pow_le_pow_right hp3.pos ha3
      have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
      rcases hstop with hbnd | hrat
      · have : n2 * q3 * q3 * (q3 + 2) ≤ n2 * p3 ^ a3 * p4 ^ a4 := by
          calc _ = n2 * ((q3 * q3) * (q3 + 2)) := by ring
            _ ≤ n2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans (by nlinarith) hpa3) (by omega))
            _ = _ := by ring
        omega
      · have hq2 : 2 ≤ q3 := hge2 q3 List.mem_cons_self
        have h3 := sig_pp_mul_le hp3 (a := a3) (q := q3) hq2 hq_le
        have h4 := sig_pp_mul_le hp4 (a := a4) (q := q3 + 2) (by omega) (by omega)
        have hmul : s2 * sig (p3 ^ a3) * sig (p4 ^ a4) * ((q3 - 1) * (q3 + 1)) ≤ 2 * (n2 * p3 ^ a3 * p4 ^ a4) * ((q3 - 1) * (q3 + 1)) := by
          calc _ = s2 * (sig (p3 ^ a3) * (q3 - 1)) * (sig (p4 ^ a4) * (q3 + 1)) := by ring
            _ ≤ s2 * (p3 ^ a3 * q3) * (p4 ^ a4 * (q3 + 2)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4
            _ = s2 * q3 * (q3 + 2) * (p3 ^ a3 * p4 ^ a4) := by ring
            _ ≤ 2 * n2 * (q3 - 1) * (q3 + 1) * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hrat
            _ = _ := by ring
        have := Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (by omega))
        omega
    · simp only [Bool.and_eq_true] at h
      by_cases heq : p3 = q3
      · subst heq
        have h1 := h.1
        have h1' : checkA3_ge n2 s2 p3 (p3 ^ 2) (sig (p3 ^ 2)) 8 = true := by rw [sig_pp_two hp3, sq p3]; exact h1
        exact checkA3_ge_spec 8 h1' hp3 hp3o hp4 hp4o h34 ha4 a3 ha3 hb hsig hdef3 hs2_22 hok3
      · have hor' : p3 ∈ rest ∨ 14053 ≤ p3 := by
          rcases hor with hm | hg
          · exact Or.inl ((List.mem_cons.mp hm).resolve_left heq)
          · exact Or.inr hg
        exact checkP3_ge2_spec rest h.2 hpw.2 (fun x hx => hge2 x (List.mem_cons_of_mem q3 hx))
          (fun x hx => hle x (List.mem_cons_of_mem q3 hx)) hor' hp3 hp3o hp4 hp4o h34 ha3 ha4 hb hsig hdef3 hs2_22 hok3

private lemma checkA2_spec : ∀ fuel {n1 s1 p2 k ps2 p3 a3 p4 a4},
    checkA2 n1 s1 p2 (p2 ^ k) (sig (p2 ^ k)) ps2 fuel = true →
    ps2.Pairwise (· < ·) → (∀ x ∈ ps2, 101 ≤ x) → (∀ x ∈ ps2, x ≤ 14051) → (p3 ∈ ps2 ∨ 14053 ≤ p3) →
    p2.Prime → Odd p2 → p3.Prime → Odd p3 → p4.Prime → Odd p4 →
    p2 < p3 → p3 < p4 → 0 < a3 → 0 < a4 →
    ∀ a2, k ≤ a2 → n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND21 →
    s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
    s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 22 →
    s1 * sig (p2 ^ a2) < 2 * (n1 * p2 ^ a2) →
    s1 * sig (p2 ^ a2) * sig (p3 ^ a3) < 2 * (n1 * p2 ^ a2 * p3 ^ a3) →
    22 < s1 → okBad (sig (p2 ^ a2)) = true → okBad (sig (p3 ^ a3)) = true → False
  | 0, n1, s1, p2, k, _, p3, a3, p4, a4, h, _, _, _, _, hp2, hp2o, hp3, hp3o, hp4, hp4o, h23, h34, ha3, ha4, a2, hka, hb, _, _, _, _, _, _ => by
    simp only [checkA2, decide_eq_true_eq] at h
    have hs23 : p2 + 2 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
    have hs34 : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa3 : p2 + 2 ≤ p3 ^ a3 := le_trans hs23 (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3))
    have hpa4 : p2 + 4 ≤ p4 ^ a4 := le_trans (show p2 + 4 ≤ p4 by omega) (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4))
    have : n1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≤ n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc _ = n1 * (p2 ^ k * ((p2 + 2) * (p2 + 4))) := by ring
        _ ≤ n1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hp2.pos hka) (Nat.mul_le_mul hpa3 hpa4))
        _ = _ := by ring
    omega
  | fuel + 1, n1, s1, p2, k, ps2, p3, a3, p4, a4, h, hpw, hge2, hle13, hor, hp2, hp2o, hp3, hp3o, hp4, hp4o, h23, h34, ha3, ha4, a2, hka, hb, hsig, hdef2, hdef3, hs1_22, hok2, hok3 => by
    have hs23 : p2 + 2 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
    have hs34 : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa3 : p2 + 2 ≤ p3 ^ a3 := le_trans hs23 (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3))
    have hpa4 : p2 + 4 ≤ p4 ^ a4 := le_trans (show p2 + 4 ≤ p4 by omega) (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4))
    simp only [checkA2] at h
    split_ifs at h with hbnd h2le hskip hlt_b2
    · have : n1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≤ n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        calc _ = n1 * (p2 ^ k * ((p2 + 2) * (p2 + 4))) := by ring
          _ ≤ n1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hp2.pos hka) (Nat.mul_le_mul hpa3 hpa4))
          _ = _ := by ring
      omega
    · have hrm := sig_pp_ratio_mono hp2 hka
      have : s1 * sig (p2 ^ k) * p2 ^ a2 ≤ s1 * sig (p2 ^ a2) * p2 ^ k := by
        calc _ = s1 * (sig (p2 ^ k) * p2 ^ a2) := by ring
          _ ≤ s1 * (sig (p2 ^ a2) * p2 ^ k) := Nat.mul_le_mul_left _ hrm
          _ = _ := by ring
      have : 2 * (n1 * p2 ^ a2) * p2 ^ k ≤ s1 * sig (p2 ^ a2) * p2 ^ k := by
        calc 2 * (n1 * p2 ^ a2) * p2 ^ k = 2 * (n1 * p2 ^ k) * p2 ^ a2 := by ring
          _ ≤ s1 * sig (p2 ^ k) * p2 ^ a2 := Nat.mul_le_mul_right _ h2le
          _ ≤ s1 * sig (p2 ^ a2) * p2 ^ k := by assumption
      have := Nat.le_of_mul_le_mul_right this (Nat.pow_pos hp2.pos)
      omega
    · by_cases heq : a2 = k
      · subst heq
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hskip
        rcases hskip with hbad | hrat
        · rw [hok2] at hbad; exact absurd hbad (by decide)
        · have h3 := sig_pp_mul_le hp3 (a := a3) (q := p2 + 2) (by omega) hs23
          have h4 := sig_pp_mul_le hp4 (a := a4) (q := p2 + 4) (by omega) (by omega)
          have hmul : s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) * ((p2 + 1) * (p2 + 3)) ≤
              2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * ((p2 + 1) * (p2 + 3)) := by
            calc _ = s1 * sig (p2 ^ a2) * (sig (p3 ^ a3) * (p2 + 1)) * (sig (p4 ^ a4) * (p2 + 3)) := by ring
              _ ≤ s1 * sig (p2 ^ a2) * (p3 ^ a3 * (p2 + 2)) * (p4 ^ a4 * (p2 + 4)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4
              _ = s1 * sig (p2 ^ a2) * (p2 + 2) * (p2 + 4) * (p3 ^ a3 * p4 ^ a4) := by ring
              _ ≤ 2 * (n1 * p2 ^ a2) * (p2 + 1) * (p2 + 3) * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hrat
              _ = _ := by ring
          have := Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (by omega))
          omega
      · rw [← pow_succ, ← sig_pp_succ hp2] at h
        exact checkA2_spec fuel h hpw hge2 hle13 hor hp2 hp2o hp3 hp3o hp4 hp4o h23 h34 ha3 ha4 a2 (by omega) hb hsig hdef2 hdef3 hs1_22 hok2 hok3
    · simp only [Bool.and_eq_true] at h
      by_cases heq : a2 = k
      · subst heq
        have hs2_22 : 22 < s1 * sig (p2 ^ a2) := lt_of_lt_of_le hs1_22 (Nat.le_mul_of_pos_right s1 (sig_pp_ge_one p2 a2 hp2))
        by_cases ha3_1 : a3 = 1
        · subst ha3_1
          have hok3' : okBad (p3 + 1) = true := by rwa [sig_pp_one hp3, add_comm] at hok3
          have hor_g : p3 ∈ pGood ∨ 14053 ≤ p3 := by
            by_cases hle3 : p3 ≤ 14051
            · exact Or.inl (mem_pGood hp3 (hge2 p3 (hor.resolve_right (by omega))) hle3 hok3')
            · exact Or.inr (by rcases hp3o with ⟨v, hv⟩; omega)
          have hb1 : n1 * p2 ^ a2 * p3 * p4 ^ a4 < BOUND21 := by simpa only [pow_one] using hb
          have hsig1 : s1 * sig (p2 ^ a2) * sig (p3 ^ 1) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 * p4 ^ a4) + 2 ∨
                       s1 * sig (p2 ^ a2) * sig (p3 ^ 1) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 * p4 ^ a4) + 22 := by
            have h' := hsig; rw [show n1 * p2 ^ a2 * p3 ^ 1 * p4 ^ a4 = n1 * p2 ^ a2 * p3 * p4 ^ a4 by rw [pow_one]] at h'; exact h'
          have hdef31 : s1 * sig (p2 ^ a2) * sig (p3 ^ 1) < 2 * (n1 * p2 ^ a2 * p3) := by
            have h' := hdef3; rw [show n1 * p2 ^ a2 * p3 ^ 1 = n1 * p2 ^ a2 * p3 by rw [pow_one]] at h'; exact h'
          exact checkP3_a1_spec pGood h.1.1 pairwise_pGood (fun _ => mem_pGood_le) hor_g hdef2 hs2_22
            h23 hp3 hp3o hp4 hp4o h34 ha4 hb1 hsig1 hdef31
        · have ha3_2 : 2 ≤ a3 := by omega
          have hlt_b : n1 * p2 ^ a2 * (p2 + 2) * (p2 + 2) * (p2 + 4) < BOUND21 := by
            have h3p : (p2 + 2) * (p2 + 2) ≤ p3 ^ a3 := by
              calc _ = (p2 + 2) ^ 2 := by ring
                _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hs23 2
                _ ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos ha3_2
            have hmul : n1 * p2 ^ a2 * (p2 + 2) * (p2 + 2) * (p2 + 4) ≤ n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
              calc _ = n1 * p2 ^ a2 * ((p2 + 2) * (p2 + 2) * (p2 + 4)) := by ring
                _ ≤ n1 * p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3p hpa4)
                _ = _ := by ring
            omega
          exact checkP3_ge2_spec ps2 h.1.2 hpw (fun x hx => by have := hge2 x hx; omega) hle13 hor
            hp3 hp3o hp4 hp4o h34 ha3_2 ha4 (by nlinarith) hsig hdef3 hs2_22 hok3
      · have hrec := h.2
        rw [← pow_succ, ← sig_pp_succ hp2] at hrec
        exact checkA2_spec fuel hrec hpw hge2 hle13 hor hp2 hp2o hp3 hp3o hp4 hp4o h23 h34 ha3 ha4 a2 (by omega) hb hsig hdef2 hdef3 hs1_22 hok2 hok3
    · simp only [Bool.and_eq_true] at h
      by_cases heq : a2 = k
      · subst heq
        have hs2_22 : 22 < s1 * sig (p2 ^ a2) := lt_of_lt_of_le hs1_22 (Nat.le_mul_of_pos_right s1 (sig_pp_ge_one p2 a2 hp2))
        by_cases ha3_1 : a3 = 1
        · subst ha3_1
          have hok3' : okBad (p3 + 1) = true := by rwa [sig_pp_one hp3, add_comm] at hok3
          have hor_g : p3 ∈ pGood ∨ 14053 ≤ p3 := by
            by_cases hle3 : p3 ≤ 14051
            · exact Or.inl (mem_pGood hp3 (hge2 p3 (hor.resolve_right (by omega))) hle3 hok3')
            · exact Or.inr (by rcases hp3o with ⟨v, hv⟩; omega)
          have hb1 : n1 * p2 ^ a2 * p3 * p4 ^ a4 < BOUND21 := by simpa only [pow_one] using hb
          have hsig1 : s1 * sig (p2 ^ a2) * sig (p3 ^ 1) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 * p4 ^ a4) + 2 ∨
                       s1 * sig (p2 ^ a2) * sig (p3 ^ 1) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 * p4 ^ a4) + 22 := by
            have h' := hsig; rw [show n1 * p2 ^ a2 * p3 ^ 1 * p4 ^ a4 = n1 * p2 ^ a2 * p3 * p4 ^ a4 by rw [pow_one]] at h'; exact h'
          have hdef31 : s1 * sig (p2 ^ a2) * sig (p3 ^ 1) < 2 * (n1 * p2 ^ a2 * p3) := by
            have h' := hdef3; rw [show n1 * p2 ^ a2 * p3 ^ 1 = n1 * p2 ^ a2 * p3 by rw [pow_one]] at h'; exact h'
          exact checkP3_a1_spec pGood h.1.1 pairwise_pGood (fun _ => mem_pGood_le) hor_g hdef2 hs2_22
            h23 hp3 hp3o hp4 hp4o h34 ha4 hb1 hsig1 hdef31
        · have ha3_2 : 2 ≤ a3 := by omega
          have h3p : (p2 + 2) * (p2 + 2) ≤ p3 ^ a3 := by
            calc _ = (p2 + 2) ^ 2 := by ring
              _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hs23 2
              _ ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos ha3_2
          have hmul : n1 * p2 ^ a2 * (p2 + 2) * (p2 + 2) * (p2 + 4) ≤ n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
            calc _ = n1 * p2 ^ a2 * ((p2 + 2) * (p2 + 2) * (p2 + 4)) := by ring
              _ ≤ n1 * p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3p hpa4)
              _ = _ := by ring
          omega
      · have hrec := h.2
        rw [← pow_succ, ← sig_pp_succ hp2] at hrec
        exact checkA2_spec fuel hrec hpw hge2 hle13 hor hp2 hp2o hp3 hp3o hp4 hp4o h23 h34 ha3 ha4 a2 (by omega) hb hsig hdef2 hdef3 hs1_22 hok2 hok3

private lemma checkP2_spec {n1 s1 p2 a2 p3 a3 p4 a4} :
    ∀ (ps2 : List ℕ),
    checkP2 n1 s1 ps2 = true →
    ps2.Pairwise (· < ·) → (∀ x ∈ ps2, 101 ≤ x) → (∀ x ∈ ps2, x ≤ 14051) →
    (p2 ∈ ps2 ∨ 14053 ≤ p2) →
    (∀ q, q.Prime → p2 < q → q ≤ 14051 → q ∈ ps2) →
    p2.Prime → Odd p2 → p3.Prime → Odd p3 → p4.Prime → Odd p4 →
    p2 < p3 → p3 < p4 → 0 < a2 → 0 < a3 → 0 < a4 →
    n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND21 →
    s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
    s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 22 →
    s1 * sig (p2 ^ a2) < 2 * (n1 * p2 ^ a2) →
    s1 * sig (p2 ^ a2) * sig (p3 ^ a3) < 2 * (n1 * p2 ^ a2 * p3 ^ a3) →
    22 < s1 → okBad (sig (p2 ^ a2)) = true → okBad (sig (p3 ^ a3)) = true → False
  | [], h, _, _, _, hor, _, hp2, hp2o, hp3, hp3o, hp4, hp4o, h23, h34, ha2, ha3, ha4, hb, hsig, _, _, _, _, _ => by
    simp only [checkP2, Bool.or_eq_true, decide_eq_true_eq] at h
    have hge2 : 14053 ≤ p2 := by rcases hor with hm | hg; exact absurd hm (by simp); exact hg
    have hge3 : 14055 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
    have hge4 : 14057 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa2 : p2 ≤ p2 ^ a2 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp2.pos ha2)
    have hpa3 : p3 ≤ p3 ^ a3 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3)
    have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
    rcases h with hbnd | hrat
    · have : n1 * 14053 * 14055 * 14057 ≤ n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        calc _ = n1 * (14053 * (14055 * 14057)) := by ring
          _ ≤ n1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans hge2 hpa2) (Nat.mul_le_mul (le_trans hge3 hpa3) (le_trans hge4 hpa4)))
          _ = _ := by ring
      omega
    · have h2 := sig_pp_mul_le hp2 (a := a2) (by omega) hge2
      have h3 := sig_pp_mul_le hp3 (a := a3) (by omega) hge3
      have h4 := sig_pp_mul_le hp4 (a := a4) (by omega) hge4
      have hmul : s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) * (14052 * 14054 * 14056) ≤
          2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (14052 * 14054 * 14056) := by
        calc _ = s1 * (sig (p2 ^ a2) * 14052) * (sig (p3 ^ a3) * 14054) * (sig (p4 ^ a4) * 14056) := by ring
          _ ≤ s1 * (p2 ^ a2 * 14053) * (p3 ^ a3 * 14055) * (p4 ^ a4 * 14057) := by gcongr
          _ = s1 * 14053 * 14055 * 14057 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
          _ ≤ 2 * n1 * 14052 * 14054 * 14056 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hrat
          _ = _ := by ring
      have := Nat.le_of_mul_le_mul_right hmul (by norm_num)
      omega
  | q2 :: ps2, h, hpw, hge101, hle13, hor, hcov, hp2, hp2o, hp3, hp3o, hp4, hp4o, h23, h34, ha2, ha3, ha4, hb, hsig, hdef2, hdef3, hs1_22, hok2, hok3 => by
    rw [List.pairwise_cons] at hpw
    have hq_le : q2 ≤ p2 := by
      rcases hor with hm | hge
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact le_refl _
        · exact le_of_lt (hpw.1 p2 hm')
      · have := hle13 q2 List.mem_cons_self; omega
    simp only [checkP2] at h
    split_ifs at h with hstop
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      have hs23 : p2 + 2 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
      have hs34 : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
      have hpa2 : p2 ≤ p2 ^ a2 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp2.pos ha2)
      have hpa3 : p3 ≤ p3 ^ a3 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3)
      have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
      rcases hstop with hbnd | hrat
      · have : n1 * q2 * (q2 + 2) * (q2 + 4) ≤ n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
          calc _ = n1 * (q2 * ((q2 + 2) * (q2 + 4))) := by ring
            _ ≤ n1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans hq_le hpa2) (Nat.mul_le_mul (by omega) (by omega)))
            _ = _ := by ring
        omega
      · have hq2_ge : 2 ≤ q2 := by have := hge101 q2 List.mem_cons_self; omega
        have h2 := sig_pp_mul_le hp2 (a := a2) (q := q2) hq2_ge hq_le
        have h3 := sig_pp_mul_le hp3 (a := a3) (q := q2 + 2) (by omega) (by omega)
        have h4 := sig_pp_mul_le hp4 (a := a4) (q := q2 + 4) (by omega) (by omega)
        have hmul : s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) * ((q2 - 1) * (q2 + 1) * (q2 + 3)) ≤
            2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * ((q2 - 1) * (q2 + 1) * (q2 + 3)) := by
          calc _ = s1 * (sig (p2 ^ a2) * (q2 - 1)) * (sig (p3 ^ a3) * (q2 + 1)) * (sig (p4 ^ a4) * (q2 + 3)) := by ring
            _ ≤ s1 * (p2 ^ a2 * q2) * (p3 ^ a3 * (q2 + 2)) * (p4 ^ a4 * (q2 + 4)) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h4
            _ = s1 * q2 * (q2 + 2) * (q2 + 4) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
            _ ≤ 2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hrat
            _ = _ := by ring
        have := Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        omega
    · simp only [Bool.and_eq_true] at h
      by_cases heq : p2 = q2
      · subst heq
        have h1 : checkA2 n1 s1 p2 (p2 ^ 1) (sig (p2 ^ 1)) ps2 8 = true := by rw [sig_pp_one hp2, pow_one]; exact h.1
        have hor3 : p3 ∈ ps2 ∨ 14053 ≤ p3 := by
          by_cases hle3 : p3 ≤ 14051
          · exact Or.inl ((List.mem_cons.mp (hcov p3 hp3 h23 hle3)).resolve_left (Nat.ne_of_gt h23))
          · exact Or.inr (by rcases hp3o with ⟨v, hv⟩; omega)
        exact checkA2_spec 8 h1 hpw.2 (fun x hx => hge101 x (List.mem_cons_of_mem p2 hx))
          (fun x hx => hle13 x (List.mem_cons_of_mem p2 hx)) hor3
          hp2 hp2o hp3 hp3o hp4 hp4o h23 h34 ha3 ha4 a2 ha2 hb hsig hdef2 hdef3 hs1_22 hok2 hok3
      · have hor' : p2 ∈ ps2 ∨ 14053 ≤ p2 := by
          rcases hor with hm | hge
          · exact Or.inl ((List.mem_cons.mp hm).resolve_left heq)
          · exact Or.inr hge
        have hcov' : ∀ q, q.Prime → p2 < q → q ≤ 14051 → q ∈ ps2 := fun q hq hlt hle =>
          (List.mem_cons.mp (hcov q hq hlt hle)).resolve_left (by omega)
        exact checkP2_spec ps2 h.2 hpw.2 (fun x hx => hge101 x (List.mem_cons_of_mem q2 hx))
          (fun x hx => hle13 x (List.mem_cons_of_mem q2 hx)) hor' hcov'
          hp2 hp2o hp3 hp3o hp4 hp4o h23 h34 ha2 ha3 ha4 hb hsig hdef2 hdef3 hs1_22 hok2 hok3

private lemma checkA1_spec : ∀ fuel {n0 s0 p1 k ps1 p2 a2 p3 a3 p4 a4},
    checkA1 n0 s0 p1 (p1 ^ k) (sig (p1 ^ k)) ps1 fuel = true →
    ps1.Pairwise (· < ·) → (∀ x ∈ ps1, 101 ≤ x) → (∀ x ∈ ps1, x ≤ 14051) →
    (p2 ∈ ps1 ∨ 14053 ≤ p2) →
    (∀ q, q.Prime → p2 < q → q ≤ 14051 → q ∈ ps1) →
    p1.Prime → Odd p1 → p2.Prime → Odd p2 → p3.Prime → Odd p3 → p4.Prime → Odd p4 →
    p1 < p2 → p2 < p3 → p3 < p4 → 0 < a2 → 0 < a3 → 0 < a4 →
    ∀ a1, k ≤ a1 → n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND21 →
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 22 →
    s0 * sig (p1 ^ a1) < 2 * (n0 * p1 ^ a1) →
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) < 2 * (n0 * p1 ^ a1 * p2 ^ a2) →
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) < 2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) →
    22 < s0 → okBad (sig (p1 ^ a1)) = true → okBad (sig (p2 ^ a2)) = true → okBad (sig (p3 ^ a3)) = true → False
  | 0, n0, s0, p1, k, _, p2, a2, p3, a3, p4, a4, h, _, _, _, _, _, hp1, hp1o, hp2, hp2o, hp3, hp3o, hp4, hp4o, h12, h23, h34, ha2, ha3, ha4, a1, hka, hb, _, _, _, _, _, _, _, _ => by
    simp only [checkA1, decide_eq_true_eq] at h
    have hs12 : p1 + 2 ≤ p2 := by rcases hp1o with ⟨u, hu⟩; rcases hp2o with ⟨v, hv⟩; omega
    have hs23 : p2 + 2 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
    have hs34 : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa2 : p1 + 2 ≤ p2 ^ a2 := le_trans hs12 (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp2.pos ha2))
    have hpa3 : p1 + 4 ≤ p3 ^ a3 := le_trans (show p1 + 4 ≤ p3 by omega) (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3))
    have hpa4 : p1 + 6 ≤ p4 ^ a4 := le_trans (show p1 + 6 ≤ p4 by omega) (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4))
    have : n0 * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc _ = n0 * (p1 ^ k * ((p1 + 2) * ((p1 + 4) * (p1 + 6)))) := by ring
        _ ≤ n0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hp1.pos hka)
              (Nat.mul_le_mul hpa2 (Nat.mul_le_mul hpa3 hpa4)))
        _ = _ := by ring
    omega
  | fuel + 1, n0, s0, p1, k, ps1, p2, a2, p3, a3, p4, a4, h, hpw, hge101, hle13, hor, hcov, hp1, hp1o, hp2, hp2o, hp3, hp3o, hp4, hp4o, h12, h23, h34, ha2, ha3, ha4, a1, hka, hb, hsig, hdef1, hdef2, hdef3, hs0_22, hok1, hok2, hok3 => by
    have hs12 : p1 + 2 ≤ p2 := by rcases hp1o with ⟨u, hu⟩; rcases hp2o with ⟨v, hv⟩; omega
    have hs23 : p2 + 2 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
    have hs34 : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have hpa2 : p1 + 2 ≤ p2 ^ a2 := le_trans hs12 (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp2.pos ha2))
    have hpa3 : p1 + 4 ≤ p3 ^ a3 := le_trans (show p1 + 4 ≤ p3 by omega) (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3))
    have hpa4 : p1 + 6 ≤ p4 ^ a4 := le_trans (show p1 + 6 ≤ p4 by omega) (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4))
    simp only [checkA1] at h
    split_ifs at h with hbnd h2le hskip
    · have : n0 * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        calc _ = n0 * (p1 ^ k * ((p1 + 2) * ((p1 + 4) * (p1 + 6)))) := by ring
          _ ≤ n0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hp1.pos hka)
                (Nat.mul_le_mul hpa2 (Nat.mul_le_mul hpa3 hpa4)))
          _ = _ := by ring
      omega
    · have hrm := sig_pp_ratio_mono hp1 hka
      have : s0 * sig (p1 ^ k) * p1 ^ a1 ≤ s0 * sig (p1 ^ a1) * p1 ^ k := by
        calc _ = s0 * (sig (p1 ^ k) * p1 ^ a1) := by ring
          _ ≤ s0 * (sig (p1 ^ a1) * p1 ^ k) := Nat.mul_le_mul_left _ hrm
          _ = _ := by ring
      have : 2 * (n0 * p1 ^ a1) * p1 ^ k ≤ s0 * sig (p1 ^ a1) * p1 ^ k := by
        calc 2 * (n0 * p1 ^ a1) * p1 ^ k = 2 * (n0 * p1 ^ k) * p1 ^ a1 := by ring
          _ ≤ s0 * sig (p1 ^ k) * p1 ^ a1 := Nat.mul_le_mul_right _ h2le
          _ ≤ s0 * sig (p1 ^ a1) * p1 ^ k := by assumption
      have := Nat.le_of_mul_le_mul_right this (Nat.pow_pos hp1.pos)
      omega
    · by_cases heq : a1 = k
      · subst heq
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hskip
        rcases hskip with hbad | hrat
        · rw [hok1] at hbad; exact absurd hbad (by decide)
        · have h2 := sig_pp_mul_le hp2 (a := a2) (q := p1 + 2) (by omega) hs12
          have h3 := sig_pp_mul_le hp3 (a := a3) (q := p1 + 4) (by omega) (by omega)
          have h4 := sig_pp_mul_le hp4 (a := a4) (q := p1 + 6) (by omega) (by omega)
          have hmul : s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) * ((p1 + 1) * (p1 + 3) * (p1 + 5)) ≤
              2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * ((p1 + 1) * (p1 + 3) * (p1 + 5)) := by
            calc _ = s0 * sig (p1 ^ a1) * (sig (p2 ^ a2) * (p1 + 1)) * (sig (p3 ^ a3) * (p1 + 3)) * (sig (p4 ^ a4) * (p1 + 5)) := by ring
              _ ≤ s0 * sig (p1 ^ a1) * (p2 ^ a2 * (p1 + 2)) * (p3 ^ a3 * (p1 + 4)) * (p4 ^ a4 * (p1 + 6)) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h4
              _ = s0 * sig (p1 ^ a1) * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
              _ ≤ 2 * (n0 * p1 ^ a1) * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hrat
              _ = _ := by ring
          have := Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
          omega
      · rw [← pow_succ, ← sig_pp_succ hp1] at h
        exact checkA1_spec fuel h hpw hge101 hle13 hor hcov hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha2 ha3 ha4 a1 (by omega) hb hsig hdef1 hdef2 hdef3 hs0_22 hok1 hok2 hok3
    · simp only [Bool.and_eq_true] at h
      by_cases heq : a1 = k
      · subst heq
        have hs1_22 : 22 < s0 * sig (p1 ^ a1) := lt_of_lt_of_le hs0_22 (Nat.le_mul_of_pos_right s0 (sig_pp_ge_one p1 a1 hp1))
        exact checkP2_spec ps1 h.1 hpw hge101 hle13 hor hcov hp2 hp2o hp3 hp3o hp4 hp4o h23 h34 ha2 ha3 ha4 (by nlinarith) hsig hdef2 hdef3 hs1_22 hok2 hok3
      · have hrec := h.2
        rw [← pow_succ, ← sig_pp_succ hp1] at hrec
        exact checkA1_spec fuel hrec hpw hge101 hle13 hor hcov hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha2 ha3 ha4 a1 (by omega) hb hsig hdef1 hdef2 hdef3 hs0_22 hok1 hok2 hok3

private lemma checkP1_spec {n0 s0 p1 a1 p2 a2 p3 a3 p4 a4} :
    ∀ (ps : List ℕ),
    checkP1 n0 s0 ps = true →
    ps.Pairwise (· < ·) → (∀ x ∈ ps, 101 ≤ x) → (∀ x ∈ ps, x ≤ 14051) →
    p1 ∈ ps →
    (∀ q, q.Prime → p1 < q → q ≤ 14051 → q ∈ ps) →
    p1.Prime → Odd p1 → p2.Prime → Odd p2 → p3.Prime → Odd p3 → p4.Prime → Odd p4 →
    p1 < p2 → p2 < p3 → p3 < p4 → 0 < a1 → 0 < a2 → 0 < a3 → 0 < a4 →
    n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND21 →
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) = 2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 22 →
    s0 * sig (p1 ^ a1) < 2 * (n0 * p1 ^ a1) →
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) < 2 * (n0 * p1 ^ a1 * p2 ^ a2) →
    s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) < 2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) →
    22 < s0 → okBad (sig (p1 ^ a1)) = true → okBad (sig (p2 ^ a2)) = true → okBad (sig (p3 ^ a3)) = true → False
  | [], _, _, _, _, hmem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hmem
  | q1 :: ps1, h, hpw, hge101, hle13, hmem, hcov, hp1, hp1o, hp2, hp2o, hp3, hp3o, hp4, hp4o, h12, h23, h34, ha1, ha2, ha3, ha4, hb, hsig, hdef1, hdef2, hdef3, hs0_22, hok1, hok2, hok3 => by
    rw [List.pairwise_cons] at hpw
    have hq_le : q1 ≤ p1 := by
      rcases List.mem_cons.mp hmem with rfl | hm'
      · exact le_refl _
      · exact le_of_lt (hpw.1 p1 hm')
    simp only [checkP1] at h
    split_ifs at h with hstop
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      have hs12 : p1 + 2 ≤ p2 := by rcases hp1o with ⟨u, hu⟩; rcases hp2o with ⟨v, hv⟩; omega
      have hs23 : p2 + 2 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
      have hs34 : p3 + 2 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
      have hpa1 : p1 ≤ p1 ^ a1 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp1.pos ha1)
      have hpa2 : p2 ≤ p2 ^ a2 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp2.pos ha2)
      have hpa3 : p3 ≤ p3 ^ a3 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3)
      have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
      rcases hstop with hbnd | hrat
      · have : n0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
          calc _ = n0 * (q1 * ((q1 + 2) * ((q1 + 4) * (q1 + 6)))) := by ring
            _ ≤ n0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans hq_le hpa1) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
            _ = _ := by ring
        omega
      · have hq1_ge : 2 ≤ q1 := by have := hge101 q1 List.mem_cons_self; omega
        have h1 := sig_pp_mul_le hp1 (a := a1) (q := q1) hq1_ge hq_le
        have h2 := sig_pp_mul_le hp2 (a := a2) (q := q1 + 2) (by omega) (by omega)
        have h3 := sig_pp_mul_le hp3 (a := a3) (q := q1 + 4) (by omega) (by omega)
        have h4 := sig_pp_mul_le hp4 (a := a4) (q := q1 + 6) (by omega) (by omega)
        have hmul : s0 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) * ((q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5)) ≤
            2 * (n0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * ((q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5)) := by
          calc _ = s0 * (sig (p1 ^ a1) * (q1 - 1)) * (sig (p2 ^ a2) * (q1 + 1)) * (sig (p3 ^ a3) * (q1 + 3)) * (sig (p4 ^ a4) * (q1 + 5)) := by ring
            _ ≤ s0 * (p1 ^ a1 * q1) * (p2 ^ a2 * (q1 + 2)) * (p3 ^ a3 * (q1 + 4)) * (p4 ^ a4 * (q1 + 6)) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3) h4
            _ = s0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
            _ ≤ 2 * n0 * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hrat
            _ = _ := by ring
        have := Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
        omega
    · simp only [Bool.and_eq_true] at h
      by_cases heq : p1 = q1
      · subst heq
        have h1 : checkA1 n0 s0 p1 (p1 ^ 1) (sig (p1 ^ 1)) ps1 8 = true := by rw [sig_pp_one hp1, pow_one]; exact h.1
        have hor2 : p2 ∈ ps1 ∨ 14053 ≤ p2 := by
          by_cases hle2 : p2 ≤ 14051
          · exact Or.inl ((List.mem_cons.mp (hcov p2 hp2 h12 hle2)).resolve_left (Nat.ne_of_gt h12))
          · exact Or.inr (by rcases hp2o with ⟨v, hv⟩; omega)
        have hcov2 : ∀ q, q.Prime → p2 < q → q ≤ 14051 → q ∈ ps1 := fun q hq hlt hle =>
          (List.mem_cons.mp (hcov q hq (lt_trans h12 hlt) hle)).resolve_left (by omega)
        exact checkA1_spec 8 h1 hpw.2 (fun x hx => hge101 x (List.mem_cons_of_mem p1 hx))
          (fun x hx => hle13 x (List.mem_cons_of_mem p1 hx)) hor2 hcov2
          hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha2 ha3 ha4 a1 ha1 hb hsig hdef1 hdef2 hdef3 hs0_22 hok1 hok2 hok3
      · have hor' : p1 ∈ ps1 := (List.mem_cons.mp hmem).resolve_left heq
        have hcov' : ∀ q, q.Prime → p1 < q → q ≤ 14051 → q ∈ ps1 := fun q hq hlt hle =>
          (List.mem_cons.mp (hcov q hq hlt hle)).resolve_left (by omega)
        exact checkP1_spec ps1 h.2 hpw.2 (fun x hx => hge101 x (List.mem_cons_of_mem q1 hx))
          (fun x hx => hle13 x (List.mem_cons_of_mem q1 hx)) hor' hcov'
          hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha1 ha2 ha3 ha4 hb hsig hdef1 hdef2 hdef3 hs0_22 hok1 hok2 hok3

private lemma small_or_bad {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 22)
    (hnd : d ∉ ([2, 7, 11, 22] : List ℕ)) : d ∈ smallList := by
  have hlt_all : (List.range' 1 22).all (fun k =>
      decide (k ∈ ([2, 7, 11, 22] : List ℕ)) || decide (k ∈ smallList)) = true := by decide
  have h0 := List.all_eq_true.mp hlt_all d
    (List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
  exact h0.resolve_left hnd

private lemma sub_eq_sub_two_mul {a b c : ℕ} (h : a + b = c) : a - b = c - 2 * b := by omega

private lemma sig_eq_2n_add_2_or_22 {k sp sg : ℕ}
    (hsum : sp + k = sg) (hab : k < sp) (h4 : 4 ∣ sg) (ho : Odd k)
    (hsmall : sp - k ∈ ([2, 7, 11, 22] : List ℕ)) :
    sg = 2 * k + 2 ∨ sg = 2 * k + 22 := by
  rcases h4 with ⟨m, hm⟩
  rcases ho with ⟨t, ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
  rcases hsmall with h | h | h | h <;> omega

private lemma nx_lt_bound {nx n : ℕ} (hmul : nx * (89 * 97 * 101 * 103) ≤ n) (hb : n < 10 ^ 21) :
    nx < 11134729232726 := by omega

private lemma spd_ge_of_6075 {m : ℕ} (hd : 6075 ∣ m) (hm : 0 < m) : 5209 ≤ spd m := by
  have h1 := sig_ge_of_dvd hd hm
  have hsm := spd_add_self m
  have hq : 6075 * (m / 6075) = m := Nat.mul_div_cancel' hd
  have hpos_q : 1 ≤ m / 6075 := by
    rcases Nat.eq_zero_or_pos (m / 6075) with h0 | hpos
    · rw [h0] at hq; omega
    · exact hpos
  rw [sig_6075] at h1
  omega

private lemma cov_35_5k : ∀ k : ℕ, Cov (3 ^ 5 * 5 ^ (2 + k)) := by
  intro k
  induction k with
  | zero => simpa [show (3 ^ 5 * 5 ^ 2 : ℕ) = 6075 by norm_num] using cov_6075
  | succ k ih =>
    set m := 3 ^ 5 * 5 ^ (2 + k)
    have hm_eq : 3 ^ 5 * 5 ^ (2 + (k + 1)) = 5 * m := by simp only [m]; ring
    rw [hm_eq]
    have h6m : 6075 ∣ m := by
      rw [show (6075 : ℕ) = 3 ^ 5 * 5 ^ 2 by norm_num]
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 (Nat.le_add_right 2 k))
    have hm_pos : 0 < m := by positivity
    have hspd_m : 5209 ≤ spd m := spd_ge_of_6075 h6m hm_pos
    have hsig_5m : sig (5 * m) = 364 + 5 * sig m := by
      have hcop_35 : Nat.Coprime (3 ^ 5) (5 ^ (2 + k)) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow 5 (2 + k)
      have hcop_35' : Nat.Coprime (3 ^ 5) (5 ^ (2 + k + 1)) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow 5 (2 + k + 1)
      have h5eq : 5 * m = 3 ^ 5 * 5 ^ (2 + k + 1) := by simp only [m]; ring
      rw [h5eq, sig_mul_coprime hcop_35', sig_mul_coprime hcop_35]
      have hs35 : sig (3 ^ 5) = 364 := by
        rw [sig_prime_pow 3 5 (by decide)]; norm_num [Finset.sum_range_succ]
      have hs5 : sig (5 ^ (2 + k + 1)) = 1 + 5 * sig (5 ^ (2 + k)) := by
        rw [sig_prime_pow 5 (2 + k + 1) (by decide), sig_prime_pow 5 (2 + k) (by decide)]
        rw [Finset.sum_range_succ']
        simp [Finset.mul_sum, pow_succ', add_comm]
      rw [hs35, hs5]; ring
    have hspd_5m : spd (5 * m) = 364 + 5 * spd m := by
      have h1 := spd_add_self m
      have h2 := spd_add_self (5 * m)
      omega
    have hmono : ∀ x, ProperSS m x → ProperSS (5 * m) x := by
      rintro x ⟨T, hT, rfl⟩
      refine ⟨T, ?_, rfl⟩
      intro d hd
      have hd' := hT hd
      rw [Nat.mem_properDivisors] at hd' ⊢
      exact ⟨dvd_mul_of_dvd_right hd'.1 5, by omega⟩
    have hmid : ∀ z, 127 ≤ z → z ≤ 5 * spd m - 115 → ProperSS (5 * m) z := by
      intro z hz1 hz2
      have hrem : ∃ r, r ∈ ([0, 1, 12, 3, 4] : List ℕ) ∧ z % 5 = r % 5 ∧ r ≤ 12 := by
        have : z % 5 < 5 := Nat.mod_lt z (by norm_num)
        interval_cases (z % 5)
        · exact ⟨0, by decide, by norm_num, by norm_num⟩
        · exact ⟨1, by decide, by norm_num, by norm_num⟩
        · exact ⟨12, by decide, by norm_num, by norm_num⟩
        · exact ⟨3, by decide, by norm_num, by norm_num⟩
        · exact ⟨4, by decide, by norm_num, by norm_num⟩
      rcases hrem with ⟨r, hr_mem, hrmod, hr12⟩
      have hb_eq : r + 5 * ((z - r) / 5) = z := by omega
      set b := (z - r) / 5
      have hb_lo : 23 ≤ b := by omega
      have hb_hi : b ≤ spd m - 23 := by omega
      rcases ih.1 b hb_lo hb_hi with ⟨T, hT, hsumT⟩
      have hR : ∃ R : Finset ℕ, R ⊆ ({1, 3, 9} : Finset ℕ) ∧ ∑ x ∈ R, x = r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
        rcases hr_mem with rfl | rfl | rfl | rfl | rfl
        · exact ⟨∅, by decide, by decide⟩
        · exact ⟨{1}, by decide, by decide⟩
        · exact ⟨{3, 9}, by decide, by decide⟩
        · exact ⟨{3}, by decide, by decide⟩
        · exact ⟨{1, 3}, by decide, by decide⟩
      rcases hR with ⟨R, hRsub, hsumR⟩
      let T5 := T.image (5 * ·)
      have hdisj : Disjoint R T5 := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        rcases Finset.mem_image.mp hxT with ⟨y, _, rfl⟩
        have hx139 := hRsub hxR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx139
        rcases hx139 with h | h | h <;> omega
      refine ⟨R ∪ T5, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hxR | hxT
        · have hx139 := hRsub hxR
          rw [Nat.mem_properDivisors]
          have h3m : 3 ^ 5 ∣ m := dvd_mul_right _ _
          have hxm : x ∣ 5 * m := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx139
            rcases hx139 with rfl | rfl | rfl
            · exact one_dvd _
            · exact dvd_mul_of_dvd_right (dvd_trans (by norm_num : 3 ∣ 3 ^ 5) h3m) 5
            · exact dvd_mul_of_dvd_right (dvd_trans (by norm_num : 9 ∣ 3 ^ 5) h3m) 5
          have hxlt : x < 5 * m := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx139
            have : 6075 ≤ m := Nat.le_of_dvd hm_pos h6m
            rcases hx139 with rfl | rfl | rfl <;> omega
          exact ⟨hxm, hxlt⟩
        · rcases Finset.mem_image.mp hxT with ⟨y, hy, rfl⟩
          have hy' := hT hy
          rw [Nat.mem_properDivisors] at hy' ⊢
          exact ⟨Nat.mul_dvd_mul_left 5 hy'.1, by omega⟩
      · rw [Finset.sum_union hdisj, hsumR, Finset.sum_image (fun a _ b _ h => by omega),
          ← Finset.mul_sum, hsumT, hb_eq]
    refine ⟨fun z hz1 hz2 => ?_, fun x hx => hmono x (ih.2 x hx)⟩
    by_cases h1 : z ≤ spd m - 23
    · exact hmono z (ih.1 z hz1 h1)
    · by_cases h2 : z ≤ 5 * spd m - 115
      · exact hmid z (by omega) h2
      · have hsub := hmono (spd (5 * m) - z) (ih.1 (spd (5 * m) - z) (by omega) (by omega))
        have := properSS_sub hsub
        rwa [Nat.sub_sub_self (by omega)] at this


private lemma two_mul_lt_of_lt_spd {a b c : ℕ} (hsum : b + a = c) (hab : a < b) : 2 * a < c := by omega

private lemma okBad_of_dvd {n s d : ℕ} (hdiff : s = 2 * n + d) (hd : d = 2 ∨ d = 22)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h17 : 17 ∣ n) {t : ℕ} (ht : t ∣ s) : okBad t = true := by
  have hnot : ∀ q, q = 3 ∨ q = 5 ∨ q = 17 → ¬ q ∣ s := fun q hq hqs => by
    have hqn : q ∣ n := by rcases hq with rfl | rfl | rfl <;> assumption
    have hqd : q ∣ d := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp (hdiff ▸ hqs)
    rcases hq with rfl | rfl | rfl <;> rcases hd with rfl | rfl <;> omega
  simp only [okBad, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨fun hm => hnot 3 (Or.inl rfl) (dvd_trans (Nat.dvd_of_mod_eq_zero hm) ht),
          fun hm => hnot 5 (Or.inr (Or.inl rfl)) (dvd_trans (Nat.dvd_of_mod_eq_zero hm) ht)⟩,
          fun hm => hnot 17 (Or.inr (Or.inr rfl)) (dvd_trans (Nat.dvd_of_mod_eq_zero hm) ht)⟩

private lemma mem_primesAll_ge101 {x : ℕ} (hx : x ∈ primesAll) : 101 ≤ x := by
  have h : listGe 101 primesAll = true := by decide +kernel
  exact listGe_spec h x hx

set_option maxHeartbeats 800000 in
private lemma h3_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, hpw⟩
  dsimp only
  intro hbound hweird hprim
  rcases xs with _ | ⟨⟨q1, e3⟩, _ | ⟨⟨q2, e5⟩, _ | ⟨⟨q3, e17⟩, _ | ⟨_, _⟩⟩⟩⟩
  · cases hxs
  · cases hxs with | cons _ hxs => cases hxs
  · cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs
  swap
  · cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs
  rcases hxs with _ | ⟨h1, hxs⟩
  rcases hxs with _ | ⟨h2, hxs⟩
  rcases hxs with _ | ⟨h3, _⟩
  dsimp only at h1 h2 h3
  have hq1 : q1 = 3 := h1.2.1.symm
  have he3 : e3 = 5 := (h1.2.2.2 rfl).symm
  have hq2 : q2 = 5 := h2.2.1.symm
  have he5_ge : 2 ≤ e5 := h2.2.2.1
  have hq3 : q3 = 17 := h3.2.1.symm
  have he17 : e17 = 2 := (h3.2.2.2 rfl).symm
  subst hq1 he3 hq2 hq3 he17
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp at hlen
  dsimp only [List.foldr] at hys
  rcases hys with ⟨h99, _, hp1, hp1o, ha1, hcut2, _, hp2, hp2o, ha2, hcut3, _, hp3, hp3o, ha3, hcut4, _, hp4, hp4o, ha4, _⟩
  have h101 : 101 ≤ p1 := by
    by_contra hlt
    have : p1 = 99 := by rcases hp1o with ⟨u, hu⟩; omega
    subst this; exact (by decide : ¬ Nat.Prime 99) hp1
  have h12 : p1 < p2 := by omega
  have h23 : p2 < p3 := by omega
  have h34 : p3 < p4 := by omega
  have h103 : 103 ≤ p2 := by rcases hp1o with ⟨u, hu⟩; rcases hp2o with ⟨v, hv⟩; omega
  have h107 : 107 ≤ p3 := by
    by_contra hlt
    have : p3 = 105 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
    subst this; exact (by decide : ¬ Nat.Prime 105) hp3
  have h109 : 109 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
  set nx := 3 ^ 5 * 5 ^ e5 * 17 ^ 2 with hnx_def
  set n := nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 with hn_def
  have hn_eq : ((([(3, 5), (5, e5), (17, 2)] ++ [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod) = n := by
    simp [hn_def, hnx_def]; ring
  rw [hn_eq] at hbound hweird hprim
  have hbound' : n < BOUND21 := by simpa [BOUND21] using hbound
  have hcop_pp : ∀ q1 q2 e1 e2, q1.Prime → q2.Prime → q1 ≠ q2 → Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
    fun q1 q2 e1 e2 h1' h2' hne => ((Nat.coprime_primes h1' h2').mpr hne).pow e1 e2
  have hcop_nx_p : ∀ p a, p.Prime → 101 ≤ p → Nat.Coprime nx (p ^ a) := fun p a hp hge => by
    rw [hnx_def]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (hcop_pp _ _ _ _ (by decide) hp (by omega))
      (hcop_pp _ _ _ _ (by decide) hp (by omega)))
      (hcop_pp _ _ _ _ (by decide) hp (by omega))
  have hsig_nx : sig nx = sig (3 ^ 5) * sig (5 ^ e5) * sig (17 ^ 2) := by
    rw [hnx_def]
    rw [sig_mul_coprime (Nat.Coprime.mul_left
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide)))]
    rw [sig_mul_coprime (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))]
  have hsig_n : sig n = sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) := by
    rw [hn_def]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
      · exact hcop_nx_p p4 a4 hp4 (by omega)
      · exact hcop_pp _ _ _ _ hp1 hp4 (by omega)
      · exact hcop_pp _ _ _ _ hp2 hp4 (by omega)
      · exact hcop_pp _ _ _ _ hp3 hp4 (by omega))]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
      · exact hcop_nx_p p3 a3 hp3 (by omega)
      · exact hcop_pp _ _ _ _ hp1 hp3 (by omega)
      · exact hcop_pp _ _ _ _ hp2 hp3 (by omega))]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left
      · exact hcop_nx_p p2 a2 hp2 (by omega)
      · exact hcop_pp _ _ _ _ hp1 hp2 (by omega))]
    rw [sig_mul_coprime (hcop_nx_p p1 a1 hp1 h101)]
  have hspd_ge : ∀ m, 6075 ∣ m → 0 < m → 5209 ≤ spd m := fun _ hd hm => spd_ge_of_6075 hd hm
  have hcov_step : ∀ {m p e}, Cov m → 6075 ∣ m → p.Prime → Nat.Coprime m (p ^ e) →
      3 ≤ p → 0 < e → 2 * p ≤ spd m - 45 → Cov (m * p ^ e) := by
    intro m p e hc h6 hp hcop hp3 he hbp
    have hnd : ¬ p ∣ m := fun hd => by
      have : p ∣ Nat.gcd m (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
      rw [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    exact cov_mul_prime_pow hc h6 hp hnd hp3 he hbp
  have h6075_5 : 6075 ∣ 3 ^ 5 * 5 ^ e5 := by
    rw [show (6075 : ℕ) = 3 ^ 5 * 5 ^ 2 by norm_num]
    exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 he5_ge)
  have hm0 : Cov (3 ^ 5 * 5 ^ e5) := by
    have heq : 3 ^ 5 * 5 ^ e5 = 3 ^ 5 * 5 ^ (2 + (e5 - 2)) := by rw [Nat.add_sub_cancel' he5_ge]
    rw [heq]; exact cov_35_5k (e5 - 2)
  have h17_cop : Nat.Coprime (3 ^ 5 * 5 ^ e5) (17 ^ 2) :=
    Nat.Coprime.mul_left (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
  have hm_nx : Cov nx :=
    hcov_step hm0 h6075_5 (by decide) h17_cop (by omega) (by omega)
      (by have := hspd_ge _ h6075_5 (by positivity); omega)
  have h6075_nx : 6075 ∣ nx := dvd_mul_of_dvd_left h6075_5 _
  have hnx_min : 1755675 ≤ nx := by
    rw [hnx_def]
    calc 1755675 = 3 ^ 5 * 5 ^ 2 * 17 ^ 2 := by norm_num
      _ ≤ 3 ^ 5 * 5 ^ e5 * 17 ^ 2 := by gcongr <;> norm_num
  have hspd_nx : 1500000 ≤ spd nx := by
    have h1 := sig_ge_of_dvd h6075_nx (by omega)
    have hsm := spd_add_self nx
    have hq : 6075 * (nx / 6075) = nx := Nat.mul_div_cancel' h6075_nx
    rw [sig_6075] at h1; omega
  have hpa1 : p1 ≤ p1 ^ a1 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp1.pos ha1)
  have hpa2 : p2 ≤ p2 ^ a2 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp2.pos ha2)
  have hpa3 : p3 ≤ p3 ^ a3 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos ha3)
  have hpa4 : p4 ≤ p4 ^ a4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp4.pos ha4)
  have hp1_ub : p1 ≤ 5000 := by
    by_contra h
    have : 1755675 * 5000 * 5000 * 5000 * 5000 ≤ n := by
      rw [hn_def]
      calc _ = 1755675 * (5000 * (5000 * (5000 * 5000))) := by ring
        _ ≤ nx * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by gcongr <;> omega
        _ = _ := by ring
    omega
  have hp2_ub : p2 ≤ 20000 := by
    by_contra h
    have : 1755675 * 101 * 20000 * 20000 * 20000 ≤ n := by
      rw [hn_def]
      calc _ = 1755675 * (101 * (20000 * (20000 * 20000))) := by ring
        _ ≤ nx * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by gcongr <;> omega
        _ = _ := by ring
    omega
  have hp3_ub : p3 ≤ 250000 := by
    by_contra h
    have : 1755675 * 101 * 103 * 250000 * 250000 ≤ n := by
      rw [hn_def]
      calc _ = 1755675 * (101 * (103 * (250000 * 250000))) := by ring
        _ ≤ nx * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by gcongr <;> omega
        _ = _ := by ring
    omega
  have hp4_ub : p4 ≤ 520000000 := by
    by_contra h
    have : 1755675 * 101 * 103 * 107 * 520000000 ≤ n := by
      rw [hn_def]
      calc _ = 1755675 * (101 * (103 * (107 * 520000000))) := by ring
        _ ≤ nx * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by gcongr <;> omega
        _ = _ := by ring
    omega
  have hcov_1 : Cov (nx * p1 ^ a1) :=
    hcov_step hm_nx h6075_nx hp1 (hcop_nx_p p1 a1 hp1 h101) (by omega) ha1 (by omega)
  have h6075_1 : 6075 ∣ nx * p1 ^ a1 := dvd_mul_of_dvd_left h6075_nx _
  have hspd_1 : 150000000 ≤ spd (nx * p1 ^ a1) := by
    have hle : nx * 101 ≤ nx * p1 ^ a1 := Nat.mul_le_mul_left _ (le_trans h101 hpa1)
    have h1 := sig_ge_of_dvd h6075_1 (by omega)
    have hsm := spd_add_self (nx * p1 ^ a1)
    have hq : 6075 * (nx * p1 ^ a1 / 6075) = nx * p1 ^ a1 := Nat.mul_div_cancel' h6075_1
    rw [sig_6075] at h1; omega
  have hcov_2 : Cov (nx * p1 ^ a1 * p2 ^ a2) :=
    hcov_step hcov_1 h6075_1 hp2
      (Nat.Coprime.mul_left (hcop_nx_p p2 a2 hp2 (by omega)) (hcop_pp _ _ _ _ hp1 hp2 (by omega)))
      (by omega) ha2 (by omega)
  have h6075_2 : 6075 ∣ nx * p1 ^ a1 * p2 ^ a2 := dvd_mul_of_dvd_left h6075_1 _
  have hspd_2 : 15000000000 ≤ spd (nx * p1 ^ a1 * p2 ^ a2) := by
    have hle : nx * 101 * 103 ≤ nx * p1 ^ a1 * p2 ^ a2 := by
      calc _ ≤ nx * p1 ^ a1 * 103 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans h101 hpa1))
        _ ≤ _ := Nat.mul_le_mul_left _ (le_trans h103 hpa2)
    have h1 := sig_ge_of_dvd h6075_2 (by omega)
    have hsm := spd_add_self (nx * p1 ^ a1 * p2 ^ a2)
    have hq : 6075 * (nx * p1 ^ a1 * p2 ^ a2 / 6075) = nx * p1 ^ a1 * p2 ^ a2 := Nat.mul_div_cancel' h6075_2
    rw [sig_6075] at h1; omega
  have hcov_3 : Cov (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    hcov_step hcov_2 h6075_2 hp3
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (hcop_nx_p p3 a3 hp3 (by omega))
        (hcop_pp _ _ _ _ hp1 hp3 (by omega))) (hcop_pp _ _ _ _ hp2 hp3 (by omega)))
      (by omega) ha3 (by omega)
  have h6075_3 : 6075 ∣ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := dvd_mul_of_dvd_left h6075_2 _
  have hspd_3 : 1500000000000 ≤ spd (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have hle : nx * 101 * 103 * 107 ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      calc _ ≤ nx * p1 ^ a1 * 103 * 107 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans h101 hpa1)))
        _ ≤ nx * p1 ^ a1 * p2 ^ a2 * 107 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans h103 hpa2))
        _ ≤ _ := Nat.mul_le_mul_left _ (le_trans h107 hpa3)
    have h1 := sig_ge_of_dvd h6075_3 (by omega)
    have hsm := spd_add_self (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    have hq : 6075 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 / 6075) = nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_div_cancel' h6075_3
    rw [sig_6075] at h1; omega
  have hcov_n : Cov n := by
    rw [hn_def]
    exact hcov_step hcov_3 h6075_3 hp4
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (hcop_nx_p p4 a4 hp4 (by omega)) (hcop_pp _ _ _ _ hp1 hp4 (by omega)))
        (hcop_pp _ _ _ _ hp2 hp4 (by omega))) (hcop_pp _ _ _ _ hp3 hp4 (by omega)))
      (by omega) ha4 (by omega)
  have hab : n < spd n := hweird.1
  have hn_pos : 0 < n := by rw [hn_def]; positivity
  have hnot_pp : ¬ ProperSS n n := fun ⟨T, hT, hs⟩ => hweird.2 ⟨hn_pos, T, hT, hs⟩
  have hnot_diff : ¬ ProperSS n (spd n - n) := fun h => by
    have := properSS_sub h
    rw [Nat.sub_sub_self (by omega)] at this
    exact hnot_pp this
  have hsmall_d : spd n - n ∈ ([2, 7, 11, 22] : List ℕ) := by
    by_contra h
    by_cases h1 : 23 ≤ spd n - n
    · have hn_ge23 : 23 ≤ n := by
        rw [hn_def]
        calc 23 ≤ 1755675 := by norm_num
          _ ≤ nx := hnx_min
          _ = nx * 1 := (mul_one nx).symm
          _ ≤ nx * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
              Nat.mul_le_mul_left nx (Nat.one_le_iff_ne_zero.mpr (by positivity))
          _ = nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
      have hspd_n : 5209 ≤ spd n := hspd_ge n (dvd_mul_of_dvd_left h6075_3 _) hn_pos
      exact hnot_diff (hcov_n.1 (spd n - n) h1 (by omega))
    · exact hnot_diff (hcov_n.2 _ (small_or_bad (by omega) (by omega) h))
  have hs35 : sig (3 ^ 5) = 364 := by rw [sig_prime_pow 3 5 (by decide)]; norm_num [Finset.sum_range_succ]
  have hs17 : sig (17 ^ 2) = 307 := by rw [sig_prime_pow 17 2 (by decide)]; norm_num [Finset.sum_range_succ]
  have h4_sig : 4 ∣ sig n := by
    have h364 : 364 ∣ sig n := by
      rw [hsig_n, hsig_nx, hs35]
      exact ⟨sig (5 ^ e5) * sig (17 ^ 2) * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4), by ring⟩
    exact dvd_trans (by norm_num : 4 ∣ 364) h364
  have hn_odd : Odd n := by
    rw [hn_def, hnx_def]
    exact ((((Odd.mul (Odd.mul (by decide : Odd (3 ^ 5)) (Odd.pow (by decide))) (by decide : Odd (17 ^ 2))).mul
      (hp1o.pow)).mul (hp2o.pow)).mul (hp3o.pow)).mul (hp4o.pow)
  have hd_2_22 : sig n = 2 * n + 2 ∨ sig n = 2 * n + 22 :=
    sig_eq_2n_add_2_or_22 (spd_add_self n) hab h4_sig hn_odd hsmall_d
  have hq_n : 3 ∣ n ∧ 5 ∣ n ∧ 17 ∣ n := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hn_def, hnx_def]
      exact ⟨3 ^ 4 * 5 ^ e5 * 17 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
    · rw [hn_def, hnx_def]
      exact ⟨3 ^ 5 * 5 ^ (e5 - 1) * 17 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by
        have h5p : 5 * 5 ^ (e5 - 1) = 5 ^ e5 := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        calc 3 ^ 5 * 5 ^ e5 * 17 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
            = 3 ^ 5 * (5 * 5 ^ (e5 - 1)) * 17 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [h5p]
          _ = _ := by ring⟩
    · rw [hn_def, hnx_def]
      exact ⟨3 ^ 5 * 5 ^ e5 * 17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hok : ∀ t, t ∣ sig n → okBad t = true := fun t ht => by
    rcases hd_2_22 with h2 | h22
    · exact okBad_of_dvd h2 (Or.inl rfl) hq_n.1 hq_n.2.1 hq_n.2.2 ht
    · exact okBad_of_dvd h22 (Or.inr rfl) hq_n.1 hq_n.2.1 hq_n.2.2 ht
  have he5_lt : e5 < 12 := by
    by_contra hge
    have h12 : 3 ^ 5 * 5 ^ 12 * 17 ^ 2 * 101 * 103 * 107 * 109 ≤ n := by
      rw [hn_def, hnx_def]
      calc _ = 3 ^ 5 * 5 ^ 12 * 17 ^ 2 * (101 * (103 * (107 * 109))) := by ring
        _ ≤ 3 ^ 5 * 5 ^ e5 * 17 ^ 2 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by gcongr <;> omega
        _ = _ := by ring
    norm_num at h12; omega
  have he5_even : e5 % 2 = 0 := by
    by_contra hodd
    have h3_s5 : 3 ∣ sig (5 ^ e5) := by
      rw [sig_prime_pow 5 e5 (by decide)]
      have : ∀ k, (∑ j ∈ Finset.range (2 * k + 2), 5 ^ j) % 3 = 0 := by
        intro k
        induction k with
        | zero => norm_num [Finset.sum_range_succ]
        | succ k ih =>
          rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
          have hadd : ∑ j ∈ Finset.range (2 * k + 2), 5 ^ j + 5 ^ (2 * k + 2) + 5 ^ (2 * k + 2 + 1) =
              ∑ j ∈ Finset.range (2 * k + 2), 5 ^ j + 3 * (2 * 5 ^ (2 * k + 2)) := by
            rw [pow_succ]; ring
          rw [hadd, Nat.add_mul_mod_self_left, ih]
      have heq_e5 : e5 + 1 = 2 * (e5 / 2) + 2 := by omega
      rw [heq_e5]; exact Nat.dvd_of_mod_eq_zero (this (e5 / 2))
    have h3_sn : 3 ∣ sig n := by
      rw [hsig_n, hsig_nx]
      rcases h3_s5 with ⟨t, ht⟩
      exact ⟨sig (3 ^ 5) * t * sig (17 ^ 2) * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4), by rw [ht]; ring⟩
    have hok3 := hok _ h3_sn
    simp [okBad] at hok3
  have hp1_le : p1 ≤ 725 := by
    by_contra h
    have hge1 : 727 ≤ p1 := by rcases hp1o with ⟨u, hu⟩; omega
    have hge2 : 729 ≤ p2 := by rcases hp1o with ⟨u, hu⟩; rcases hp2o with ⟨v, hv⟩; omega
    have hge3 : 731 ≤ p3 := by rcases hp2o with ⟨u, hu⟩; rcases hp3o with ⟨v, hv⟩; omega
    have hge4 : 733 ≤ p4 := by rcases hp3o with ⟨u, hu⟩; rcases hp4o with ⟨v, hv⟩; omega
    have h5_ub : sig (5 ^ e5) * 4 ≤ 5 ^ e5 * 5 := sig_pp_mul_le (q := 5) (by decide) (by decide) (by decide)
    have h1 : sig (p1 ^ a1) * 726 ≤ p1 ^ a1 * 727 := sig_pp_mul_le hp1 (a := a1) (q := 727) (by decide) hge1
    have h2 : sig (p2 ^ a2) * 728 ≤ p2 ^ a2 * 729 := sig_pp_mul_le hp2 (a := a2) (q := 729) (by decide) hge2
    have h3 : sig (p3 ^ a3) * 730 ≤ p3 ^ a3 * 731 := sig_pp_mul_le hp3 (a := a3) (q := 731) (by decide) hge3
    have h4 : sig (p4 ^ a4) * 732 ≤ p4 ^ a4 * 733 := sig_pp_mul_le hp4 (a := a4) (q := 733) (by decide) hge4
    have h2n_lt : 2 * n < sig n := two_mul_lt_of_lt_spd (spd_add_self n) hab
    have hmul : sig n * (4 * 726 * 728 * 730 * 732) ≤ 2 * n * (4 * 726 * 728 * 730 * 732) := by
      rw [hsig_n, hsig_nx, hs35, hs17, hn_def, hnx_def]
      calc 364 * sig (5 ^ e5) * 307 * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) *
            (4 * 726 * 728 * 730 * 732)
          = 364 * 307 * (sig (5 ^ e5) * 4) * (sig (p1 ^ a1) * 726) * (sig (p2 ^ a2) * 728) *
            (sig (p3 ^ a3) * 730) * (sig (p4 ^ a4) * 732) := by ring
        _ ≤ 364 * 307 * (5 ^ e5 * 5) * (p1 ^ a1 * 727) * (p2 ^ a2 * 729) * (p3 ^ a3 * 731) * (p4 ^ a4 * 733) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h5_ub) h1) h2) h3) h4
        _ = (364 * 5 * 307 * 727 * 729 * 731 * 733) * (5 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
        _ ≤ (2 * 243 * 289 * 4 * 726 * 728 * 730 * 732) * (5 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 * (3 ^ 5 * 5 ^ e5 * 17 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (4 * 726 * 728 * 730 * 732) := by ring
    exact not_lt_of_ge (Nat.le_of_mul_le_mul_right hmul (by norm_num)) h2n_lt
  have hdef_of : ∀ {d : ℕ}, d ∣ n → d < n → 0 < d → sig d < 2 * d := by
    intro d hd hlt hpos
    have hm : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd, hlt⟩
    have hd_def := hprim d hm
    unfold Nat.Deficient at hd_def
    have := spd_add_self d
    change spd d < d at hd_def
    omega
  have hdef1 : sig nx * sig (p1 ^ a1) < 2 * (nx * p1 ^ a1) := by
    have hgt : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc 1 < p2 ^ a2 := lt_of_lt_of_le hp2.one_lt hpa2
        _ = p2 ^ a2 * 1 * 1 := by ring
        _ ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hd := hdef_of (d := nx * p1 ^ a1)
      (by rw [hn_def]; exact ⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩)
      (by rw [show n = nx * p1 ^ a1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) by rw [hn_def]; ring]; exact lt_mul_of_one_lt_right (by positivity) hgt)
      (by positivity)
    rwa [sig_mul_coprime (hcop_nx_p p1 a1 hp1 h101)] at hd
  have hdef2 : sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) < 2 * (nx * p1 ^ a1 * p2 ^ a2) := by
    have hgt : 1 < p3 ^ a3 * p4 ^ a4 := by
      calc 1 < p3 ^ a3 := lt_of_lt_of_le hp3.one_lt hpa3
        _ = p3 ^ a3 * 1 := by ring
        _ ≤ p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hd := hdef_of (d := nx * p1 ^ a1 * p2 ^ a2)
      (by rw [hn_def]; exact ⟨p3 ^ a3 * p4 ^ a4, by ring⟩)
      (by rw [show n = nx * p1 ^ a1 * p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) by rw [hn_def]; ring]; exact lt_mul_of_one_lt_right (by positivity) hgt)
      (by positivity)
    rwa [sig_mul_coprime (Nat.Coprime.mul_left (hcop_nx_p p2 a2 hp2 (by omega))
          (hcop_pp _ _ _ _ hp1 hp2 (by omega))),
         sig_mul_coprime (hcop_nx_p p1 a1 hp1 h101)] at hd
  have hdef3 : sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) < 2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have hgt : 1 < p4 ^ a4 := lt_of_lt_of_le hp4.one_lt hpa4
    have hd := hdef_of (d := nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
      (by rw [hn_def]; exact dvd_mul_right _ _)
      (by rw [hn_def]; exact lt_mul_of_one_lt_right (by positivity) hgt)
      (by positivity)
    rwa [sig_mul_coprime (Nat.Coprime.mul_left (Nat.Coprime.mul_left (hcop_nx_p p3 a3 hp3 (by omega))
          (hcop_pp _ _ _ _ hp1 hp3 (by omega))) (hcop_pp _ _ _ _ hp2 hp3 (by omega))),
         sig_mul_coprime (Nat.Coprime.mul_left (hcop_nx_p p2 a2 hp2 (by omega))
          (hcop_pp _ _ _ _ hp1 hp2 (by omega))),
         sig_mul_coprime (hcop_nx_p p1 a1 hp1 h101)] at hd
  have hok1 : okBad (sig (p1 ^ a1)) = true := hok _ (by rw [hsig_n]; exact ⟨sig nx * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4), by ring⟩)
  have hok2 : okBad (sig (p2 ^ a2)) = true := hok _ (by rw [hsig_n]; exact ⟨sig nx * sig (p1 ^ a1) * sig (p3 ^ a3) * sig (p4 ^ a4), by ring⟩)
  have hok3 : okBad (sig (p3 ^ a3)) = true := hok _ (by rw [hsig_n]; exact ⟨sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p4 ^ a4), by ring⟩)
  have hsig_eq : sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) =
        2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
      sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) =
        2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 22 := by
    rw [← hsig_n, ← hn_def]; exact hd_2_22
  have hmem1 : p1 ∈ primesAll := mem_primesAll hp1 h101 (by omega)
  have hcov1 : ∀ q, q.Prime → p1 < q → q ≤ 14051 → q ∈ primesAll := fun q hq hlt hle =>
    mem_primesAll hq (by omega) hle
  have he5_cases : e5 = 2 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 8 ∨ e5 = 10 := by omega
  rcases he5_cases with rfl | rfl | rfl | rfl | rfl
  · have hnx_v : nx = 1755675 := by rw [hnx_def]; norm_num
    have hsx_v : sig nx = 3464188 := by rw [hsig_nx, hs35, hs17, sig_prime_pow 5 2 (by decide)]; norm_num [Finset.sum_range_succ]
    exact checkP1_spec primesAll checkP1_e2 pairwise_primesAll (fun _ => mem_primesAll_ge101) (fun _ => mem_primesAll_le)
      hmem1 hcov1 hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha1 ha2 ha3 ha4
      (hnx_v ▸ hbound') (hnx_v ▸ hsx_v ▸ hsig_eq) (hnx_v ▸ hsx_v ▸ hdef1) (hnx_v ▸ hsx_v ▸ hdef2) (hnx_v ▸ hsx_v ▸ hdef3)
      (by omega) hok1 hok2 hok3
  · have hnx_v : nx = 43891875 := by rw [hnx_def]; norm_num
    have hsx_v : sig nx = 87275188 := by rw [hsig_nx, hs35, hs17, sig_prime_pow 5 4 (by decide)]; norm_num [Finset.sum_range_succ]
    exact checkP1_spec primesAll checkP1_e4 pairwise_primesAll (fun _ => mem_primesAll_ge101) (fun _ => mem_primesAll_le)
      hmem1 hcov1 hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha1 ha2 ha3 ha4
      (hnx_v ▸ hbound') (hnx_v ▸ hsx_v ▸ hsig_eq) (hnx_v ▸ hsx_v ▸ hdef1) (hnx_v ▸ hsx_v ▸ hdef2) (hnx_v ▸ hsx_v ▸ hdef3)
      (by omega) hok1 hok2 hok3
  · have hnx_v : nx = 1097296875 := by rw [hnx_def]; norm_num
    have hsx_v : sig nx = 2182550188 := by rw [hsig_nx, hs35, hs17, sig_prime_pow 5 6 (by decide)]; norm_num [Finset.sum_range_succ]
    exact checkP1_spec primesAll checkP1_e6 pairwise_primesAll (fun _ => mem_primesAll_ge101) (fun _ => mem_primesAll_le)
      hmem1 hcov1 hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha1 ha2 ha3 ha4
      (hnx_v ▸ hbound') (hnx_v ▸ hsx_v ▸ hsig_eq) (hnx_v ▸ hsx_v ▸ hdef1) (hnx_v ▸ hsx_v ▸ hdef2) (hnx_v ▸ hsx_v ▸ hdef3)
      (by omega) hok1 hok2 hok3
  · have hnx_v : nx = 27432421875 := by rw [hnx_def]; norm_num
    have hsx_v : sig nx = 54564425188 := by rw [hsig_nx, hs35, hs17, sig_prime_pow 5 8 (by decide)]; norm_num [Finset.sum_range_succ]
    exact checkP1_spec primesAll checkP1_e8 pairwise_primesAll (fun _ => mem_primesAll_ge101) (fun _ => mem_primesAll_le)
      hmem1 hcov1 hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha1 ha2 ha3 ha4
      (hnx_v ▸ hbound') (hnx_v ▸ hsx_v ▸ hsig_eq) (hnx_v ▸ hsx_v ▸ hdef1) (hnx_v ▸ hsx_v ▸ hdef2) (hnx_v ▸ hsx_v ▸ hdef3)
      (by omega) hok1 hok2 hok3
  · have hnx_v : nx = 685810546875 := by rw [hnx_def]; norm_num
    have hsx_v : sig nx = 1364111300188 := by rw [hsig_nx, hs35, hs17, sig_prime_pow 5 10 (by decide)]; norm_num [Finset.sum_range_succ]
    exact checkP1_spec primesAll checkP1_e10 pairwise_primesAll (fun _ => mem_primesAll_ge101) (fun _ => mem_primesAll_le)
      hmem1 hcov1 hp1 hp1o hp2 hp2o hp3 hp3o hp4 hp4o h12 h23 h34 ha1 ha2 ha3 ha4
      (hnx_v ▸ hbound') (hnx_v ▸ hsx_v ▸ hsig_eq) (hnx_v ▸ hsx_v ▸ hdef1) (hnx_v ▸ hsx_v ▸ hdef2) (hnx_v ▸ hsx_v ▸ hdef3)
      (by omega) hok1 hok2 hok3

end ProofH3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3.H3 :=
  ProofH3.h3_proof
