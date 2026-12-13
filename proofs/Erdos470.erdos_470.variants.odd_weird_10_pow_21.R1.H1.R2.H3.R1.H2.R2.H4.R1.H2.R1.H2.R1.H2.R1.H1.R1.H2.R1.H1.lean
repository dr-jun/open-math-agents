import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! Proof of step H1 for Erdos 470 odd weird numbers below 10^21 with 3^3, 7^1, 13^4 fixed. -/

namespace Erdos470Step

def m3C : ℕ := 5398029
def s3C : ℕ := 9901120
def u3C : ℕ := 4503091
def bound21 : ℕ := 1000000000000000000000

def ppSigma (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * ppSigma p e

lemma ppSigma_succ_add (p e : ℕ) : ppSigma p (e + 1) = ppSigma p e + p ^ (e + 1) := by
  induction e with
  | zero => simp [ppSigma]
  | succ k ih =>
    calc
      ppSigma p (k + 2) = 1 + p * ppSigma p (k + 1) := rfl
      _ = 1 + p * (ppSigma p k + p ^ (k + 1)) := by rw [ih]
      _ = (1 + p * ppSigma p k) + p * p ^ (k + 1) := by ring
      _ = ppSigma p (k + 1) + p ^ (k + 2) := by rw [← Nat.pow_succ']; rfl

lemma ppSigma_eq_range (p e : ℕ) : ppSigma p e = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  induction e with
  | zero => simp [ppSigma]
  | succ k ih => rw [ppSigma_succ_add, ih, ← Finset.sum_range_succ]

lemma ppSigma_pos (p e : ℕ) : 0 < ppSigma p e := by
  cases e with
  | zero => simp [ppSigma]
  | succ k => simp [ppSigma]

lemma ppSigma_ge_pow (p e : ℕ) : p ^ e ≤ ppSigma p e := by
  cases e with
  | zero => simp [ppSigma]
  | succ k =>
    rw [ppSigma_succ_add]
    exact Nat.le_add_left _ _

lemma ppSigma_ge_add_one {p e : ℕ} (he : 0 < e) : p + 1 ≤ ppSigma p e := by
  cases e with
  | zero => omega
  | succ k =>
    have hpos : 1 ≤ ppSigma p k := ppSigma_pos p k
    calc
      p + 1 = 1 + p * 1 := by ring
      _ ≤ 1 + p * ppSigma p k := by gcongr
      _ = ppSigma p (k + 1) := rfl

lemma ppSigma_mul_sub_one_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    ppSigma p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp [ppSigma]
    omega
  | succ k ih =>
    calc
      ppSigma p (k + 1) * (p - 1) + 1 = (1 + p * ppSigma p k) * (p - 1) + 1 := rfl
      _ = (p - 1 + 1) + p * (ppSigma p k * (p - 1)) := by ring
      _ = p * 1 + p * (ppSigma p k * (p - 1)) := by omega
      _ = p * (ppSigma p k * (p - 1) + 1) := by ring
      _ = p * p ^ (k + 1) := by rw [ih]
      _ = p ^ (k + 2) := by rw [← Nat.pow_succ']

lemma ppSigma_mul_sub_one_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    ppSigma p e * (p - 1) < p * p ^ e := by
  have h := ppSigma_mul_sub_one_add_one hp e
  rw [Nat.pow_succ'] at h
  omega

lemma ppSigma_mul_le_of_le {p e a : ℕ} (ha : 2 ≤ a) (hap : a ≤ p) :
    ppSigma p e * (a - 1) < a * p ^ e := by
  have h1 := ppSigma_mul_sub_one_lt (by omega : 1 ≤ p) e
  have ha1 : 0 < a - 1 := by omega
  have h2 : ppSigma p e * (p - 1) * (a - 1) < p * p ^ e * (a - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 ha1
  obtain ⟨qa, hqa⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hap
  have h3 : p * (a - 1) ≤ a * (p - 1) := by
    rw [hd, hqa, show qa + 2 + d - 1 = qa + 1 + d by omega, show qa + 2 - 1 = qa + 1 by omega]
    nlinarith
  have h4 : ppSigma p e * (a - 1) * (p - 1) < (a * p ^ e) * (p - 1) := by
    calc
      ppSigma p e * (a - 1) * (p - 1) = ppSigma p e * (p - 1) * (a - 1) := by ring
      _ < p * p ^ e * (a - 1) := h2
      _ = (p * (a - 1)) * p ^ e := by ring
      _ ≤ (a * (p - 1)) * p ^ e := Nat.mul_le_mul_right (p ^ e) h3
      _ = (a * p ^ e) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h4

lemma sigma_mul_prime_pow {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    ∑ d ∈ (m * p ^ e).divisors, d = (∑ d ∈ m.divisors, d) * ppSigma p e := by
  have hcop : Nat.Coprime m (p ^ e) := Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_apply, pow_one] at hmul
  rw [hmul]
  congr 1
  have hpp := ArithmeticFunction.sigma_apply_prime_pow hp (k := 1) (i := e)
  simp only [ArithmeticFunction.sigma_apply, mul_one, pow_one] at hpp
  rw [hpp, ← ppSigma_eq_range]

lemma sigma_m3C : ∑ d ∈ m3C.divisors, d = s3C := by
  have hm3 : m3C = 1 * 3 ^ 3 * 7 ^ 1 * 13 ^ 4 := by decide
  rw [hm3]
  have hs1 : ∑ d ∈ (1 * 3 ^ 3).divisors, d = 1 * ppSigma 3 3 := by
    rw [sigma_mul_prime_pow (by decide) (by decide)]
    decide
  have hs2 : ∑ d ∈ (1 * 3 ^ 3 * 7 ^ 1).divisors, d = 1 * ppSigma 3 3 * ppSigma 7 1 := by
    rw [sigma_mul_prime_pow (by decide) (by decide), hs1]
  have hs3 : ∑ d ∈ (1 * 3 ^ 3 * 7 ^ 1 * 13 ^ 4).divisors, d =
      1 * ppSigma 3 3 * ppSigma 7 1 * ppSigma 13 4 := by
    rw [sigma_mul_prime_pow (by decide) (by decide), hs2]
  rw [hs3]
  decide

lemma sigma_lt_two_mul_of_deficient {d : ℕ} (hd : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hdiv : ∑ x ∈ d.divisors, x = ∑ x ∈ d.properDivisors, x + d :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdef : ∑ x ∈ d.properDivisors, x < d := hd
  omega

lemma two_mul_lt_sigma_of_abundant {n : ℕ} (hn : n.Abundant) :
    2 * n < ∑ x ∈ n.divisors, x := by
  have hdiv : ∑ x ∈ n.divisors, x = ∑ x ∈ n.properDivisors, x + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : n < ∑ x ∈ n.properDivisors, x := hn
  omega

lemma pseudoperfect_of_sub_sigma {n : ℕ} (hn : 0 < n) (hAb : n.Abundant)
    {t : Finset ℕ} (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = (∑ d ∈ n.divisors, d) - 2 * n) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiv : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hAb' : n < ∑ d ∈ n.properDivisors, d := hAb
  have hsdiff := Finset.sum_sdiff (f := fun d => d) ht
  omega

def badLow (t : ℕ) : Bool := t == 2 || t == 5 || t == 6 || t == 15 || t == 18

lemma badLow_ge19 {t : ℕ} (ht : 19 ≤ t) : badLow t = false := by
  simp [badLow]
  omega

lemma exists_good_three (b : ℕ) :
    badLow b = false ∨ badLow (b - 1) = false ∨ badLow (b - 2) = false := by
  simp [badLow]
  omega

def GoodSym (D : Finset ℕ) (U : ℕ) : Prop :=
  (∑ d ∈ D, d = U) ∧
    ∀ t : ℕ, t ≤ U → badLow t = false → badLow (U - t) = false →
      ∃ s ⊆ D, ∑ d ∈ s, d = t

lemma goodSym_insert {D : Finset ℕ} {U d : ℕ} (hG : GoodSym D U) (hd : d ∉ D)
    (hgap : d + 37 ≤ U) : GoodSym (insert d D) (U + d) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_insert hd, hG.1, Nat.add_comm]
  · intro t ht h1 h2
    by_cases hlow : t ≤ U - 19
    · have hUsub : badLow (U - t) = false := badLow_ge19 (by omega)
      obtain ⟨s, hsD, hsum⟩ := hG.2 t (by omega) h1 hUsub
      exact ⟨s, Finset.Subset.trans hsD (Finset.subset_insert _ _), hsum⟩
    · by_cases hhigh : U + d - t ≤ 18
      · have hcomp_le : U + d - t ≤ U := by omega
        have hcomp_sub : badLow (U - (U + d - t)) = false := badLow_ge19 (by omega)
        obtain ⟨s, hsD, hsum⟩ := hG.2 (U + d - t) hcomp_le h2 hcomp_sub
        have hsI : s ⊆ insert d D := Finset.Subset.trans hsD (Finset.subset_insert _ _)
        refine ⟨insert d D \ s, Finset.sdiff_subset, ?_⟩
        have hsdiff := Finset.sum_sdiff (f := fun x => x) hsI
        rw [Finset.sum_insert hd, hG.1] at hsdiff
        omega
      · have htd : d + 19 ≤ t := by omega
        have htm : 19 ≤ t - d := by omega
        have htu : t - d ≤ U - 19 := by omega
        have hbad1 : badLow (t - d) = false := badLow_ge19 htm
        have hbad2 : badLow (U - (t - d)) = false := badLow_ge19 (by omega)
        obtain ⟨s, hsD, hsum⟩ := hG.2 (t - d) (by omega) hbad1 hbad2
        have hdns : d ∉ s := fun h => hd (hsD h)
        refine ⟨insert d s, Finset.insert_subset_insert d hsD, ?_⟩
        rw [Finset.sum_insert hdns, hsum]
        omega

lemma goodSym_addMul {D_U D_V : Finset ℕ} {U V p : ℕ}
    (hGU : GoodSym D_U U) (hGV : GoodSym D_V V)
    (hdisj : Disjoint D_U (D_V.image (· * p)))
    (hp : 2 ≤ p) (hgap : 3 * p + 38 ≤ U) (hUV : U ≤ V) :
    GoodSym (D_U ∪ D_V.image (· * p)) (U + p * V) := by
  have hsumW : ∑ x ∈ D_U ∪ D_V.image (· * p), x = U + p * V := by
    rw [Finset.sum_union hdisj, hGU.1]
    have hinj : Function.Injective (· * p) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_right (by omega) hab
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have hmul : ∑ x ∈ D_V, x * p = (∑ x ∈ D_V, x) * p := by rw [← Finset.sum_mul]
    rw [hmul, hGV.1, Nat.mul_comm]
  have half : ∀ t : ℕ, 2 * t ≤ U + p * V → badLow t = false → badLow (U + p * V - t) = false →
      ∃ s ⊆ D_U ∪ D_V.image (· * p), ∑ x ∈ s, x = t := by
    intro t ht h1 h2
    by_cases hlow : t ≤ U - 19
    · have hUsub : badLow (U - t) = false := badLow_ge19 (by omega)
      obtain ⟨s, hsU, hsum⟩ := hGU.2 t (by omega) h1 hUsub
      exact ⟨s, Finset.Subset.trans hsU Finset.subset_union_left, hsum⟩
    · have ht' : 3 * p + 20 ≤ t := by omega
      set bhi := (t - 19) / p
      have hbhi_ge3 : 3 ≤ bhi := by
        have ht19' : 3 * p ≤ t - 19 := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr ht19'
      have hbhi_mul : bhi * p ≤ t - 19 := Nat.div_mul_le_self (t - 19) p
      have ht_lt : t - 19 < (bhi + 1) * p := by
        have hlt := Nat.lt_mul_div_succ (t - 19) (by omega : 0 < p)
        rw [Nat.mul_comm p _] at hlt
        exact hlt
      have hbhi_le : bhi ≤ V - 19 := by
        have hV38 : 38 ≤ V := by omega
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp
        obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' hV38
        have hmul2 : 2 * (bhi * p) ≤ 2 * (t - 19) := Nat.mul_le_mul_left 2 hbhi_mul
        have hnonneg : V + p * V - 38 ≤ 2 * p * (V - 19) := by
          rw [hq, hv, show v + 38 - 19 = v + 19 by omega,
            show v + 38 + (q + 2) * (v + 38) - 38 = v + (q + 2) * (v + 38) by omega]
          ring_nf
          omega
        have hle2p : 2 * p * bhi ≤ 2 * p * (V - 19) := by
          calc
            2 * p * bhi = 2 * (bhi * p) := by ring
            _ ≤ 2 * (t - 19) := hmul2
            _ ≤ U + p * V - 38 := by omega
            _ ≤ V + p * V - 38 := by omega
            _ ≤ 2 * p * (V - 19) := hnonneg
        exact Nat.le_of_mul_le_mul_left hle2p (by omega)
      have hpick : ∃ b : ℕ, bhi - 2 ≤ b ∧ b ≤ bhi ∧ badLow b = false := by
        rcases exists_good_three bhi with h | h | h
        · exact ⟨bhi, by omega, le_rfl, h⟩
        · exact ⟨bhi - 1, by omega, by omega, h⟩
        · exact ⟨bhi - 2, le_rfl, by omega, h⟩
      obtain ⟨b, hb_lo, hb_hi, hb_good⟩ := hpick
      have hpb_le : p * b ≤ t - 19 := by
        calc
          p * b ≤ p * bhi := Nat.mul_le_mul_left p hb_hi
          _ = bhi * p := Nat.mul_comm _ _
          _ ≤ t - 19 := hbhi_mul
      have ht_lt_b : t - 19 < p * b + 3 * p := by
        have h1' : (bhi + 1) * p ≤ (b + 3) * p := Nat.mul_le_mul_right p (by omega)
        calc
          t - 19 < (bhi + 1) * p := ht_lt
          _ ≤ (b + 3) * p := h1'
          _ = p * b + 3 * p := by ring
      set a := t - p * b
      have ha_lo : 19 ≤ a := by omega
      have ha_hi : a ≤ U - 19 := by omega
      have ha_good : badLow a = false := badLow_ge19 ha_lo
      have ha_comp : badLow (U - a) = false := badLow_ge19 (by omega)
      have hb_comp : badLow (V - b) = false := badLow_ge19 (by omega)
      obtain ⟨sU, hsU, hsumU⟩ := hGU.2 a (by omega) ha_good ha_comp
      obtain ⟨sV, hsV, hsumV⟩ := hGV.2 b (by omega) hb_good hb_comp
      refine ⟨sU ∪ sV.image (· * p), Finset.union_subset_union hsU (Finset.image_subset_image hsV), ?_⟩
      have hdisj' : Disjoint sU (sV.image (· * p)) :=
        hdisj.mono hsU (Finset.image_subset_image hsV)
      have hinj : Function.Injective (· * p) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_right (by omega) hxy
      rw [Finset.sum_union hdisj', Finset.sum_image (fun x _ y _ h => hinj h)]
      have hmul : ∑ x ∈ sV, x * p = (∑ x ∈ sV, x) * p := by rw [← Finset.sum_mul]
      rw [hsumU, hmul, hsumV, Nat.mul_comm b p]
      omega
  refine ⟨hsumW, ?_⟩
  intro t ht h1 h2
  by_cases hhalf : 2 * t ≤ U + p * V
  · exact half t hhalf h1 h2
  · obtain ⟨s', hs', hsum'⟩ := half (U + p * V - t) (by omega) h2 (by
      have : U + p * V - (U + p * V - t) = t := by omega
      rw [this]
      exact h1)
    refine ⟨(D_U ∪ D_V.image (· * p)) \ s', Finset.sdiff_subset, ?_⟩
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hs'
    rw [hsumW, hsum'] at hsdiff
    omega

def mulLayer (D : Finset ℕ) (p : ℕ) : ℕ → Finset ℕ
  | 0 => D
  | k + 1 => D ∪ (mulLayer D p k).image (· * p)

lemma mulLayer_subset_properDivisors {D : Finset ℕ} {m p : ℕ}
    (hD : ∀ d ∈ D, d ∈ m.properDivisors) (hp : 2 ≤ p) :
    ∀ e d, d ∈ mulLayer D p e → d ∈ (m * p ^ e).properDivisors := by
  intro e
  induction e with
  | zero =>
    intro d hd
    simpa [mulLayer] using hD d hd
  | succ k ih =>
    intro d hd
    simp only [mulLayer, Finset.mem_union, Finset.mem_image] at hd
    rcases hd with hdD | ⟨y, hy, rfl⟩
    · have hdm := Nat.mem_properDivisors.mp (hD d hdD)
      have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hlt : d < m * p ^ (k + 1) := by
        calc
          d < m := hdm.2
          _ = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * p ^ (k + 1) := Nat.mul_le_mul_left m hpow
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm.1 _, hlt⟩
    · have hym := Nat.mem_properDivisors.mp (ih y hy)
      have hdvd : y * p ∣ m * p ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        exact mul_dvd_mul_right hym.1 p
      have hlt : y * p < m * p ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hym.2 (by omega)
      exact Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩

lemma goodSym_mulLayer {D : Finset ℕ} {U m p : ℕ}
    (hD : ∀ d ∈ D, d ∈ m.properDivisors) (hG : GoodSym D U)
    (hp : 2 ≤ p) (hnd : ¬ p ∣ m) (hgap : 3 * p + 38 ≤ U) :
    ∀ e : ℕ, GoodSym (mulLayer D p e) (U * ppSigma p e) := by
  intro e
  induction e with
  | zero => simpa [mulLayer, ppSigma] using hG
  | succ k ih =>
    have hdisj : Disjoint D ((mulLayer D p k).image (· * p)) := by
      rw [Finset.disjoint_left]
      intro z hzD hzIm
      rw [Finset.mem_image] at hzIm
      rcases hzIm with ⟨y, _, rfl⟩
      have hzd : y * p ∣ m := (Nat.mem_properDivisors.mp (hD (y * p) hzD)).1
      exact hnd (dvd_trans (dvd_mul_left p y) hzd)
    have hUV : U ≤ U * ppSigma p k := Nat.le_mul_of_pos_right U (ppSigma_pos p k)
    have hadd := goodSym_addMul hG ih hdisj hp hgap hUV
    have hmul : U + p * (U * ppSigma p k) = U * ppSigma p (k + 1) := by
      calc
        U + p * (U * ppSigma p k) = U * (1 + p * ppSigma p k) := by ring
        _ = U * ppSigma p (k + 1) := rfl
    rwa [hmul] at hadd

def allNatRange (f : ℕ → Bool) (lo len : ℕ) : ℕ → Bool
  | 0 => len == 0
  | d + 1 =>
    if len == 0 then true
    else if len == 1 then f lo
    else
      let half := len / 2
      allNatRange f lo half d && allNatRange f (lo + half) (len - half) d

lemma allNatRange_sound (f : ℕ → Bool) (lo len d : ℕ)
    (h : allNatRange f lo len d = true) : ∀ k, k < len → f (lo + k) = true := by
  induction d generalizing lo len with
  | zero =>
    intro k hk
    simp only [allNatRange, beq_iff_eq] at h
    omega
  | succ d ih =>
    intro k hk
    dsimp only [allNatRange] at h
    split_ifs at h with h0 h1
    · have : len = 0 := beq_iff_eq.mp h0
      omega
    · have : len = 1 := beq_iff_eq.mp h1
      have : k = 0 := by omega
      subst this
      simpa using h
    · rw [Bool.and_eq_true] at h
      by_cases hk_lt : k < len / 2
      · exact ih lo (len / 2) h.1 k hk_lt
      · have hres := ih (lo + len / 2) (len - len / 2) h.2 (k - len / 2) (by omega)
        have hidx : lo + len / 2 + (k - len / 2) = lo + k := by omega
        rwa [hidx] at hres

def listB1 : List ℕ := [1, 3, 7, 9, 13, 21, 27, 39, 63, 91, 117, 189, 273, 351, 819]
def extra24 : List ℕ :=
  [169, 507, 1183, 1521, 2457, 3549, 4563, 10647,
   2197, 6591, 15379, 19773, 31941, 46137, 59319, 138411,
   28561, 85683, 199927, 257049, 415233, 599781, 771147, 1799343]

def bitmaskReachR : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := bitmaskReachR ds
    m ||| (m <<< d)

lemma zero_testBit (k : ℕ) : (0 : ℕ).testBit k = false := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.testBit_succ, Nat.zero_div]
    exact ih

lemma one_testBit_eq_true {t : ℕ} (h : (1 : ℕ).testBit t = true) : t = 0 := by
  cases t with
  | zero => rfl
  | succ k =>
    rw [Nat.testBit_succ, show (1 : ℕ) / 2 = 0 by decide, zero_testBit] at h
    exact absurd h Bool.false_ne_true

lemma bitmaskReachR_sound (xs : List ℕ) (hnodup : xs.Nodup) :
    ∀ t : ℕ, (bitmaskReachR xs).testBit t = true → ∃ s ⊆ xs.toFinset, ∑ x ∈ s, x = t := by
  induction xs with
  | nil =>
    intro t ht
    have := one_testBit_eq_true ht
    subst this
    exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
  | cons d ds ih =>
    intro t ht
    rw [List.nodup_cons] at hnodup
    have hd_not : d ∉ ds.toFinset := by simpa using hnodup.1
    dsimp only [bitmaskReachR] at ht
    rw [Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with hm | hsh
    · obtain ⟨s, hs, hsum⟩ := ih hnodup.2 t hm
      exact ⟨s, Finset.Subset.trans hs (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _), hsum⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsh
      obtain ⟨s, hs, hsum⟩ := ih hnodup.2 (t - d) hsh.2
      have hds : d ∉ s := fun h => hd_not (hs h)
      refine ⟨insert d s, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert d hs
      · rw [Finset.sum_insert hds, hsum]
        omega

lemma sum_toFinset_of_nodup (xs : List ℕ) (h : xs.Nodup) : ∑ d ∈ xs.toFinset, d = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), List.sum_cons, ih h.2]

def okExtras (curU : ℕ) (seen : List ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    !(seen.contains d) && decide (d + 37 ≤ curU) && okExtras (curU + d) (d :: seen) ds

lemma goodSym_extras (xs : List ℕ) :
    ∀ (D : Finset ℕ) (U : ℕ) (seen : List ℕ),
      GoodSym D U → (∀ x ∈ D, x ∈ seen) → okExtras U seen xs = true →
      GoodSym (D ∪ xs.toFinset) (U + xs.sum) := by
  induction xs with
  | nil =>
    intro D U _ hG _ _
    simpa using hG
  | cons d ds ih =>
    intro D U seen hG hseen hok
    dsimp only [okExtras] at hok
    rw [Bool.and_eq_true, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hnot, hgap⟩, hrest⟩
    have hnot' : ¬ (d ∈ seen) := by
      simpa [List.contains_iff_mem] using hnot
    have hd_notD : d ∉ D := fun h => hnot' (hseen d h)
    have hgap' : d + 37 ≤ U := decide_eq_true_eq.mp hgap
    have hG' := goodSym_insert hG hd_notD hgap'
    have hseen' : ∀ x ∈ insert d D, x ∈ d :: seen := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxD
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem d (hseen x hxD)
    have hih := ih (insert d D) (U + d) (d :: seen) hG' hseen' hrest
    have hset : D ∪ (d :: ds).toFinset = insert d D ∪ ds.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    have hsum : U + (d :: ds).sum = U + d + ds.sum := by
      rw [List.sum_cons, Nat.add_assoc]
    rw [hset, hsum]
    exact hih

def m3D : Finset ℕ := listB1.toFinset ∪ extra24.toFinset

lemma listB1_goodSym : GoodSym listB1.toFinset 2023 := by
  have hnodup : listB1.Nodup := by decide
  have hsumL : listB1.sum = 2023 := by decide
  have hmask :
      allNatRange (fun t => badLow t || badLow (2023 - t) || (bitmaskReachR listB1).testBit t)
        0 2024 12 = true := by decide
  refine ⟨?_, ?_⟩
  · rw [sum_toFinset_of_nodup listB1 hnodup, hsumL]
  · intro t ht h1 h2
    have hm := allNatRange_sound _ 0 2024 12 hmask t (by omega)
    rw [Nat.zero_add, h1, h2, Bool.false_or, Bool.false_or] at hm
    exact bitmaskReachR_sound listB1 hnodup t hm

lemma m3D_goodSym : GoodSym m3D u3C := by
  have hok : okExtras 2023 listB1 extra24 = true := by decide
  have hsum : 2023 + extra24.sum = u3C := by decide
  have hg := goodSym_extras extra24 listB1.toFinset 2023 listB1 listB1_goodSym
    (fun x hx => List.mem_toFinset.mp hx) hok
  rwa [hsum] at hg

lemma m3D_properDivisors : ∀ d ∈ m3D, d ∈ m3C.properDivisors := by
  have hb1 : listB1.all (fun d => 0 < d && d < m3C && m3C % d == 0) = true := by decide
  have he2 : extra24.all (fun d => 0 < d && d < m3C && m3C % d == 0) = true := by decide
  intro d hd
  rw [m3D, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
  have hcheck : (0 < d ∧ d < m3C) ∧ m3C % d = 0 := by
    rcases hd with hd1 | hd2
    · have h := List.all_eq_true.mp hb1 d hd1
      simpa using h
    · have h := List.all_eq_true.mp he2 d hd2
      simpa using h
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hcheck.2, hcheck.1.2⟩

lemma prime_mod_ne_zero {q d : ℕ} (hq : q.Prime) (hd1 : 1 < d) (hdq : d < q) : q % d ≠ 0 := by
  intro hmod
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

lemma prime_not_dvd_mul {p m q e : ℕ} (hp : p.Prime) (hq0 : 0 < q) (hqp : q < p) (hm : ¬ p ∣ m) :
    ¬ p ∣ m * q ^ e := by
  intro h
  rcases hp.dvd_mul.mp h with hpm | hpq
  · exact hm hpm
  · exact absurd (Nat.le_of_dvd hq0 (hp.dvd_of_dvd_pow hpq)) (by omega)

lemma m3_coprime_prime {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) : ¬ p ∣ m3C := by
  have hm3 : m3C = 3 ^ 3 * 7 * 13 ^ 4 := by decide
  rw [hm3]
  intro h
  rcases hp.dvd_mul.mp h with h1 | h13
  · rcases hp.dvd_mul.mp h1 with h3 | h7
    · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3)) (by omega)
    · exact absurd (Nat.le_of_dvd (by decide) h7) (by omega)
  · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h13)) (by omega)

lemma ge23_of_ge19 {p4 p5 : ℕ} (hp4 : 19 ≤ p4) (h45 : p4 + 2 ≤ p5) (hp5 : p5.Prime) : 23 ≤ p5 := by
  by_contra h
  have : p5 = 21 ∨ p5 = 22 := by omega
  rcases this with rfl | rfl <;> exact absurd hp5 (by decide)

lemma ge29_of_ge23 {p5 p6 : ℕ} (hp5 : 23 ≤ p5) (h56 : p5 + 2 ≤ p6) (hp6 : p6.Prime) : 29 ≤ p6 := by
  by_contra h
  have : p6 = 25 ∨ p6 = 26 ∨ p6 = 27 ∨ p6 = 28 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact absurd hp6 (by decide)

lemma ge31_of_ge29 {p6 p7 : ℕ} (hp6 : 29 ≤ p6) (h67 : p6 + 2 ≤ p7) : 31 ≤ p7 := by omega

lemma contra_of_prime_lowers {p4 p5 p6 p7 e4 e5 e6 e7 a4 a5 a6 a7 : ℕ}
    (hs7 : 2 * (m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      s3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7)
    (ha4 : 2 ≤ a4) (hp4 : a4 ≤ p4)
    (ha5 : 2 ≤ a5) (hp5 : a5 ≤ p5)
    (ha6 : 2 ≤ a6) (hp6 : a6 ≤ p6)
    (ha7 : 2 ≤ a7) (hp7 : a7 ≤ p7)
    (hnum : s3C * a4 * a5 * a6 * a7 ≤
      2 * m3C * (a4 - 1) * (a5 - 1) * (a6 - 1) * (a7 - 1)) : False := by
  have h4 := ppSigma_mul_le_of_le ha4 hp4 (e := e4)
  have h5 := ppSigma_mul_le_of_le ha5 hp5 (e := e5)
  have h6 := ppSigma_mul_le_of_le ha6 hp6 (e := e6)
  have h7 := ppSigma_mul_le_of_le ha7 hp7 (e := e7)
  have h4' : ppSigma p4 e4 * (a4 - 1) ≤ a4 * p4 ^ e4 := h4.le
  have h5' : ppSigma p5 e5 * (a5 - 1) ≤ a5 * p5 ^ e5 := h5.le
  have h6' : ppSigma p6 e6 * (a6 - 1) ≤ a6 * p6 ^ e6 := h6.le
  have h7' : ppSigma p7 e7 * (a7 - 1) ≤ a7 * p7 ^ e7 := h7.le
  set c := (a4 - 1) * (a5 - 1) * (a6 - 1) * (a7 - 1)
  have hc : 0 < c := by
    have : 0 < a4 - 1 := by omega
    have : 0 < a5 - 1 := by omega
    have : 0 < a6 - 1 := by omega
    have : 0 < a7 - 1 := by omega
    positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs7 hc
  have hlhs : 2 * (m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * c =
      (2 * m3C * (a4 - 1) * (a5 - 1) * (a6 - 1) * (a7 - 1)) *
        (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
    dsimp [c]; ring
  have hrhs1 : s3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7 * c =
      s3C * (ppSigma p4 e4 * (a4 - 1)) * (ppSigma p5 e5 * (a5 - 1)) *
        (ppSigma p6 e6 * (a6 - 1)) * (ppSigma p7 e7 * (a7 - 1)) := by
    dsimp [c]; ring
  have hrhs2 : s3C * (ppSigma p4 e4 * (a4 - 1)) * (ppSigma p5 e5 * (a5 - 1)) *
      (ppSigma p6 e6 * (a6 - 1)) * (ppSigma p7 e7 * (a7 - 1)) ≤
      s3C * (a4 * p4 ^ e4) * (a5 * p5 ^ e5) * (a6 * p6 ^ e6) * (a7 * p7 ^ e7) := by
    gcongr
  have hrhs3 : s3C * (a4 * p4 ^ e4) * (a5 * p5 ^ e5) * (a6 * p6 ^ e6) * (a7 * p7 ^ e7) =
      (s3C * a4 * a5 * a6 * a7) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by ring
  have hble : (s3C * a4 * a5 * a6 * a7) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤
      (2 * m3C * (a4 - 1) * (a5 - 1) * (a6 - 1) * (a7 - 1)) *
        (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_right _ hnum
  omega

lemma p4_le_41 {p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6) (h67 : p6 + 2 ≤ p7)
    (hs7 : 2 * (m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      s3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) : p4 ≤ 41 := by
  by_contra h
  have hp4_43 : 43 ≤ p4 := by
    by_contra hlt
    have : p4 = 42 := by omega
    subst this
    exact absurd hp4 (by decide)
  have hp5_47 : 47 ≤ p5 := by
    by_contra hlt
    have : p5 = 45 ∨ p5 = 46 := by omega
    rcases this with rfl | rfl <;> exact absurd hp5 (by decide)
  have hp6_53 : 53 ≤ p6 := by
    by_contra hlt
    have : p6 = 49 ∨ p6 = 50 ∨ p6 = 51 ∨ p6 = 52 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd hp6 (by decide)
  have hp7_59 : 59 ≤ p7 := by
    by_contra hlt
    have : p7 = 55 ∨ p7 = 56 ∨ p7 = 57 ∨ p7 = 58 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd hp7 (by decide)
  exact contra_of_prime_lowers hs7 (by omega) hp4_43 (by omega) hp5_47 (by omega) hp6_53
    (by omega) hp7_59 (by norm_num [m3C, s3C])

lemma p5_le_100 {p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : 19 ≤ p4) (h56 : p5 + 2 ≤ p6) (h67 : p6 + 2 ≤ p7)
    (hs7 : 2 * (m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      s3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) : p5 ≤ 100 := by
  by_contra h
  have hp5_101 : 101 ≤ p5 := by omega
  have hp6_103 : 103 ≤ p6 := by omega
  have hp7_105 : 105 ≤ p7 := by omega
  exact contra_of_prime_lowers hs7 (by omega) hp4 (by omega) hp5_101 (by omega) hp6_103
    (by omega) hp7_105 (by norm_num [m3C, s3C])

lemma p6_lt_660000 {m5 p6 p7 e6 e7 : ℕ}
    (hm5 : m3C * 19 * 23 ≤ m5) (h67 : p6 + 2 ≤ p7) (he6 : 0 < e6) (he7 : 0 < e7)
    (hn : m5 * p6 ^ e6 * p7 ^ e7 < bound21) : p6 < 660000 := by
  by_contra h
  have hp6 : 660000 ≤ p6 := by omega
  have hpe6 : 660000 ≤ p6 ^ e6 := le_trans hp6 (Nat.le_self_pow (by omega) p6)
  have hpe7 : p6 + 2 ≤ p7 ^ e7 := le_trans h67 (Nat.le_self_pow (by omega) p7)
  have hmul : (m3C * 19 * 23) * 660000 * 660002 ≤ m5 * p6 ^ e6 * p7 ^ e7 := by
    have h1 : 660002 ≤ p7 ^ e7 := by omega
    gcongr
  have hnum : bound21 ≤ (m3C * 19 * 23) * 660000 * 660002 := by norm_num [m3C, bound21]
  omega

lemma p7_lt_15e9 {m6 p7 e7 : ℕ}
    (hm6 : m3C * 19 * 23 * 29 ≤ m6) (he7 : 0 < e7)
    (hn : m6 * p7 ^ e7 < bound21) : p7 < 15000000000 := by
  by_contra h
  have hp7 : 15000000000 ≤ p7 := by omega
  have hpe7 : 15000000000 ≤ p7 ^ e7 := le_trans hp7 (Nat.le_self_pow (by omega) p7)
  have hmul : (m3C * 19 * 23 * 29) * 15000000000 ≤ m6 * p7 ^ e7 := by gcongr
  have hnum : bound21 ≤ (m3C * 19 * 23 * 29) * 15000000000 := by norm_num [m3C, bound21]
  omega

lemma delta_add_19_le_u7 {p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : 19 ≤ p4) (hp5 : 23 ≤ p5) (hp6 : 29 ≤ p6) (hp7 : 31 ≤ p7)
    (h2n : 2 * (m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      s3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    s3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7 -
      2 * (m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) + 19 ≤
      u3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7 := by
  set P := p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
  set m7 := m3C * P
  set s7 := s3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7
  set u7 := u3C * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7
  have he4 : 1 ≤ p4 ^ e4 := Nat.one_le_pow _ _ (by omega)
  have he5 : 1 ≤ p5 ^ e5 := Nat.one_le_pow _ _ (by omega)
  have he6 : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ (by omega)
  have he7 : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ (by omega)
  have hs4 : ppSigma p4 e4 * 18 ≤ 19 * p4 ^ e4 := (ppSigma_mul_le_of_le (by omega) hp4).le
  have hs5 : ppSigma p5 e5 * 22 ≤ 23 * p5 ^ e5 := (ppSigma_mul_le_of_le (by omega) hp5).le
  have hs6 : ppSigma p6 e6 * 28 ≤ 29 * p6 ^ e6 := (ppSigma_mul_le_of_le (by omega) hp6).le
  have hs7 : ppSigma p7 e7 * 30 ≤ 31 * p7 ^ e7 := (ppSigma_mul_le_of_le (by omega) hp7).le
  have hs7_ub : s7 * 332640 ≤ (s3C * 392863) * P := by
    calc
      s7 * 332640 = s3C * (ppSigma p4 e4 * 18) * (ppSigma p5 e5 * 22) *
          (ppSigma p6 e6 * 28) * (ppSigma p7 e7 * 30) := by dsimp [s7]; ring
      _ ≤ s3C * (19 * p4 ^ e4) * (23 * p5 ^ e5) * (29 * p6 ^ e6) * (31 * p7 ^ e7) := by gcongr
      _ = (s3C * 392863) * P := by dsimp [P]; ring
  have hu7_lb : u3C * P ≤ u7 := by
    have h4 := ppSigma_ge_pow p4 e4
    have h5 := ppSigma_ge_pow p5 e5
    have h6 := ppSigma_ge_pow p6 e6
    have h7 := ppSigma_ge_pow p7 e7
    calc
      u3C * P = u3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by dsimp [P]; ring
      _ ≤ u7 := by dsimp [u7]; gcongr
  have hP1 : 1 ≤ P := by
    dsimp [P]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos he4 he5) he6) he7
  have hm7_eq : m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 = m7 := by dsimp [m7, P]; ring
  rw [hm7_eq] at h2n ⊢
  have hcoeff : s3C * 392863 + 19 * 332640 ≤ (u3C + 2 * m3C) * 332640 := by norm_num [s3C, u3C, m3C]
  have hcomp : s7 * 332640 + 19 * 332640 ≤ (u7 + 2 * m7) * 332640 := by
    calc
      s7 * 332640 + 19 * 332640 ≤ (s3C * 392863) * P + 19 * 332640 * P :=
        Nat.add_le_add hs7_ub (Nat.le_mul_of_pos_right _ hP1)
      _ = (s3C * 392863 + 19 * 332640) * P := by ring
      _ ≤ ((u3C + 2 * m3C) * 332640) * P := Nat.mul_le_mul_right P hcoeff
      _ = (u3C * P + 2 * m7) * 332640 := by dsimp [m7]; ring
      _ ≤ (u7 + 2 * m7) * 332640 := by gcongr
  have hcomp' : (s7 + 19) * 332640 ≤ (u7 + 2 * m7) * 332640 := by
    calc
      (s7 + 19) * 332640 = s7 * 332640 + 19 * 332640 := by ring
      _ ≤ (u7 + 2 * m7) * 332640 := hcomp
  have hs19 : s7 + 19 ≤ u7 + 2 * m7 := Nat.le_of_mul_le_mul_right hcomp' (by positivity)
  have hrew : s7 - 2 * m7 + 19 + 2 * m7 = s7 + 19 := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel h2n.le]
  exact Nat.le_of_add_le_add_right (hrew ▸ hs19)

lemma prime_19_41 {p : ℕ} (hp : p.Prime) (hlo : 19 ≤ p) (hhi : p ≤ 41) :
    p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 := by
  have hall :
      allNatRange
        (fun x => !(19 ≤ x) || !Nat.Prime x || x == 19 || x == 23 || x == 29 || x == 31 || x == 37 || x == 41)
        0 42 7 = true := by decide
  have h := allNatRange_sound _ 0 42 7 hall p (by omega)
  rw [Nat.zero_add] at h
  simpa [hp, hlo, or_assoc] using h

lemma delta_mod_four_eq_two {n s : ℕ} (hodd : Odd n) (hdvd : 4 ∣ s) (h2n : 2 * n < s) :
    (s - 2 * n) % 4 = 2 := by
  rcases hodd with ⟨k, rfl⟩
  rcases hdvd with ⟨q, rfl⟩
  omega

lemma ne_5_15_of_mod_4_eq_2 {d : ℕ} (h : d % 4 = 2) : d ≠ 5 ∧ d ≠ 15 := by omega

def isDeltaBad (d : ℕ) : Bool := d == 2 || d == 6 || d == 18

def coprimeSmall (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 && x % 11 != 0 && x % 13 != 0 && x % 17 != 0

lemma coprimeSmall_of_prime {q : ℕ} (hq : q.Prime) (hq19 : 19 ≤ q) : coprimeSmall q = true := by
  dsimp [coprimeSmall]
  have h2 : q % 2 ≠ 0 := prime_mod_ne_zero hq (by decide) (by omega)
  have h3 : q % 3 ≠ 0 := prime_mod_ne_zero hq (by decide) (by omega)
  have h5 : q % 5 ≠ 0 := prime_mod_ne_zero hq (by decide) (by omega)
  have h7 : q % 7 ≠ 0 := prime_mod_ne_zero hq (by decide) (by omega)
  have h11 : q % 11 ≠ 0 := prime_mod_ne_zero hq (by decide) (by omega)
  have h13 : q % 13 ≠ 0 := prime_mod_ne_zero hq (by decide) (by omega)
  have h17 : q % 17 ≠ 0 := prime_mod_ne_zero hq (by decide) (by omega)
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩

def fastCap (m5 : ℕ) : ℕ :=
  if 100000000000000000 ≤ m5 then 100
  else if 10000000000000000 ≤ m5 then 320
  else if 1000000000000000 ≤ m5 then 1000
  else if 100000000000000 ≤ m5 then 3200
  else if 50000000000000 ≤ m5 then 4500
  else if 10000000000000 ≤ m5 then 10000
  else if 1000000000000 ≤ m5 then 32000
  else 660000

lemma p6_le_fastCap {m5 p6 : ℕ} (hm5 : m3C * 19 * 23 ≤ m5)
    (hm5p6 : m5 * p6 * (p6 + 2) < bound21) : p6 ≤ fastCap m5 := by
  dsimp [fastCap]
  by_contra hgt
  split_ifs at hgt with h1 h2 h3 h4 h5 h6 h7
  · have : 101 ≤ p6 := by omega
    have : 103 ≤ p6 + 2 := by omega
    have hmul : 100000000000000000 * 101 * 103 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ 100000000000000000 * 101 * 103 := by norm_num [bound21]
    omega
  · have : 321 ≤ p6 := by omega
    have : 323 ≤ p6 + 2 := by omega
    have hmul : 10000000000000000 * 321 * 323 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ 10000000000000000 * 321 * 323 := by norm_num [bound21]
    omega
  · have : 1001 ≤ p6 := by omega
    have : 1003 ≤ p6 + 2 := by omega
    have hmul : 1000000000000000 * 1001 * 1003 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ 1000000000000000 * 1001 * 1003 := by norm_num [bound21]
    omega
  · have : 3201 ≤ p6 := by omega
    have : 3203 ≤ p6 + 2 := by omega
    have hmul : 100000000000000 * 3201 * 3203 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ 100000000000000 * 3201 * 3203 := by norm_num [bound21]
    omega
  · have : 4501 ≤ p6 := by omega
    have : 4503 ≤ p6 + 2 := by omega
    have hmul : 50000000000000 * 4501 * 4503 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ 50000000000000 * 4501 * 4503 := by norm_num [bound21]
    omega
  · have : 10001 ≤ p6 := by omega
    have : 10003 ≤ p6 + 2 := by omega
    have hmul : 10000000000000 * 10001 * 10003 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ 10000000000000 * 10001 * 10003 := by norm_num [bound21]
    omega
  · have : 32001 ≤ p6 := by omega
    have : 32003 ≤ p6 + 2 := by omega
    have hmul : 1000000000000 * 32001 * 32003 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ 1000000000000 * 32001 * 32003 := by norm_num [bound21]
    omega
  · have : 660001 ≤ p6 := by omega
    have : 660003 ≤ p6 + 2 := by omega
    have hmul : (m3C * 19 * 23) * 660001 * 660003 ≤ m5 * p6 * (p6 + 2) := by gcongr
    have hnum : bound21 ≤ (m3C * 19 * 23) * 660001 * 660003 := by norm_num [m3C, bound21]
    omega

lemma exp_lt_70 {p e m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (h : m * p ^ e < bound21) : e < 70 := by
  by_contra hge
  have he70 : 70 ≤ e := by omega
  have hpow : 2 ^ 70 ≤ p ^ e := by
    calc
      2 ^ 70 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he70
      _ ≤ p ^ e := Nat.pow_le_pow_left hp e
  have hmul : 2 ^ 70 ≤ m * p ^ e := by
    calc
      2 ^ 70 = 1 * 2 ^ 70 := (Nat.one_mul _).symm
      _ ≤ m * p ^ e := Nat.mul_le_mul hm hpow
  have hnum : bound21 ≤ 2 ^ 70 := by norm_num [bound21]
  omega

def okE7ge2 (m6 s6 p7 pw7 sig7 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if m6 * pw7 < bound21 then
      let delta := s6 * sig7 - 2 * m6 * pw7
      if isDeltaBad delta then false
      else okE7ge2 m6 s6 p7 (pw7 * p7) (sig7 + pw7 * p7) fuel
    else true

def checkP7 (p6 m6 s6 : ℕ) : Bool :=
  let D6 := 2 * m6 - s6
  let ok1 :=
    [2, 6, 18].all fun delta =>
      if s6 > delta && (s6 - delta) % D6 == 0 then
        let p7 := (s6 - delta) / D6
        !(p6 < p7 && p7 % 2 != 0 && m6 * p7 < bound21)
      else true
  let ok2 :=
    if s6 % D6 != 0 then
      let p7 := s6 / D6 + 1
      if p6 < p7 && p7 % 2 != 0 && m6 * (p7 * p7) < bound21 then
        okE7ge2 m6 s6 p7 (p7 * p7) (1 + p7 + p7 * p7) 70
      else true
    else true
  ok1 && ok2

def loopE6 (p6 m5 s5 pw6 sig6 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m6 := m5 * pw6
    if m6 * (p6 + 2) < bound21 then
      let s6 := s5 * sig6
      let okThis := if 2 * m6 > s6 then checkP7 p6 m6 s6 else true
      if okThis then
        loopE6 p6 m5 s5 (pw6 * p6) (sig6 + pw6 * p6) fuel
      else false
    else true

def checkOneP6 (m5 s5 p6 : ℕ) : Bool :=
  if coprimeSmall p6 && m5 * p6 * (p6 + 2) < bound21 &&
      2 * m5 * (p6 - 1) * (p6 + 1) < s5 * p6 * (p6 + 2) then
    loopE6 p6 m5 s5 p6 (1 + p6) 70
  else true

def loopP6Len (p5 m5 s5 : ℕ) : ℕ :=
  let D5 := 2 * m5 - s5
  let p6hi := Nat.min ((2 * s5) / D5 + 1) (fastCap m5)
  if p5 + 2 ≤ p6hi then (p6hi - (p5 + 2)) / 2 + 1 else 0

def loopP6Prop (p5 m5 s5 : ℕ) : Prop :=
  ∀ k, k < loopP6Len p5 m5 s5 → checkOneP6 m5 s5 (p5 + 2 + 2 * k) = true

def loopP6 (p5 m5 s5 : ℕ) : Bool :=
  allNatRange (fun k => checkOneP6 m5 s5 (p5 + 2 + 2 * k)) 0 (loopP6Len p5 m5 s5) 15

def loopE5 (p5 m4 s4 pw5 sig5 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m5 := m4 * pw5
    if m5 * (p5 + 2) * (p5 + 4) < bound21 then
      let s5 := s4 * sig5
      let okThis := if 2 * m5 > s5 then loopP6 p5 m5 s5 else true
      if okThis then
        loopE5 p5 m4 s4 (pw5 * p5) (sig5 + pw5 * p5) fuel
      else false
    else true

def loopP5Range (p5Lo p5Hi m4 s4 : ℕ) : Bool :=
  if p5Lo ≤ p5Hi then
    let len := (p5Hi - p5Lo) / 2 + 1
    allNatRange (fun k =>
      let p5 := p5Lo + 2 * k
      if coprimeSmall p5 && m4 * p5 * (p5 + 2) * (p5 + 4) < bound21 then
        loopE5 p5 m4 s4 p5 (1 + p5) 70
      else true) 0 len 7
  else true

def loopE4Go (p4 eMin eMax e pw4 sig4 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m4 := m3C * pw4
    if e ≤ eMax && m4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < bound21 then
      let s4 := s3C * sig4
      let okThis := if eMin ≤ e then loopP5Range (p4 + 2) 100 m4 s4 else true
      if okThis then
        loopE4Go p4 eMin eMax (e + 1) (pw4 * p4) (sig4 + pw4 * p4) fuel
      else false
    else true

lemma loopP6Prop_of_decide {p5 m5 s5 : ℕ} (h : loopP6 p5 m5 s5 = true) :
    loopP6Prop p5 m5 s5 := by
  intro k hk
  simpa using allNatRange_sound _ 0 (loopP6Len p5 m5 s5) 15 h k hk

lemma loopP6Prop_of_split {p5 m5 s5 d : ℕ}
    (h1 : allNatRange (fun k => checkOneP6 m5 s5 (p5 + 2 + 2 * k)) 0 (loopP6Len p5 m5 s5 / 2) d = true)
    (h2 : allNatRange (fun k => checkOneP6 m5 s5 (p5 + 2 + 2 * k))
      (loopP6Len p5 m5 s5 / 2) (loopP6Len p5 m5 s5 - loopP6Len p5 m5 s5 / 2) d = true) :
    loopP6Prop p5 m5 s5 := by
  intro k hk
  by_cases hlt : k < loopP6Len p5 m5 s5 / 2
  · simpa using allNatRange_sound _ 0 (loopP6Len p5 m5 s5 / 2) d h1 k hlt
  · have hres := allNatRange_sound _ (loopP6Len p5 m5 s5 / 2)
      (loopP6Len p5 m5 s5 - loopP6Len p5 m5 s5 / 2) d h2 (k - loopP6Len p5 m5 s5 / 2) (by omega)
    have hidx : loopP6Len p5 m5 s5 / 2 + (k - loopP6Len p5 m5 s5 / 2) = k := by omega
    rwa [hidx] at hres

lemma sound_okE7ge2 {m6 s6 p7 : ℕ} (hp7 : 2 ≤ p7) :
    ∀ (fuel k pw7 sig7 : ℕ),
      pw7 = p7 ^ k → sig7 = ppSigma p7 k →
      okE7ge2 m6 s6 p7 pw7 sig7 fuel = true →
      ∀ e7 : ℕ, k ≤ e7 → e7 < k + fuel →
      m6 * p7 ^ e7 < bound21 →
      isDeltaBad (s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro k pw7 sig7 _ _ h
    simp [okE7ge2] at h
  | succ fuel ih =>
    intro k pw7 sig7 hpw hsig h e7 hke hlt hbd
    dsimp only [okE7ge2] at h
    by_cases hm6 : m6 * pw7 < bound21
    · rw [if_pos hm6] at h
      by_cases hbad : isDeltaBad (s6 * sig7 - 2 * m6 * pw7) = true
      · rw [if_pos hbad] at h
        exact absurd h Bool.false_ne_true
      · rw [if_neg hbad] at h
        by_cases heq : e7 = k
        · subst heq
          rw [← hpw, ← hsig]
          exact Bool.eq_false_iff.mpr hbad
        · exact ih (k + 1) (pw7 * p7) (sig7 + pw7 * p7)
            (by rw [hpw, Nat.pow_succ])
            (by rw [hsig, hpw, ← Nat.pow_succ, ← ppSigma_succ_add])
            h e7 (by omega) (by omega) hbd
    · have hk_le_e : p7 ^ k ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) hke
      have hge : m6 * pw7 ≤ m6 * p7 ^ e7 := by rw [hpw]; exact Nat.mul_le_mul_left m6 hk_le_e
      omega

lemma sound_checkP7 {p6 m6 s6 p7 e7 : ℕ}
    (hp67 : p6 < p7) (hp7_2 : 2 ≤ p7) (hodd7 : Odd p7) (he7_pos : 0 < e7) (he7_lt : e7 < 72)
    (hD6 : s6 < 2 * m6) (hn_lt : m6 * p7 ^ e7 < bound21)
    (hAb : 2 * (m6 * p7 ^ e7) < s6 * ppSigma p7 e7)
    (hdef7 : 2 ≤ e7 → s6 * (p7 + 1) < 2 * (m6 * p7))
    (hchk : checkP7 p6 m6 s6 = true) :
    isDeltaBad (s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7) = false := by
  dsimp only [checkP7] at hchk
  rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hok1, hok2⟩
  set D6 := 2 * m6 - s6
  have hD6_pos : 0 < D6 := by omega
  have hm6_eq : 2 * m6 = s6 + D6 := by omega
  by_cases he7_one : e7 = 1
  · subst he7_one
    simp only [Nat.pow_one, ppSigma]
    change isDeltaBad (s6 * (1 + p7 * 1) - 2 * m6 * p7) = false
    rw [Nat.mul_one]
    by_contra hbad
    have hbad_t : isDeltaBad (s6 * (1 + p7) - 2 * m6 * p7) = true :=
      Bool.eq_true_of_not_eq_false hbad
    set delta := s6 * (1 + p7) - 2 * m6 * p7
    have hAb1 : 2 * (m6 * p7) < s6 * (1 + p7) := by
      simpa [ppSigma] using hAb
    have hdelta_eq : p7 * D6 + delta = s6 := by
      have h1a : 2 * m6 * p7 = s6 * p7 + p7 * D6 := by rw [hm6_eq]; ring
      have h1b : s6 * (1 + p7) = s6 + s6 * p7 := by ring
      have h1c : 2 * (m6 * p7) = 2 * m6 * p7 := by ring
      dsimp [delta]
      rw [h1c, h1a, h1b] at hAb1
      rw [← h1c, h1c, h1a, h1b]
      omega
    have hlt_s6 : delta < s6 := by
      have : 0 < p7 * D6 := Nat.mul_pos (by omega) hD6_pos
      omega
    have hmod0 : (s6 - delta) % D6 = 0 := by
      rw [show s6 - delta = p7 * D6 by omega]
      exact Nat.mul_mod_left p7 D6
    have hdiv_eq : (s6 - delta) / D6 = p7 := by
      rw [show s6 - delta = p7 * D6 by omega]
      exact Nat.mul_div_cancel p7 hD6_pos
    have hodd_ne : (p7 % 2 != 0) = true := by rw [Nat.odd_iff.mp hodd7]; decide
    have hn_lt1 : decide (m6 * p7 < bound21) = true := decide_eq_true (by simpa using hn_lt)
    have hp67b : decide (p6 < p7) = true := decide_eq_true hp67
    have hall := List.all_eq_true.mp hok1
    have hmem : delta ∈ ([2, 6, 18] : List ℕ) := by
      simp only [delta, isDeltaBad, Bool.or_eq_true, beq_iff_eq] at hbad_t
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hbad_t with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hspec := hall delta hmem
    have hgtb : decide (s6 > delta) = true := decide_eq_true hlt_s6
    have hmodb : ((s6 - delta) % D6 == 0) = true := beq_iff_eq.mpr hmod0
    simp only [hgtb, hmodb, Bool.and_self, ite_true, hdiv_eq, hp67b, hodd_ne, hn_lt1,
      Bool.not_true] at hspec
    exact Bool.false_ne_true hspec
  · have he2 : 2 ≤ e7 := by omega
    have hdef := hdef7 he2
    have hlo : s6 < D6 * p7 := by
      have h1a : s6 * (p7 + 1) = s6 * p7 + s6 := by ring
      have h1b : 2 * (m6 * p7) = s6 * p7 + D6 * p7 := by
        calc
          2 * (m6 * p7) = 2 * m6 * p7 := by ring
          _ = (s6 + D6) * p7 := by rw [hm6_eq]
          _ = s6 * p7 + D6 * p7 := by ring
      omega
    have hhi : D6 * p7 < s6 + D6 := by
      have hpp := ppSigma_mul_sub_one_lt (by omega : 1 ≤ p7) e7
      have hp1 : 0 < p7 - 1 := by omega
      have hs6_pos : 0 < s6 := by
        by_contra h0
        have hsz : s6 = 0 := by omega
        rw [hsz, Nat.zero_mul] at hAb
        omega
      have hmul1 : 2 * (m6 * p7 ^ e7) * (p7 - 1) < s6 * ppSigma p7 e7 * (p7 - 1) :=
        Nat.mul_lt_mul_of_pos_right hAb hp1
      have hmul2 : s6 * ppSigma p7 e7 * (p7 - 1) < s6 * (p7 * p7 ^ e7) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hpp hs6_pos
      have hmul3 : (2 * m6 * (p7 - 1)) * p7 ^ e7 < (s6 * p7) * p7 ^ e7 := by
        calc
          (2 * m6 * (p7 - 1)) * p7 ^ e7 = 2 * (m6 * p7 ^ e7) * (p7 - 1) := by ring
          _ < s6 * (p7 * p7 ^ e7) := lt_trans hmul1 hmul2
          _ = (s6 * p7) * p7 ^ e7 := by ring
      have hp7pow : 0 < p7 ^ e7 := pow_pos (by omega) e7
      have hlt' : 2 * m6 * (p7 - 1) < s6 * p7 := Nat.lt_of_mul_lt_mul_right hmul3
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp7_2
      rw [hm6_eq, hq, show q + 2 - 1 = q + 1 by omega] at hlt'
      rw [hq]
      nlinarith
    have hmod_ne : s6 % D6 ≠ 0 := by
      intro h0
      have hs_eq : D6 * (s6 / D6) = s6 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
      have hlt1 : s6 / D6 < p7 := Nat.lt_of_mul_lt_mul_left (by rw [hs_eq]; exact hlo)
      have hlt2 : p7 < s6 / D6 + 1 :=
        Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_add, Nat.mul_one, hs_eq]; exact hhi)
      omega
    have hp7_eq : s6 / D6 + 1 = p7 := by
      have hle1 : D6 * (s6 / D6) ≤ s6 := Nat.mul_div_le s6 D6
      have hlt1 : s6 / D6 < p7 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hle1 hlo)
      have hlt_div : s6 < D6 * (s6 / D6 + 1) := Nat.lt_mul_div_succ s6 hD6_pos
      have hlt2 : D6 * p7 < D6 * (s6 / D6 + 2) := by
        calc
          D6 * p7 < s6 + D6 := hhi
          _ < D6 * (s6 / D6 + 1) + D6 := by omega
          _ = D6 * (s6 / D6 + 2) := by ring
      have hlt3 : p7 < s6 / D6 + 2 := Nat.lt_of_mul_lt_mul_left hlt2
      omega
    have hsq_le : p7 * p7 ≤ p7 ^ e7 := by
      simpa [Nat.pow_two] using Nat.pow_le_pow_right (by omega : 1 ≤ p7) he2
    have hn_sq : m6 * (p7 * p7) < bound21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left m6 hsq_le) hn_lt
    have hodd_ne : (p7 % 2 != 0) = true := by rw [Nat.odd_iff.mp hodd7]; decide
    have hne : (s6 % D6 != 0) = true := bne_iff_ne.mpr hmod_ne
    have hp67b : decide (p6 < p7) = true := decide_eq_true hp67
    have hn_sqb : decide (m6 * (p7 * p7) < bound21) = true := decide_eq_true hn_sq
    simp only [hne, hp7_eq, hp67b, hodd_ne, hn_sqb, Bool.and_self, ite_true] at hok2
    exact sound_okE7ge2 hp7_2 70 2 (p7 * p7) (1 + p7 + p7 * p7)
      (by simp [Nat.pow_two])
      (by simp [ppSigma]; ring)
      hok2 e7 he2 he7_lt hn_lt

lemma checkP7_of_loopE6 {p6 m5 s5 : ℕ} (hp6 : 2 ≤ p6) :
    ∀ (fuel k pw6 sig6 : ℕ),
      pw6 = p6 ^ k → sig6 = ppSigma p6 k →
      loopE6 p6 m5 s5 pw6 sig6 fuel = true →
      ∀ e6 : ℕ, k ≤ e6 → e6 < k + fuel →
      m5 * p6 ^ e6 * (p6 + 2) < bound21 →
      s5 * ppSigma p6 e6 < 2 * (m5 * p6 ^ e6) →
      checkP7 p6 (m5 * p6 ^ e6) (s5 * ppSigma p6 e6) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro k pw6 sig6 _ _ h
    simp [loopE6] at h
  | succ fuel ih =>
    intro k pw6 sig6 hpw hsig h e6 hke hlt hbd hdef
    dsimp only [loopE6] at h
    by_cases hm6 : m5 * pw6 * (p6 + 2) < bound21
    · rw [if_pos hm6] at h
      have hok : (if 2 * (m5 * pw6) > s5 * sig6 then checkP7 p6 (m5 * pw6) (s5 * sig6) else true) = true := by
        by_contra hnot
        have hfalse : (if 2 * (m5 * pw6) > s5 * sig6 then checkP7 p6 (m5 * pw6) (s5 * sig6) else true) = false :=
          Bool.eq_false_iff.mpr hnot
        simp [hfalse] at h
      by_cases heq : e6 = k
      · subst heq
        rw [← hpw, ← hsig]
        have hgt : 2 * (m5 * pw6) > s5 * sig6 := by rwa [hpw, hsig]
        simpa [hgt] using hok
      · rw [if_pos hok] at h
        exact ih (k + 1) (pw6 * p6) (sig6 + pw6 * p6)
          (by rw [hpw, Nat.pow_succ])
          (by rw [hsig, hpw, ← Nat.pow_succ, ← ppSigma_succ_add])
          h e6 (by omega) (by omega) hbd hdef
    · have hk_le_e : p6 ^ k ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) hke
      have hge : m5 * pw6 * (p6 + 2) ≤ m5 * p6 ^ e6 * (p6 + 2) := by rw [hpw]; gcongr
      omega

lemma loopE6_of_loopP6Prop {m5 s5 p5 p6 : ℕ}
    (hm5_lb : m3C * 19 * 23 ≤ m5)
    (hp56 : p5 + 2 ≤ p6) (hp6_2 : 2 ≤ p6) (heven : 2 ∣ p6 - (p5 + 2))
    (hcop : coprimeSmall p6 = true) (hs5 : s5 < 2 * m5)
    (hm5p6 : m5 * p6 * (p6 + 2) < bound21)
    (hquad : 2 * m5 * (p6 - 1) * (p6 + 1) < s5 * p6 * (p6 + 2))
    (hprop : loopP6Prop p5 m5 s5) :
    loopE6 p6 m5 s5 p6 (1 + p6) 70 = true := by
  have hle_fc : p6 ≤ fastCap m5 := p6_le_fastCap hm5_lb hm5p6
  have hle_qd : p6 ≤ (2 * s5) / (2 * m5 - s5) + 1 := by
    by_contra hgt
    set D5 := 2 * m5 - s5
    have hD5_pos : 0 < D5 := by omega
    have hm5_eq : 2 * m5 = s5 + D5 := by omega
    have h1 : (2 * s5) / D5 + 2 ≤ p6 := by omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp6_2
    have hdiv' : 2 * s5 < D5 * ((2 * s5) / D5 + 1) := Nat.lt_mul_div_succ (2 * s5) hD5_pos
    have hdiv : 2 * s5 < ((2 * s5) / D5 + 1) * D5 := by rw [Nat.mul_comm _ D5]; exact hdiv'
    have h2 : 2 * s5 + D5 < (q + 2) * D5 := by
      have : ((2 * s5) / D5 + 1) * D5 + D5 = ((2 * s5) / D5 + 2) * D5 := by ring
      have : ((2 * s5) / D5 + 2) * D5 ≤ p6 * D5 := Nat.mul_le_mul_right D5 h1
      rw [hq] at this
      omega
    have hge : s5 * p6 * (p6 + 2) ≤ 2 * m5 * (p6 - 1) * (p6 + 1) := by
      rw [hm5_eq, hq, show q + 2 - 1 = q + 1 by omega]
      have key : (q + 2) * D5 ≥ 2 * s5 + D5 + 1 := h2
      nlinarith
    omega
  set D5 := 2 * m5 - s5
  set p6hi := Nat.min ((2 * s5) / D5 + 1) (fastCap m5)
  have hp6_hi : p6 ≤ p6hi := Nat.le_min.mpr ⟨hle_qd, hle_fc⟩
  have hlo_hi : p5 + 2 ≤ p6hi := le_trans hp56 hp6_hi
  set k := (p6 - (p5 + 2)) / 2
  have hk_eq : p5 + 2 + 2 * k = p6 := by
    have hmul : 2 * k = p6 - (p5 + 2) := Nat.mul_div_cancel' heven
    omega
  have hk_lt : k < loopP6Len p5 m5 s5 := by
    dsimp only [loopP6Len]
    rw [if_pos hlo_hi]
    have hdiv_le : (p6 - (p5 + 2)) / 2 ≤ (p6hi - (p5 + 2)) / 2 :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hp6_hi (p5 + 2))
    exact Nat.lt_succ_of_le hdiv_le
  have hchk := hprop k hk_lt
  rw [hk_eq] at hchk
  dsimp only [checkOneP6] at hchk
  have h1 : decide (m5 * p6 * (p6 + 2) < bound21) = true := decide_eq_true hm5p6
  have h2 : decide (2 * m5 * (p6 - 1) * (p6 + 1) < s5 * p6 * (p6 + 2)) = true := decide_eq_true hquad
  simpa [hcop, h1, h2] using hchk

lemma loopP6Prop_of_loopE5 {p5 m4 s4 : ℕ} (hp5 : 2 ≤ p5) :
    ∀ (fuel k pw5 sig5 : ℕ),
      pw5 = p5 ^ k → sig5 = ppSigma p5 k →
      loopE5 p5 m4 s4 pw5 sig5 fuel = true →
      ∀ e5 : ℕ, k ≤ e5 → e5 < k + fuel →
      m4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) < bound21 →
      s4 * ppSigma p5 e5 < 2 * (m4 * p5 ^ e5) →
      loopP6Prop p5 (m4 * p5 ^ e5) (s4 * ppSigma p5 e5) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k pw5 sig5 _ _ h
    simp [loopE5] at h
  | succ fuel ih =>
    intro k pw5 sig5 hpw hsig h e5 hke hlt hbd hdef
    dsimp only [loopE5] at h
    by_cases hm5 : m4 * pw5 * (p5 + 2) * (p5 + 4) < bound21
    · rw [if_pos hm5] at h
      have hok : (if 2 * (m4 * pw5) > s4 * sig5 then loopP6 p5 (m4 * pw5) (s4 * sig5) else true) = true := by
        by_contra hnot
        have hfalse : (if 2 * (m4 * pw5) > s4 * sig5 then loopP6 p5 (m4 * pw5) (s4 * sig5) else true) = false :=
          Bool.eq_false_iff.mpr hnot
        simp [hfalse] at h
      by_cases heq : e5 = k
      · subst heq
        rw [← hpw, ← hsig]
        have hgt : 2 * (m4 * pw5) > s4 * sig5 := by rwa [hpw, hsig]
        have hlp : loopP6 p5 (m4 * pw5) (s4 * sig5) = true := by simpa [hgt] using hok
        exact loopP6Prop_of_decide hlp
      · rw [if_pos hok] at h
        exact ih (k + 1) (pw5 * p5) (sig5 + pw5 * p5)
          (by rw [hpw, Nat.pow_succ])
          (by rw [hsig, hpw, ← Nat.pow_succ, ← ppSigma_succ_add])
          h e5 (by omega) (by omega) hbd hdef
    · have hk_le_e : p5 ^ k ≤ p5 ^ e5 := Nat.pow_le_pow_right (by omega) hke
      have hge : m4 * pw5 * (p5 + 2) * (p5 + 4) ≤ m4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) := by
        rw [hpw]; gcongr
      omega

lemma loopE5_of_loopP5Range {p5Lo p5Hi m4 s4 p5 : ℕ}
    (hlo : p5Lo ≤ p5) (hhi : p5 ≤ p5Hi) (heven : 2 ∣ p5 - p5Lo)
    (hcop : coprimeSmall p5 = true)
    (hbd : m4 * p5 * (p5 + 2) * (p5 + 4) < bound21)
    (hloop : loopP5Range p5Lo p5Hi m4 s4 = true) :
    loopE5 p5 m4 s4 p5 (1 + p5) 70 = true := by
  have hlo_hi : p5Lo ≤ p5Hi := le_trans hlo hhi
  dsimp only [loopP5Range] at hloop
  rw [if_pos hlo_hi] at hloop
  set k := (p5 - p5Lo) / 2
  have hk_eq : p5Lo + 2 * k = p5 := by
    have hmul : 2 * k = p5 - p5Lo := Nat.mul_div_cancel' heven
    omega
  have hk_lt : k < (p5Hi - p5Lo) / 2 + 1 := by
    have hdiv_le : (p5 - p5Lo) / 2 ≤ (p5Hi - p5Lo) / 2 :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hhi p5Lo)
    exact Nat.lt_succ_of_le hdiv_le
  have hres := allNatRange_sound _ 0 ((p5Hi - p5Lo) / 2 + 1) 7 hloop k hk_lt
  rw [Nat.zero_add, hk_eq] at hres
  have hbd' : decide (m4 * p5 * (p5 + 2) * (p5 + 4) < bound21) = true := decide_eq_true hbd
  simpa [hcop, hbd'] using hres

lemma loopP5Range_of_loopE4Go {p4 eMin eMax : ℕ} (hp4 : 2 ≤ p4) :
    ∀ (fuel e pw4 sig4 : ℕ),
      pw4 = p4 ^ e → sig4 = ppSigma p4 e →
      loopE4Go p4 eMin eMax e pw4 sig4 fuel = true →
      ∀ e4 : ℕ, e ≤ e4 → eMin ≤ e4 → e4 ≤ eMax → e4 < e + fuel →
      m3C * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < bound21 →
      loopP5Range (p4 + 2) 100 (m3C * p4 ^ e4) (s3C * ppSigma p4 e4) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro e pw4 sig4 _ _ h
    simp [loopE4Go] at h
  | succ fuel ih =>
    intro e pw4 sig4 hpw hsig h e4 hee hemin hemax hlt hbd
    dsimp only [loopE4Go] at h
    have hm4 : (e ≤ eMax && m3C * pw4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < bound21) = true := by
      have he_le_max : e ≤ eMax := le_trans hee hemax
      have hk_le_e : p4 ^ e ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) hee
      have hge : m3C * pw4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤
          m3C * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) := by
        rw [hpw]; gcongr
      simp [he_le_max, show m3C * pw4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < bound21 by omega]
    rw [if_pos hm4] at h
    have hok : (if eMin ≤ e then loopP5Range (p4 + 2) 100 (m3C * pw4) (s3C * sig4) else true) = true := by
      by_contra hnot
      have hfalse : (if eMin ≤ e then loopP5Range (p4 + 2) 100 (m3C * pw4) (s3C * sig4) else true) = false :=
        Bool.eq_false_iff.mpr hnot
      simp [hfalse] at h
    by_cases heq : e4 = e
    · subst heq
      rw [← hpw, ← hsig]
      simpa [hemin] using hok
    · rw [if_pos hok] at h
      exact ih (e + 1) (pw4 * p4) (sig4 + pw4 * p4)
        (by rw [hpw, Nat.pow_succ])
        (by rw [hsig, hpw, ← Nat.pow_succ, ← ppSigma_succ_add])
        h e4 (by omega) hemin hemax (by omega) hbd

-- Computational theorems
lemma chk_41 : loopE4Go 41 1 70 1 41 42 70 = true := by decide
lemma chk_37 : loopE4Go 37 1 70 1 37 38 70 = true := by decide
lemma chk_31 : loopE4Go 31 1 70 1 31 32 70 = true := by decide
lemma chk_29 : loopE4Go 29 1 70 1 29 30 70 = true := by decide
lemma chk_23a : loopE4Go 23 1 2 1 23 24 70 = true := by decide
lemma chk_23b : loopE4Go 23 3 70 1 23 24 70 = true := by decide
lemma chk_19_e2 : loopE4Go 19 2 2 1 19 20 70 = true := by decide
lemma chk_19_e3 : loopE4Go 19 3 3 1 19 20 70 = true := by decide
lemma chk_19_e4 : loopE4Go 19 4 70 1 19 20 70 = true := by decide
lemma chk_19_e1_23 : loopP5Range 23 23 (m3C * 19) (s3C * 20) = true := by decide
lemma chk_19_e1_hi : loopP5Range 31 100 (m3C * 19) (s3C * 20) = true := by decide
lemma chk_19_e1_29_e1 :
    loopP6 29 (m3C * 19 * 29 ^ 1) (s3C * 20 * ppSigma 29 1) = true := by decide
lemma chk_19_e1_29_e2_a :
    allNatRange (fun k => checkOneP6 (m3C * 19 * 29 ^ 2) (s3C * 20 * ppSigma 29 2) (29 + 2 + 2 * k))
      0 (loopP6Len 29 (m3C * 19 * 29 ^ 2) (s3C * 20 * ppSigma 29 2) / 2) 14 = true := by decide
lemma chk_19_e1_29_e2_b :
    allNatRange (fun k => checkOneP6 (m3C * 19 * 29 ^ 2) (s3C * 20 * ppSigma 29 2) (29 + 2 + 2 * k))
      (loopP6Len 29 (m3C * 19 * 29 ^ 2) (s3C * 20 * ppSigma 29 2) / 2)
      (loopP6Len 29 (m3C * 19 * 29 ^ 2) (s3C * 20 * ppSigma 29 2) -
        loopP6Len 29 (m3C * 19 * 29 ^ 2) (s3C * 20 * ppSigma 29 2) / 2) 14 = true := by decide
lemma chk_19_e1_29_e3_a :
    allNatRange (fun k => checkOneP6 (m3C * 19 * 29 ^ 3) (s3C * 20 * ppSigma 29 3) (29 + 2 + 2 * k))
      0 (loopP6Len 29 (m3C * 19 * 29 ^ 3) (s3C * 20 * ppSigma 29 3) / 2) 14 = true := by decide
lemma chk_19_e1_29_e3_b :
    allNatRange (fun k => checkOneP6 (m3C * 19 * 29 ^ 3) (s3C * 20 * ppSigma 29 3) (29 + 2 + 2 * k))
      (loopP6Len 29 (m3C * 19 * 29 ^ 3) (s3C * 20 * ppSigma 29 3) / 2)
      (loopP6Len 29 (m3C * 19 * 29 ^ 3) (s3C * 20 * ppSigma 29 3) -
        loopP6Len 29 (m3C * 19 * 29 ^ 3) (s3C * 20 * ppSigma 29 3) / 2) 14 = true := by decide
lemma chk_19_e1_29_e4 :
    loopP6 29 (m3C * 19 * 29 ^ 4) (s3C * 20 * ppSigma 29 4) = true := by decide
lemma chk_19_e1_29_e5 :
    loopE5 29 (m3C * 19) (s3C * 20) (29 ^ 5) (ppSigma 29 5) 70 = true := by decide

lemma loopP6Prop_19_1_29 {e5 : ℕ} (he5_pos : 0 < e5) (he5_lt : e5 < 70)
    (hbd5 : m3C * 19 * 29 ^ e5 * 31 * 33 < bound21)
    (hdef5 : s3C * 20 * ppSigma 29 e5 < 2 * (m3C * 19 * 29 ^ e5)) :
    loopP6Prop 29 (m3C * 19 * 29 ^ e5) (s3C * 20 * ppSigma 29 e5) := by
  rcases (show e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ 5 ≤ e5 by omega) with
      rfl | rfl | rfl | rfl | he5_5
  · exact loopP6Prop_of_decide chk_19_e1_29_e1
  · exact loopP6Prop_of_split chk_19_e1_29_e2_a chk_19_e1_29_e2_b
  · exact loopP6Prop_of_split chk_19_e1_29_e3_a chk_19_e1_29_e3_b
  · exact loopP6Prop_of_decide chk_19_e1_29_e4
  · exact loopP6Prop_of_loopE5 (by omega) 70 5 (29 ^ 5) (ppSigma 29 5)
      rfl rfl chk_19_e1_29_e5 e5 he5_5 (by omega) hbd5 hdef5

lemma loopP6Prop_all {p4 e4 p5 e5 : ℕ}
    (hp4_p : p4.Prime) (hp4_19 : 19 ≤ p4) (hp4_41 : p4 ≤ 41)
    (hp5_p : p5.Prime) (h45 : p4 + 2 ≤ p5) (hp5_100 : p5 ≤ 100) (heven45 : 2 ∣ p5 - (p4 + 2))
    (he4_pos : 0 < e4) (he4_lt : e4 < 70)
    (he5_pos : 0 < e5) (he5_lt : e5 < 70)
    (hbd4 : m3C * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < bound21)
    (hbd5 : m3C * p4 ^ e4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) < bound21)
    (hdef5 : s3C * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (m3C * p4 ^ e4 * p5 ^ e5)) :
    loopP6Prop p5 (m3C * p4 ^ e4 * p5 ^ e5) (s3C * ppSigma p4 e4 * ppSigma p5 e5) := by
  have hp5_ge23 : 23 ≤ p5 := ge23_of_ge19 hp4_19 h45 hp5_p
  have hcop5 : coprimeSmall p5 = true := coprimeSmall_of_prime hp5_p (by omega)
  have hbd5_one : m3C * p4 ^ e4 * p5 * (p5 + 2) * (p5 + 4) < bound21 := by
    have hpe5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
    exact lt_of_le_of_lt (by gcongr) hbd5
  have hfromRange : ∀ hloop : loopP5Range (p4 + 2) 100 (m3C * p4 ^ e4) (s3C * ppSigma p4 e4) = true,
      loopP6Prop p5 (m3C * p4 ^ e4 * p5 ^ e5) (s3C * ppSigma p4 e4 * ppSigma p5 e5) := by
    intro hloop
    have he5 := loopE5_of_loopP5Range h45 hp5_100 heven45 hcop5 hbd5_one hloop
    exact loopP6Prop_of_loopE5 (by omega) 70 1 p5 (1 + p5)
      (Nat.pow_one _).symm (by simp [ppSigma]) he5 e5 he5_pos (by omega) hbd5 hdef5
  rcases prime_19_41 hp4_p hp4_19 hp4_41 with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases he4_1 : e4 = 1
    · subst he4_1
      have h19 : m3C * 19 ^ 1 = m3C * 19 := by simp
      have hs19 : s3C * ppSigma 19 1 = s3C * 20 := rfl
      rw [h19] at hbd5 hbd5_one hdef5 ⊢
      rw [hs19] at hdef5 ⊢
      by_cases hp5_23 : p5 = 23
      · subst hp5_23
        have he5 := loopE5_of_loopP5Range (p5Lo := 23) (p5Hi := 23) (by decide) (by omega)
          (by decide) hcop5 hbd5_one chk_19_e1_23
        exact loopP6Prop_of_loopE5 (by decide) 70 1 23 (1 + 23)
          (Nat.pow_one _).symm (by simp [ppSigma]) he5 e5 he5_pos (Nat.lt_trans he5_lt (by decide)) hbd5 hdef5
      · by_cases hp5_29 : p5 = 29
        · subst hp5_29
          exact loopP6Prop_19_1_29 he5_pos he5_lt hbd5 hdef5
        · have hp5_31 : 31 ≤ p5 := by
            by_contra hlt
            have : p5 = 24 ∨ p5 = 25 ∨ p5 = 26 ∨ p5 = 27 ∨ p5 = 28 ∨ p5 = 30 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hp5_p (by decide)
          have heven31 : 2 ∣ p5 - 31 := by
            have : 2 ∣ p5 - 21 := heven45
            omega
          have he5 := loopE5_of_loopP5Range (p5Lo := 31) (p5Hi := 100) hp5_31 hp5_100
            heven31 hcop5 hbd5_one chk_19_e1_hi
          exact loopP6Prop_of_loopE5 (by omega) 70 1 p5 (1 + p5)
            (Nat.pow_one _).symm (by simp [ppSigma]) he5 e5 he5_pos (Nat.lt_trans he5_lt (by decide)) hbd5 hdef5
    · by_cases he4_2 : e4 = 2
      · subst he4_2
        exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 19 20
          (Nat.pow_one _).symm rfl chk_19_e2 2 (by decide) (by decide) (by decide) (by decide) hbd4)
      · by_cases he4_3 : e4 = 3
        · subst he4_3
          exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 19 20
            (Nat.pow_one _).symm rfl chk_19_e3 3 (by decide) (by decide) (by decide) (by decide) hbd4)
        · exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 19 20
            (Nat.pow_one _).symm rfl chk_19_e4 e4 he4_pos (by omega) (Nat.le_of_lt he4_lt)
            (Nat.lt_trans he4_lt (by decide)) hbd4)
  · by_cases he4_2 : e4 ≤ 2
    · exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 23 24
        (Nat.pow_one _).symm rfl chk_23a e4 he4_pos he4_pos he4_2 (Nat.lt_trans he4_lt (by decide)) hbd4)
    · exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 23 24
        (Nat.pow_one _).symm rfl chk_23b e4 he4_pos (by omega) (Nat.le_of_lt he4_lt)
        (Nat.lt_trans he4_lt (by decide)) hbd4)
  · exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 29 30
      (Nat.pow_one _).symm rfl chk_29 e4 he4_pos he4_pos (Nat.le_of_lt he4_lt)
      (Nat.lt_trans he4_lt (by decide)) hbd4)
  · exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 31 32
      (Nat.pow_one _).symm rfl chk_31 e4 he4_pos he4_pos (Nat.le_of_lt he4_lt)
      (Nat.lt_trans he4_lt (by decide)) hbd4)
  · exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 37 38
      (Nat.pow_one _).symm rfl chk_37 e4 he4_pos he4_pos (Nat.le_of_lt he4_lt)
      (Nat.lt_trans he4_lt (by decide)) hbd4)
  · exact hfromRange (loopP5Range_of_loopE4Go (by decide) 70 1 41 42
      (Nat.pow_one _).symm rfl chk_41 e4 he4_pos he4_pos (Nat.le_of_lt he4_lt)
      (Nat.lt_trans he4_lt (by decide)) hbd4)

end Erdos470Step

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨_, _⟩ n hn_lt hn_weird hn_prop
  rcases xs with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨_, _⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa2 => cases hfa2
  · cases hfa with | cons _ hfa2 => cases hfa2 with | cons _ hfa3 => cases hfa3
  · cases hfa with
    | cons h1f hfa2 =>
      cases hfa2 with
      | cons h2f hfa3 =>
        cases hfa3 with
        | cons h3f hfa4 =>
          cases hfa4
          rcases ys with _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ys_rest⟩⟩⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hlen
          · simp at hlen
          · have hp1 : p1 = 3 := h1f.2.1.symm
            have he1 : e1 = 3 := (h1f.2.2.2 rfl).symm
            have hp2 : p2 = 7 := h2f.2.1.symm
            have he2 : e2 = 1 := (h2f.2.2.2 rfl).symm
            have hp3 : p3 = 13 := h3f.2.1.symm
            have he3 : e3 = 4 := (h3f.2.2.2 rfl).symm
            subst hp1 he1 hp2 he2 hp3 he3
            rcases hfold with ⟨hp4_19, _, hp4_p, hodd4, he4_pos, hfold5⟩
            rcases hfold5 with ⟨h45, _, hp5_p, hodd5, he5_pos, hfold6⟩
            rcases hfold6 with ⟨h56, _, hp6_p, hodd6, he6_pos, hfold7⟩
            rcases hfold7 with ⟨h67, _, hp7_p, hodd7, he7_pos, _⟩
            set m4 := Erdos470Step.m3C * p4 ^ e4
            set m5 := m4 * p5 ^ e5
            set m6 := m5 * p6 ^ e6
            set m7 := m6 * p7 ^ e7
            have hn_eq : n = m7 := by
              dsimp [n, m7, m6, m5, m4, Erdos470Step.m3C]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
              ring
            rw [hn_eq] at hn_lt hn_weird hn_prop
            have hp5_ge23 : 23 ≤ p5 := Erdos470Step.ge23_of_ge19 hp4_19 h45 hp5_p
            have hp6_ge29 : 29 ≤ p6 := Erdos470Step.ge29_of_ge23 hp5_ge23 h56 hp6_p
            have hp7_ge31 : 31 ≤ p7 := Erdos470Step.ge31_of_ge29 hp6_ge29 h67
            have hnd4 : ¬ p4 ∣ Erdos470Step.m3C := Erdos470Step.m3_coprime_prime hp4_p hp4_19
            have hnd5 : ¬ p5 ∣ m4 := Erdos470Step.prime_not_dvd_mul hp5_p (by omega) (by omega)
              (Erdos470Step.m3_coprime_prime hp5_p (by omega))
            have hnd6 : ¬ p6 ∣ m5 := Erdos470Step.prime_not_dvd_mul hp6_p (by omega) (by omega)
              (Erdos470Step.prime_not_dvd_mul hp6_p (by omega) (by omega)
                (Erdos470Step.m3_coprime_prime hp6_p (by omega)))
            have hnd7 : ¬ p7 ∣ m6 := Erdos470Step.prime_not_dvd_mul hp7_p (by omega) (by omega)
              (Erdos470Step.prime_not_dvd_mul hp7_p (by omega) (by omega)
                (Erdos470Step.prime_not_dvd_mul hp7_p (by omega) (by omega)
                  (Erdos470Step.m3_coprime_prime hp7_p (by omega))))
            have hs4 : ∑ d ∈ m4.divisors, d = Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 := by
              rw [Erdos470Step.sigma_mul_prime_pow hp4_p hnd4, Erdos470Step.sigma_m3C]
            have hs5 : ∑ d ∈ m5.divisors, d =
                Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 := by
              rw [Erdos470Step.sigma_mul_prime_pow hp5_p hnd5, hs4]
            have hs6 : ∑ d ∈ m6.divisors, d =
                Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6 := by
              rw [Erdos470Step.sigma_mul_prime_pow hp6_p hnd6, hs5]
            have hs7 : ∑ d ∈ m7.divisors, d =
                Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6 * Erdos470Step.ppSigma p7 e7 := by
              rw [Erdos470Step.sigma_mul_prime_pow hp7_p hnd7, hs6]
            have hm7_ab : 2 * m7 < ∑ d ∈ m7.divisors, d :=
              Erdos470Step.two_mul_lt_sigma_of_abundant hn_weird.1
            have hs7_gt : 2 * (Erdos470Step.m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
                Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6 * Erdos470Step.ppSigma p7 e7 := by
              simpa [m7, m6, m5, m4, hs7] using hm7_ab
            have hp4_41 : p4 ≤ 41 :=
              Erdos470Step.p4_le_41 hp4_p hp5_p hp6_p hp7_p h45 h56 h67 hs7_gt
            have hp5_100 : p5 ≤ 100 :=
              Erdos470Step.p5_le_100 hp4_19 h56 h67 hs7_gt
            have hm4_pos : 0 < m4 := Nat.mul_pos (by decide) (pow_pos (by omega) _)
            have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (pow_pos (by omega) _)
            have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos (pow_pos (by omega) _)
            have hm5_lb : Erdos470Step.m3C * 19 * 23 ≤ m5 := by
              have : 19 ≤ p4 ^ e4 := le_trans hp4_19 (Nat.le_self_pow (Nat.ne_of_gt he4_pos) p4)
              have : 23 ≤ p5 ^ e5 := le_trans hp5_ge23 (Nat.le_self_pow (Nat.ne_of_gt he5_pos) p5)
              dsimp [m5, m4]; gcongr
            have hm6_lb : Erdos470Step.m3C * 19 * 23 * 29 ≤ m6 := by
              have : 29 ≤ p6 ^ e6 := le_trans hp6_ge29 (Nat.le_self_pow (Nat.ne_of_gt he6_pos) p6)
              dsimp [m6]; gcongr
            have hp6_lt : p6 < 660000 := by
              have : m5 * p6 ^ e6 * p7 ^ e7 < Erdos470Step.bound21 := by
                simpa [m7, m6, Erdos470Step.bound21] using hn_lt
              exact Erdos470Step.p6_lt_660000 hm5_lb h67 he6_pos he7_pos this
            have hp7_lt : p7 < 15000000000 :=
              Erdos470Step.p7_lt_15e9 hm6_lb he7_pos
                (by simpa [m7, Erdos470Step.bound21] using hn_lt)
            -- Deficient proper divisors m5, m6
            have hm5_prop : m5 ∈ m7.properDivisors := by
              refine Nat.mem_properDivisors.mpr ⟨⟨p6 ^ e6 * p7 ^ e7, by dsimp [m7, m6]; ring⟩, ?_⟩
              have hlt_pow : 2 ≤ p6 ^ e6 * p7 ^ e7 := by
                have h1 : 29 ≤ p6 ^ e6 := le_trans hp6_ge29 (Nat.le_self_pow (Nat.ne_of_gt he6_pos) p6)
                have h2 : 31 ≤ p7 ^ e7 := le_trans hp7_ge31 (Nat.le_self_pow (Nat.ne_of_gt he7_pos) p7)
                have h3 : 2 ≤ 29 * 31 := by decide
                exact le_trans h3 (Nat.mul_le_mul h1 h2)
              calc
                m5 = m5 * 1 := (Nat.mul_one _).symm
                _ < m5 * (p6 ^ e6 * p7 ^ e7) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide) hlt_pow) hm5_pos
                _ = m7 := by dsimp [m7, m6]; ring
            have hm6_prop : m6 ∈ m7.properDivisors := by
              refine Nat.mem_properDivisors.mpr ⟨⟨p7 ^ e7, rfl⟩, ?_⟩
              have h1p : 2 ≤ p7 ^ e7 :=
                le_trans (by decide : 2 ≤ 31) (le_trans hp7_ge31 (Nat.le_self_pow (Nat.ne_of_gt he7_pos) p7))
              calc
                m6 = m6 * 1 := (Nat.mul_one _).symm
                _ < m6 * p7 ^ e7 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide) h1p) hm6_pos
                _ = m7 := rfl
            have hdef5 : Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 <
                2 * m5 := by
              rw [← hs5]
              exact Erdos470Step.sigma_lt_two_mul_of_deficient (hn_prop m5 hm5_prop)
            have hdef6 : Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                Erdos470Step.ppSigma p6 e6 < 2 * m6 := by
              rw [← hs6]
              exact Erdos470Step.sigma_lt_two_mul_of_deficient (hn_prop m6 hm6_prop)
            -- Parity & bounds for checker soundness
            have heven45 : 2 ∣ p5 - (p4 + 2) := by
              rcases hodd4 with ⟨k4, hk4⟩
              rcases hodd5 with ⟨k5, hk5⟩
              omega
            have heven56 : 2 ∣ p6 - (p5 + 2) := by
              rcases hodd5 with ⟨k5, hk5⟩
              rcases hodd6 with ⟨k6, hk6⟩
              omega
            have he4_70 : e4 < 70 := by
              have hle : p4 ^ e4 ≤ m7 := by
                have : 1 ≤ Erdos470Step.m3C := by decide
                have : 1 ≤ p5 ^ e5 := Nat.one_le_pow _ _ (by omega)
                have : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ (by omega)
                have : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ (by omega)
                calc
                  p4 ^ e4 = 1 * p4 ^ e4 * 1 * 1 * 1 := by ring
                  _ ≤ m7 := by dsimp [m7, m6, m5, m4]; gcongr
              exact Erdos470Step.exp_lt_70 (le_trans (by decide) hp4_19) le_rfl
                (by rw [Nat.one_mul]; exact lt_of_le_of_lt hle hn_lt)
            have he5_70 : e5 < 70 := by
              have hle : p5 ^ e5 ≤ m7 := by
                have : 1 ≤ m4 := hm4_pos
                have : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ (by omega)
                have : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ (by omega)
                calc
                  p5 ^ e5 = 1 * p5 ^ e5 * 1 * 1 := by ring
                  _ ≤ m7 := by dsimp [m7, m6, m5]; gcongr
              exact Erdos470Step.exp_lt_70 (le_trans (by decide) hp5_ge23) le_rfl
                (by rw [Nat.one_mul]; exact lt_of_le_of_lt hle hn_lt)
            have he6_70 : e6 < 70 := by
              have hle : p6 ^ e6 ≤ m7 := by
                have : 1 ≤ m5 := hm5_pos
                have : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ (by omega)
                calc
                  p6 ^ e6 = 1 * p6 ^ e6 * 1 := by ring
                  _ ≤ m7 := by dsimp [m7, m6]; gcongr
              exact Erdos470Step.exp_lt_70 (le_trans (by decide) hp6_ge29) le_rfl
                (by rw [Nat.one_mul]; exact lt_of_le_of_lt hle hn_lt)
            have he7_70 : e7 < 70 := by
              have hle : p7 ^ e7 ≤ m7 := by
                have : 1 ≤ m6 := hm6_pos
                calc
                  p7 ^ e7 = 1 * p7 ^ e7 := by ring
                  _ ≤ m7 := by dsimp [m7]; gcongr
              exact Erdos470Step.exp_lt_70 (le_trans (by decide) hp7_ge31) le_rfl
                (by rw [Nat.one_mul]; exact lt_of_le_of_lt hle hn_lt)
            have hbd4 : Erdos470Step.m3C * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) <
                Erdos470Step.bound21 := by
              have hp5e : p4 + 2 ≤ p5 ^ e5 := le_trans h45 (Nat.le_self_pow (Nat.ne_of_gt he5_pos) p5)
              have hp6e : p4 + 4 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6_pos) p6)
              have hp7e : p4 + 6 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7_pos) p7)
              have hle : Erdos470Step.m3C * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤ m7 := by
                dsimp [m7, m6, m5, m4]; gcongr
              exact lt_of_le_of_lt hle hn_lt
            have hbd5 : Erdos470Step.m3C * p4 ^ e4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) <
                Erdos470Step.bound21 := by
              have hp6e : p5 + 2 ≤ p6 ^ e6 := le_trans h56 (Nat.le_self_pow (Nat.ne_of_gt he6_pos) p6)
              have hp7e : p5 + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7_pos) p7)
              have hle : Erdos470Step.m3C * p4 ^ e4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) ≤ m7 := by
                dsimp [m7, m6, m5, m4]; gcongr
              exact lt_of_le_of_lt hle hn_lt
            have hprop6 := Erdos470Step.loopP6Prop_all hp4_p hp4_19 hp4_41 hp5_p h45 hp5_100
              heven45 he4_pos he4_70 he5_pos he5_70 hbd4 hbd5 hdef5
            have hcop6 : Erdos470Step.coprimeSmall p6 = true :=
              Erdos470Step.coprimeSmall_of_prime hp6_p (by omega)
            have hm5p6_lt : m5 * p6 * (p6 + 2) < Erdos470Step.bound21 := by
              have hp6e : p6 ≤ p6 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_pos) p6
              have hp7e : p6 + 2 ≤ p7 ^ e7 := le_trans h67 (Nat.le_self_pow (Nat.ne_of_gt he7_pos) p7)
              have hle : m5 * p6 * (p6 + 2) ≤ m7 := by dsimp [m7, m6]; gcongr
              exact lt_of_le_of_lt hle hn_lt
            have hquad6 : 2 * m5 * (p6 - 1) * (p6 + 1) <
                (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5) *
                  p6 * (p6 + 2) := by
              have h6 := Erdos470Step.ppSigma_mul_sub_one_lt (p := p6) (by omega : 1 ≤ p6) e6
              have h7 := Erdos470Step.ppSigma_mul_le_of_le (p := p7) (Nat.le_add_left 2 p6) h67 (e := e7)
              have hpow6 : 0 < p6 ^ e6 := pow_pos (by omega) e6
              have hpow7 : 0 < p7 ^ e7 := pow_pos (by omega) e7
              have hp6m1 : 0 < p6 - 1 := by omega
              have hp6p1 : 0 < p6 + 1 := by omega
              have hm1 := Nat.mul_lt_mul_of_pos_right hs7_gt (Nat.mul_pos hp6m1 hp6p1)
              have hlhs' : 2 * (Erdos470Step.m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) *
                  ((p6 - 1) * (p6 + 1)) =
                  (2 * m5 * (p6 - 1) * (p6 + 1)) * (p6 ^ e6 * p7 ^ e7) := by
                dsimp [m5, m4]; ring
              have hrhs' : Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6 * Erdos470Step.ppSigma p7 e7 * ((p6 - 1) * (p6 + 1)) =
                  (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5) *
                    (Erdos470Step.ppSigma p6 e6 * (p6 - 1)) * (Erdos470Step.ppSigma p7 e7 * (p6 + 1)) := by
                ring
              have hrhs_le : (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5) *
                  (Erdos470Step.ppSigma p6 e6 * (p6 - 1)) * (Erdos470Step.ppSigma p7 e7 * (p6 + 1)) ≤
                  (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                    p6 * (p6 + 2)) * (p6 ^ e6 * p7 ^ e7) := by
                have h6' : Erdos470Step.ppSigma p6 e6 * (p6 - 1) ≤ p6 * p6 ^ e6 := h6.le
                have h7' : Erdos470Step.ppSigma p7 e7 * (p6 + 1) ≤ (p6 + 2) * p7 ^ e7 := by
                  simpa [show p6 + 2 - 1 = p6 + 1 by omega] using h7.le
                calc
                  _ ≤ (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5) *
                      (p6 * p6 ^ e6) * ((p6 + 2) * p7 ^ e7) := by gcongr
                  _ = _ := by ring
              have hcomb : (2 * m5 * (p6 - 1) * (p6 + 1)) * (p6 ^ e6 * p7 ^ e7) <
                  (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                    p6 * (p6 + 2)) * (p6 ^ e6 * p7 ^ e7) := by
                calc
                  _ = 2 * (Erdos470Step.m3C * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) *
                      ((p6 - 1) * (p6 + 1)) := hlhs'.symm
                  _ < _ := hm1
                  _ = _ := hrhs'
                  _ ≤ _ := hrhs_le
              exact Nat.lt_of_mul_lt_mul_right hcomb
            have hE6 := Erdos470Step.loopE6_of_loopP6Prop hm5_lb (p5 := p5) h56 (by omega)
              heven56 hcop6 hdef5 hm5p6_lt hquad6 hprop6
            have hbd6 : m5 * p6 ^ e6 * (p6 + 2) < Erdos470Step.bound21 := by
              have hp7e : p6 + 2 ≤ p7 ^ e7 := le_trans h67 (Nat.le_self_pow (Nat.ne_of_gt he7_pos) p7)
              have hle : m5 * p6 ^ e6 * (p6 + 2) ≤ m7 := by dsimp [m7, m6]; gcongr
              exact lt_of_le_of_lt hle hn_lt
            have hchk7 := Erdos470Step.checkP7_of_loopE6 (by omega) 70 1 p6 (1 + p6)
              (Nat.pow_one _).symm (by simp [Erdos470Step.ppSigma]) hE6 e6 he6_pos
              (Nat.lt_trans he6_70 (by decide)) hbd6 hdef6
            have hdef7 : 2 ≤ e7 →
                (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6) * (p7 + 1) < 2 * (m6 * p7) := by
              intro he2
              have hm6p7_prop : m6 * p7 ∈ m7.properDivisors := by
                obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le he2
                have hr_eq : p7 ^ e7 = p7 * p7 ^ (1 + r) := by
                  rw [← Nat.pow_succ', hr]; congr 1; omega
                refine Nat.mem_properDivisors.mpr ⟨⟨p7 ^ (1 + r), by dsimp [m7]; rw [hr_eq]; ring⟩, ?_⟩
                have h2p : 2 ≤ p7 ^ (1 + r) :=
                  le_trans (le_trans (by decide : 2 ≤ 31) hp7_ge31)
                    (Nat.le_self_pow (Nat.ne_of_gt (Nat.add_pos_left (by decide) r)) p7)
                calc
                  m6 * p7 = m6 * p7 * 1 := (Nat.mul_one _).symm
                  _ < m6 * p7 * p7 ^ (1 + r) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) h2p)
                      (Nat.mul_pos hm6_pos (by omega))
                  _ = m7 := by dsimp [m7]; rw [hr_eq]; ring
              have hs67 : ∑ d ∈ (m6 * p7).divisors, d =
                  (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                    Erdos470Step.ppSigma p6 e6) * (p7 + 1) := by
                have hpow1 : m6 * p7 = m6 * p7 ^ 1 := by simp
                rw [hpow1, Erdos470Step.sigma_mul_prime_pow hp7_p hnd7, hs6]
                have : Erdos470Step.ppSigma p7 1 = p7 + 1 := by simp [Erdos470Step.ppSigma, Nat.add_comm]
                rw [this]
              rw [← hs67]
              exact Erdos470Step.sigma_lt_two_mul_of_deficient (hn_prop (m6 * p7) hm6p7_prop)
            have hp67_lt : p6 < p7 := Nat.lt_of_succ_le (le_trans (Nat.le_succ _) h67)
            have hn_lt_7 : m6 * p7 ^ e7 < Erdos470Step.bound21 := by
              simpa [m7, Erdos470Step.bound21] using hn_lt
            have hAb_7 : 2 * (m6 * p7 ^ e7) <
                (Erdos470Step.s3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6) * Erdos470Step.ppSigma p7 e7 := by
              simpa [m7, hs7] using hm7_ab
            have hnot_bad1 : Erdos470Step.isDeltaBad
                ((∑ d ∈ m7.divisors, d) - 2 * m7) = false := by
              have hres := Erdos470Step.sound_checkP7 hp67_lt (le_trans (by decide) hp7_ge31)
                hodd7 he7_pos (Nat.lt_trans he7_70 (by decide)) hdef6 hn_lt_7 hAb_7 hdef7 hchk7
              simpa [m7, hs7, Nat.mul_assoc] using hres
            -- Combine with mod 4
            have hodd_m7 : Odd m7 := by
              have h3 : Odd Erdos470Step.m3C := by decide
              exact (((h3.mul (hodd4.pow)).mul (hodd5.pow)).mul (hodd6.pow)).mul (hodd7.pow)
            have hdvd4_s7 : 4 ∣ ∑ d ∈ m7.divisors, d := by
              rw [hs7]
              have hd : 4 ∣ Erdos470Step.s3C := by decide
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _
            have hmod4 : ((∑ d ∈ m7.divisors, d) - 2 * m7) % 4 = 2 :=
              Erdos470Step.delta_mod_four_eq_two hodd_m7 hdvd4_s7 hm7_ab
            set delta := (∑ d ∈ m7.divisors, d) - 2 * m7
            have hbad_delta : Erdos470Step.badLow delta = false := by
              dsimp only [Erdos470Step.badLow]
              dsimp only [Erdos470Step.isDeltaBad] at hnot_bad1
              have h2 : delta ≠ 2 := by intro h; simp [h] at hnot_bad1
              have h6 : delta ≠ 6 := by intro h; simp [h] at hnot_bad1
              have h18 : delta ≠ 18 := by intro h; simp [h] at hnot_bad1
              have ⟨h5, h15⟩ := Erdos470Step.ne_5_15_of_mod_4_eq_2 hmod4
              simp [h2, h5, h6, h15, h18]
            have hdelta_le : delta + 19 ≤
                Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6 * Erdos470Step.ppSigma p7 e7 := by
              have hu := Erdos470Step.delta_add_19_le_u7 hp4_19 hp5_ge23 hp6_ge29 hp7_ge31 hs7_gt
              simpa [delta, hs7, m7, m6, m5, m4] using hu
            -- GoodSym tower (kept at end so no omega sees mulLayer hypotheses)
            have hgap4 : 3 * p4 + 38 ≤ Erdos470Step.u3C := by
              have h3p : 3 * p4 + 38 ≤ 3 * 41 + 38 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hp4_41) 38
              exact le_trans h3p (by decide)
            have hG4 := Erdos470Step.goodSym_mulLayer (p := p4) Erdos470Step.m3D_properDivisors
              Erdos470Step.m3D_goodSym (le_trans (by decide) hp4_19) hnd4 hgap4 e4
            have hD4 : ∀ d ∈ Erdos470Step.mulLayer Erdos470Step.m3D p4 e4, d ∈ m4.properDivisors :=
              Erdos470Step.mulLayer_subset_properDivisors (p := p4) Erdos470Step.m3D_properDivisors
                (le_trans (by decide) hp4_19) e4
            have hgap5 : 3 * p5 + 38 ≤ Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 := by
              have h1 : 1 ≤ Erdos470Step.ppSigma p4 e4 := Erdos470Step.ppSigma_pos p4 e4
              have h2 : Erdos470Step.u3C ≤ Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 :=
                Nat.le_mul_of_pos_right _ h1
              have h3p : 3 * p5 + 38 ≤ 3 * 100 + 38 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hp5_100) 38
              exact le_trans (le_trans h3p (by decide)) h2
            have hG5 := Erdos470Step.goodSym_mulLayer (p := p5) hD4 hG4 (le_trans (by decide) hp5_ge23) hnd5 hgap5 e5
            have hD5 := Erdos470Step.mulLayer_subset_properDivisors (p := p5) hD4 (le_trans (by decide) hp5_ge23) e5
            have hgap6 : 3 * p6 + 38 ≤
                Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 := by
              have hs4_ge : 20 ≤ Erdos470Step.ppSigma p4 e4 :=
                le_trans (by exact Nat.add_le_add_right hp4_19 1) (Erdos470Step.ppSigma_ge_add_one he4_pos)
              have hs5_ge : 24 ≤ Erdos470Step.ppSigma p5 e5 :=
                le_trans (by exact Nat.add_le_add_right hp5_ge23 1) (Erdos470Step.ppSigma_ge_add_one he5_pos)
              have h1 : Erdos470Step.u3C * 20 * 24 ≤
                  Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 := by gcongr
              have h2 : 3 * 660000 + 38 ≤ Erdos470Step.u3C * 20 * 24 := by norm_num [Erdos470Step.u3C]
              have h3p : 3 * p6 + 38 ≤ 3 * 660000 + 38 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 3 hp6_lt.le) 38
              exact le_trans h3p (le_trans h2 h1)
            have hG6 := Erdos470Step.goodSym_mulLayer (p := p6) hD5 hG5 (le_trans (by decide) hp6_ge29) hnd6 hgap6 e6
            have hD6 := Erdos470Step.mulLayer_subset_properDivisors (p := p6) hD5 (le_trans (by decide) hp6_ge29) e6
            have hgap7 : 3 * p7 + 38 ≤
                Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6 := by
              have hs4_ge : 20 ≤ Erdos470Step.ppSigma p4 e4 :=
                le_trans (by exact Nat.add_le_add_right hp4_19 1) (Erdos470Step.ppSigma_ge_add_one he4_pos)
              have hs5_ge : 24 ≤ Erdos470Step.ppSigma p5 e5 :=
                le_trans (by exact Nat.add_le_add_right hp5_ge23 1) (Erdos470Step.ppSigma_ge_add_one he5_pos)
              have hs6_ge : 30 ≤ Erdos470Step.ppSigma p6 e6 :=
                le_trans (by exact Nat.add_le_add_right hp6_ge29 1) (Erdos470Step.ppSigma_ge_add_one he6_pos)
              have h1 : Erdos470Step.u3C * 20 * 24 * 30 ≤
                  Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                    Erdos470Step.ppSigma p6 e6 := by gcongr
              have h2 : 3 * 15000000000 + 38 ≤ Erdos470Step.u3C * 20 * 24 * 30 := by
                norm_num [Erdos470Step.u3C]
              have h3p : 3 * p7 + 38 ≤ 3 * 15000000000 + 38 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 3 hp7_lt.le) 38
              exact le_trans h3p (le_trans h2 h1)
            have hG7 := Erdos470Step.goodSym_mulLayer (p := p7) hD6 hG6 (le_trans (by decide) hp7_ge31) hnd7 hgap7 e7
            have hD7 := Erdos470Step.mulLayer_subset_properDivisors (p := p7) hD6 (le_trans (by decide) hp7_ge31) e7
            have hbad_comp : Erdos470Step.badLow
                (Erdos470Step.u3C * Erdos470Step.ppSigma p4 e4 * Erdos470Step.ppSigma p5 e5 *
                  Erdos470Step.ppSigma p6 e6 * Erdos470Step.ppSigma p7 e7 - delta) = false :=
              Erdos470Step.badLow_ge19 (Nat.le_sub_of_add_le' hdelta_le)
            obtain ⟨t, htD, htsum⟩ := hG7.2 delta (le_trans (Nat.le_add_right delta 19) hdelta_le)
              hbad_delta hbad_comp
            have htprop : t ⊆ m7.properDivisors := fun x hx => hD7 x (htD hx)
            have hm7_pos : 0 < m7 := Nat.mul_pos hm6_pos (pow_pos (lt_of_lt_of_le (by decide) hp7_ge31) _)
            exact hn_weird.2 (Erdos470Step.pseudoperfect_of_sub_sigma hm7_pos hn_weird.1 htprop htsum)
          · simp at hlen
  · cases hfa with | cons _ hfa2 => cases hfa2 with | cons _ hfa3 => cases hfa3 with | cons _ hfa4 => cases hfa4
