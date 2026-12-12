import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H3_R1

/-
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.R3.H3.R1.H2

Closes the prefix `[(3, 5, true), (5, 3, false), (17, 2, true)]` with 4 remaining odd primes `>= 127`
below `10^21` via subset-sum interval extension (`GrowCover ... 23`), AM-GM cutoff,
primitive-abundance close-floor filtering, 2-adic tail divisor-sum congruence, and finite DFS.
-/

open Finset ArithmeticFunction

namespace OMA.WeirdStep

def geom (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

def geomExec (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomExec q e * q + 1

def factValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factValue fs

def factSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => geom p e * factSigma fs

def factValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: fs => decide p.Prime && decide (p.Coprime (factValue fs)) && factValid fs

lemma geom_succ (p k : ℕ) : geom p (k + 1) = geom p k * p + 1 := by
  unfold geom
  rw [geom_sum_succ, Nat.mul_comm p]

lemma geomExec_eq (q e : ℕ) : geomExec q e = geom q e := by
  induction e with
  | zero => simp [geomExec, geom]
  | succ e ih => rw [geomExec, ih, geom_succ]

lemma factValue_eq_prod (fs : List (ℕ × ℕ)) :
    factValue fs = (fs.map fun (p, e) => p ^ e).prod := by
  induction fs with
  | nil => rfl
  | cons a fs ih => rcases a with ⟨p, e⟩; simp [factValue, ih]

lemma sigmaFact (fs : List (ℕ × ℕ)) (hv : factValid fs = true) :
    sigma 1 (factValue fs) = factSigma fs := by
  induction fs with
  | nil => simp [factValue, factSigma]
  | cons a fs ih =>
    rcases a with ⟨p, e⟩
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hp, hcop⟩, hvt⟩ := hv
    rw [factValue, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e),
      sigma_one_apply_prime_pow hp, ih hvt, factSigma]
    rfl

lemma factValuePos {t : List (ℕ × ℕ)} (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    0 < factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    have h : 2 ≤ p := (pr _ (.head _)).1
    exact Nat.mul_pos (pow_pos (by omega) e) (ih fun a ha => pr a (.tail _ ha))

lemma minProdLe {t : List (ℕ × ℕ)} (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    obtain ⟨hp, he⟩ := pr (p, e) (.head _)
    have h : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    rw [pow_one] at h
    exact Nat.mul_le_mul h (ih fun a ha => pr a (.tail _ ha))

private lemma sigmaProdLeValueProd {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    factSigma t * (t.map fun a => a.1 - 1).prod ≤ factValue t * (t.map Prod.fst).prod := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    have hp : 2 ≤ p := (pr _ (.head _)).1
    have hg : geom p e * (p - 1) ≤ p ^ e * p := by
      rw [geom, geom_sum_mul_of_one_le (show 1 ≤ p by omega), pow_succ]
      exact Nat.sub_le _ _
    have ht := ih fun a ha => pr a (.tail _ ha)
    simpa only [factSigma, factValue, List.map_cons, List.prod_cons, mul_comm, mul_left_comm,
      mul_assoc] using Nat.mul_le_mul hg ht

lemma upperForTrace {x y : ℕ} {t : List (ℕ × ℕ)} (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2)
    (ab : 2 * (x * factValue t) < y * factSigma t) :
    2 * x * (t.map fun a => a.1 - 1).prod < y * (t.map Prod.fst).prod := by
  have hpos : 0 < (t.map fun a => a.1 - 1).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (pr a ha).1)
  have h1 := Nat.mul_lt_mul_of_pos_right ab hpos
  have h2 := Nat.mul_le_mul_left y (sigmaProdLeValueProd pr)
  refine lt_of_mul_lt_mul_right (a := factValue t) ?_ (Nat.zero_le _)
  calc
    _ = (2 * (x * factValue t)) * (t.map fun a => a.1 - 1).prod := by ac_rfl
    _ < _ := h1
    _ = y * (factSigma t * (t.map fun a => a.1 - 1).prod) := by ac_rfl
    _ ≤ _ := h2
    _ = _ := by ac_rfl

lemma factValue_append_factors (xs ys : List (ℕ × ℕ)) :
    factValue (xs ++ ys) = factValue xs * factValue ys := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih => rcases a with ⟨p, e⟩; simp [factValue, ih, mul_assoc]

lemma factSigma_append (xs ys : List (ℕ × ℕ)) :
    factSigma (xs ++ ys) = factSigma xs * factSigma ys := by
  induction xs with
  | nil => simp [factSigma]
  | cons a xs ih => rcases a with ⟨p, e⟩; simp [factSigma, ih, mul_assoc]

lemma factValid_append_split {xs ys : List (ℕ × ℕ)} (h : factValid (xs ++ ys) = true) :
    factValid xs = true ∧ factValid ys = true ∧ (factValue xs).Coprime (factValue ys) := by
  induction xs with
  | nil => simpa [factValid, factValue] using h
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    simp only [List.cons_append, factValid, Bool.and_eq_true, decide_eq_true_eq,
      factValue_append_factors, Nat.coprime_mul_iff_right] at h
    obtain ⟨hx, hy, hxy⟩ := ih h.2
    exact ⟨by simpa only [factValid, Bool.and_eq_true, decide_eq_true_eq] using
      And.intro (And.intro h.1.1 h.1.2.1) hx, hy,
      Nat.coprime_mul_iff_left.mpr ⟨h.1.2.2.pow_left e, hxy⟩⟩

lemma factValue_pos_of_valid {xs : List (ℕ × ℕ)} (hv : factValid xs = true) :
    0 < factValue xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.mul_pos (pow_pos hv.1.1.pos _) (ih hv.2)

lemma factValue_one_lt_of_nonempty {xs : List (ℕ × ℕ)} (hv : factValid xs = true)
    (hexp : ∀ pe ∈ xs, 0 < pe.2) (hne : xs ≠ []) : 1 < factValue xs := by
  obtain ⟨⟨p, e⟩, tail, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have he := hexp (p, e) (by simp)
  have hpow : 1 < p ^ e := one_lt_pow₀ hv.1.1.one_lt (Nat.ne_of_gt he)
  exact hpow.trans_le (Nat.le_mul_of_pos_right _ (factValue_pos_of_valid hv.2))

lemma factorSupport {xs : List (ℕ × ℕ)} (hp : ∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) :
    (factValue xs).primeFactors = (xs.map Prod.fst).toFinset := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    obtain ⟨pr, he⟩ := hp (p, e) (.head _)
    have htail := fun b hb => hp b (List.mem_cons_of_mem (p, e) hb)
    have ht := factValuePos (fun b hb => ⟨(htail b hb).1.two_le, (htail b hb).2⟩)
    rw [factValue, Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) ht.ne',
      Nat.primeFactors_pow p (Nat.ne_of_gt he), pr.primeFactors, ih htail]
    simp

private lemma coprime_of_lt {p : ℕ} (hp : p.Prime) {xs : List (ℕ × ℕ)}
    (hpr : ∀ b ∈ xs, b.1.Prime) (hlt : ∀ b ∈ xs, p < b.1) : p.Coprime (factValue xs) := by
  induction xs with
  | nil => simp [factValue]
  | cons q qs ih =>
    have hq := hpr q (.head _)
    have hne : p ≠ q.1 := Nat.ne_of_lt (hlt q (.head _))
    rw [factValue, Nat.coprime_mul_iff_right]
    exact ⟨((Nat.coprime_primes hp hq).mpr hne).pow_right _,
      ih (fun b hb => hpr b (.tail _ hb)) (fun b hb => hlt b (.tail _ hb))⟩

lemma sorted_valid {xs : List (ℕ × ℕ)} (hp : ∀ a ∈ xs, a.1.Prime)
    (hs : xs.Pairwise (fun a b => a.1 < b.1)) : factValid xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨p, e⟩
    have hp0 := hp (p, e) (.head _)
    have hp_tail : ∀ b ∈ xs, b.1.Prime := fun b hb => hp b (.tail _ hb)
    have hs_pair := List.pairwise_cons.mp hs
    have hcop := coprime_of_lt hp0 hp_tail hs_pair.1
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp0, hcop⟩, ih hp_tail hs_pair.2⟩

lemma prefixSigmaLt {pre tail : List (ℕ × ℕ)} {n : ℕ}
    (hval : factValue (pre ++ tail) = n) (hv : factValid (pre ++ tail) = true)
    (hexp : ∀ pe ∈ tail, 0 < pe.2) (ht : tail ≠ [])
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) :
    factSigma pre < 2 * factValue pre := by
  obtain ⟨hpre, htail, _⟩ := factValid_append_split hv
  have hp := factValue_pos_of_valid hpre
  have hgt := factValue_one_lt_of_nonempty htail hexp ht
  rw [factValue_append_factors] at hval
  have hlt : factValue pre < n := by rw [← hval]; simpa using Nat.mul_lt_mul_of_pos_left hgt hp
  have hd := primitive _ (Nat.mem_properDivisors.mpr ⟨⟨_, hval.symm⟩, hlt⟩)
  rw [← sigmaFact pre hpre, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hd
  omega

/-- Every integer in `[L, H]` is a subset sum of `D`. -/
def Cover (D : Finset ℕ) (L H : ℕ) : Prop :=
  ∀ z, L ≤ z → z ≤ H → ∃ T ⊆ D, T.sum id = z

abbrev GrowCover (k L : ℕ) : Prop := Cover k.properDivisors L (k.properDivisors.sum id - L)

lemma Cover.mono {A B : Finset ℕ} {L H : ℕ} (h : Cover A L H) (hsub : A ⊆ B) : Cover B L H := by
  intro z hz1 hz2
  obtain ⟨T, hT, hs⟩ := h z hz1 hz2
  exact ⟨T, hT.trans hsub, hs⟩

lemma Cover.extend {D : Finset ℕ} {d L H : ℕ} (hd : d ∉ D) (hcov : Cover D L H)
    (h2 : d + L ≤ H + 1) : Cover (insert d D) L (H + d) := by
  intro z hzL hzH
  by_cases hle : z ≤ H
  · obtain ⟨T, hT, hs⟩ := hcov z hzL hle
    exact ⟨T, hT.trans (Finset.subset_insert _ _), hs⟩
  · have hz' : L ≤ z - d ∧ z - d ≤ H := by omega
    obtain ⟨T, hT, hs⟩ := hcov (z - d) hz'.1 hz'.2
    have hdT : d ∉ T := fun hm => hd (hT hm)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, id_eq, hs]
    omega

lemma Cover.addScaled {A B : Finset ℕ} {L S S_B m : ℕ}
    (hA : Cover A L (S - L)) (hB : Cover B L (S_B - L)) (hsumB : B.sum id = S_B)
    (hdisj : Disjoint A (B.image (m * ·))) (hL : 1 ≤ L) (hS : 2 * L ≤ S)
    (hSB : 2 * L ≤ S_B) (hgap : m * L ≤ S - 2 * L + 1) :
    Cover (A ∪ B.image (m * ·)) L (S + m * S_B - L) := by
  by_cases hm0 : m = 0
  · subst m
    simpa only [zero_mul, add_zero] using hA.mono Finset.subset_union_left
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hml : m ≤ m * L := Nat.le_mul_of_pos_right m hL
  intro z hzL hzH
  have mkUnion : ∀ {T_A T_B : Finset ℕ}, T_A ⊆ A → T_B ⊆ B →
      T_A.sum id + m * T_B.sum id = z → ∃ T ⊆ A ∪ B.image (m * ·), T.sum id = z := by
    intro T_A T_B hTA hTB htz
    refine ⟨T_A ∪ T_B.image (m * ·),
      Finset.union_subset_union hTA (Finset.image_subset_image hTB), ?_⟩
    have hd : Disjoint T_A (T_B.image (m * ·)) :=
      hdisj.mono hTA (Finset.image_subset_image hTB)
    rw [Finset.sum_union hd, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hm hxy)]
    simpa [Finset.mul_sum] using htz
  by_cases hz1 : z ≤ S - L
  · obtain ⟨T_A, hTA, hsA⟩ := hA z hzL hz1
    exact mkUnion hTA (Finset.empty_subset B) (by rw [hsA]; simp)
  · by_cases hz2 : z ≤ S - L + m * (S_B - L)
    · let t := z - (S - L)
      let b := max L ((t + m - 1) / m)
      have hb_lo : L ≤ b := le_max_left _ _
      have ht_le : t ≤ m * (S_B - L) := by omega
      have hdiv_le : (t + m - 1) / m ≤ S_B - L := by
        apply Nat.lt_succ_iff.mp
        rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, Nat.mul_comm _ m]
        omega
      have hb_hi : b ≤ S_B - L := max_le (by omega) hdiv_le
      have hmb_lo : t ≤ m * b := by
        have hq : (t + m - 1) / m ≤ b := le_max_right _ _
        have hmul := Nat.mul_le_mul_left m hq
        have hrem := Nat.div_add_mod (t + m - 1) m
        have hmod := Nat.mod_lt (t + m - 1) hm
        omega
      have hmb_hi : m * b ≤ z - L := by
        dsimp only [b]
        rcases le_or_gt ((t + m - 1) / m) L with h | h
        · rw [max_eq_left h]; omega
        · rw [max_eq_right h.le]
          have h1 : m * ((t + m - 1) / m) ≤ t + m - 1 := Nat.mul_div_le _ _
          omega
      obtain ⟨T_A, hTA, hsA⟩ := hA (z - m * b) (by omega) (by omega)
      obtain ⟨T_B, hTB, hsB⟩ := hB b hb_lo hb_hi
      exact mkUnion hTA hTB (by rw [hsA, hsB]; omega)
    · have hza : L ≤ z - m * S_B ∧ z - m * S_B ≤ S - L := by
        have hstep : S - L + m * (S_B - L) + 1 ≤ z := by omega
        have hmul : m * (S_B - L) = m * S_B - m * L := Nat.mul_sub_left_distrib m S_B L
        have hle : m * L ≤ m * S_B := Nat.mul_le_mul_left m (by omega)
        omega
      obtain ⟨T_A, hTA, hsA⟩ := hA (z - m * S_B) hza.1 hza.2
      exact mkUnion hTA Finset.Subset.rfl (by rw [hsA, hsumB]; omega)

lemma pseudoOfExcessCover {D : Finset ℕ} {n L H : ℕ} (hn : 0 < n) (hsub : D ⊆ n.properDivisors)
    (hcov : Cover D L H) (hsig : sigma 1 n = 2 * n + L) (hle : L ≤ L) (hle2 : L ≤ H) :
    n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hcov L hle hle2
  have hTn : T ⊆ n.properDivisors := hT.trans hsub
  have hS : n.properDivisors.sum id = n + L := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
    change n.properDivisors.sum id + n = 2 * n + L at hsig
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTn
  simp only [id_eq] at hs hsum hS ⊢
  omega

lemma scaledProperSum {m n : ℕ} (hn : 0 < n) :
    m.properDivisors.sum id * n ≤ (m * n).properDivisors.sum id := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hinj : Set.InjOn (· * n) (m.properDivisors : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hn h
  have hsub : m.properDivisors.image (· * n) ⊆ (m * n).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdm, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hdm n, Nat.mul_lt_mul_of_pos_right hlt hn⟩
  have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (fun _ ha _ hb h => hinj ha hb h)] at hsub_sum
  have heq : ∑ x ∈ m.properDivisors, id (x * n) = m.properDivisors.sum id * n := by
    simp [Finset.sum_mul]
  simpa only [heq] using hsub_sum

def blockPowSum (p r : ℕ) := ∑ i ∈ Finset.range r, p ^ i

private lemma blockPowSum_succ (p r : ℕ) :
    blockPowSum p (r + 1) = blockPowSum p r + p ^ r := Finset.sum_range_succ ..

private lemma blockPowSum_pos (p r : ℕ) : 0 < blockPowSum p (r + 1) := by
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ Finset.range (r + 1) by simp)
  exact Nat.succ_le_iff.mp (by simpa [blockPowSum] using h)

def primeBlocks (k p r : ℕ) :=
  (Finset.range (r + 1)).biUnion (fun i => k.properDivisors.image (p ^ i * ·))

def withBlockTops (k p e j : ℕ) :=
  primeBlocks k p e ∪ (Finset.range j).image (fun i => p ^ i * k)

private lemma memPrimeBlocks {k p r x : ℕ} : x ∈ primeBlocks k p r ↔
    ∃ i ≤ r, ∃ d ∈ k.properDivisors, p ^ i * d = x := by
  simp only [primeBlocks, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image]

private lemma blockValuation {p k d : ℕ} (hp : p.Prime) (hc : p.Coprime k)
    (hk : 0 < k) (hd : d ∣ k) (i : ℕ) : (p ^ i * d).factorization p = i := by
  have hnd : ¬p ∣ d := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hd hk).ne',
    Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hnd,
    Nat.add_zero]

lemma primeBlocks_disjoint_next {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (r : ℕ) :
    Disjoint (primeBlocks k p r) (k.properDivisors.image (p ^ (r + 1) * ·)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, d, hd, rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hy
  have h := congrArg (fun n : ℕ => n.factorization p) heq
  simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hv).1,
    blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1] at h
  omega

lemma blockTop_fresh {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (e j : ℕ) : p ^ j * k ∉ withBlockTops k p e j := by
  intro hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i, _, d, hd, heq⟩ := memPrimeBlocks.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1,
      blockValuation hp hc hk dvd_rfl] at v
    subst i
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) heq
    have := (Nat.mem_properDivisors.mp hd).2
    omega
  · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk dvd_rfl] at v
    exact (Finset.mem_range.mp hi).ne v

lemma primeBlocks_subset_proper {k p e : ℕ} (hp : p.Prime) :
    primeBlocks k p e ⊆ (k * p ^ e).properDivisors := by
  intro x hx
  obtain ⟨i, hi, d, hd, rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨hdk, hlt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm k]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p hi) hdk,
    (Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos i)).trans_le
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_right hp.pos hi))⟩

lemma withBlockTops_subset_proper {k p e : ℕ} (hp : p.Prime) (hk : 0 < k) :
    withBlockTops k p e e ⊆ (k * p ^ e).properDivisors := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact primeBlocks_subset_proper hp h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have h := Finset.mem_range.mp hi
    rw [mul_comm k]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p h.le) dvd_rfl,
      Nat.mul_lt_mul_of_pos_right ((pow_right_strictMono₀ hp.one_lt) h) hk⟩

private lemma primeBlocksCover {p k S L e : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hL : 1 ≤ L) (hS : 2 * L ≤ S) (hsum : k.properDivisors.sum id = S)
    (hbase : Cover k.properDivisors L (S - L))
    (hgap : ∀ i < e, p ^ (i + 1) * L ≤ S * blockPowSum p (i + 1) - 2 * L + 1) :
    Cover (primeBlocks k p e) L (S * blockPowSum p (e + 1) - L) := by
  induction e with
  | zero => simpa [primeBlocks, blockPowSum] using hbase
  | succ e ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have ha : S ≤ S * blockPowSum p (e + 1) := Nat.le_mul_of_pos_right S (blockPowSum_pos p e)
    have hnew := hold.addScaled hbase hsum (primeBlocks_disjoint_next hp hk hc e) hL
      (hS.trans ha) hS (hgap e (by omega))
    rw [primeBlocks, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    change Cover (primeBlocks k p e ∪ _) L _
    rw [blockPowSum_succ p (e + 1), Nat.mul_add, Nat.mul_comm S (p ^ (e + 1))]
    exact hnew

private lemma blockTopCover {p k S L e j : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hS : 2 * L ≤ S) (hbase : Cover (primeBlocks k p e) L (S * blockPowSum p (e + 1) - L))
    (hgap : ∀ i < j, k * p ^ i ≤ S * blockPowSum p (e + 1) + k * blockPowSum p i - 2 * L + 1) :
    Cover (withBlockTops k p e j) L (S * blockPowSum p (e + 1) + k * blockPowSum p j - L) := by
  induction j with
  | zero => simpa [withBlockTops, blockPowSum] using hbase
  | succ j ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have hA : 2 * L ≤ S * blockPowSum p (e + 1) :=
      hS.trans (Nat.le_mul_of_pos_right S (blockPowSum_pos p e))
    have hg := hgap j (by omega)
    rw [mul_comm k (p ^ j)] at hg
    have hnew := hold.extend (blockTop_fresh hp hk hc e j) (by omega)
    rw [withBlockTops, Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    change Cover (insert _ (withBlockTops k p e j)) L _
    rw [blockPowSum_succ p j, Nat.mul_add, Nat.mul_comm k (p ^ j)]
    convert hnew using 1
    omega

lemma coverPrimePowerBlocks {k p e L S : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (hsigma : sigma 1 k = S + k) (hL : 1 ≤ L)
    (hS : 2 * L ≤ S) (hbase : Cover k.properDivisors L (S - L))
    (hblocks : ∀ i < e, p ^ (i + 1) * L ≤ S * blockPowSum p (i + 1) - 2 * L + 1)
    (htops : ∀ j < e, k * p ^ j ≤ S * blockPowSum p (e + 1) + k * blockPowSum p j - 2 * L + 1) :
    Cover (k * p ^ e).properDivisors L (sigma 1 (k * p ^ e) - k * p ^ e - L) := by
  have hsum : k.properDivisors.sum id = S := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsigma
    exact Nat.add_right_cancel hsigma
  have h := primeBlocksCover hp hk hc hL hS hsum hbase hblocks
  have result := (blockTopCover hp hk hc hS h htops).mono (withBlockTops_subset_proper hp hk)
  have heq : sigma 1 (k * p ^ e) = S * blockPowSum p (e + 1) + k * blockPowSum p e + k * p ^ e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right e),
      sigma_one_apply_prime_pow hp, hsigma]
    change (S + k) * blockPowSum p (e + 1) = _
    rw [blockPowSum_succ]; ring
  rw [heq, Nat.add_sub_cancel]
  exact result

private lemma powerLeBlock {p i r : ℕ} (hi : i < r) : p ^ i ≤ blockPowSum p r :=
  Finset.single_le_sum (f := fun j => p ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

private lemma scaleSlack {A B L t : ℕ} (hL : 1 ≤ L) (h : A + 2 * L ≤ B + 1) (ht : 0 < t) :
    t * A + 2 * L ≤ t * B + 1 := by
  have a : A + (2 * L - 1) ≤ B := by omega
  have m := Nat.mul_le_mul_left t a
  have w := Nat.le_mul_of_pos_left (2 * L - 1) ht
  rw [Nat.mul_add] at m
  omega

lemma coverPrimePowerScalar {k p e L S : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (hs : sigma 1 k = S + k) (hL : 1 ≤ L) (hS : 2 * L ≤ S)
    (base : Cover k.properDivisors L (S - L))
    (small : p * L + 2 * L ≤ S + 1) (large : k + 2 * L ≤ p * S + 1) :
    Cover (k * p ^ e).properDivisors L (sigma 1 (k * p ^ e) - k * p ^ e - L) := by
  apply coverPrimePowerBlocks hp hk hc hs hL hS base
  · intro i _
    have h := scaleSlack hL small (pow_pos hp.pos i)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p := p) (Nat.lt_succ_self i))
    rw [pow_succ]; rw [← Nat.mul_assoc] at h; rw [Nat.mul_comm S (p ^ i)] at le
    change p ^ i * S ≤ S * blockPowSum p (i + 1) at le
    omega
  · intro j hj
    have h := scaleSlack hL large (pow_pos hp.pos j)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p := p) (show j + 1 < e + 1 by omega))
    rw [pow_succ, Nat.mul_comm S (_ * _), Nat.mul_assoc] at le
    rw [Nat.mul_comm (p ^ j) k] at h
    omega

def scalarRange (L k s lo hi : ℕ) : Bool :=
  let S := s - k
  decide (2 * L ≤ S) && decide (hi * L + 2 * L ≤ S + 1) && decide (k + 2 * L ≤ lo * S + 1)

private lemma stepSigma (n : ℕ) : sigma 1 n = n.properDivisors.sum id + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; rfl

lemma scalarGrowStep {pre : List (ℕ × ℕ)} {p e L : ℕ}
    (valid : factValid (pre ++ [(p, e)]) = true) (he : 0 < e)
    (hL : 0 < L) (base : GrowCover (factValue pre) L)
    (check : scalarRange L (factValue pre) (factSigma pre) p p = true) :
    GrowCover (factValue (pre ++ [(p, e)])) L := by
  obtain ⟨hv, hs, hcop⟩ := factValid_append_split valid
  have hp : p.Prime := by simpa [factValid, factValue] using hs
  have hc : p.Coprime (factValue pre) :=
    (Nat.coprime_pow_left_iff he _ _).mp (by simpa [factValue] using hcop.symm)
  have hm := sigmaFact pre hv
  rw [stepSigma] at hm
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq, ← hm, Nat.add_sub_cancel] at check
  obtain ⟨⟨hS, small⟩, large⟩ := check
  have h := coverPrimePowerScalar (e := e) hp (factValue_pos_of_valid hv) hc (stepSigma _)
    hL hS base small large
  rw [stepSigma, Nat.add_sub_cancel] at h
  simpa only [factValue_append_factors, factValue, Nat.mul_one] using h

end OMA.WeirdStep

namespace OMA.WeirdStep

def BitWitnesses (A : Finset ℕ) (L bits : ℕ) : Prop :=
  ∀ z < L, bits.testBit z = true → ∃ T ⊆ A, T.sum id = z

def addLowBits (L bits : ℕ) : List ℕ → ℕ
  | [] => bits
  | d :: ds => let b := addLowBits L bits ds; (b ||| (b <<< d)) % (2 ^ L)

lemma addLowBits_sound {A : Finset ℕ} {L bits : ℕ} {ds : List ℕ}
    (hold : BitWitnesses A L bits) (hnd : ds.Nodup) (hfresh : ∀ d ∈ ds, d ∉ A) :
    BitWitnesses (A ∪ ds.toFinset) L (addLowBits L bits ds) := by
  induction ds with
  | nil => simpa [addLowBits] using hold
  | cons d ds ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    have prev := ih htail (fun x hx => hfresh x (by simp [hx]))
    intro z hz hbit
    simp only [addLowBits, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbit
    have sub : A ∪ ds.toFinset ⊆ A ∪ (d :: ds).toFinset := Finset.union_subset_union_right (by simp)
    rcases hbit.2 with h | ⟨_, h⟩
    · obtain ⟨T, hT, hsum⟩ := prev z hz h
      exact ⟨T, hT.trans sub, hsum⟩
    · obtain ⟨T, hT, hsum⟩ := prev (z - d) (by omega) h
      have hnot' : d ∉ T := fun hx => by
        rcases Finset.mem_union.mp (hT hx) with ha | hb
        · exact hfresh d (by simp) ha
        · exact hnot (List.mem_toFinset.mp hb)
      refine ⟨insert d T, Finset.insert_subset (by simp) (hT.trans sub), ?_⟩
      rw [Finset.sum_insert hnot', id_eq, hsum]; omega

def prefixBits (k L : ℕ) : ℕ :=
  addLowBits L 1 ((List.range L).filter fun d => d != 0 && k % d == 0)

lemma prefixBits_witnesses {k L : ℕ} (hk : 0 < k) :
    BitWitnesses k.divisors L (prefixBits k L) := by
  let ds := (List.range L).filter fun d => d != 0 && k % d == 0
  have h0 : BitWitnesses ∅ L 1 := by
    intro z _ hz
    obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, by simp, by simp⟩
  have h := addLowBits_sound (ds := ds) h0 (List.nodup_range.filter _) (by simp)
  intro z hz hb
  obtain ⟨T, hT, hz'⟩ := h z hz hb
  refine ⟨T, hT.trans ?_, hz'⟩
  simp only [Finset.empty_union]
  intro x hx
  obtain ⟨_, hdiv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdiv.2, hk.ne'⟩

lemma bitWitnesses_promote {k n L bits : ℕ} (hk : k ∣ n) (hl : L ≤ n)
    (w : BitWitnesses k.divisors L bits) :
    ∀ z < L, bits.testBit z = true → ∃ T ⊆ n.properDivisors, T.sum id = z := by
  intro z hz h
  obtain ⟨T, hT, hsum⟩ := w z hz h
  refine ⟨T, ?_, hsum⟩
  intro d hd
  have hm : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  rw [hsum] at hm
  exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hT hd)).1.trans hk, hm.trans_lt (hz.trans_le hl)⟩

end OMA.WeirdStep

/- ### Prefix `3^5 * 5^e3 * 17^2` Coverage (`L = 23`, `3 ≤ e3 ≤ 10`) -/

namespace OMA.WeirdStep

private def baseDivs : List ℕ := [1, 3, 5, 9, 15, 25, 27, 45, 75]

private lemma base_bits_ok :
    (List.range' 23 160).all (fun z => (addLowBits 183 1 baseDivs).testBit z) = true := by
  decide +kernel

private lemma baseDivs_nodup : baseDivs.Nodup := by decide

private lemma base_cover : Cover baseDivs.toFinset 23 (205 - 23) := by
  have h0 : BitWitnesses ∅ 183 1 := by
    intro z _ hz
    obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, by simp, by simp⟩
  have hw := addLowBits_sound (ds := baseDivs) h0 baseDivs_nodup (by simp)
  rw [Finset.empty_union] at hw
  intro z hz1 hz2
  have hb := List.all_eq_true.mp base_bits_ok z (List.mem_range'_1.mpr ⟨hz1, by omega⟩)
  exact hw z (by omega) hb

private def rawDivs35 (e3 : ℕ) : List ℕ :=
  ((List.range 6).flatMap fun a => (List.range (e3 + 1)).map fun b => 3 ^ a * 5 ^ b).filter
    fun d => d < 3 ^ 5 * 5 ^ e3 && !(d ∈ baseDivs)

private def insSort : ℕ → List ℕ → List ℕ
  | v, [] => [v]
  | v, y :: ys => if v ≤ y then v :: y :: ys else y :: insSort v ys

private def sortAsc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insSort x (sortAsc xs)

private def chainDivs35 (e3 : ℕ) : List ℕ := sortAsc (rawDivs35 e3)

private def chainGapOk (L : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | acc, d :: ds => decide (d + 2 * L ≤ acc + 1) && chainGapOk L (acc + d) ds

private def checkChain35 (e3 : ℕ) : Bool :=
  let k := 3 ^ 5 * 5 ^ e3
  let S := 364 * geomExec 5 e3 - k
  let chain := chainDivs35 e3
  (baseDivs ++ chain).Nodup &&
    baseDivs.all (fun d => decide (d < k && k % d == 0)) &&
    chain.all (fun d => decide (d < k && k % d == 0)) &&
    decide (baseDivs.sum = 205) &&
    chainGapOk 23 205 chain &&
    decide (205 + chain.sum = S)

private lemma chains_35_ok :
    (List.range' 3 8).all checkChain35 = true := by decide +kernel

private lemma extend_chain {L k acc : ℕ} {D : Finset ℕ} {ds : List ℕ}
    (hcov : Cover D L (acc - L)) (hsub : D ⊆ k.properDivisors) (hL : 2 * L ≤ acc)
    (hnd : ds.Nodup) (hdisj : ∀ d ∈ ds, d ∉ D) (hdvd : ∀ d ∈ ds, d < k ∧ k % d == 0)
    (hgap : chainGapOk L acc ds = true) :
    ∃ D' ⊆ k.properDivisors, Cover D' L (acc + ds.sum - L) := by
  induction ds generalizing D acc with
  | nil => exact ⟨D, hsub, by simpa using hcov⟩
  | cons d ds ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    simp only [chainGapOk, Bool.and_eq_true, decide_eq_true_eq] at hgap
    have hd_sub := hdvd d (.head _)
    have hdk : d ∈ k.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd_sub.2), hd_sub.1⟩
    have hcov' := hcov.extend (hdisj d (.head _)) (by omega)
    have hcov'' : Cover (insert d D) L (acc + d - L) := by
      convert hcov' using 1; omega
    have hsub' : insert d D ⊆ k.properDivisors := Finset.insert_subset hdk hsub
    obtain ⟨D', hD', hfin⟩ := ih hcov'' hsub' (by omega) htail
      (fun x hx => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hnot (h ▸ hx), hdisj x (.tail _ hx)⟩)
      (fun x hx => hdvd x (.tail _ hx)) hgap.2
    refine ⟨D', hD', ?_⟩
    convert hfin using 1
    simp only [List.sum_cons]; omega

lemma cover35 (e3 : ℕ) (h3 : 3 ≤ e3) (h10 : e3 ≤ 10) :
    GrowCover (3 ^ 5 * 5 ^ e3) 23 := by
  have hok := List.all_eq_true.mp chains_35_ok e3 (List.mem_range'_1.mpr ⟨h3, by omega⟩)
  simp only [checkChain35, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hnod, hbase_dvd⟩, hchain_dvd⟩, _⟩, hgap⟩, htot⟩ := hok
  have hdisj : ∀ d ∈ chainDivs35 e3, d ∉ baseDivs.toFinset := by
    intro d hd hmem
    have := List.nodup_append.mp hnod
    exact this.2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hb_sub : baseDivs.toFinset ⊆ (3 ^ 5 * 5 ^ e3).properDivisors := by
    intro d hd
    have h1 := of_decide_eq_true (List.all_eq_true.mp hbase_dvd d (List.mem_toFinset.mp hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1.2), h1.1⟩
  obtain ⟨D', hD', hcov⟩ := extend_chain base_cover hb_sub (by decide)
    (List.nodup_append.mp hnod).2.1 hdisj
    (fun d hd => of_decide_eq_true (List.all_eq_true.mp hchain_dvd d hd)) hgap
  have hsig : sigma 1 (3 ^ 5 * 5 ^ e3) = 364 * geomExec 5 e3 := by
    have hv : factValid [(3, 5), (5, e3)] = true := by
      refine sorted_valid ?_ (by simp)
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h1
      · exact (by decide : Nat.Prime 3)
      · rcases List.mem_cons.mp h1 with rfl | _
        · exact (by decide : Nat.Prime 5)
        · contradiction
    have hsf := sigmaFact [(3, 5), (5, e3)] hv
    simpa only [factValue, factSigma, geomExec_eq, show geom 3 5 = 364 by decide,
      show factValue [] = 1 by rfl, show factSigma [] = 1 by rfl, mul_one] using hsf
  have hprop : (3 ^ 5 * 5 ^ e3).properDivisors.sum id = 364 * geomExec 5 e3 - 3 ^ 5 * 5 ^ e3 := by
    rw [← hsig, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  rw [GrowCover, hprop, ← htot]
  exact hcov.mono hD'

private lemma scalar_17_ok :
    (List.range' 3 8).all (fun e =>
      scalarRange 23 (factValue [(3, 5), (5, e)]) (factSigma [(3, 5), (5, e)]) 17 17) = true := by
  decide +kernel

lemma cover3517 (e3 : ℕ) (h3 : 3 ≤ e3) (h10 : e3 ≤ 10) :
    GrowCover (factValue [(3, 5), (5, e3), (17, 2)]) 23 := by
  have hc35 : GrowCover (factValue [(3, 5), (5, e3)]) 23 := by
    simpa only [factValue, mul_one, ← mul_assoc] using cover35 e3 h3 h10
  have hv : factValid ([(3, 5), (5, e3)] ++ [(17, 2)]) = true := by
    refine sorted_valid ?_ (by simp)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h1
    · exact (by decide : Nat.Prime 3)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact (by decide : Nat.Prime 5)
      · rcases List.mem_cons.mp h2 with rfl | _
        · exact (by decide : Nat.Prime 17)
        · contradiction
  have hchk := List.all_eq_true.mp scalar_17_ok e3 (List.mem_range'_1.mpr ⟨h3, by omega⟩)
  simpa using scalarGrowStep hv (by decide) (by decide) hc35 hchk

end OMA.WeirdStep

/- ### Actual Factorizations, AM-GM Cutoffs, Close-Floor & 2-Adic Congruence Stopping Test -/

namespace OMA.WeirdStep

private lemma prod_lt_one_of_sum_lt_card {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hp : ∀ x ∈ t, 0 < f x) (hs : ∑ x ∈ t, f x < (t.card : ℝ)) :
    ∏ x ∈ t, f x < 1 := by
  have H := Finset.sum_le_sum (fun x hx => Real.log_le_sub_one_of_pos (hp x hx))
  rw [Finset.sum_sub_distrib] at H
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at H
  have HL : Real.log (∏ x ∈ t, f x) < 0 := by
    rw [Real.log_prod (fun x hx => (hp x hx).ne')]
    linarith
  by_contra! h
  exact HL.not_ge (Real.log_nonneg h)

lemma sizeOfOmissions (T : Finset ℕ) (A B : ℕ) (hc : 1 < T.card)
    (ha : 0 < A) (hb : 0 < B) (hp : ∀ p ∈ T, 0 < p)
    (conditions : ∀ q ∈ T, (A : ℝ) * (∑ p ∈ T.erase q, (p : ℝ)⁻¹) < B) :
    (A * (T.card - 1)) ^ T.card < B ^ T.card * ∏ p ∈ T, p := by
  let S : ℝ := ∑ p ∈ T, (p : ℝ)⁻¹
  let m : ℝ := T.card
  have mpos : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < T.card by omega)
  have mone : 1 < m := by dsimp [m]; exact_mod_cast hc
  have apos : (0 : ℝ) < A := by exact_mod_cast ha
  have bpos : (0 : ℝ) < B := by exact_mod_cast hb
  have e (q) (hq : q ∈ T) : (A : ℝ) * S - A * (q : ℝ)⁻¹ < B := by
    have H := T.sum_erase_add (fun p => (p : ℝ)⁻¹) hq
    have G := conditions q hq
    dsimp [S]
    rw [← H]
    linarith
  have g := Finset.sum_lt_sum_of_nonempty (show T.Nonempty from Finset.card_pos.mp (by omega)) e
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at g
  change m * ((A : ℝ) * S) - A * S < m * B at g
  let z := (A : ℝ) * (m - 1) / B
  have zpos : 0 < z := div_pos (mul_pos apos (by linarith)) bpos
  have recSum : z * S < m := by
    dsimp [z]
    rw [div_mul_eq_mul_div, div_lt_iff₀ bpos]
    linarith only [g]
  have good := prod_lt_one_of_sum_lt_card T (fun p => z / (p : ℝ))
    (fun p ph => div_pos zpos (by exact_mod_cast hp p ph))
    (by simpa only [div_eq_mul_inv, ← Finset.mul_sum] using recSum)
  rw [Finset.prod_div_distrib, Finset.prod_const] at good
  have Ppos : 0 < ∏ p ∈ T, (p : ℝ) := Finset.prod_pos (fun p ph => by exact_mod_cast hp p ph)
  rw [div_lt_iff₀ Ppos, one_mul] at good
  dsimp [z] at good
  rw [div_pow, div_lt_iff₀ (pow_pos bpos _)] at good
  have hcast : ((T.card - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (show 1 ≤ T.card by omega)]; simp [m]
  rw [mul_comm] at good
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  simpa only [hcast, mul_comm] using good

private lemma reciprocalEstimate (U : Finset ℕ) (pos : ∀ p ∈ U, 0 < p) :
    1 + ∑ p ∈ U, (p : ℝ)⁻¹ ≤ ∏ p ∈ U, ((p : ℝ) + 1) / p := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hn ih =>
    have pp : (0 : ℝ) < p := by exact_mod_cast pos p (by simp)
    have h := ih (fun x hx => pos x (by simp [hx]))
    rw [Finset.sum_insert hn, Finset.prod_insert hn]
    have ep : (((p : ℝ) + 1) / p) = 1 + (p : ℝ)⁻¹ := by field_simp
    rw [ep]
    have P : 0 ≤ ∑ q ∈ U, (q : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have z := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + (p : ℝ)⁻¹ by positivity)
    nlinarith [mul_nonneg (inv_nonneg.mpr pp.le) P]

private lemma sigmaAtPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma primitiveSizeFilter {n b : ℕ} (hn : n ≠ 0) (hb : b ≠ 0) (bd : b ∣ n)
    (hc : b.primeFactors.card + 1 < n.primeFactors.card)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    let m := n.primeFactors.card - b.primeFactors.card
    b * (sigma 1 b * (m - 1)) ^ m < n * (2 * b - sigma 1 b) ^ m := by
  let T := n.primeFactors \ b.primeFactors
  have cardT : T.card = n.primeFactors.card - b.primeFactors.card :=
    Finset.card_sdiff_of_subset (Nat.primeFactors_mono bd hn)
  have hm : 1 < T.card := by omega
  have inf (p) (h : p ∈ T) : p.Prime ∧ b.Coprime p := by
    obtain ⟨hpn, hnp⟩ := Finset.mem_sdiff.mp h
    have hp := Nat.prime_of_mem_primeFactors hpn
    exact ⟨hp, (hp.coprime_iff_not_dvd.mpr (fun hd => hnp (hp.mem_primeFactors hd hb))).symm⟩
  have hT : T ⊆ n.primeFactors := Finset.sdiff_subset
  have dprod : b * ∏ p ∈ T, p ∣ n := by
    apply (Nat.coprime_prod_right_iff.mpr fun p hp => (inf p hp).2).mul_dvd_of_dvd_of_dvd bd
    exact (Finset.prod_dvd_prod_of_subset T n.primeFactors id hT).trans n.prod_primeFactors_dvd
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dprod
  have bdef : sigma 1 b < 2 * b := by
    have ne : b ≠ n := by rintro rfl; omega
    have h := prim b (Nat.mem_properDivisors.mpr ⟨bd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) bd) ne⟩)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at h; omega
  have positiveSig : 0 < sigma 1 b := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have cert := sizeOfOmissions T (sigma 1 b) (2 * b - sigma 1 b) hm positiveSig (by omega)
    (fun p hp => (inf p hp).1.pos) (by
    intro q hq
    let U := T.erase q
    have sub : U ⊆ T := Finset.erase_subset _ _
    have eqprod : (∏ p ∈ U, p) * q = ∏ p ∈ T, p := T.prod_erase_mul id hq
    have d : b * (∏ p ∈ U, p) ∣ n := by
      apply dvd_trans _ dprod; rw [← eqprod, ← Nat.mul_assoc]; exact dvd_mul_right _ _
    have apos : 0 < b * ∏ p ∈ U, p :=
      Nat.mul_pos (Nat.pos_of_ne_zero hb) (Finset.prod_pos (fun p hp => (inf p (sub hp)).1.pos))
    have less : b * (∏ p ∈ U, p) < n := by
      have lt := lt_mul_of_one_lt_right apos (inf q hq).1.one_lt
      rw [Nat.mul_assoc, eqprod] at lt
      exact lt.trans_le bound
    have xn := prim _ (Nat.mem_properDivisors.mpr ⟨d, less⟩)
    have sx : sigma 1 (b * ∏ p ∈ U, p) < 2 * (b * ∏ p ∈ U, p) := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at xn; omega
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_prod_right_iff.mpr fun p hp => (inf p (sub hp)).2),
      isMultiplicative_sigma.map_prod_of_subset_primeFactors n U (sub.trans hT)] at sx
    have E : (∏ p ∈ U, sigma 1 p) = ∏ p ∈ U, (p + 1) :=
      Finset.prod_congr rfl (fun p hp => sigmaAtPrime (inf p (sub hp)).1)
    rw [E] at sx
    have xr : (sigma 1 b : ℝ) * (∏ p ∈ U, ((p : ℝ) + 1)) < 2 * (b : ℝ) * (∏ p ∈ U, (p : ℝ)) := by
      have sx' := (Nat.cast_lt (α := ℝ)).mpr sx; push_cast at sx'; linarith only [sx']
    have pp : 0 < ∏ p ∈ U, (p : ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (inf p (sub hp)).1.pos)
    have rx := reciprocalEstimate U (fun p hp => (inf p (sub hp)).1.pos)
    rw [Finset.prod_div_distrib] at rx
    have bx : (sigma 1 b : ℝ) * ((∏ p ∈ U, ((p : ℝ) + 1)) / (∏ p ∈ U, (p : ℝ))) < 2 * (b : ℝ) := by
      rw [← mul_div_assoc, div_lt_iff₀ pp]; exact xr
    have sxr := lt_of_le_of_lt (mul_le_mul_of_nonneg_left rx (Nat.cast_nonneg _)) bx
    change (sigma 1 b : ℝ) * (∑ p ∈ U, (p : ℝ)⁻¹) < ((2 * b - sigma 1 b : ℕ) : ℝ)
    rw [Nat.cast_sub bdef.le]; push_cast; linarith)
  dsimp only
  rw [← cardT]
  calc
    b * (sigma 1 b * (T.card - 1)) ^ T.card < b * ((2 * b - sigma 1 b) ^ T.card * ∏ p ∈ T, p) :=
      Nat.mul_lt_mul_of_pos_left cert (Nat.pos_of_ne_zero hb)
    _ = (b * ∏ p ∈ T, p) * (2 * b - sigma 1 b) ^ T.card := by ac_rfl
    _ ≤ n * (2 * b - sigma 1 b) ^ T.card := Nat.mul_le_mul_right _ bound

structure Actual (n : ℕ) (fs : List (ℕ × ℕ)) : Prop where
  value : factValue fs = n
  valid : factValid fs = true
  sigma_eq : sigma 1 n = factSigma fs
  sorted : fs.Pairwise (fun a b => a.1 < b.1)
  factors : ∀ a ∈ fs, a.1.Prime ∧ Odd a.1 ∧ 0 < a.2
  card : fs.length = n.primeFactors.card
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma Actual.prefixAM {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre ++ tail))
    (hm : 1 < tail.length) :
    factValue pre * (factSigma pre * (tail.length - 1)) ^ tail.length <
      n * (2 * factValue pre - factSigma pre) ^ tail.length := by
  obtain ⟨hp, _, _⟩ := factValid_append_split f.valid
  have pp := factValue_pos_of_valid hp
  have hval := f.value; rw [factValue_append_factors] at hval
  have dvd : factValue pre ∣ n := ⟨factValue tail, hval.symm⟩
  have hpairs := (List.pairwise_append.mp f.sorted).1
  have hd : (pre.map Prod.fst).Nodup :=
    List.Pairwise.imp (fun {a b : ℕ} => Nat.ne_of_lt) (by simpa [List.pairwise_map] using hpairs)
  have hcard : (factValue pre).primeFactors.card = pre.length := by
    rw [factorSupport (fun a ha => by have h := f.factors a (List.mem_append_left _ ha); exact ⟨h.1, h.2.2⟩),
      List.toFinset_card_of_nodup hd, List.length_map]
  have htot := f.card; rw [List.length_append] at htot
  have cut := primitiveSizeFilter f.abundant.pos.ne' pp.ne' dvd (by omega) f.primitive
  dsimp only at cut
  rwa [hcard, ← htot, Nat.add_sub_cancel_left, sigmaFact pre hp] at cut

lemma matchedFloors {ls : List ℕ} {t : List (ℕ × ℕ)}
    (match' : ls.Forall₂ (fun p a => p ≤ a.1) t) (hp : ∀ p ∈ ls, 2 ≤ p) :
    ls.prod ≤ (t.map Prod.fst).prod ∧
    (ls.map (· - 1)).prod * (t.map Prod.fst).prod ≤ ls.prod * (t.map fun a => a.1 - 1).prod := by
  induction match' with
  | nil => simp
  | @cons p a ls t h _ ih =>
    obtain ⟨lo, ratio⟩ := ih (fun q mq => hp q (.tail _ mq))
    have p2 := hp p (.head _)
    have step : (p - 1) * a.1 ≤ p * (a.1 - 1) := by
      have q1 : a.1 - 1 + 1 = a.1 := by omega
      have p1 : p - 1 + 1 = p := by omega
      nlinarith only [h, congrArg (· * a.1) p1, congrArg (p * ·) q1]
    refine ⟨Nat.mul_le_mul h lo, ?_⟩
    simpa only [List.map_cons, List.prod_cons, mul_assoc, mul_comm, mul_left_comm]
      using Nat.mul_le_mul step ratio

lemma Actual.prefixMatched {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre ++ tail))
    (hc : n < cap) {floors : List ℕ}
    (mt : floors.Forall₂ (fun p a => p ≤ a.1) tail) (hp : ∀ p ∈ floors, 2 ≤ p) :
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (· - 1)).prod < factSigma pre * floors.prod := by
  obtain ⟨low, ratio⟩ := matchedFloors mt hp
  have pos : ∀ a ∈ tail, 2 ≤ a.1 ∧ 1 ≤ a.2 := fun a ha =>
    have h := f.factors a (List.mem_append_right _ ha); ⟨h.1.two_le, h.2.2⟩
  have val := f.value; rw [factValue_append_factors] at val
  have hs := f.sigma_eq; rw [factSigma_append] at hs
  have ab : 2 * (factValue pre * factValue tail) < factSigma pre * factSigma tail := by
    rw [val, ← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have a := f.abundant; unfold Nat.Abundant at a; omega
  refine ⟨(Nat.mul_le_mul_left _ (low.trans (minProdLe pos))).trans_lt (val.trans_lt hc), ?_⟩
  have cut := upperForTrace pos ab
  have poss : 0 < (floors.map (· - 1)).prod := by
    apply List.prod_pos; intro q hq
    obtain ⟨p, lp, rfl⟩ := List.mem_map.mp hq
    have h := hp p lp; omega
  have h1 := Nat.mul_lt_mul_of_pos_right cut poss
  have h2 := Nat.mul_le_mul_left (factSigma pre) ratio
  apply lt_of_mul_lt_mul_right (a := (tail.map fun a => a.1 - 1).prod) _ (Nat.zero_le _)
  calc
    _ = (2 * factValue pre * (tail.map fun a => a.1 - 1).prod) * (floors.map (· - 1)).prod := by ac_rfl
    _ < _ := h1
    _ = factSigma pre * ((floors.map (· - 1)).prod * (tail.map Prod.fst).prod) := by ac_rfl
    _ ≤ _ := h2
    _ = _ := by ac_rfl

lemma Actual.deficientPrefix {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre ++ tail))
    (ht : tail ≠ []) : factSigma pre < 2 * factValue pre :=
  prefixSigmaLt f.value f.valid (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.2) ht f.primitive

lemma Actual.partialDvd {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p, e) :: tail)) (hu : u ≤ e) : factValue pre * p ^ u ∣ n := by
  refine ⟨p ^ (e - u) * factValue tail, ?_⟩
  have h := f.value.symm
  rw [factValue_append_factors, factValue] at h
  have he : p ^ e = p ^ u * p ^ (e - u) := by rw [← pow_add, Nat.add_sub_of_le hu]
  rw [h, he]; ac_rfl

lemma Actual.deficientPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p, e) :: tail)) (hu : u < e) :
    sigma 1 (factValue pre * p ^ u) < 2 * (factValue pre * p ^ u) := by
  obtain ⟨pv, tv, _⟩ := factValid_append_split f.valid
  have kp := factValue_pos_of_valid pv
  have pp := (f.factors (p, e) (List.mem_append_right _ (.head _))).1.one_lt
  have tv' := (factValid_append_split (xs := [(p, e)]) (ys := tail) tv).2.1
  have tpos := factValue_pos_of_valid tv'
  have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pp hu) kp
  have hval := f.value
  rw [factValue_append_factors, factValue, ← Nat.mul_assoc] at hval
  have hl' : factValue pre * p ^ u < n := hl.trans_le ((Nat.le_mul_of_pos_right _ tpos).trans_eq hval)
  have pr := f.primitive _ (Nat.mem_properDivisors.mpr ⟨f.partialDvd hu.le, hl'⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at pr; omega

lemma Actual.sigmaPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p, e) :: tail)) (hu : u ≤ e) :
    sigma 1 (factValue pre * p ^ u) = factSigma pre * geom p u := by
  obtain ⟨pv, _, cp⟩ := factValid_append_split f.valid
  have hp := (f.factors (p, e) (List.mem_append_right _ (.head _))).1
  have dvd : p ^ u ∣ factValue ((p, e) :: tail) := (pow_dvd_pow p hu).trans (dvd_mul_right _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.of_dvd_right dvd),
    sigmaFact pre pv, sigma_one_apply_prime_pow hp, geom]

lemma Actual.partialBounds {n cap p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p, e) :: tail)) (hc : n < cap) (hu : u ≤ e)
    (proper : u < e ∨ tail ≠ []) :
    factValue pre * p ^ u < cap ∧ factSigma pre * geom p u < 2 * (factValue pre * p ^ u) := by
  refine ⟨(Nat.le_of_dvd f.abundant.pos (f.partialDvd hu)).trans_lt hc, ?_⟩
  rcases lt_or_eq_of_le hu with h | rfl
  · rw [← f.sigmaPartial hu]; exact f.deficientPartial h
  · have fpre : Actual n ((pre ++ [(p, u)]) ++ tail) := by simpa using f
    have cut := fpre.deficientPrefix (by simpa using proper)
    simpa [factSigma_append, factValue_append_factors, factValue, factSigma] using cut

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

lemma Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x :: ps)) :
    Atlas (x + 1) sentinel ps := by
  have hx := h.bounds x (.head _)
  refine ⟨by omega, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro p hp hlo hhi
    rcases List.mem_cons.mp (h.complete p hp (by omega) hhi) with rfl | mem
    · omega
    · exact mem
  · intro p hp
    exact ⟨by have := (List.pairwise_cons.mp h.sorted).1 p hp; omega, (h.bounds p (.tail _ hp)).2⟩

lemma Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (hp : q.Prime) (hq : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases hlt : q < sentinel
  · have mem := h.complete q hp hq hlt
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le
  · cases ps with
    | nil => simp; omega
    | cons x ps => exact le_trans (h.bounds x (.head _)).2.le (by omega)

private def fac67 : ℕ :=
  36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000

private lemma fac67_eq : fac67 = Nat.factorial 67 := by decide +kernel

private def primeTest67 (n : ℕ) : Bool :=
  if n ≤ 67 then decide n.Prime else n.gcd fac67 == 1

private lemma prime_lt_71_le_67 {q : ℕ} (hq : q.Prime) (hlt : q < 71) : q ≤ 67 := by
  by_contra! hgt
  interval_cases q <;> contradiction

private lemma primeTest67_iff {n : ℕ} (hi : n < 4675) :
    primeTest67 n = true ↔ n.Prime := by
  by_cases h : n ≤ 67
  · simp [primeTest67, h]
  simp only [primeTest67, h, if_false, beq_iff_eq, fac67_eq]
  change n.Coprime (Nat.factorial 67) ↔ n.Prime
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hlt : n.minFac < 71 := by
      by_contra! hl
      have hb := Nat.pow_le_pow_left hl 2
      norm_num at hb
      omega
    have hsmall : n.minFac ≤ 67 := prime_lt_71_le_67 hp hlt
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.minFac_dvd n))
      (hp.dvd_factorial.mpr hsmall)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))

def primeAtlas : List ℕ := [
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
  331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
  563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
  797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
  919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
  1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
  1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559,
  1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
  1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831,
  1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
  2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
  2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543,
  2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
  2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
  2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957,
  2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119,
  3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
  3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557,
  3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697,
  3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851,
  3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003,
  4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
  4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283,
  4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457,
  4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primeAtlas_eq :
    primeAtlas = (List.range' 127 (4675 - 127)).filter primeTest67 := by decide +kernel

lemma primeAtlasFull : Atlas 127 4675 primeAtlas := by
  rw [primeAtlas_eq]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, by omega⟩, (primeTest67_iff hh).mpr hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    have hr := List.mem_range'_1.mp (List.mem_filter.mp hp).1
    exact ⟨hr.1, by omega⟩

def minRest13 (sentinel : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | m + 1, [] => (sentinel ^ (m + 1), (sentinel - 1) ^ (m + 1))
  | m + 1, p :: ps =>
    let z := minRest13 sentinel m ps
    (p * z.1, (p - 1) * z.2)

private def floorList (v : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m + 1, [] => List.replicate (m + 1) v
  | m + 1, p :: ps => p :: floorList v m ps

private lemma minRest_eq (v m : ℕ) (ps : List ℕ) :
    minRest13 v m ps = ((floorList v m ps).prod, ((floorList v m ps).map (· - 1)).prod) := by
  induction m generalizing ps with
  | zero => simp [floorList, minRest13]
  | succ m ih =>
    cases ps with
    | nil => simp [floorList, minRest13]
    | cons p ps => simp [floorList, minRest13, ih]

private lemma floorList_nil (v m : ℕ) : floorList v m [] = List.replicate m v := by
  cases m <;> rfl

private lemma paddedMatch {lo v : ℕ} {ps : List ℕ} {t : List (ℕ × ℕ)}
    (A : Atlas lo v ps) (hl : 2 ≤ lo) (st : t.Pairwise (fun a b => a.1 < b.1))
    (pr : ∀ a ∈ t, a.1.Prime ∧ lo ≤ a.1) :
    (floorList v t.length ps).Forall₂ (fun p a => p ≤ a.1) t ∧
      ∀ p ∈ floorList v t.length ps, 2 ≤ p := by
  induction t generalizing lo ps with
  | nil => simp [floorList]
  | cons a t ih =>
    obtain ⟨ap, low⟩ := pr a (.head _)
    have h := A.head_le ap low
    have st' := List.pairwise_cons.mp st
    cases ps with
    | nil =>
      have h' := ih A hl st'.2 (fun b mb => pr b (.tail _ mb))
      rw [floorList_nil] at h' ⊢
      simp only [List.length_cons, List.replicate_succ]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans A.le_sentinel) (h'.2 p)⟩
    | cons q qs =>
      have qlo := (A.bounds q (.head _)).1
      change q ≤ a.1 at h
      have h' := ih A.tail (by omega) st'.2 (fun b mb =>
        ⟨(pr b (.tail _ mb)).1, by have := st'.1 b mb; omega⟩)
      simp only [List.length_cons, floorList]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans qlo) (h'.2 p)⟩

lemma Actual.minRestBounds {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ tail)) (cap : n < 10 ^ 21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a ∈ tail, lo ≤ a.1) :
    let z := minRest13 v tail.length ps
    factValue pre * z.1 < 10 ^ 21 ∧ 2 * factValue pre * z.2 < factSigma pre * z.1 := by
  let st := (List.pairwise_append.mp f.sorted).2.1
  obtain ⟨mt, hp⟩ := paddedMatch A low st (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  simpa only [minRest_eq] using f.prefixMatched cap mt hp

lemma Actual.minRest_le {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ tail)) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a ∈ tail, lo ≤ a.1) :
    (minRest13 v tail.length ps).1 ≤ factValue tail := by
  obtain ⟨mt, hp⟩ := paddedMatch A low (List.pairwise_append.mp f.sorted).2.1 (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  rw [minRest_eq]
  apply (matchedFloors mt hp).1.trans
  apply minProdLe
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1.two_le, h.2.2⟩

def cut13 (k s u v : ℕ) : Bool :=
  decide (10 ^ 21 ≤ k * u ∨ s * u ≤ 2 * k * v)

lemma Actual.cut13_false {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ tail)) (cap : n < 10 ^ 21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a ∈ tail, lo ≤ a.1) :
    cut13 (factValue pre) (factSigma pre) (minRest13 v tail.length ps).1
      (minRest13 v tail.length ps).2 = false := by
  obtain ⟨h1, h2⟩ := f.minRestBounds cap A low floors
  simp only [cut13, decide_eq_false_iff_not]
  omega

def powers13 (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, e, z, g =>
    let zz := z * p
    let gg := g * p + 1
    let x := k * zz
    let y := s * gg
    if 10 ^ 21 ≤ x * u ∨ 2 * x ≤ y then true
    else step (e + 1) x y && powers13 k s p u step fuel (e + 1) zz gg

def primes13 (sentinel r k s : ℕ)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => let z := minRest13 sentinel (r + 1) []; cut13 k s z.1 z.2
  | p :: ps =>
    let z := minRest13 sentinel r ps
    cut13 k s (p * z.1) ((p - 1) * z.2) ||
      (powers13 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primes13 sentinel r k s step ps)

private lemma powers13_extract {k s p u fuel done target : ℕ} {step : ℕ → ℕ → ℕ → Bool}
    (gt : done < target) (hmax : target ≤ done + fuel)
    (live : ∀ i, done < i → i ≤ target → k * p ^ i * u < 10 ^ 21 ∧ s * geom p i < 2 * (k * p ^ i))
    (ok : powers13 k s p u step fuel done (p ^ done) (geom p done) = true) :
    step target (k * p ^ target) (s * geom p target) = true := by
  induction fuel generalizing done with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cap, defi⟩ := live (done + 1) (by omega) (by omega)
    have pass : ¬(10 ^ 21 ≤ k * p ^ (done + 1) * u ∨ 2 * (k * p ^ (done + 1)) ≤ s * geom p (done + 1)) := by omega
    rw [powers13, ← pow_succ, ← geom_succ, if_neg pass, Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show done + 1 ≤ target by omega) with eq | lt
    · exact eq ▸ ok.1
    · exact ih lt (by omega) (fun i h => live i (by omega)) ok.2

private lemma exp_lt_49 {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p, e) :: tail)) (cap : n < 10 ^ 21) : e < 49 := by
  have h := f.factors (p, e) (List.mem_append_right _ (.head _))
  have p2 : 2 ≤ p := h.1.two_le
  have odd : ¬2 ∣ p := h.2.1.not_two_dvd_nat
  have p3 : 3 ≤ p := by omega
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have vd := Nat.le_of_dvd f.abundant.pos (f.partialDvd (u := e) le_rfl)
  by_contra! he
  have low : 3 ^ 49 ≤ p ^ e := (Nat.pow_le_pow_left p3 _).trans (Nat.pow_le_pow_right (by omega) he)
  have up := Nat.le_mul_of_pos_left (p ^ e) vp
  have huge : 10 ^ 21 ≤ 3 ^ 49 := by decide
  omega

lemma Actual.primes13_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p, e) :: tail)) (cap : n < 10 ^ 21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool}
    (ok : primes13 v tail.length (factValue pre) (factSigma pre) step ps = true) :
    ∃ post, Atlas (p + 1) v post ∧
      step p e (factValue pre * p ^ e) (factSigma pre * geom p e) post = true := by
  have fpd := f.factors (p, e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut13_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    exact False.elim (Bool.noConfusion (ok.symm.trans no))
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut13_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut13 _ _ (q * (minRest13 v tail.length qs).1) ((q - 1) * (minRest13 v tail.length qs).2) = false at no
    simp only [primes13, no, Bool.false_or, Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine ⟨qs, A.tail, ?_⟩
      have fs : Actual n ((pre ++ [(q, e)]) ++ tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors, factValue, mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre * q ^ i * (minRest13 v tail.length qs).1 < 10 ^ 21 ∧
          factSigma pre * geom q i < 2 * (factValue pre * q ^ i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers13_extract (step := fun i x y => step q i x y qs) (done := 0) (fuel := 48)
        fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2

private lemma tailFloor {fs : List (ℕ × ℕ)} {b : ℕ}
    (h : ∀ a ∈ fs, b ≤ a.1 ∧ 0 < a.1 ∧ 1 ≤ a.2) : b ^ fs.length ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue]
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    obtain ⟨hb, hp, he⟩ := h _ (.head _)
    have hpow : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp he
    simpa only [List.length_cons, factValue, pow_succ'] using
      Nat.mul_le_mul (hb.trans hpow) (ih fun a ha => h a (.tail _ ha))

private lemma widthMult {a v z L : ℕ} (h : a + 2 * L ≤ v + 1) (hl : 1 ≤ L) (hz : 0 < z) :
    z * a + 2 * L ≤ z * v + 1 := by
  have hm := Nat.mul_le_mul_left z (show a + (2 * L - 1) ≤ v by omega)
  have hw := Nat.le_mul_of_pos_left (2 * L - 1) hz
  rw [Nat.mul_add] at hm
  omega

private lemma uniformProperSum (k : ℕ) : sigma 1 k = k.properDivisors.sum id + k := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; rfl

lemma tailCoverUniform {fs : List (ℕ × ℕ)} {k b L Q M cap : ℕ}
    (hk : 0 < k) (hL : 1 ≤ L) (hMQ : M ≤ Q) (hMb : M ≤ b * b)
    (hv : factValid fs = true) (hc : k.Coprime (factValue fs))
    (bounds : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2)
    (hsort : fs.Pairwise (fun u v => u.1 ≤ v.1))
    (hfit : k * factValue fs < cap) (hcut : cap ≤ k * Q * M ^ (fs.length - 1))
    (hS : 2 * L ≤ k.properDivisors.sum id)
    (small : Q * L + 2 * L ≤ k.properDivisors.sum id + 1)
    (large : k + 2 * L ≤ b * k.properDivisors.sum id + 1)
    (base : Cover k.properDivisors L (k.properDivisors.sum id - L)) :
    Cover (k * factValue fs).properDivisors L ((k * factValue fs).properDivisors.sum id - L) := by
  induction fs generalizing k Q with
  | nil => simpa [factValue] using base
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hp, hpt⟩ := hv.1
    obtain ⟨hbp, he⟩ := bounds _ (.head _)
    have zp := pow_pos hp.pos e
    have pz : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he
    have bz := hbp.trans pz
    have hrest (a) (ha : a ∈ t) := bounds a (.tail _ ha)
    rw [factValue] at hfit hc ⊢
    rw [← Nat.mul_assoc] at hfit ⊢
    have hpair := List.pairwise_cons.mp hsort
    have hck := Nat.coprime_mul_iff_right.mp hc
    have hcp := (Nat.coprime_pow_left_iff (by omega : 0 < e) _ _).mp hck.1.symm
    have hcap : cap ≤ k * Q * M ^ t.length := by simpa using hcut
    have hpQ : p ≤ Q := by
      by_contra! bad
      have htail : M ^ t.length ≤ factValue t := by
        apply tailFloor
        intro a ha
        have low := hpair.1 a ha
        exact ⟨(hMQ.trans bad.le).trans low, hp.pos.trans_le low, (hrest a ha).2⟩
      have hbad : k * Q * M ^ t.length ≤ k * p ^ e * factValue t :=
        Nat.mul_le_mul (Nat.mul_le_mul_left k (bad.le.trans pz)) htail
      omega
    have grow := coverPrimePowerScalar (e := e) hp hk hcp (uniformProperSum k) hL hS base
      (by have := Nat.mul_le_mul_right L hpQ; omega)
      (by change b ≤ p at hbp; have := Nat.mul_le_mul_right (k.properDivisors.sum id) hbp; omega)
    rw [uniformProperSum (k * p ^ e), Nat.add_sub_cancel] at grow
    by_cases ht : t = []
    · subst t; simpa [factValue] using grow
    have hlen : 0 < t.length := List.length_pos_iff.mpr ht
    have hsc : p ^ e * (k.properDivisors.sum id) ≤ (k * p ^ e).properDivisors.sum id := by
      simpa only [Nat.mul_comm] using scaledProperSum (m := k) zp
    have hmass := (Nat.le_mul_of_pos_left (k.properDivisors.sum id) zp).trans hsc
    have mzz : M ≤ p ^ e * p ^ e := hMb.trans (Nat.mul_le_mul bz bz)
    apply ih (Q := p ^ e * Q) (Nat.mul_pos hk zp) (hMQ.trans (Nat.le_mul_of_pos_left Q zp))
      hv.2 (Nat.coprime_mul_iff_left.mpr ⟨hck.2, hpt.pow_left e⟩) hrest hpair.2 hfit
      _ (hS.trans hmass) _ _ grow
    · calc
        cap ≤ k * Q * (M ^ (t.length - 1) * M) := by rwa [← pow_succ, Nat.sub_add_cancel hlen]
        _ ≤ k * Q * (M ^ (t.length - 1) * (p ^ e * p ^ e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mzz)
        _ = _ := by ring
    · have w := widthMult small hL zp; rw [← Nat.mul_assoc] at w; omega
    · have w := widthMult large hL zp
      have v := Nat.mul_le_mul_left b hsc
      rw [Nat.mul_left_comm b] at v
      rw [Nat.mul_comm (p ^ e) k] at w
      omega

lemma succDvdGeomOdd {p e : ℕ} (he : Odd e) : p + 1 ∣ geom p e := by
  obtain ⟨j, rfl⟩ := he
  induction j with
  | zero => simp [geom, Finset.sum_range_succ, Nat.add_comm]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega, geom_succ, geom_succ]
    rw [show (geom p (2 * j + 1) * p + 1) * p + 1 = geom p (2 * j + 1) * (p * p) + (p + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

def coefficient13 : ℕ → ℕ → ℕ → ℤ → ℤ → Option ℤ
  | 0, _, _, _, _ => none
  | _ + 1, 0, _, _, a' => some a'
  | fuel + 1, r + 1, r', a, a' =>
    coefficient13 fuel (r' % (r + 1)) (r + 1) (a' - (r' / (r + 1) : ℕ) * a) a

lemma coefficient13_spec {fuel r r' : ℕ} {a a' c : ℤ}
    (h : coefficient13 fuel r r' a a' = some c) (b b' : ℤ) :
    c = (Nat.xgcdAux r a b r' a' b').2.1 := by
  induction fuel generalizing r r' a a' b b' with
  | zero => simp [coefficient13] at h
  | succ fuel ih =>
    cases r with
    | zero => simpa [coefficient13, Nat.xgcd_zero_left, eq_comm] using h
    | succ r =>
      rw [Nat.xgcdAux_rec (Nat.succ_pos r)]
      exact ih h _ _

def fastGcdA13 (x y : ℕ) : ℤ :=
  (coefficient13 128 x y 1 0).getD (x.gcdA y)

lemma fastGcdA13_eq (x y : ℕ) : fastGcdA13 x y = x.gcdA y := by
  unfold fastGcdA13
  cases h : coefficient13 128 x y 1 0 with
  | none => rfl
  | some c => exact coefficient13_spec h 0 1

def probeWindow13 (accept : ℕ → Bool) (g m : ℕ) (v : ℤ) (e lo hi : ℕ) : Bool :=
  let t := (e : ℤ) * v
  let first := ((g : ℤ) * lo + t - 1) / (m : ℤ) + 1
  let last := ((g : ℤ) * hi + t) / (m : ℤ)
  if last < first then false else
    decide (15 < last - first) || (List.range ((last - first).toNat + 1)).any fun i =>
      accept ((((first + (i : ℤ)) * m - t) / (g : ℤ)).toNat)

lemma probeWindow13_actual {accept : ℕ → Bool} {a m e x lo hi : ℕ}
    (ha : 0 < a) (hm : 0 < m) (hlo : lo ≤ x) (hhi : x ≤ hi) (hd : m ∣ a * x + e)
    (yes : accept x = true) :
    probeWindow13 accept (a.gcd m) m (fastGcdA13 a m) e lo hi = true := by
  rw [fastGcdA13_eq]
  obtain ⟨y, hy⟩ := hd
  let g := a.gcd m
  let u := a.gcdA m
  let v := a.gcdB m
  let z := (y : ℤ) * u + v * x
  let t := (e : ℤ) * u
  let first := ((g : ℤ) * lo + t - 1) / (m : ℤ) + 1
  let last := ((g : ℤ) * hi + t) / (m : ℤ)
  have gb : (g : ℤ) = a * u + m * v := Nat.gcd_eq_gcd_ab a m
  have gp : (0 : ℤ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left m ha
  have mp : (0 : ℤ) < m := by exact_mod_cast hm
  have xy : (a : ℤ) * x + e = m * y := by exact_mod_cast hy
  have mult : (g : ℤ) * x + t = z * m := by
    calc
      (g : ℤ) * x + t = ((a : ℤ) * x + e) * u + m * v * x := by dsimp [t]; rw [gb]; ring
      _ = z * m := by rw [xy]; dsimp [z]; ring
  have h1 := mul_le_mul_of_nonneg_left (show (lo : ℤ) ≤ x by exact_mod_cast hlo) gp.le
  have h2 := mul_le_mul_of_nonneg_left (show (x : ℤ) ≤ hi by exact_mod_cast hhi) gp.le
  have below : first ≤ z := by
    have h := (Int.ediv_lt_iff_lt_mul mp).mpr (show (g : ℤ) * lo + t - 1 < z * m by omega)
    dsimp [first]; omega
  have above : z ≤ last := (Int.le_ediv_iff_mul_le mp).mpr (by omega)
  change (if last < first then false else
    decide (15 < last - first) || (List.range ((last - first).toNat + 1)).any fun i =>
      accept ((((first + (i : ℤ)) * m - t) / (g : ℤ)).toNat)) = true
  rw [if_neg (by omega : ¬last < first), Bool.or_eq_true]
  apply Or.inr
  apply List.any_eq_true.mpr
  refine ⟨(z - first).toNat, List.mem_range.mpr (by omega), ?_⟩
  have idz : first + ((z - first).toNat : ℤ) = z := by omega
  rw [idz, show z * (m : ℤ) - t = (g : ℤ) * x by omega, Int.mul_ediv_cancel_left _ gp.ne']
  simpa using yes

def probeLow13 (accept : ℕ → Bool) (k m L bits lo hi : ℕ) : Bool :=
  let g := (2 * k).gcd m
  let v := fastGcdA13 (2 * k) m
  decide (L ≤ g) || (List.range ((L - 1) / g)).all fun i =>
    let e := g * (i + 1)
    bits.testBit e || !(probeWindow13 accept g m v e lo hi)

lemma probeLow13_bit {accept : ℕ → Bool} {k m L bits lo hi x e : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hlo : lo ≤ x) (hhi : x ≤ hi) (he : 0 < e) (hL : e < L)
    (hd : m ∣ (2 * k) * x + e) (yes : accept x = true)
    (ok : probeLow13 accept k m L bits lo hi = true) : bits.testBit e = true := by
  let g := (2 * k).gcd m
  have apos : 0 < 2 * k := Nat.mul_pos (by decide) hk
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ apos
  have dv1 : g ∣ (2 * k) * x + e := (Nat.gcd_dvd_right ..).trans hd
  have dv2 : g ∣ (2 * k) * x := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) x
  have gd : g ∣ e := (Nat.dvd_add_right dv2).mp dv1
  have rel := Nat.le_of_dvd he gd
  simp only [probeLow13, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with large | entries
  · change L ≤ g at large; omega
  obtain ⟨j, hj⟩ := gd
  have jpos : 0 < j := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hj; omega
  have jle : j ≤ (L - 1) / g :=
    (Nat.le_div_iff_mul_le gp).mpr (by simpa [Nat.mul_comm j g] using (show g * j ≤ L - 1 by omega))
  have use := List.all_eq_true.mp entries (j - 1) (List.mem_range.mpr (show j - 1 < (L - 1) / g by omega))
  change (bits.testBit (g * (j - 1 + 1)) || !probeWindow13 accept g m (fastGcdA13 (2 * k) m)
    (g * (j - 1 + 1)) lo hi) = true at use
  rw [show j - 1 + 1 = j by omega, ← hj, probeWindow13_actual apos hm hlo hhi hd yes] at use
  simpa using use

def probeStop13 (accept : ℕ → Bool) (bits k s L b remaining lo hi m : ℕ) : Bool :=
  let S := s - k
  let Q := (S + 1 - 2 * L) / L
  let M := min Q (b * b)
  decide (0 < L ∧ 2 * L ≤ S ∧ k + 2 * L ≤ b * S + 1 ∧ 10 ^ 21 ≤ k * Q * M ^ (remaining - 1)) &&
    probeLow13 accept k m L bits lo hi

lemma probeStop13_sound {accept : ℕ → Bool} {bits k s L b lo hi m : ℕ}
    {fs : List (ℕ × ℕ)} (hk : 0 < k) (hs : sigma 1 k = s) (hv : factValid fs = true)
    (cp : k.Coprime (factValue fs)) (pos : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2)
    (ordered : fs.Pairwise (fun p q => p.1 ≤ q.1))
    (size : k * factValue fs < 10 ^ 21)
    (hlow : sigma 1 (k * factValue fs) < 2 * (k * factValue fs) + L → lo ≤ factValue fs)
    (hhigh : factValue fs ≤ hi)
    (mpos : 0 < m) (md : m ∣ sigma 1 (k * factValue fs)) (yes : accept (factValue fs) = true)
    (ab : 2 * (k * factValue fs) < sigma 1 (k * factValue fs)) (hL : L ≤ k * factValue fs)
    (middle : Cover k.properDivisors L (k.properDivisors.sum id - L))
    (low : ∀ e < L, bits.testBit e = true → ∃ T ⊆ (k * factValue fs).properDivisors, T.sum id = e)
    (ok : probeStop13 accept bits k s L b fs.length lo hi m = true) :
    (k * factValue fs).Pseudoperfect := by
  simp only [probeStop13, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨lpos, sLo, kLo, capLo⟩, win⟩ := ok
  have sig : k.properDivisors.sum id = s - k := by
    rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; simp
  have qLo := Nat.div_mul_le_self (s - k + 1 - 2 * L) L
  have hsum : (s - k + 1 - 2 * L) / L * L + 2 * L ≤ k.properDivisors.sum id + 1 := by omega
  have Qcover := tailCoverUniform hk lpos (min_le_left _ _) (min_le_right _ _)
    hv cp pos ordered size capLo (sig ▸ sLo) hsum (sig ▸ kLo) middle
  let n := k * factValue fs
  let E := sigma 1 n - 2 * n
  have hn : 0 < n := Nat.mul_pos hk (factValue_pos_of_valid hv)
  have epos : 0 < E := Nat.sub_pos_of_lt ab
  have eq : 2 * n + E = sigma 1 n := by dsimp [n, E]; omega
  by_cases he : E < L
  · have div : m ∣ 2 * k * factValue fs + E := by rwa [Nat.mul_assoc, eq]
    have close : sigma 1 n < 2 * n + L := by omega
    have bit := probeLow13_bit hk mpos (hlow close) hhigh epos he div yes win
    obtain ⟨T, hT, hE⟩ := low E he bit
    apply pseudoOfExcessCover (D := n.properDivisors) (L := E) (H := E) hn (by rfl) _ eq.symm le_rfl le_rfl
    intro z hz hz'; exact ⟨T, hT, by omega⟩
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
    change 2 * n + E = n.properDivisors.sum id + n at eq
    obtain ⟨T, hT, ht⟩ := Qcover n hL (show n ≤ n.properDivisors.sum id - L by omega)
    exact ⟨hn, T, hT, ht⟩

private lemma recipSigma (u : ℕ) (hp : 0 < u) :
    (u : ℝ) * (1 + ∑ p ∈ u.primeFactors, (p : ℝ)⁻¹) ≤ sigma 1 u := by
  let f (p : ℕ) := u / p
  have eqn p (h : p ∈ u.primeFactors) : f p * p = u := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)
  have inj : Set.InjOn f (u.primeFactors : Set ℕ) := by
    intro p hp' q hq he
    have eq := eqn q hq; rw [← he] at eq
    have ppos : 0 < f p := Nat.div_pos (Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactors hp')) (Nat.prime_of_mem_primeFactors hp').pos
    exact Nat.eq_of_mul_eq_mul_left ppos ((eqn p hp').trans eq.symm)
  have sub : u.primeFactors.image f ⊆ u.properDivisors := by
    intro x hx; obtain ⟨p, hm, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_properDivisors.mpr ⟨⟨p, (eqn p hm).symm⟩, Nat.div_lt_self hp (Nat.prime_of_mem_primeFactors hm).one_lt⟩
  have nn := Finset.sum_le_sum_of_subset_of_nonneg (f := id) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (fun _ ha _ hb eq => inj ha hb eq)] at nn
  have nh : u + ∑ p ∈ u.primeFactors, u / p ≤ sigma 1 u := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ p ∈ u.primeFactors, u / p ≤ u.properDivisors.sum id at nn
    simp only [id_eq] at nn; omega
  have rr := (Nat.cast_le (α := ℝ)).mpr nh
  push_cast at rr
  rw [mul_add, mul_one, Finset.mul_sum]
  refine (le_of_eq (congrArg ((u : ℝ) + ·) (Finset.sum_congr rfl ?_))).trans rr
  intro p hp'
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp') (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp').ne_zero)]
  rfl

def closeFloor13 (k s L r lo : ℕ) : ℕ :=
  max lo ((s * r * lo / ((2 * k - s) * lo + L)) ^ r)

lemma closeFloor13_le {k s L u lo : ℕ} (hu : 0 < u) (hs : 0 < s) (hlo : lo ≤ u)
    (hd : s ≤ 2 * k) (hnear : s * sigma 1 u < 2 * k * u + L) :
    closeFloor13 k s L u.primeFactors.card lo ≤ u := by
  unfold closeFloor13
  apply max_le hlo
  let q := s * u.primeFactors.card * lo / ((2 * k - s) * lo + L)
  change q ^ u.primeFactors.card ≤ u
  by_cases hr : u.primeFactors.card = 0
  · simpa [hr] using (show 1 ≤ u by omega)
  by_cases hq : q = 0
  · simp [hq, zero_pow hr]
  by_cases hl : lo = 0
  · simp [q, hl] at hq
  have ur : (0 : ℝ) < u := by exact_mod_cast hu
  have sr : (0 : ℝ) < s := by exact_mod_cast hs
  have lr : (0 : ℝ) < lo := by exact_mod_cast Nat.pos_of_ne_zero hl
  have qr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  let S := ∑ p ∈ u.primeFactors, (p : ℝ)⁻¹
  have sm := recipSigma u hu; change (u : ℝ) * (1 + S) ≤ _ at sm
  have near := (Nat.cast_lt (α := ℝ)).mpr hnear; push_cast at near
  let delta := (2 * k - s : ℕ)
  have delt : (delta : ℝ) = 2 * (k : ℝ) - (s : ℝ) := by simp [delta, Nat.cast_sub hd]
  have cut : (s : ℝ) * u * S < (delta : ℝ) * u + L := by
    have h := (mul_le_mul_of_nonneg_left sm sr.le).trans_lt near; rw [delt]; linarith only [h]
  have window : ((s : ℝ) * lo) * S < delta * lo + (L : ℝ) := by
    apply lt_of_mul_lt_mul_right (a := (u : ℝ))
    have le : (lo : ℝ) * L ≤ (u : ℝ) * L := by gcongr
    nlinarith only [mul_lt_mul_of_pos_left cut lr, le]
    exact ur.le
  have floor_nat : q * (delta * lo + L) ≤ s * u.primeFactors.card * lo := Nat.div_mul_le_self _ _
  have floor := (Nat.cast_le (α := ℝ)).mpr floor_nat; push_cast at floor
  have hsum : (q : ℝ) * S < u.primeFactors.card := by
    apply lt_of_mul_lt_mul_right (a := (s : ℝ) * lo)
    nlinarith only [(mul_lt_mul_of_pos_left window qr).trans_le floor]
    exact (mul_pos sr lr).le
  have logarithm := Finset.sum_le_sum (s := u.primeFactors) (fun p hp =>
    Real.log_le_sub_one_of_pos (show 0 < (q : ℝ) / p from div_pos qr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)))
  rw [Finset.sum_sub_distrib] at logarithm
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv, ← Finset.mul_sum] at logarithm
  have hp' : 0 < ∏ p ∈ u.primeFactors, (p : ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have lneg : Real.log (∏ p ∈ u.primeFactors, (q : ℝ) / p) < 0 := by
    rw [Real.log_prod (fun p hp => (div_pos qr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)).ne')]
    simpa only [div_eq_mul_inv] using (lt_of_le_of_lt logarithm (sub_neg.mpr hsum))
  have hpLt : (∏ p ∈ u.primeFactors, (q : ℝ) / p) < 1 := by
    by_contra! HH; exact lneg.not_ge (Real.log_nonneg HH)
  rw [Finset.prod_div_distrib, Finset.prod_const, div_lt_iff₀ hp', one_mul] at hpLt
  have tail : q ^ u.primeFactors.card ≤ ∏ p ∈ u.primeFactors, p := by
    apply Nat.cast_le (α := ℝ) |>.mp; simpa only [Nat.cast_pow, Nat.cast_prod] using hpLt.le
  exact tail.trans (Nat.le_of_dvd hu u.prod_primeFactors_dvd)

def roughPrimes13 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma roughPrimes_spec :
    roughPrimes13 = (List.range' 2 508).filter primeTest67 := by decide +kernel

private lemma trialAtlas : Atlas 2 510 roughPrimes13 := by
  rw [roughPrimes_spec]
  refine ⟨by decide, ?_, (List.pairwise_lt_range' 1 (by decide)).filter _, ?_⟩
  · intro p hp lo hi
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo, hi⟩, (primeTest67_iff (by omega)).mpr hp⟩
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

def stripTrial13 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p = 0 then stripTrial13 p fuel (x / p) else x

private lemma stripTrial13_exact {p x : ℕ} (hp : p.Prime) (hn : ¬p ∣ x) {e fuel : ℕ}
    (he : e ≤ fuel) : stripTrial13 p fuel (p ^ e * x) = x := by
  induction fuel generalizing e with
  | zero => simp [show e = 0 by omega, stripTrial13]
  | succ fuel ih =>
    cases e with
    | zero => simp [stripTrial13, Nat.dvd_iff_mod_eq_zero.not.mp hn]
    | succ e =>
      rw [pow_succ', Nat.mul_assoc, stripTrial13, Nat.mul_mod_right, if_pos rfl,
        Nat.mul_div_cancel_left _ hp.pos]
      exact ih (by omega)

def trialLoop13 (b : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], r, P => decide ((max b 510) ^ r ≤ P ∧ (r = 0 → P = 1))
  | p :: ps, r, P => if P % p = 0 then
      decide (b ≤ p ∧ 0 < r) && trialLoop13 b ps (r - 1) (stripTrial13 p 72 P)
    else trialLoop13 b ps r P

def roughTrial13 (b r P : ℕ) : Bool := trialLoop13 b roughPrimes13 r P

lemma primeDivisor_inFactors {fs : List (ℕ × ℕ)} {p : ℕ}
    (hv : ∀ a ∈ fs, a.1.Prime ∧ 0 < a.2) (hp : p.Prime) (hd : p ∣ factValue fs) :
    p ∈ fs.map Prod.fst := by
  have pos := factValuePos (fun a ha => ⟨(hv a ha).1.two_le, (hv a ha).2⟩)
  have m := hp.mem_primeFactors hd pos.ne'
  rwa [factorSupport hv, List.mem_toFinset] at m

lemma primeDivisor_floor {fs : List (ℕ × ℕ)} {b p : ℕ}
    (hv : ∀ a ∈ fs, a.1.Prime ∧ 0 < a.2) (floor : ∀ a ∈ fs, b ≤ a.1)
    (hp : p.Prime) (hd : p ∣ factValue fs) : b ≤ p := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (primeDivisor_inFactors hv hp hd)
  exact floor a ha

private lemma minPowValue {x : ℕ} {fs : List (ℕ × ℕ)}
    (h : ∀ a ∈ fs, x ≤ a.1) (hp : ∀ a ∈ fs, a.1.Prime ∧ 0 < a.2) :
    x ^ fs.length ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue]
  | cons a fs ih =>
    obtain ⟨p, e⟩ := a
    have pe := hp (p, e) (.head _)
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right pe.1.pos pe.2
    rw [pow_one] at h1
    simp only [List.length_cons, pow_succ', factValue]
    exact Nat.mul_le_mul ((h _ (.head _)).trans h1) (ih (fun a ha => h a (.tail _ ha)) (fun a ha => hp a (.tail _ ha)))

private lemma trialLoop13_sound {lo b : ℕ} {ps : List ℕ} {fs : List (ℕ × ℕ)}
    (A : Atlas lo 510 ps) (primes : ∀ p ∈ ps, p.Prime)
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (lower : ∀ a ∈ fs, lo ≤ a.1)
    (pr : ∀ a ∈ fs, a.1.Prime ∧ 0 < a.2) (floor : ∀ a ∈ fs, b ≤ a.1)
    (cap : factValue fs < 10 ^ 21) : trialLoop13 b ps fs.length (factValue fs) = true := by
  induction ps generalizing lo fs with
  | nil =>
    have l (a) (ha : a ∈ fs) : 510 ≤ a.1 := A.head_le (pr a ha).1 (lower a ha)
    exact decide_eq_true ⟨minPowValue (fun a ha => max_le (floor a ha) (l a ha)) pr,
      fun hz => by rw [List.length_eq_zero_iff.mp hz]; rfl⟩
  | cons p ps ih =>
    have pp := primes p (.head _)
    have prip (q) (hq : q ∈ ps) := primes q (.tail _ hq)
    by_cases div : p ∣ factValue fs
    · have mem := primeDivisor_inFactors pr pp div
      cases fs with
      | nil => simp at mem
      | cons a fs =>
        obtain ⟨q, e⟩ := a
        have qlo : p ≤ q := A.head_le (pr (q, e) (.head _)).1 (lower _ (.head _))
        obtain ⟨t, ht, eq⟩ := List.mem_map.mp mem
        have phead : p = q := by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact eq.symm
          · have z := (List.pairwise_cons.mp sort).1 t ht; omega
        subst q
        have sub (t) (ht : t ∈ fs) := pr t (.tail _ ht)
        have newlow (t) (ht : t ∈ fs) : p + 1 ≤ t.1 := (List.pairwise_cons.mp sort).1 t ht
        have pe := pr (p, e) (.head _)
        have co : ¬p ∣ factValue fs := fun hd => by have := primeDivisor_floor sub newlow pp hd; omega
        have valpos := factValuePos (fun a ha => ⟨(sub a ha).1.two_le, (sub a ha).2⟩)
        change p ^ e * factValue fs < 10 ^ 21 at cap
        have emax : e ≤ 72 := by
          by_contra! e'
          have le : 2 ^ 73 ≤ p ^ e := (Nat.pow_le_pow_left pp.two_le _).trans (Nat.pow_le_pow_right pp.pos e')
          have mul := Nat.le_mul_of_pos_right (p ^ e) valpos
          omega
        rw [trialLoop13, if_pos (Nat.dvd_iff_mod_eq_zero.mp div)]
        simp only [List.length_cons, factValue, Nat.succ_sub_one,
          stripTrial13_exact pp co emax, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨floor (p, e) (.head _), Nat.zero_lt_succ _⟩,
          ih A.tail prip (List.pairwise_cons.mp sort).2 newlow sub (fun a ha => floor a (.tail _ ha))
            ((Nat.le_mul_of_pos_left _ (pow_pos pp.pos e)).trans_lt cap)⟩
    · rw [trialLoop13, if_neg (Nat.dvd_iff_mod_eq_zero.not.mp div)]
      apply ih A.tail prip sort _ pr floor cap
      intro a ha
      have ple : p ≤ a.1 := A.head_le (pr a ha).1 (lower a ha)
      by_contra! low
      have eq : p = a.1 := by omega
      have hit : a.1 ∈ (factValue fs).primeFactors := by
        rw [factorSupport pr]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
      exact div (eq ▸ Nat.dvd_of_mem_primeFactors hit)

lemma Actual.roughTrial13_ok {n b : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ tail)) (hc : n < 10 ^ 21) (floor : ∀ a ∈ tail, b ≤ a.1) :
    roughTrial13 b tail.length (factValue tail) = true := by
  have val := f.value; rw [factValue_append_factors] at val
  have pos := factValue_pos_of_valid (factValid_append_split f.valid).1
  apply trialLoop13_sound trialAtlas _ (List.pairwise_append.mp f.sorted).2.1
    (fun a ha => (f.factors a (List.mem_append_right _ ha)).1.two_le)
    (fun a ha => have h := f.factors a (List.mem_append_right _ ha); ⟨h.1, h.2.2⟩)
    floor ((Nat.le_mul_of_pos_left _ pos).trans_lt (val.trans_lt hc))
  intro p hp
  rw [roughPrimes_spec] at hp
  obtain ⟨in_range, test⟩ := List.mem_filter.mp hp
  have range := List.mem_range'_1.mp in_range
  exact (primeTest67_iff (by omega)).mp test

def oddExponentCount : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, e) :: fs => if e % 2 = 1 then oddExponentCount fs + 1 else oddExponentCount fs

lemma oddExponentCount_dvd (fs : List (ℕ × ℕ)) (ho : ∀ pe ∈ fs, Odd pe.1) :
    2 ^ oddExponentCount fs ∣ factSigma fs := by
  induction fs with
  | nil => simp [oddExponentCount, factSigma]
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    have ht := ih (fun pe hm => ho pe (List.mem_cons_of_mem _ hm))
    simp only [oddExponentCount, factSigma]
    split
    · rename_i he
      obtain ⟨j, hj⟩ := ho (p, e) (by simp)
      have two : 2 ∣ p + 1 := ⟨j + 1, by dsimp at hj; omega⟩
      have hg := two.trans (succDvdGeomOdd (Nat.odd_iff.mpr he))
      rw [pow_succ, Nat.mul_comm _ 2]
      exact Nat.mul_dvd_mul hg ht
    · exact dvd_mul_of_dvd_right ht _

lemma sigmaTailDvdTwoPow {fs : List (ℕ × ℕ)} {h : ℕ}
    (valid : factValid fs = true) (odd : ∀ pe ∈ fs, Odd pe.1)
    (bound : h ≤ oddExponentCount fs) : 2 ^ h ∣ sigma 1 (factValue fs) := by
  rw [sigmaFact fs valid]
  exact (pow_dvd_pow _ bound).trans (oddExponentCount_dvd fs odd)

private def evenBases : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (p, e) :: fs => if e % 2 = 1 then evenBases fs else p :: evenBases fs

private lemma evenBaseProperties (fs : List (ℕ × ℕ)) :
    (evenBases fs).Sublist (fs.map Prod.fst) ∧ (evenBases fs).length + oddExponentCount fs = fs.length := by
  induction fs with
  | nil => simp [evenBases, oddExponentCount]
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    rcases ih with ⟨hne, hlen⟩
    by_cases he : e % 2 = 1
    · simpa [evenBases, oddExponentCount, he, Nat.add_assoc] using
        And.intro (hne.cons p) (show (evenBases fs).length + (oddExponentCount fs + 1) = fs.length + 1 by omega)
    · simpa [evenBases, oddExponentCount, he] using
        And.intro (hne.cons_cons p) (show (evenBases fs).length + 1 + oddExponentCount fs = fs.length + 1 by omega)

private lemma evenBaseCost (fs : List (ℕ × ℕ)) (pos : ∀ x ∈ fs, 0 < x.1 ∧ 0 < x.2) :
    (fs.map Prod.fst).prod * (evenBases fs).prod ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue, evenBases]
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    have ⟨hp, he⟩ := pos (p, e) (by simp)
    have ht := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    by_cases odd : e % 2 = 1
    · simp only [List.map_cons, List.prod_cons, evenBases, if_pos odd, factValue]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (by simpa using (Nat.pow_le_pow_right hp (show 1 ≤ e by exact he))) ht
    · have h2 : 2 ≤ e := by change 0 < e at he; omega
      simp only [List.map_cons, List.prod_cons, evenBases, if_neg odd, factValue]
      have eq : p * (fs.map Prod.fst).prod * (p * (evenBases fs).prod) =
          p ^ 2 * ((fs.map Prod.fst).prod * (evenBases fs).prod) := by ring
      rw [eq]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hp h2) ht

private lemma takeShift (xs : List ℕ) (a j : ℕ) (ord : (a :: xs).Pairwise (· ≤ ·))
    (hlen : j ≤ xs.length) : ((a :: xs).take j).prod ≤ (xs.take j).prod := by
  induction xs generalizing a j with
  | nil =>
    have hj : j = 0 := by simpa using hlen
    subst j; simp
  | cons b xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hb := (List.pairwise_cons.mp ord).1 b (by simp)
      exact Nat.mul_le_mul hb (ih b j (List.pairwise_cons.mp ord).2 (by simpa using hlen))

private lemma takeCostSub {xs ys : List ℕ} (sub : ys.Sublist xs) (ord : xs.Pairwise (· ≤ ·)) :
    (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | cons _ sub ih => exact (takeShift _ _ _ ord sub.length_le).trans (ih (List.pairwise_cons.mp ord).2)
  | cons_cons a _ ih => exact Nat.mul_le_mul_left _ (ih (List.pairwise_cons.mp ord).2)

private lemma prodCostCompare {xs ys : List ℕ} (le : List.Forall₂ (· ≤ ·) xs ys) :
    xs.prod ≤ ys.prod ∧ ∀ i, (xs.take i).prod ≤ (ys.take i).prod := by
  induction le with
  | nil => simp
  | cons hab _ ih =>
    refine ⟨Nat.mul_le_mul hab ih.1, ?_⟩
    intro i; cases i with
    | zero => simp
    | succ i => exact Nat.mul_le_mul hab (ih.2 i)

lemma oddCountOfCost {fs : List (ℕ × ℕ)} {mins : List ℕ} {h hi : ℕ}
    (pos : ∀ x ∈ fs, 0 < x.1 ∧ 0 < x.2) (ord : (fs.map Prod.fst).Pairwise (· ≤ ·))
    (bounds : List.Forall₂ (· ≤ ·) mins (fs.map Prod.fst))
    (hlen : h ≤ fs.length) (size : factValue fs ≤ hi)
    (fail : hi < mins.prod * (mins.take (fs.length - h + 1)).prod) : h ≤ oddExponentCount fs := by
  by_contra! hn
  obtain ⟨hsub, hlen'⟩ := evenBaseProperties fs
  let j := fs.length - h + 1
  have hj : j ≤ (evenBases fs).length := by dsimp [j]; omega
  have hcost := takeCostSub ((List.take_sublist j (evenBases fs)).trans hsub) ord
  rw [List.length_take, Nat.min_eq_left hj] at hcost
  have ht : ((evenBases fs).take j).prod ≤ (evenBases fs).prod := by
    apply Nat.le_of_dvd (List.prod_pos ?_)
    · exact ⟨_, (List.prod_take_mul_prod_drop (evenBases fs) j).symm⟩
    · intro x hx
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp (hsub.subset hx)
      exact (pos pe hpe).1
  have cmp := prodCostCompare bounds
  have all := (Nat.mul_le_mul cmp.1 ((cmp.2 j).trans (hcost.trans ht))).trans (evenBaseCost fs pos)
  exact Nat.not_lt_of_ge (all.trans size) fail

def oddFloorProd13 (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => b * oddFloorProd13 (b + 2) r

def parityGain13 (b remaining nominal hi : ℕ) : ℕ :=
  match remaining with
  | 0 => 0
  | r + 1 => if hi < nominal * b then r + 1 else parityGain13 (b + 2) r (nominal * b) hi

private lemma parityGain_spec (b r nominal hi : ℕ) :
    let h := parityGain13 b r nominal hi
    h ≤ r ∧ (0 < h → hi < nominal * oddFloorProd13 b (r - h + 1)) := by
  induction r generalizing b nominal with
  | zero => simp [parityGain13]
  | succ r ih =>
    dsimp only; rw [parityGain13]
    split
    next cut => simpa [oddFloorProd13] using cut
    next _ =>
      obtain ⟨bound, rest⟩ := ih (b + 2) (nominal * b)
      refine ⟨by omega, ?_⟩
      intro hp
      have h := rest hp
      rw [show r + 1 - parityGain13 (b + 2) r (nominal * b) hi + 1 =
          (r - parityGain13 (b + 2) r (nominal * b) hi + 1) + 1 by omega, oddFloorProd13, ← Nat.mul_assoc]
      exact h

private lemma oddFloor_le_take {b : ℕ} {fs : List (ℕ × ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a ∈ fs, Odd a.1)
    (floor : ∀ a ∈ fs, b ≤ a.1) {j : ℕ} (len : j ≤ fs.length) :
    oddFloorProd13 b j ≤ ((fs.map Prod.fst).take j).prod := by
  induction fs generalizing b j with
  | nil => simp_all [oddFloorProd13]
  | cons a fs ih =>
    cases j with
    | zero => simp [oddFloorProd13]
    | succ j =>
      obtain ⟨ord, sort'⟩ := List.pairwise_cons.mp sort
      have low := floor a (.head _)
      have lo (c) (hc : c ∈ fs) : b + 2 ≤ c.1 := by
        obtain ⟨k, hk⟩ := odd a (.head _)
        obtain ⟨t, ht⟩ := odd c (.tail _ hc)
        have h := ord c hc; omega
      simp only [oddFloorProd13, List.map_cons, List.take_succ_cons, List.prod_cons]
      exact Nat.mul_le_mul low (ih sort' (fun c hc => odd c (.tail _ hc)) lo (by simpa using len))

lemma oddFloorProd13_le_rad {b : ℕ} {fs : List (ℕ × ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a ∈ fs, Odd a.1)
    (floor : ∀ a ∈ fs, b ≤ a.1) :
    oddFloorProd13 b fs.length ≤ (fs.map Prod.fst).prod := by
  have h := oddFloor_le_take sort odd floor (le_refl fs.length)
  rw [List.take_of_length_le (by simp)] at h
  exact h

lemma parityGain13_le_count {b nominal hi : ℕ} {fs : List (ℕ × ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a ∈ fs, Odd a.1)
    (pos : ∀ a ∈ fs, 0 < a.1 ∧ 0 < a.2) (floor : ∀ a ∈ fs, b ≤ a.1)
    (rad : nominal ≤ (fs.map Prod.fst).prod) (size : factValue fs ≤ hi) :
    parityGain13 b fs.length nominal hi ≤ oddExponentCount fs := by
  let h := parityGain13 b fs.length nominal hi
  obtain ⟨bound, fail⟩ := parityGain_spec b fs.length nominal hi
  by_cases zero : h = 0
  · change h ≤ _; omega
  have hp : 0 < h := by omega
  have len : fs.length - h + 1 ≤ fs.length := by omega
  have lt := fail hp
  have prod := oddFloor_le_take sort odd floor len
  apply oddCountOfCost (mins := fs.map Prod.fst) pos _ _ bound size (lt.trans_le (Nat.mul_le_mul rad prod))
  · exact List.pairwise_map.mpr (sort.imp fun h => Nat.le_of_lt h)
  · exact List.forall₂_same.mpr (fun _ _ => le_rfl)

def adjustMod13 (k s b r : ℕ) : ℕ :=
  s * 2 ^ (parityGain13 b r (oddFloorProd13 b r) ((10 ^ 21 - 1) / k))

lemma Actual.adjustMod13_dvd {n b : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ tail)) (cap : n < 10 ^ 21) (floor : ∀ a ∈ tail, b ≤ a.1) :
    adjustMod13 (factValue pre) (factSigma pre) b tail.length ∣ sigma 1 n := by
  obtain ⟨vp, vt, cp⟩ := factValid_append_split f.valid
  have val := f.value; rw [factValue_append_factors] at val
  have vp_pos := factValue_pos_of_valid vp
  have pr := fun a (ha : a ∈ tail) => f.factors a (List.mem_append_right _ ha)
  have odd := fun a ha => (pr a ha).2.1
  have rad := oddFloorProd13_le_rad (List.pairwise_append.mp f.sorted).2.1 odd floor
  have hi_le : factValue tail ≤ (10 ^ 21 - 1) / factValue pre :=
    (Nat.le_div_iff_mul_le vp_pos).mpr (by rw [Nat.mul_comm, val]; omega)
  have bound := parityGain13_le_count (List.pairwise_append.mp f.sorted).2.1 odd
    (fun a ha => ⟨(pr a ha).1.pos, (pr a ha).2.2⟩) floor rad hi_le
  have tailDvd := sigmaTailDvdTwoPow vt odd bound
  rw [← val, isMultiplicative_sigma.map_mul_of_coprime cp, sigmaFact pre vp]
  exact Nat.mul_dvd_mul_left _ tailDvd

def rootK : ℕ := 3 ^ 5 * 5 ^ 3 * 17 ^ 2
def fixedBits : ℕ := prefixBits rootK 23

private lemma fixedBits_witnesses : BitWitnesses rootK.divisors 23 fixedBits :=
  prefixBits_witnesses (by decide)

def parityStop13 (k s L b r lo : ℕ) : Bool :=
  decide (L = 23 ∧ k % rootK = 0) &&
    probeStop13 (roughTrial13 b r) fixedBits k s L b r lo ((10 ^ 21 - 1) / k) (adjustMod13 k s b r)

def nearStop13 (k s L b r lo : ℕ) : Bool :=
  parityStop13 k s L b r (closeFloor13 k s L r lo)

def fullStop13 (k s L b remaining lo : ℕ) : Bool :=
  decide (1 < remaining ∧ 10 ^ 21 * (2 * k - s) ^ remaining ≤ k * (s * (remaining - 1)) ^ remaining) ||
    nearStop13 k s L b remaining lo

lemma fullStop13_sound {n L u b : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ tail)) (cap : n < 10 ^ 21) (nt : tail ≠ [])
    (floors : ∀ x ∈ tail, b ≤ x.1) (hlow : u ≤ factValue tail)
    (cov : 0 < L → GrowCover (factValue pre) L)
    (ok : fullStop13 (factValue pre) (factSigma pre) L b tail.length u = true) :
    n.Pseudoperfect := by
  simp only [fullStop13, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨range, cut⟩ | checked
  · have h := f.prefixAM range
    exact False.elim ((not_le_of_gt h) ((Nat.mul_le_mul_right _ cap.le).trans cut))
  · unfold nearStop13 parityStop13 at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨rfl, hkmod⟩, win⟩ := checked
    let k := factValue pre
    let s := factSigma pre
    let v := factValue tail
    have vv := f.value; rw [factValue_append_factors] at vv
    change k * v = n at vv
    obtain ⟨vp, vt, cp⟩ := factValid_append_split f.valid
    have hk : 0 < k := factValue_pos_of_valid vp
    have hu : 0 < v := factValue_pos_of_valid vt
    have hs : sigma 1 k = s := sigmaFact pre vp
    have defic : s < 2 * k := f.deficientPrefix nt
    have sumk : k.properDivisors.sum id = s - k := by
      rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; simp
    have pps : ∀ a ∈ tail, a.1.Prime ∧ 0 < a.2 :=
      fun a ha => ⟨(f.factors a (List.mem_append_right pre ha)).1, (f.factors a (List.mem_append_right pre ha)).2.2⟩
    have st := (List.pairwise_append.mp f.sorted).2.1
    have hnd : (tail.map Prod.fst).Nodup :=
      List.Pairwise.imp (fun {a b : ℕ} => Nat.ne_of_lt) (by simpa [List.pairwise_map] using st)
    have card : v.primeFactors.card = tail.length := by
      rw [show v.primeFactors = (tail.map Prod.fst).toFinset from factorSupport pps,
        List.toFinset_card_of_nodup hnd, List.length_map]
    have hmul : sigma 1 n = s * sigma 1 v := by
      rw [← vv, isMultiplicative_sigma.map_mul_of_coprime cp, hs]
    have sn : 0 < s := by
      rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    by_cases near : s * sigma 1 v < 2 * k * v + 23
    · have lem := closeFloor13_le hu sn hlow defic.le near
      rw [card] at lem
      have hdvd : rootK ∣ k * v := (Nat.dvd_of_mod_eq_zero hkmod).trans (dvd_mul_right k v)
      have lower : 23 ≤ k := by
        have hrle : 23 ≤ rootK := by decide
        exact hrle.trans (Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero hkmod))
      have lower' := lower.trans (Nat.le_mul_of_pos_right _ hu)
      have ab : 2 * n < sigma 1 n := by
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        have j := f.abundant; unfold Nat.Abundant at j; omega
      have hi : v ≤ (10 ^ 21 - 1) / k :=
        (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
      have sp : 0 < adjustMod13 k s b tail.length := by unfold adjustMod13; positivity
      have yes := f.roughTrial13_ok cap floors
      have dv := f.adjustMod13_dvd cap floors
      rw [← vv] at dv cap ab ⊢
      exact probeStop13_sound hk hs vt cp (fun a ha => ⟨floors a ha, (pps a ha).2⟩)
        (st.imp fun h => Nat.le_of_lt h) cap (fun _ => lem) hi sp dv yes ab lower'
        (cov (by decide)) (bitWitnesses_promote (vv ▸ hdvd) (vv ▸ lower') fixedBits_witnesses) win
    · have win' := win
      simp only [probeStop13, Bool.and_eq_true, decide_eq_true_eq] at win'
      obtain ⟨⟨lp, sLo, kLo, capLo⟩, _⟩ := win'
      have ord := st.imp (fun h => Nat.le_of_lt h)
      have hpow : k * v < 10 ^ 21 := vv ▸ cap
      have div := Nat.div_mul_le_self (s - k + 1 - 2 * 23) 23
      have sm : (s - k + 1 - 2 * 23) / 23 * 23 + 2 * 23 ≤ k.properDivisors.sum id + 1 := by omega
      have middle := tailCoverUniform hk lp (min_le_left _ _) (min_le_right _ _) vt cp
        (fun a ha => ⟨floors a ha, (pps a ha).2⟩) ord hpow capLo (sumk ▸ sLo) sm (sumk ▸ kLo) (cov lp)
      change Cover (k * v).properDivisors 23 ((k * v).properDivisors.sum id - 23) at middle
      rw [vv] at middle
      have low : 23 ≤ n := by
        have hrle : 23 ≤ rootK := by decide
        have hk23 : 23 ≤ k := hrle.trans (Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero hkmod))
        exact vv ▸ hk23.trans (Nat.le_mul_of_pos_right _ hu)
      have rhs : 2 * n + 23 ≤ sigma 1 n := by
        rw [hmul, ← vv]; simpa only [Nat.mul_assoc] using (Nat.le_of_not_gt near)
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at rhs
      have hhi : n ≤ n.properDivisors.sum id - 23 := by
        change 2 * n + 23 ≤ n.properDivisors.sum id + n at rhs; omega
      obtain ⟨T, hT, hv⟩ := middle n low hhi
      exact ⟨f.abundant.pos, T, hT, hv⟩

def guarded13 (sentinel remaining k s L : ℕ) (ps : List ℕ) : Bool :=
  let z := minRest13 sentinel remaining ps
  decide (2 * k ≤ s) || cut13 k s z.1 z.2 ||
    (decide (0 < L) && fullStop13 k s L (ps.headD sentinel) remaining z.1)

def stepL (k s L p : ℕ) : ℕ :=
  if 0 < L && scalarRange L k s p p then L else 0

def dfs13 (sentinel : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, k, s, L, ps => guarded13 sentinel 1 k s L ps
  | r + 2, k, s, L, ps =>
    guarded13 sentinel (r + 2) k s L ps ||
      primes13 sentinel (r + 1) k s (fun p _ x y post => dfs13 sentinel (r + 1) x y (stepL k s L p) post) ps

lemma guardActual {n L lo v : ℕ} {ps : List ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ tail)) (cap : n < 10 ^ 21) (nt : tail ≠ [])
    (A : Atlas lo v ps) (lp : 2 ≤ lo) (floors : ∀ a ∈ tail, lo ≤ a.1)
    (cov : 0 < L → GrowCover (factValue pre) L)
    (ok : guarded13 v tail.length (factValue pre) (factSigma pre) L ps = true) :
    n.Pseudoperfect := by
  simp only [guarded13, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] at ok
  rcases ok with bad | bad | ⟨_, st⟩
  · exact (Nat.not_le_of_lt (f.deficientPrefix nt) bad).elim
  · rw [f.cut13_false cap A lp floors] at bad; contradiction
  · exact fullStop13_sound f cap nt (fun a h => A.head_le (f.factors a (List.mem_append_right _ h)).1 (floors a h))
      (f.minRest_le A lp floors) cov st

lemma stepL_sound {pre : List (ℕ × ℕ)} {p e L : ℕ}
    (hv : factValid (pre ++ [(p, e)]) = true) (he : 0 < e)
    (cov : 0 < L → GrowCover (factValue pre) L) :
    let L' := stepL (factValue pre) (factSigma pre) L p
    0 < L' → GrowCover (factValue (pre ++ [(p, e)])) L' := by
  dsimp only [stepL]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro _; exact scalarGrowStep hv he h.1 (cov h.1) h.2
  · intro h0; omega

lemma dfsActual {n v : ℕ} (cap : n < 10 ^ 21) (r : ℕ) {pre tail : List (ℕ × ℕ)}
    {lo L : ℕ} {ps : List ℕ} (len : tail.length = r) (f : Actual n (pre ++ tail))
    (A : Atlas lo v ps) (lp : 2 ≤ lo) (floors : ∀ a ∈ tail, lo ≤ a.1)
    (cov : 0 < L → GrowCover (factValue pre) L)
    (ok : dfs13 v r (factValue pre) (factSigma pre) L ps = true) :
    n.Pseudoperfect := by
  induction r using Nat.strong_induction_on generalizing pre tail lo L ps with
  | h r ih =>
    cases r with
    | zero => simp [dfs13] at ok
    | succ r =>
      have nt : tail ≠ [] := by intro h; simp [h] at len
      cases r with
      | zero => exact guardActual f cap nt A lp floors cov (by simpa [len, dfs13] using ok)
      | succ j =>
        simp only [dfs13, Bool.or_eq_true] at ok
        rcases ok with guard | check
        · exact guardActual f cap nt A lp floors cov (by simpa [len] using guard)
        · cases tail with
          | nil => contradiction
          | cons a t =>
            obtain ⟨p, e⟩ := a
            have len' : t.length = j + 1 := by simpa using len
            have nt' : t ≠ [] := by intro z; simp [z] at len'
            rw [← len'] at check
            obtain ⟨post, at', ok'⟩ := f.primes13_extract cap nt' A lp (floors (p, e) (.head _)) check
            let pre' := pre ++ [(p, e)]
            have f' : Actual n (pre' ++ t) := by simpa [pre'] using f
            have vp := (factValid_append_split f'.valid).1
            have he := (f'.factors (p, e) (by simp [pre'])).2.2
            have cov' := stepL_sound vp he cov
            have lt' := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1
            have fp := (f.factors (p, e) (List.mem_append_right pre (.head _))).1
            apply ih (j + 1) (by omega) len' f' at' (by have := fp.two_le; omega)
              (fun a ha => lt' a ha) cov'
            simpa [pre', factValue_append_factors, factSigma_append, factValue, factSigma, len'] using ok'

def rowCheck (e3 : ℕ) : Bool :=
  dfs13 4675 4 (3 ^ 5 * 5 ^ e3 * 17 ^ 2) (364 * geomExec 5 e3 * 307) 23 primeAtlas

lemma row_3 : rowCheck 3 = true := by decide +kernel
lemma row_4 : rowCheck 4 = true := by decide +kernel
lemma row_5 : rowCheck 5 = true := by decide +kernel
lemma row_6 : rowCheck 6 = true := by decide +kernel
lemma row_7 : rowCheck 7 = true := by decide +kernel
lemma row_8 : rowCheck 8 = true := by decide +kernel
lemma row_9 : rowCheck 9 = true := by decide +kernel
lemma row_10 : rowCheck 10 = true := by decide +kernel

private lemma ys_foldr_props : ∀ (ys : List (ℕ × ℕ)) (c : ℕ),
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) c) →
    ∀ a ∈ ys, c ≤ a.1 ∧ Odd a.1 ∧ 0 < a.2 := by
  intro ys
  induction ys with
  | nil => intro c _ a ha; simp at ha
  | cons x xs ih =>
    intro c h a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · have hrec := ih (x.1 + 2) h.2.2.2.2.2 a hm
      exact ⟨le_trans h.1 (Nat.le_trans (Nat.le_add_right _ 2) hrec.1), hrec.2.1, hrec.2.2⟩

private lemma unpack_xs {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 5, true), (5, 3, false), (17, 2, true)] xs) :
    ∃ e3, 3 ≤ e3 ∧ xs = [(3, 5), (5, e3), (17, 2)] := by
  cases xs with
  | nil => cases h
  | cons x1 xs1 =>
    cases xs1 with
    | nil => cases h with | cons _ h1 => cases h1
    | cons x2 xs2 =>
      cases xs2 with
      | nil => cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
      | cons x3 xs3 =>
        cases xs3 with
        | cons _ _ =>
          cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3
        | nil =>
          cases h with | cons h1 h1' =>
          cases h1' with | cons h2 h2' =>
          cases h2' with | cons h3 _ =>
          refine ⟨x2.2, h2.2.2.1, ?_⟩
          have hx1 : x1 = (3, 5) := Prod.ext h1.2.1.symm (h1.2.2.2 rfl).symm
          have hx2 : x2 = (5, x2.2) := Prod.ext h2.2.1.symm rfl
          have hx3 : x3 = (17, 2) := Prod.ext h3.2.1.symm (h3.2.2.2 rfl).symm
          rw [hx1, hx2, hx3]

end OMA.WeirdStep

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hpr, hsort⟩ n hn_lt hn_weird hprim
  have hys_props := OMA.WeirdStep.ys_foldr_props ys 127 hys_fold
  obtain ⟨e3, he2, rfl⟩ := OMA.WeirdStep.unpack_xs hxs
  have hvalid : OMA.WeirdStep.factValid ([(3, 5), (5, e3), (17, 2)] ++ ys) = true :=
    OMA.WeirdStep.sorted_valid hpr hsort
  have hval : OMA.WeirdStep.factValue ([(3, 5), (5, e3), (17, 2)] ++ ys) = n :=
    OMA.WeirdStep.factValue_eq_prod _
  have hfac : ∀ a ∈ [(3, 5), (5, e3), (17, 2)] ++ ys, a.1.Prime ∧ Odd a.1 ∧ 0 < a.2 := by
    intro a ha
    rcases List.mem_append.mp ha with ha1 | ha2
    · rcases List.mem_cons.mp ha1 with rfl | hb
      · exact ⟨(by decide : Nat.Prime 3), (by decide : Odd 3), by decide⟩
      · rcases List.mem_cons.mp hb with rfl | hc
        · exact ⟨(by decide : Nat.Prime 5), (by decide : Odd 5), by omega⟩
        · rcases List.mem_cons.mp hc with rfl | hd
          · exact ⟨(by decide : Nat.Prime 17), (by decide : Odd 17), by decide⟩
          · simp at hd
    · exact ⟨hpr a (List.mem_append_right _ ha2), (hys_props a ha2).2.1, (hys_props a ha2).2.2⟩
  have hnd : (([(3, 5), (5, e3), (17, 2)] ++ ys).map Prod.fst).Nodup :=
    List.Pairwise.imp (fun {a b : ℕ} => Nat.ne_of_lt) (by simpa [List.pairwise_map] using hsort)
  have hcard : ([(3, 5), (5, e3), (17, 2)] ++ ys).length = n.primeFactors.card := by
    rw [← hval, OMA.WeirdStep.factorSupport (fun a ha => ⟨(hfac a ha).1, (hfac a ha).2.2⟩),
      List.toFinset_card_of_nodup hnd, List.length_map]
  have hact : OMA.WeirdStep.Actual n ([(3, 5), (5, e3), (17, 2)] ++ ys) :=
    ⟨hval, hvalid, hval ▸ OMA.WeirdStep.sigmaFact _ hvalid, hsort, hfac, hcard, hn_weird.1, hprim⟩
  have hfloor : ∀ a ∈ ys, 127 ≤ a.1 := fun a ha => (hys_props a ha).1
  have hmrb := (hact.minRestBounds hn_lt OMA.WeirdStep.primeAtlasFull (by decide) hfloor).1
  rw [hys_len] at hmrb
  have hmin : (OMA.WeirdStep.minRest13 4675 4 OMA.WeirdStep.primeAtlas).1 = 316818391 := by decide
  rw [hmin] at hmrb
  simp only [OMA.WeirdStep.factValue, mul_one] at hmrb
  have he3_le : e3 ≤ 10 := by
    by_contra! hbig
    have hpow : 5 ^ 11 ≤ 5 ^ e3 := Nat.pow_le_pow_right (by decide) hbig
    have hmul : 3 ^ 5 * (5 ^ 11 * 17 ^ 2) * 316818391 ≤ 3 ^ 5 * (5 ^ e3 * 17 ^ 2) * 316818391 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow))
    have hbig2 : 10 ^ 21 ≤ 3 ^ 5 * (5 ^ 11 * 17 ^ 2) * 316818391 := by decide
    omega
  have hcov : ∀ L, 0 < L → OMA.WeirdStep.GrowCover (OMA.WeirdStep.factValue [(3, 5), (5, e3), (17, 2)]) 23 :=
    fun _ _ => OMA.WeirdStep.cover3517 e3 he2 he3_le
  have hrow : OMA.WeirdStep.rowCheck e3 = true := by
    interval_cases e3
    · exact OMA.WeirdStep.row_3
    · exact OMA.WeirdStep.row_4
    · exact OMA.WeirdStep.row_5
    · exact OMA.WeirdStep.row_6
    · exact OMA.WeirdStep.row_7
    · exact OMA.WeirdStep.row_8
    · exact OMA.WeirdStep.row_9
    · exact OMA.WeirdStep.row_10
  have hpseudo : n.Pseudoperfect := by
    apply OMA.WeirdStep.dfsActual (pre := [(3, 5), (5, e3), (17, 2)]) (tail := ys) (L := 23)
      hn_lt 4 hys_len hact OMA.WeirdStep.primeAtlasFull (by decide) hfloor (fun _ => hcov 23 (by decide))
    simpa only [OMA.WeirdStep.rowCheck, OMA.WeirdStep.factValue, OMA.WeirdStep.factSigma,
      OMA.WeirdStep.geomExec_eq, show OMA.WeirdStep.geom 3 5 = 364 by decide,
      show OMA.WeirdStep.geom 17 2 = 307 by decide, mul_one, ← mul_assoc] using hrow
  exact hn_weird.2 hpseudo
