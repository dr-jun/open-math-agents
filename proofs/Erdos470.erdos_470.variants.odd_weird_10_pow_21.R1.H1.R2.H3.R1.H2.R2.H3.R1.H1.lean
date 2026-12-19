import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1

/-!
# Odd primitive abundant numbers below `10^21` with `v_3 = 1`, `5 ∤ n`, `7 ∣ n`, `ω = 7`

We show every such number is pseudoperfect via:
1. A prime-support classification pinning `(p₃, p₄) ∈ {(11,13),(11,17),(11,19),(13,17)}`,
   ten triples `(p₃, p₄, p₅)`, and `p₆ ≤ 127`.
2. Interval-coverage (`Covers`) for `m = 3 * 7^a₂ * p₃^a₃ * p₄^a₄` on `[L, σ(m) - m - L]`
   via `GoodGap` induction, extended multiplicatively across `p₅^a₅`, `p₆^a₆`, and `p₇^a₇`.
3. Finite kernel-checked DFS bounds excluding `δ = σ(n) - 2n ∈ {2, 6, 26, 30}` and the
   large-`p₇` margin case `L * (p₇ + 1) > 42 * σ(M) / 100 + 1`.
-/

namespace OMA.Erdos470H1Proof

open scoped BigOperators
open ArithmeticFunction

private abbrev σ (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private lemma sigma_eq_sum_divisors (n : ℕ) : σ n = ∑ d ∈ n.divisors, d :=
  ArithmeticFunction.sigma_one_apply n

private lemma sum_properDivisors_eq (n : ℕ) (_hn : 0 < n) :
    ∑ d ∈ n.properDivisors, d = σ n - n := by
  have h : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [sigma_eq_sum_divisors]
  omega

private lemma sigma_eq_sum_proper_add (n : ℕ) (_hn : 0 < n) :
    σ n = (∑ d ∈ n.properDivisors, d) + n := by
  have h : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [sigma_eq_sum_divisors]
  exact h

private lemma self_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ σ n := by
  rw [sigma_eq_sum_proper_add n hn]
  omega

private lemma sigma_prime_pow (p a : ℕ) (hp : p.Prime) :
    σ (p ^ a) = ∑ j ∈ Finset.range (a + 1), p ^ j := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 1) hp (i := a)
  simpa [σ] using h

private lemma sigma_prime_pow_succ (p a : ℕ) (hp : p.Prime) :
    σ (p ^ (a + 1)) = σ (p ^ a) * p + 1 := by
  rw [sigma_prime_pow p (a + 1) hp, sigma_prime_pow p a hp, Finset.sum_range_succ']
  simp only [pow_zero, Finset.sum_mul, pow_succ]

private lemma sigma_prime_pow_add_pow (p a : ℕ) (hp : p.Prime) :
    σ (p ^ (a + 1)) = p ^ (a + 1) + σ (p ^ a) := by
  rw [sigma_prime_pow p (a + 1) hp, sigma_prime_pow p a hp, Finset.sum_range_succ, add_comm]

private lemma sigma_prime_pow_ratio_lt (p a : ℕ) (hp : p.Prime) :
    σ (p ^ a) * (p - 1) < p ^ (a + 1) := by
  induction a with
  | zero =>
    have := hp.two_le
    simp [σ]
    omega
  | succ a ih =>
    rw [sigma_prime_pow_succ p a hp]
    calc
      (σ (p ^ a) * p + 1) * (p - 1)
          = σ (p ^ a) * (p - 1) * p + (p - 1) := by ring
      _ < p ^ (a + 1) * p := by
            have h1 : σ (p ^ a) * (p - 1) + 1 ≤ p ^ (a + 1) := ih
            have h2 := Nat.mul_le_mul_right p h1
            have h3 : (σ (p ^ a) * (p - 1) + 1) * p = σ (p ^ a) * (p - 1) * p + p := by ring
            have h4 : p - 1 < p := by have := hp.two_le; omega
            omega
      _ = p ^ (a + 2) := by rw [← pow_succ]

private lemma sigma_prime_pow_ratio_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    σ (p ^ a) * p ^ b ≤ σ (p ^ b) * p ^ a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ih' := ih (by omega)
      rw [sigma_prime_pow_add_pow p b hp, pow_succ p b]
      have h1 : σ (p ^ a) * (p ^ b * p) = (σ (p ^ a) * p ^ b) * p := by ring
      have h2 : (p ^ b * p + σ (p ^ b)) * p ^ a =
          p ^ (b + 1) * p ^ a + (σ (p ^ b) * p ^ a) := by rw [pow_succ]; ring
      rw [h1, h2]
      have hstep : σ (p ^ a) * p ^ b * p ≤ σ (p ^ b) * p ^ a * p :=
        Nat.mul_le_mul_right p ih'
      have hlt' : σ (p ^ b) * (p - 1) < p ^ (b + 1) := sigma_prime_pow_ratio_lt p b hp
      have hmul : σ (p ^ b) * (p - 1) * p ^ a ≤ p ^ (b + 1) * p ^ a :=
        Nat.mul_le_mul_right (p ^ a) hlt'.le
      have hexp : σ (p ^ b) * p ^ a * p = σ (p ^ b) * (p - 1) * p ^ a + σ (p ^ b) * p ^ a := by
        have hp1 : p - 1 + 1 = p := by have := hp.one_lt; omega
        calc σ (p ^ b) * p ^ a * p = σ (p ^ b) * p ^ a * (p - 1 + 1) := by rw [hp1]
          _ = σ (p ^ b) * (p - 1) * p ^ a + σ (p ^ b) * p ^ a := by ring
      omega

private lemma sigma_prime_pow_mul_ge (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    (p + 1) * p ^ a ≤ σ (p ^ a) * p := by
  have h := sigma_prime_pow_ratio_mono p 1 a hp ha
  have h1 : σ (p ^ 1) = p + 1 := by
    rw [sigma_prime_pow p 1 hp, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  rw [h1, pow_one] at h
  exact h

private lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : σ (a * b) = σ a * σ b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_pos {n : ℕ} (hn : 0 < n) : 0 < σ n :=
  lt_of_lt_of_le hn (self_le_sigma hn)

/- Section 1: Subset-sum interval coverage (`Covers`) and `Pseudoperfect` -/

private def Covers (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ r, L ≤ r → r ≤ U → ∃ T ⊆ S, ∑ d ∈ T, d = r

private lemma Covers.mono {S S' : Finset ℕ} {L U L' U' : ℕ}
    (h : Covers S L U) (hS : S ⊆ S') (hL : L ≤ L') (hU : U' ≤ U) : Covers S' L' U' := by
  intro r hrL hrU
  obtain ⟨T, hTS, hsum⟩ := h r (hL.trans hrL) (hrU.trans hU)
  exact ⟨T, hTS.trans hS, hsum⟩

private lemma Covers.insert_step {S : Finset ℕ} {L U d : ℕ}
    (h : Covers S L U) (hd : d ∉ S) (hLU : L ≤ U + 1) (hdle : d ≤ U + 1 - L) :
    Covers (insert d S) L (U + d) := by
  intro r hrL hrU
  by_cases hle : r ≤ U
  · obtain ⟨T, hTS, hsum⟩ := h r hrL hle
    exact ⟨T, hTS.trans (Finset.subset_insert d S), hsum⟩
  · have hsubL : L ≤ r - d := by omega
    have hsubU : r - d ≤ U := by omega
    obtain ⟨T, hTS, hsum⟩ := h (r - d) hsubL hsubU
    have hdT : d ∉ T := fun hm => hd (hTS hm)
    refine ⟨insert d T, Finset.insert_subset_insert d hTS, ?_⟩
    rw [Finset.sum_insert hdT, hsum]
    omega

private lemma pseudoperfect_of_covers {n L U : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (hcov : Covers n.properDivisors L U) (hL : L ≤ σ n - 2 * n) (hU : σ n - 2 * n ≤ U) :
    n.Pseudoperfect := by
  have hsumP := sum_properDivisors_eq n hn
  have hgt : 2 * n < σ n := by
    change n < ∑ i ∈ n.properDivisors, i at hab
    omega
  obtain ⟨T, hTsub, hTsum⟩ := hcov (σ n - 2 * n) hL hU
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit := Finset.sum_sdiff (f := id) hTsub
  simp only [id_eq] at hsplit
  rw [hTsum, hsumP] at hsplit
  omega

private lemma covers_proper_of_divisors {n L U : ℕ}
    (hcov : Covers n.divisors L U) (hUn : U < n) :
    Covers n.properDivisors L U := by
  intro r hrL hrU
  obtain ⟨T, hTsub, hTsum⟩ := hcov r hrL hrU
  refine ⟨T, ?_, hTsum⟩
  intro x hxT
  have hxD := hTsub hxT
  have hxle : x ≤ r := hTsum ▸ Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxT
  have hne : x ≠ n := by omega
  exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp hxD).1, by
    have hpos : x < n := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hxD).2) (Nat.mem_divisors.mp hxD).1) hne
    exact hpos⟩

private lemma covers_mul_prime_pow {m p L U : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hcop : ¬ p ∣ m) (hcov : Covers m.divisors L U)
    (hL1 : 1 ≤ L) (hLp : L * (p + 1) ≤ U + 1) :
    ∀ a : ℕ, Covers (m * p ^ a).divisors L (U * σ (p ^ a)) := by
  intro a
  induction a with
  | zero =>
    simpa [σ] using hcov
  | succ a ih =>
    set Ua := U * σ (p ^ a)
    have hUa_ge : U ≤ Ua := by
      have hs : 1 ≤ σ (p ^ a) := sigma_pos (pow_pos hp.pos a)
      exact Nat.le_mul_of_pos_right U hs
    have hrec : U * σ (p ^ (a + 1)) = U + p * Ua := by
      rw [sigma_prime_pow_succ p a hp]
      dsimp [Ua]; ring
    rw [hrec]
    intro r hrL hrU
    by_cases hle : r ≤ U
    · obtain ⟨T, hTm, hsum⟩ := hcov r hrL hle
      refine ⟨T, ?_, hsum⟩
      intro x hx
      have hxD := Nat.mem_divisors.mp (hTm hx)
      exact Nat.mem_divisors.mpr ⟨dvd_trans hxD.1 (dvd_mul_right m _),
        (Nat.mul_pos hm (pow_pos hp.pos _)).ne'⟩
    · have hp_le : p ≤ U + 1 - L := by
        have : L * p + L ≤ U + 1 := by linarith
        have : p ≤ L * p := Nat.le_mul_of_pos_left p hL1
        omega
      let q := min Ua ((r - L) / p)
      let rem := r - p * q
      have hq_lo : L ≤ q := by
        have h1 : L ≤ Ua := by
          have : L * 1 ≤ L * (p + 1) := Nat.mul_le_mul_left L (by omega)
          have hLU : L ≤ U := by
            have : L + L ≤ L * (p + 1) := by nlinarith [hp.two_le]
            omega
          omega
        have h2 : L ≤ (r - L) / p := by
          apply (Nat.le_div_iff_mul_le hp.pos).mpr
          have : L * p + L ≤ U + 1 := by linarith
          omega
        exact le_min h1 h2
      have hq_hi : q ≤ Ua := min_le_left _ _
      have hpq_le : p * q ≤ r - L := by
        have hq_div : q ≤ (r - L) / p := min_le_right _ _
        have := Nat.mul_le_mul_left p hq_div
        exact le_trans this (Nat.mul_div_le (r - L) p)
      have hrem_lo : L ≤ rem := by dsimp [rem]; omega
      have hrem_hi : rem ≤ U := by
        dsimp [rem, q]
        by_cases hcase : (r - L) / p ≤ Ua
        · rw [min_eq_right hcase]
          have hmod := Nat.mod_lt (r - L) hp.pos
          have hdm := Nat.div_add_mod (r - L) p
          omega
        · rw [min_eq_left (le_of_not_ge hcase)]
          omega
      obtain ⟨T₁, hT₁, hsum₁⟩ := hcov rem hrem_lo hrem_hi
      obtain ⟨T₂, hT₂, hsum₂⟩ := ih q hq_lo hq_hi
      let T₂' := T₂.image (p * ·)
      have hdisj : Disjoint T₁ T₂' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
        have hdvd : p * y ∣ m := (Nat.mem_divisors.mp (hT₁ hx1)).1
        exact hcop (dvd_trans (dvd_mul_right p y) hdvd)
      refine ⟨T₁ ∪ T₂', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · have hxD := Nat.mem_divisors.mp (hT₁ hx1)
          exact Nat.mem_divisors.mpr ⟨dvd_trans hxD.1 (dvd_mul_right m _),
            (Nat.mul_pos hm (pow_pos hp.pos _)).ne'⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
          have hyD := Nat.mem_divisors.mp (hT₂ hy)
          refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hm (pow_pos hp.pos _)).ne'⟩
          rw [pow_succ']
          have : m * (p * p ^ a) = p * (m * p ^ a) := by ring
          rw [this]
          exact Nat.mul_dvd_mul_left p hyD.1
      · rw [Finset.sum_union hdisj, hsum₁, Finset.sum_image]
        · rw [← Finset.mul_sum, hsum₂]
          dsimp [rem]
          omega
        · intro x _ y _ hxy
          exact Nat.eq_of_mul_eq_mul_left hp.pos hxy

/- Section 2: Bitmask base certificates and `insert_list` -/

private def reachMask (ds : List ℕ) : ℕ :=
  ds.foldl (fun m d => m ||| (m <<< d)) 1

private lemma testBit_or_shift (m d r : ℕ) :
    (m ||| (m <<< d)).testBit r = true →
      m.testBit r = true ∨ (d ≤ r ∧ m.testBit (r - d) = true) := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  intro h
  rcases h with h1 | h2
  · exact Or.inl h1
  · right
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2

private lemma reachMask_fold_sound_nodup :
    ∀ (ds : List ℕ) (m : ℕ) (r : ℕ), ds.Nodup →
      (ds.foldl (fun acc d => acc ||| (acc <<< d)) m).testBit r = true →
      ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d ≤ r ∧ m.testBit (r - ∑ d ∈ T, d) = true := by
  intro ds
  induction ds with
  | nil =>
    intro m r _ h
    exact ⟨∅, by simp, Nat.zero_le r, by simpa using h⟩
  | cons d rest ih =>
    intro m r hnd h
    obtain ⟨hd_not, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨T, hTsub, hTle, hbit⟩ := ih (m ||| (m <<< d)) r hnd' h
    have hdT : d ∉ T := fun hm => hd_not (List.mem_toFinset.mp (hTsub hm))
    rcases testBit_or_shift m d (r - ∑ x ∈ T, x) hbit with hno | ⟨hdle, hyes⟩
    · refine ⟨T, ?_, hTle, hno⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hTsub hx)))
    · refine ⟨insert d T, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hTsub hx')))
      · rw [Finset.sum_insert hdT]; omega
      · rw [Finset.sum_insert hdT]
        have : r - (d + ∑ x ∈ T, x) = r - ∑ x ∈ T, x - d := by omega
        rw [this]; exact hyes

private def allBits (m lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all (fun i => m.testBit (lo + i))

private lemma covers_of_allBits (ds : List ℕ) (L U : ℕ) (hnd : ds.Nodup)
    (h : allBits (reachMask ds) L U = true) : Covers ds.toFinset L U := by
  intro r hrL hrU
  have hi : r - L ∈ List.range (U + 1 - L) := List.mem_range.mpr (by omega)
  have hbit : (reachMask ds).testBit r = true := by
    have := List.all_eq_true.mp h (r - L) hi
    have heq : L + (r - L) = r := by omega
    rwa [heq] at this
  obtain ⟨T, hTsub, hTle, h1⟩ := reachMask_fold_sound_nodup ds 1 r hnd hbit
  have hzero : r - ∑ d ∈ T, d = 0 := by
    by_contra hne
    rw [Nat.testBit_eq_decide_div_mod_eq] at h1
    have hdiv : 1 / 2 ^ (r - ∑ d ∈ T, d) = 0 := by
      apply Nat.div_eq_of_lt
      have : 1 ≤ r - ∑ d ∈ T, d := Nat.pos_of_ne_zero hne
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (r - ∑ d ∈ T, d) := Nat.pow_le_pow_right (by decide) this
    simp [hdiv] at h1
  exact ⟨T, hTsub, by omega⟩

private def chainOk (L : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | u, d :: rest => L ≤ u + 1 ∧ d ≤ u + 1 - L ∧ chainOk L (u + d) rest

private def chainOkB (L : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: rest => decide (L ≤ u + 1 ∧ d ≤ u + 1 - L) && chainOkB L (u + d) rest

private lemma chainOk_of_chainOkB (L u : ℕ) (ds : List ℕ) (h : chainOkB L u ds = true) :
    chainOk L u ds := by
  induction ds generalizing u with
  | nil => trivial
  | cons d rest ih =>
    simp only [chainOkB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, ih (u + d) h.2⟩

private lemma covers_insert_list {L : ℕ} :
    ∀ (ds : List ℕ) (S : Finset ℕ) (U : ℕ),
      Covers S L U → ds.Nodup → (∀ d ∈ ds, d ∉ S) → chainOk L U ds →
      Covers (S ∪ ds.toFinset) L (U + ds.sum) := by
  intro ds
  induction ds with
  | nil =>
    intro S U hcov _ _ _
    simpa using hcov
  | cons d rest ih =>
    intro S U hcov hnd hdisj ⟨hLU, hdle, hrest⟩
    obtain ⟨hd_not, hnd'⟩ := List.nodup_cons.mp hnd
    have h1 : Covers (insert d S) L (U + d) :=
      hcov.insert_step (hdisj d (by simp)) hLU hdle
    have hdisj' : ∀ x ∈ rest, x ∉ insert d S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hS
      · exact hd_not hx
      · exact hdisj x (by simp [hx]) hS
    have h2 := ih (insert d S) (U + d) h1 hnd' hdisj' hrest
    have heqS : insert d S ∪ rest.toFinset = S ∪ (d :: rest).toFinset := by
      ext x; simp
    have heqU : U + d + rest.sum = U + (d :: rest).sum := by simp [add_assoc]
    rwa [heqS, heqU] at h2

/- Section 3: `GoodGap` and exponent-increment induction for `3 * 7^a * p₃^b * p₄^c` -/

private def GoodGap (m c D : ℕ) : Prop :=
  ∀ x ∈ m.properDivisors,
    D * x ≤ c * m + D * ∑ y ∈ m.properDivisors.filter (· < x), y

private lemma sum_filter_lt_le_of_subset {A B : Finset ℕ} {x : ℕ} (h : A ⊆ B) :
    ∑ y ∈ A.filter (· < x), y ≤ ∑ y ∈ B.filter (· < x), y :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ h)

private lemma goodGap_mul_prime {m t c D : ℕ} (hm : 0 < m) (ht : t.Prime)
    (hgg : GoodGap m c D)
    (hm_step : D * m ≤ c * (m * t) + D * ∑ y ∈ (m * t).properDivisors.filter (· < m), y) :
    GoodGap (m * t) c D := by
  intro x hx
  have hxD := Nat.mem_properDivisors.mp hx
  have hsub : m.properDivisors ⊆ (m * t).properDivisors := by
    intro y hy
    have hyD := Nat.mem_properDivisors.mp hy
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hyD.1 (dvd_mul_right m t),
      lt_of_lt_of_le hyD.2 (Nat.le_mul_of_pos_right m ht.pos)⟩
  by_cases hdvd_t : t ∣ x
  · obtain ⟨y, rfl⟩ := hdvd_t
    have hy_dvd : y ∣ m := by
      have : t * y ∣ t * m := by rw [mul_comm t m]; exact hxD.1
      exact (Nat.mul_dvd_mul_iff_left ht.pos).mp this
    have hy_lt : y < m := by
      have : t * y < t * m := by rw [mul_comm t m]; exact hxD.2
      exact Nat.lt_of_mul_lt_mul_left this
    have hy_mem : y ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hy_dvd, hy_lt⟩
    have hiy := hgg y hy_mem
    have hmul := Nat.mul_le_mul_left t hiy
    let img := (m.properDivisors.filter (· < y)).image (t * ·)
    have himg_sub : img ⊆ (m * t).properDivisors.filter (· < t * y) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hwm, hwlt⟩ := Finset.mem_filter.mp hw
      have hwD := Nat.mem_properDivisors.mp hwm
      refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨?_, ?_⟩,
        Nat.mul_lt_mul_of_pos_left hwlt ht.pos⟩
      · rw [mul_comm m t]; exact Nat.mul_dvd_mul_left t hwD.1
      · rw [mul_comm m t]; exact Nat.mul_lt_mul_of_pos_left hwD.2 ht.pos
    have hsum_img : t * ∑ w ∈ m.properDivisors.filter (· < y), w ≤
        ∑ z ∈ (m * t).properDivisors.filter (· < t * y), z := by
      calc t * ∑ w ∈ m.properDivisors.filter (· < y), w
          = ∑ w ∈ m.properDivisors.filter (· < y), t * w := Finset.mul_sum _ _ _
        _ = ∑ z ∈ img, z := by
            rw [Finset.sum_image]
            intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left ht.pos hab
        _ ≤ ∑ z ∈ (m * t).properDivisors.filter (· < t * y), z :=
            Finset.sum_le_sum_of_subset himg_sub
    calc D * (t * y)
        = t * (D * y) := by ring
      _ ≤ t * (c * m + D * ∑ w ∈ m.properDivisors.filter (· < y), w) := hmul
      _ = c * (m * t) + D * (t * ∑ w ∈ m.properDivisors.filter (· < y), w) := by ring
      _ ≤ c * (m * t) + D * ∑ z ∈ (m * t).properDivisors.filter (· < t * y), z := by
            have := Nat.mul_le_mul_left D hsum_img; omega
  · have hx_m : x ∣ m := (ht.coprime_iff_not_dvd.mpr hdvd_t).symm.dvd_of_dvd_mul_right hxD.1
    rcases eq_or_lt_of_le (Nat.le_of_dvd hm hx_m) with rfl | hxlt
    · exact hm_step
    · have hx_mem : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx_m, hxlt⟩
      have hix := hgg x hx_mem
      have hsum := sum_filter_lt_le_of_subset (x := x) hsub
      have hcm : c * m ≤ c * (m * t) := Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right m ht.pos)
      have := Nat.mul_le_mul_left D hsum
      omega

private lemma covers_insert_finset_sorted {L : ℕ} (S T : Finset ℕ) (U : ℕ)
    (hcov : Covers S L U) (hdisj : Disjoint S T) (hLU : L ≤ U + 1)
    (hstep : ∀ x ∈ T, x ≤ (U + 1 - L) + ∑ y ∈ T.filter (· < x), y) :
    Covers (S ∪ T) L (U + ∑ x ∈ T, x) := by
  let Lst := T.sort (· ≤ ·)
  have hnd : Lst.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ x, x ∈ Lst ↔ x ∈ T := fun x => Finset.mem_sort _
  have hsorted : Lst.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hstr' : ∀ i j (hi : i < Lst.length) (hj : j < Lst.length), i < j → Lst[i] < Lst[j] := by
    intro i j hi hj hij
    have hle : Lst[i] ≤ Lst[j] := (List.pairwise_iff_getElem.mp hsorted) i j hi hj hij
    have hne : Lst[i] ≠ Lst[j] := fun heq => by
      have h := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have hval : i = j := congrArg Fin.val h
      omega
    omega
  have hgo : ∀ (pre suf : List ℕ) (cur : Finset ℕ) (u : ℕ),
      pre ++ suf = Lst →
      Covers cur L u →
      L ≤ u + 1 →
      u = U + pre.sum →
      Disjoint cur suf.toFinset →
      Covers (cur ∪ suf.toFinset) L (u + suf.sum) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro cur u _ hcov' _ _ _
      simpa using hcov'
    | cons x rest ih =>
      intro cur u happ hcov' hLU' hu hdj
      have hxT : x ∈ T := (hmem x).mp (by rw [← happ]; simp)
      have hpre_sub : pre.toFinset = T.filter (· < x) := by
        ext y
        simp only [Finset.mem_filter, List.mem_toFinset]
        constructor
        · intro hyL
          have hyT : y ∈ T := (hmem y).mp (by rw [← happ]; simp [hyL])
          refine ⟨hyT, ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyL
          have hlt_len : i < Lst.length := by rw [← happ]; simp; omega
          have hp_len : pre.length < Lst.length := by rw [← happ]; simp
          have hxi : Lst[i]'hlt_len = pre[i] := by
            simp [← happ, List.getElem_append_left hi]
          have hxj : Lst[pre.length]'hp_len = x := by
            simp [← happ]
          have hlt := hstr' i pre.length hlt_len hp_len hi
          rwa [hxi, hxj] at hlt
        · intro ⟨hyT, hylt⟩
          have hyLst : y ∈ Lst := (hmem y).mpr hyT
          rw [← happ, List.mem_append] at hyLst
          rcases hyLst with hypre | hyxr
          · exact hypre
          · exfalso
            rcases List.mem_cons.mp hyxr with rfl | hyrest
            · exact lt_irrefl _ hylt
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyrest
              have hp_len : pre.length < Lst.length := by rw [← happ]; simp
              have hq_len : pre.length + 1 + j < Lst.length := by rw [← happ]; simp; omega
              have hxp : Lst[pre.length]'hp_len = x := by simp [← happ]
              have hxq : Lst[pre.length + 1 + j]'hq_len = rest[j] := by
                have h1 : (pre ++ x :: rest)[pre.length + 1 + j]'(by rw [← happ] at hq_len; exact hq_len) =
                    (x :: rest)[1 + j]'(by simp; omega) := by
                  rw [List.getElem_append_right (by omega)]
                  congr 1; omega
                have h2 : Lst[pre.length + 1 + j]'hq_len = (pre ++ x :: rest)[pre.length + 1 + j]'(by rw [← happ] at hq_len; exact hq_len) := by
                  congr 1; exact happ.symm
                have h3 : (x :: rest)[1 + j]'(by rw [← happ, List.length_append, List.length_cons] at hq_len; simp; omega) =
                    (x :: rest)[j + 1]'(by rw [← happ, List.length_append, List.length_cons] at hq_len; simp; omega) := by
                  congr 1; omega
                rw [h2, h1, h3]; rfl
              have hlt := hstr' pre.length (pre.length + 1 + j) hp_len hq_len (by omega)
              rw [hxp, hxq] at hlt
              omega
      have hpre_nd : pre.Nodup := by
        have hndA : (pre ++ x :: rest).Nodup := happ ▸ hnd
        exact (List.nodup_append.mp hndA).1
      have hpre_sum : ∑ y ∈ T.filter (· < x), y = pre.sum := by
        rw [← hpre_sub]; simpa using (List.sum_toFinset id hpre_nd)
      have hx_le : x ≤ u + 1 - L := by
        have h := hstep x hxT
        rw [hpre_sum] at h
        have hLU0 : L ≤ U + 1 := hLU
        omega
      have hx_not : x ∉ cur := fun hm => Finset.disjoint_left.mp hdj hm (by simp)
      have hcov1 : Covers (insert x cur) L (u + x) := hcov'.insert_step hx_not hLU' hx_le
      have hnd_xr : (x :: rest).Nodup := (List.nodup_append.mp (happ ▸ hnd)).2.1
      have hdj' : Disjoint (insert x cur) rest.toFinset := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_insert.mp hy1 with rfl | hcur
        · exact (List.nodup_cons.mp hnd_xr).1 (List.mem_toFinset.mp hy2)
        · exact Finset.disjoint_left.mp hdj hcur (by simp [List.mem_toFinset.mp hy2])
      have hrec := ih (pre ++ [x]) (insert x cur) (u + x)
        (by simp [List.append_assoc, happ]) hcov1 (by omega)
        (by simp [hu, add_assoc]) hdj'
      have hset : insert x cur ∪ rest.toFinset = cur ∪ (x :: rest).toFinset := by
        ext y; simp
      have hsumU : u + x + rest.sum = u + (x :: rest).sum := by simp [add_assoc]
      rwa [hset, hsumU] at hrec
  have hres := hgo [] Lst S U (by simp) hcov hLU (by simp) (by
    rw [show Lst.toFinset = T by ext x; simp [hmem]]; exact hdisj)
  have hsetT : Lst.toFinset = T := by ext x; simp [hmem]
  have hsumT : Lst.sum = ∑ x ∈ T, x := by
    rw [← hsetT]; simpa using (List.sum_toFinset id hnd).symm
  rwa [hsetT, hsumT] at hres

private lemma covers_inc_pow {m0 q v L c D : ℕ} (hm0 : 0 < m0) (hq : q.Prime)
    (hcop : ¬ q ∣ m0) (_hv : 1 ≤ v) (hL : 1 ≤ L) (hD_pos : 0 < D)
    (hcov : Covers (q ^ v * m0).properDivisors L (σ (q ^ v * m0) - q ^ v * m0 - L))
    (hgg : GoodGap m0 c D)
    (hlow_ok : c * q ^ (v + 1) * m0 + D * (2 * L) ≤
      D * (σ (q ^ v * m0) - q ^ v * m0 + 1))
    (hLU : L ≤ σ (q ^ v * m0) - q ^ v * m0 - L + 1)
    (hm_ok : q ^ v * m0 + 2 * L ≤
      σ (q ^ v * m0) - q ^ v * m0 + 1 +
      ∑ y ∈ m0.properDivisors.filter (fun y => q ^ (v + 1) * y < q ^ v * m0), q ^ (v + 1) * y) :
    Covers (q ^ (v + 1) * m0).properDivisors L
      (σ (q ^ (v + 1) * m0) - q ^ (v + 1) * m0 - L) := by
  set m := q ^ v * m0
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos hq.pos v) hm0
  let S := m.properDivisors
  let T₁ := m0.properDivisors.image (q ^ (v + 1) * ·)
  let T := insert m T₁
  have hm_not_S : m ∉ S := by simp [S, Nat.mem_properDivisors]
  have hT₁_disj_S : Disjoint S T₁ := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxT
    have hvd : q ^ (v + 1) ∣ q ^ v * m0 := dvd_trans (dvd_mul_right _ y) (Nat.mem_properDivisors.mp hxS).1
    rw [pow_succ'] at hvd
    have h1 : q ∣ m0 := by
      have : q ^ v * q ∣ q ^ v * m0 := by rwa [mul_comm q (q ^ v)] at hvd
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos v)).mp this
    exact hcop h1
  have hm_not_T₁ : m ∉ T₁ := by
    intro hmT
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hmT
    have hvd : q ^ (v + 1) ∣ q ^ v * m0 := ⟨y, heq.symm⟩
    rw [pow_succ', mul_comm q (q ^ v)] at hvd
    exact hcop ((Nat.mul_dvd_mul_iff_left (pow_pos hq.pos v)).mp hvd)
  have hdisj : Disjoint S T := Finset.disjoint_insert_right.mpr ⟨hm_not_S, hT₁_disj_S⟩
  have hST_eq : S ∪ T = (q ^ (v + 1) * m0).properDivisors := by
    ext x
    simp only [Finset.mem_union, T, Finset.mem_insert, S, T₁, Finset.mem_image]
    constructor
    · rintro (hxS | rfl | ⟨y, hy, rfl⟩)
      · have hxD := Nat.mem_properDivisors.mp hxS
        refine Nat.mem_properDivisors.mpr ⟨dvd_trans hxD.1 ?_, lt_of_lt_of_le hxD.2 ?_⟩
        · exact ⟨q, by dsimp [m]; rw [pow_succ']; ring⟩
        · dsimp [m]; rw [pow_succ']
          have hpos : 0 < q ^ v * m0 := hm_pos
          nlinarith [hq.two_le]
      · refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · exact ⟨q, by dsimp [m]; rw [pow_succ']; ring⟩
        · dsimp [m]; rw [pow_succ']
          have hpos : 0 < q ^ v * m0 := hm_pos
          nlinarith [hq.two_le]
      · have hyD := Nat.mem_properDivisors.mp hy
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ hyD.1,
          Nat.mul_lt_mul_of_pos_left hyD.2 (pow_pos hq.pos _)⟩
    · intro hx
      have hxD := Nat.mem_properDivisors.mp hx
      by_cases hqv : q ^ (v + 1) ∣ x
      · obtain ⟨y, rfl⟩ := hqv
        have hy_dvd : y ∣ m0 := (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos _)).mp hxD.1
        have hy_lt : y < m0 := Nat.lt_of_mul_lt_mul_left hxD.2
        exact Or.inr (Or.inr ⟨y, Nat.mem_properDivisors.mpr ⟨hy_dvd, hy_lt⟩, rfl⟩)
      · have hxm : x ∣ m := by
          have hx0 : x ≠ 0 := fun h0 => by subst h0; exact hqv (dvd_zero _)
          have hfx := (Nat.factorization_le_iff_dvd hx0 (Nat.mul_pos (pow_pos hq.pos _) hm0).ne').mpr hxD.1
          apply (Nat.factorization_le_iff_dvd hx0 hm_pos.ne').mp
          intro p
          by_cases hpq : p = q
          · rw [hpq]
            have hlt : x.factorization q < v + 1 := by
              by_contra hge
              exact hqv (dvd_trans (pow_dvd_pow q (le_of_not_gt hge)) (Nat.ordProj_dvd x q))
            have hmq : m.factorization q = v := by
              dsimp [m]
              rw [Nat.factorization_mul (pow_pos hq.pos v).ne' hm0.ne', Finsupp.add_apply,
                hq.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hcop, add_zero]
            omega
          · have h1 := hfx p
            have h2 : (q ^ (v + 1) * m0).factorization p = m.factorization p := by
              dsimp [m]
              rw [Nat.factorization_mul (pow_pos hq.pos _).ne' hm0.ne',
                Nat.factorization_mul (pow_pos hq.pos _).ne' hm0.ne',
                Finsupp.add_apply, Finsupp.add_apply,
                hq.factorization_pow, hq.factorization_pow,
                Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpq]
            omega
        rcases eq_or_lt_of_le (Nat.le_of_dvd hm_pos hxm) with rfl | hlt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Nat.mem_properDivisors.mpr ⟨hxm, hlt⟩)
  have hsum_T : ∑ x ∈ T, x = m + q ^ (v + 1) * (σ m0 - m0) := by
    rw [Finset.sum_insert hm_not_T₁]
    congr 1
    rw [Finset.sum_image]
    · rw [← Finset.mul_sum, sum_properDivisors_eq m0 hm0]
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) hab
  have hU_eq : (σ m - m - L) + ∑ x ∈ T, x = σ (q ^ (v + 1) * m0) - q ^ (v + 1) * m0 - L := by
    rw [hsum_T]
    have hcop_v : Nat.Coprime (q ^ v) m0 := (hq.coprime_iff_not_dvd.mpr hcop).pow_left v
    have hcop_v1 : Nat.Coprime (q ^ (v + 1)) m0 := (hq.coprime_iff_not_dvd.mpr hcop).pow_left (v + 1)
    have hs1 : σ m = σ (q ^ v) * σ m0 := sigma_mul_coprime hcop_v
    have hs2 : σ (q ^ (v + 1) * m0) = σ (q ^ (v + 1)) * σ m0 := sigma_mul_coprime hcop_v1
    have hss := sigma_prime_pow_add_pow q v hq
    have hm_le_sm : m ≤ σ m := self_le_sigma hm_pos
    have hm0_le : m0 ≤ σ m0 := self_le_sigma hm0
    have hL_le : L ≤ σ m - m := by
      have h3 : D * (2 * L) ≤ D * (σ m - m + 1) := by omega
      have h4 : 2 * L ≤ σ m - m + 1 := Nat.le_of_mul_le_mul_left h3 hD_pos
      omega
    rw [hs2, hss]
    dsimp [m] at hs1 hm_le_sm hL_le ⊢
    have hmul_eq : (q ^ (v + 1) + σ (q ^ v)) * σ m0 = q ^ (v + 1) * σ m0 + σ (q ^ v) * σ m0 := by ring
    rw [hmul_eq, ← hs1]
    have hq_mul : q ^ (v + 1) * m0 ≤ q ^ (v + 1) * σ m0 := Nat.mul_le_mul_left _ hm0_le
    rw [Nat.mul_sub_left_distrib]
    omega
  have hstep : ∀ x ∈ T, x ≤ ((σ m - m - L) + 1 - L) + ∑ y ∈ T.filter (· < x), y := by
    intro x hxT
    rcases Finset.mem_insert.mp hxT with rfl | hx1
    · have himg_sub : (m0.properDivisors.filter (fun y => q ^ (v + 1) * y < m)).image (q ^ (v + 1) * ·) ⊆
          T.filter (· < m) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hym, hylt⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hym), hylt⟩
      have hsum_le : ∑ y ∈ m0.properDivisors.filter (fun y => q ^ (v + 1) * y < m), q ^ (v + 1) * y ≤
          ∑ y ∈ T.filter (· < m), y := by
        calc ∑ y ∈ m0.properDivisors.filter (fun y => q ^ (v + 1) * y < m), q ^ (v + 1) * y
            = ∑ z ∈ (m0.properDivisors.filter (fun y => q ^ (v + 1) * y < m)).image (q ^ (v + 1) * ·), z := by
                rw [Finset.sum_image]
                intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) hab
          _ ≤ ∑ y ∈ T.filter (· < m), y := Finset.sum_le_sum_of_subset himg_sub
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx1
      have hiy := hgg y hy
      have hmul := Nat.mul_le_mul_left (q ^ (v + 1)) hiy
      let img := (m0.properDivisors.filter (· < y)).image (q ^ (v + 1) * ·)
      have himg_sub : img ⊆ T.filter (· < q ^ (v + 1) * y) := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hwm, hwlt⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwm),
          Nat.mul_lt_mul_of_pos_left hwlt (pow_pos hq.pos _)⟩
      have hsum_le : q ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w ≤
          ∑ z ∈ T.filter (· < q ^ (v + 1) * y), z := by
        calc q ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w
            = ∑ w ∈ m0.properDivisors.filter (· < y), q ^ (v + 1) * w := Finset.mul_sum _ _ _
          _ = ∑ z ∈ img, z := by
              rw [Finset.sum_image]
              intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) hab
          _ ≤ ∑ z ∈ T.filter (· < q ^ (v + 1) * y), z := Finset.sum_le_sum_of_subset himg_sub
      have hD_ineq : D * (q ^ (v + 1) * y) ≤
          D * (((σ m - m - L) + 1 - L) + ∑ z ∈ T.filter (· < q ^ (v + 1) * y), z) := by
        have h1 : D * (q ^ (v + 1) * y) = q ^ (v + 1) * (D * y) := by ring
        have h2 : q ^ (v + 1) * (c * m0 + D * ∑ w ∈ m0.properDivisors.filter (· < y), w) =
            c * q ^ (v + 1) * m0 + D * (q ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w) := by ring
        have h3 : D * (q ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w) ≤
            D * ∑ z ∈ T.filter (· < q ^ (v + 1) * y), z := Nat.mul_le_mul_left D hsum_le
        have h4 : c * q ^ (v + 1) * m0 ≤ D * ((σ m - m - L) + 1 - L) := by
          have hL_le : L ≤ σ m - m := by
            have h3' : D * (2 * L) ≤ D * (σ m - m + 1) := by omega
            have h4' : 2 * L ≤ σ m - m + 1 := Nat.le_of_mul_le_mul_left h3' hD_pos
            omega
          have h2L : 2 * L ≤ σ m - m + 1 := by
            exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_left _ _) hlow_ok) hD_pos
          have heq_sub : (σ m - m - L) + 1 - L = σ m - m + 1 - 2 * L := by omega
          rw [heq_sub]
          have hsub : D * (σ m - m + 1 - 2 * L) + D * (2 * L) = D * (σ m - m + 1) := by
            rw [← mul_add, Nat.sub_add_cancel h2L]
          have hlow' : c * q ^ (v + 1) * m0 + D * (2 * L) ≤ D * (σ m - m + 1) := hlow_ok
          linarith
        have hadd : D * ((σ m - m - L) + 1 - L) + D * ∑ z ∈ T.filter (· < q ^ (v + 1) * y), z =
            D * (((σ m - m - L) + 1 - L) + ∑ z ∈ T.filter (· < q ^ (v + 1) * y), z) := by ring
        have hmul' : q ^ (v + 1) * (D * y) ≤
            q ^ (v + 1) * (c * m0 + D * ∑ w ∈ m0.properDivisors.filter (· < y), w) := hmul
        linarith
      exact Nat.le_of_mul_le_mul_left hD_ineq hD_pos
  have hres := covers_insert_finset_sorted S T (σ m - m - L) hcov hdisj hLU hstep
  rwa [hST_eq, hU_eq] at hres

/- Section 4: The four `(p₃, p₄)` base theorems and arbitrary `(a₂, a₃, a₄)` exponents -/

private lemma covers_base_of_cert (m L U0 : ℕ) (small rest : List ℕ)
    (hndS : small.Nodup) (hndR : rest.Nodup)
    (hsubS : ∀ d ∈ small, d ∈ m.properDivisors)
    (hsubR : ∀ d ∈ rest, d ∈ m.properDivisors)
    (hdisj : ∀ d ∈ rest, d ∉ small.toFinset)
    (hmask : allBits (reachMask small) L U0 = true)
    (hchain : chainOkB L U0 rest = true)
    (hU : σ m - m - L ≤ U0 + rest.sum) :
    Covers m.properDivisors L (σ m - m - L) := by
  have h1 := covers_of_allBits small L U0 hndS hmask
  have h2 := covers_insert_list rest small.toFinset U0 h1 hndR hdisj (chainOk_of_chainOkB L U0 rest hchain)
  refine h2.mono ?_ le_rfl hU
  intro x hx
  rcases Finset.mem_union.mp hx with hxS | hxR
  · exact hsubS x (List.mem_toFinset.mp hxS)
  · exact hsubR x (List.mem_toFinset.mp hxR)

set_option maxRecDepth 4096 in
private lemma covers_3003 : Covers (3003 : ℕ).properDivisors 31 (σ 3003 - 3003 - 31) := by
  have hσ : σ 3003 = 5376 := by
    rw [show (3003 : ℕ) = 3 * (7 * (11 * 13)) by norm_num,
      sigma_mul_coprime (by decide), sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
    have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
    have h7 : σ 7 = 8 := by rw [← pow_one 7, sigma_prime_pow 7 1 (by decide)]; norm_num
    have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
    have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
    rw [h3, h7, h11, h13]
  refine covers_base_of_cert 3003 31 174
    [1, 3, 7, 11, 13, 21, 33, 39, 77] [91, 143, 231, 273, 429, 1001]
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by rw [hσ]; norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)

set_option maxRecDepth 4096 in
private lemma covers_3927 : Covers (3927 : ℕ).properDivisors 68 (σ 3927 - 3927 - 68) := by
  have hσ : σ 3927 = 6912 := by
    rw [show (3927 : ℕ) = 3 * (7 * (11 * 17)) by norm_num,
      sigma_mul_coprime (by decide), sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
    have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
    have h7 : σ 7 = 8 := by rw [← pow_one 7, sigma_prime_pow 7 1 (by decide)]; norm_num
    have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
    have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
    rw [h3, h7, h11, h17]
  refine covers_base_of_cert 3927 68 272
    [1, 3, 7, 11, 17, 21, 33, 51, 77, 119] [187, 231, 357, 561, 1309]
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by rw [hσ]; norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)

set_option maxRecDepth 4096 in
private lemma covers_4389 : Covers (4389 : ℕ).properDivisors 50 (σ 4389 - 4389 - 50) := by
  have hσ : σ 4389 = 7680 := by
    rw [show (4389 : ℕ) = 3 * (7 * (11 * 19)) by norm_num,
      sigma_mul_coprime (by decide), sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
    have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
    have h7 : σ 7 = 8 := by rw [← pow_one 7, sigma_prime_pow 7 1 (by decide)]; norm_num
    have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
    have h19 : σ 19 = 20 := by rw [← pow_one 19, sigma_prime_pow 19 1 (by decide)]; norm_num
    rw [h3, h7, h11, h19]
  refine covers_base_of_cert 4389 50 312
    [1, 3, 7, 11, 19, 21, 33, 57, 77, 133] [209, 231, 399, 627, 1463]
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by rw [hσ]; norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)

set_option maxRecDepth 4096 in
private lemma covers_4641 : Covers (4641 : ℕ).properDivisors 37 (σ 4641 - 4641 - 37) := by
  have hσ : σ 4641 = 8064 := by
    rw [show (4641 : ℕ) = 3 * (7 * (13 * 17)) by norm_num,
      sigma_mul_coprime (by decide), sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
    have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
    have h7 : σ 7 = 8 := by rw [← pow_one 7, sigma_prime_pow 7 1 (by decide)]; norm_num
    have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
    have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
    rw [h3, h7, h13, h17]
  refine covers_base_of_cert 4641 37 206
    [1, 3, 7, 13, 17, 21, 39, 51, 91] [119, 221, 273, 357, 663, 1547]
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by rw [hσ]; norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)
  · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr (by norm_num)

private lemma goodGap_3_7_s_pow (s c : ℕ) (hs : s.Prime) (hs7 : s ≠ 7) (hs3 : s ≠ 3)
    (hs_ge : 11 ≤ s) (hs_le : s ≤ 19)
    (hbase : GoodGap (3 * 7 * s) c 1000) :
    ∀ a : ℕ, 1 ≤ a → GoodGap (3 * 7 ^ a * s) c 1000 := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => simpa using hbase
  | succ k hk ih =>
    have heq : 3 * 7 ^ (k + 1) * s = (3 * 7 ^ k * s) * 7 := by ring
    rw [heq]
    set m := 3 * 7 ^ k * s
    have hm_pos : 0 < m := by positivity
    refine goodGap_mul_prime hm_pos (by decide) ih ?_
    have hsum_all : ∑ y ∈ m.properDivisors, y = σ m - m := sum_properDivisors_eq m hm_pos
    have hsub1 : m.properDivisors ⊆ (m * 7).properDivisors.filter (· < m) := by
      intro y hy
      have hyD := Nat.mem_properDivisors.mp hy
      exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd_trans hyD.1 (dvd_mul_right m 7),
        lt_of_lt_of_le hyD.2 (Nat.le_mul_of_pos_right m (by decide))⟩, hyD.2⟩
    have h7k1_mem : 7 ^ (k + 1) ∈ (m * 7).properDivisors.filter (· < m) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨?_, ?_⟩, ?_⟩
      · exact ⟨3 * s, by dsimp [m]; ring⟩
      · dsimp [m]; rw [pow_succ]; have := pow_pos (by decide : 0 < 7) k; nlinarith
      · dsimp [m]; rw [pow_succ]; have := pow_pos (by decide : 0 < 7) k; nlinarith
    have h7k1_not : 7 ^ (k + 1) ∉ m.properDivisors := by
      intro hm'
      have hd := (Nat.mem_properDivisors.mp hm').1
      have hcop7 : Nat.Coprime (7 ^ (k + 1)) (3 * s) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right (by decide)
        exact ((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr (fun h =>
          hs7 ((Nat.prime_dvd_prime_iff_eq (by decide) hs).mp h).symm)
      have h7d : 7 ^ (k + 1) ∣ 7 ^ k := by
        have : 7 ^ (k + 1) ∣ 7 ^ k * (3 * s) := by dsimp [m] at hd; convert hd using 1; ring
        exact hcop7.dvd_of_dvd_mul_right this
      have := Nat.le_of_dvd (pow_pos (by decide) k) h7d
      have hlt : 7 ^ k < 7 ^ (k + 1) := by rw [pow_succ]; nlinarith [pow_pos (by decide : 0 < 7) k]
      omega
    have hσm : 160 * m ≤ 100 * σ m := by
      have hcop3 : Nat.Coprime 3 (7 ^ k * s) := by
        apply Nat.Coprime.mul_right
        · exact (Nat.Coprime.pow_right k (by decide))
        · exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr (fun h =>
            hs3 ((Nat.prime_dvd_prime_iff_eq (by decide) hs).mp h).symm)
      have hcop7s : Nat.Coprime (7 ^ k) s :=
        Nat.Coprime.pow_left k (((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr (fun h =>
          hs7 ((Nat.prime_dvd_prime_iff_eq (by decide) hs).mp h).symm))
      have hsm : σ m = 4 * σ (7 ^ k) * (s + 1) := by
        dsimp [m]; rw [mul_assoc, sigma_mul_coprime hcop3, sigma_mul_coprime hcop7s]
        have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
        have hs1 : σ s = s + 1 := by
          have h := sigma_prime_pow s 1 hs
          rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h
          simp at h; omega
        rw [h3, hs1]; ring
      have h7ge : 8 * 7 ^ k ≤ σ (7 ^ k) * 7 := sigma_prime_pow_mul_ge 7 k (by decide) hk
      rw [hsm]; dsimp [m]
      nlinarith [pow_pos (by decide : 0 < 7) k]
    have h3_7k1_mem : 3 * 7 ^ (k + 1) ∈ (m * 7).properDivisors.filter (· < m) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨?_, ?_⟩, ?_⟩
      · exact ⟨s, by dsimp [m]; ring⟩
      · dsimp [m]; rw [pow_succ]; have := pow_pos (by decide : 0 < 7) k; nlinarith
      · dsimp [m]; rw [pow_succ]; have := pow_pos (by decide : 0 < 7) k; nlinarith
    have h3_7k1_not : 3 * 7 ^ (k + 1) ∉ m.properDivisors := by
      intro hm'
      have hd := (Nat.mem_properDivisors.mp hm').1
      have hcop7 : Nat.Coprime (7 ^ (k + 1)) (3 * s) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right (by decide)
        exact ((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr (fun h =>
          hs7 ((Nat.prime_dvd_prime_iff_eq (by decide) hs).mp h).symm)
      have h7d : 7 ^ (k + 1) ∣ 7 ^ k := by
        have hd' : 3 * 7 ^ (k + 1) ∣ 7 ^ k * (3 * s) := by
          dsimp [m] at hd; rwa [show 3 * 7 ^ k * s = 7 ^ k * (3 * s) by ring] at hd
        exact hcop7.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_left (7 ^ (k + 1)) 3) hd')
      have := Nat.le_of_dvd (pow_pos (by decide) k) h7d
      have hlt : 7 ^ k < 7 ^ (k + 1) := by rw [pow_succ]; nlinarith [pow_pos (by decide : 0 < 7) k]
      omega
    have hne_7 : 3 * 7 ^ (k + 1) ≠ 7 ^ (k + 1) := by
      have := pow_pos (by decide : 0 < 7) (k + 1); omega
    have hsum_big : (σ m - m) + 4 * 7 ^ (k + 1) ≤ ∑ y ∈ (m * 7).properDivisors.filter (· < m), y := by
      have himg : insert (3 * 7 ^ (k + 1)) (insert (7 ^ (k + 1)) m.properDivisors) ⊆
          (m * 7).properDivisors.filter (· < m) :=
        Finset.insert_subset_iff.mpr ⟨h3_7k1_mem, Finset.insert_subset_iff.mpr ⟨h7k1_mem, hsub1⟩⟩
      have hle : ∑ y ∈ insert (3 * 7 ^ (k + 1)) (insert (7 ^ (k + 1)) m.properDivisors), y ≤
          ∑ y ∈ (m * 7).properDivisors.filter (· < m), y :=
        Finset.sum_le_sum_of_subset himg
      have hnot2 : 3 * 7 ^ (k + 1) ∉ insert (7 ^ (k + 1)) m.properDivisors := by
        simp [hne_7, h3_7k1_not]
      rw [Finset.sum_insert hnot2, Finset.sum_insert h7k1_not, hsum_all] at hle
      omega
    have hsub := Nat.mul_le_mul_left 1000 hsum_big
    have hsm_le : m ≤ σ m := self_le_sigma hm_pos
    have h4eq : 3 * s * 7 ^ (k + 1) = 7 * m := by dsimp [m]; rw [pow_succ]; ring
    have h60 : 60 * m ≤ 100 * (σ m - m) := by omega
    have h4ge : 28 * m ≤ 3 * 19 * (4 * 7 ^ (k + 1)) := by
      have h1 : 3 * s * (4 * 7 ^ (k + 1)) = 28 * m := by linarith only [h4eq]
      have h2 : 3 * s * (4 * 7 ^ (k + 1)) ≤ 3 * 19 * (4 * 7 ^ (k + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith only [h1, h2]
    have hm_le_sum : m ≤ (σ m - m) + 4 * 7 ^ (k + 1) := by linarith only [h60, h4ge]
    have h1000 := Nat.mul_le_mul_left 1000 hm_le_sum
    exact le_trans h1000 (le_trans hsub (Nat.le_add_left _ _))

private lemma goodGap_3_7_pow_r_pow (r c : ℕ) (hr : r.Prime) (hr7 : r ≠ 7) (hr3 : r ≠ 3)
    (hr_ge : 11 ≤ r) (hr_le : r ≤ 19)
    (hbase : GoodGap (3 * 7 * r) c 1000) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → GoodGap (3 * 7 ^ a * r ^ b) c 1000 := by
  intro a b ha hb
  have ha_case : GoodGap (3 * 7 ^ a * r) c 1000 := goodGap_3_7_s_pow r c hr hr7 hr3 hr_ge hr_le hbase a ha
  induction b, hb using Nat.le_induction with
  | base => simpa using ha_case
  | succ k hk ih =>
    have heq : 3 * 7 ^ a * r ^ (k + 1) = (3 * 7 ^ a * r ^ k) * r := by ring
    rw [heq]
    set m := 3 * 7 ^ a * r ^ k
    have hm_pos : 0 < m := by positivity
    refine goodGap_mul_prime hm_pos hr ih ?_
    have hsum_all : ∑ y ∈ m.properDivisors, y = σ m - m := sum_properDivisors_eq m hm_pos
    have hsub1 : m.properDivisors ⊆ (m * r).properDivisors.filter (· < m) := by
      intro y hy
      have hyD := Nat.mem_properDivisors.mp hy
      exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd_trans hyD.1 (dvd_mul_right m r),
        lt_of_lt_of_le hyD.2 (Nat.le_mul_of_pos_right m hr.pos)⟩, hyD.2⟩
    let w := 7 ^ (a - 1) * r ^ (k + 1)
    have hw_lt : w < m := by
      dsimp [w, m]
      have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
      rw [h7a, pow_succ r k]
      have hpos : 0 < 7 ^ (a - 1) * r ^ k := by positivity
      have h1 : 7 ^ (a - 1) * (r ^ k * r) = (7 ^ (a - 1) * r ^ k) * r := by ring
      have h2 : 3 * (7 ^ (a - 1) * 7) * r ^ k = (7 ^ (a - 1) * r ^ k) * 21 := by ring
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have hw_mem : w ∈ (m * r).properDivisors.filter (· < m) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨⟨21, ?_⟩, ?_⟩, hw_lt⟩
      · dsimp [w, m]
        have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
        rw [h7a]; ring
      · exact lt_of_lt_of_le hw_lt (Nat.le_mul_of_pos_right m hr.pos)
    have hw_not : w ∉ m.properDivisors := by
      intro hm'
      have hd := (Nat.mem_properDivisors.mp hm').1
      have hcop : Nat.Coprime (r ^ (k + 1)) (3 * 7 ^ a) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right
        · exact (hr.coprime_iff_not_dvd).mpr (fun h =>
            hr3 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h))
        · apply Nat.Coprime.pow_right
          exact (hr.coprime_iff_not_dvd).mpr (fun h =>
            hr7 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h))
      have hrd : r ^ (k + 1) ∣ r ^ k := by
        have hmul_eq : m = r ^ k * (3 * 7 ^ a) := by dsimp [m]; ring
        have : r ^ (k + 1) ∣ r ^ k * (3 * 7 ^ a) :=
          dvd_trans (dvd_mul_left _ (7 ^ (a - 1))) (hmul_eq ▸ hd)
        exact hcop.dvd_of_dvd_mul_right this
      have := Nat.le_of_dvd (pow_pos hr.pos k) hrd
      have hlt : r ^ k < r ^ (k + 1) := by rw [pow_succ]; nlinarith [pow_pos hr.pos k, hr.two_le]
      omega
    have hσm : 160 * m ≤ 100 * σ m := by
      have hcop3 : Nat.Coprime 3 (7 ^ a * r ^ k) := by
        apply Nat.Coprime.mul_right (Nat.Coprime.pow_right a (by decide))
        exact Nat.Coprime.pow_right k (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr (fun h =>
          hr3 ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp h).symm))
      have hcop7r : Nat.Coprime (7 ^ a) (r ^ k) :=
        (Nat.Coprime.pow_right k (((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr (fun h =>
          hr7 ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp h).symm))).pow_left a
      have hsm : σ m = 4 * σ (7 ^ a) * σ (r ^ k) := by
        dsimp [m]; rw [mul_assoc, sigma_mul_coprime hcop3, sigma_mul_coprime hcop7r]
        have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
        rw [h3]; ring
      have h7ge : 8 * 7 ^ a ≤ σ (7 ^ a) * 7 := sigma_prime_pow_mul_ge 7 a (by decide) ha
      have hrge : (r + 1) * r ^ k ≤ σ (r ^ k) * r := sigma_prime_pow_mul_ge r k hr hk
      have hprod : 4 * (8 * 7 ^ a) * ((r + 1) * r ^ k) ≤ (4 * σ (7 ^ a) * σ (r ^ k)) * (7 * r) := by
        calc 4 * (8 * 7 ^ a) * ((r + 1) * r ^ k)
            = 4 * ((8 * 7 ^ a) * ((r + 1) * r ^ k)) := by ring
          _ ≤ 4 * ((σ (7 ^ a) * 7) * (σ (r ^ k) * r)) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul h7ge hrge)
          _ = (4 * σ (7 ^ a) * σ (r ^ k)) * (7 * r) := by ring
      rw [hsm]; dsimp [m]
      nlinarith [pow_pos (by decide : 0 < 7) a, pow_pos hr.pos k]
    have hsum_big : (σ m - m) + w ≤ ∑ y ∈ (m * r).properDivisors.filter (· < m), y := by
      have himg : insert w m.properDivisors ⊆ (m * r).properDivisors.filter (· < m) :=
        Finset.insert_subset_iff.mpr ⟨hw_mem, hsub1⟩
      have hle : ∑ y ∈ insert w m.properDivisors, y ≤
          ∑ y ∈ (m * r).properDivisors.filter (· < m), y :=
        Finset.sum_le_sum_of_subset himg
      rw [Finset.sum_insert hw_not, hsum_all] at hle
      omega
    have hw_ge : 21 * w = r * m := by
      dsimp [w, m]
      have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
      rw [h7a, pow_succ r k]; ring
    have hm_le : m ≤ (σ m - m) + w := by
      have : 11 * m ≤ 21 * w := by rw [hw_ge]; exact Nat.mul_le_mul_right m hr_ge
      omega
    have hsub := Nat.mul_le_mul_left 1000 hsum_big
    omega

private lemma goodGap_231 : GoodGap 231 13 1000 := by
  intro x hx
  have hmem : x ∈ (231 : ℕ).properDivisors := hx
  have hlist : (231 : ℕ).properDivisors = {1, 3, 7, 11, 21, 33, 77} := by decide
  rw [hlist] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hlist]; decide)

private lemma goodGap_273 : GoodGap 273 26 1000 := by
  intro x hx
  have hmem : x ∈ (273 : ℕ).properDivisors := hx
  have hlist : (273 : ℕ).properDivisors = {1, 3, 7, 13, 21, 39, 91} := by decide
  rw [hlist] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hlist]; decide)

private lemma goodGap_357 : GoodGap 357 54 1000 := by
  intro x hx
  have hmem : x ∈ (357 : ℕ).properDivisors := hx
  have hlist : (357 : ℕ).properDivisors = {1, 3, 7, 17, 21, 51, 119} := by decide
  rw [hlist] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hlist]; decide)

private lemma goodGap_399 : GoodGap 399 63 1000 := by
  intro x hx
  have hmem : x ∈ (399 : ℕ).properDivisors := hx
  have hlist : (399 : ℕ).properDivisors = {1, 3, 7, 19, 21, 57, 133} := by decide
  rw [hlist] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hlist]; decide)

private lemma sigma_3_7_p3_p4_ge {p3 p4 a b c : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hpair : (p3 = 11 ∧ (p4 = 13 ∨ p4 = 17 ∨ p4 = 19)) ∨ (p3 = 13 ∧ p4 = 17))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    173 * (3 * 7 ^ a * p3 ^ b * p4 ^ c) ≤ 100 * σ (3 * 7 ^ a * p3 ^ b * p4 ^ c) := by
  have hcop3 : Nat.Coprime 3 (7 ^ a * p3 ^ b * p4 ^ c) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_right (Nat.Coprime.pow_right a (by decide))
      exact Nat.Coprime.pow_right b (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp3).mp h
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
    · exact Nat.Coprime.pow_right c (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp4).mp h
        rcases hpair with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega))
  have hcop7 : Nat.Coprime (7 ^ a) (p3 ^ b * p4 ^ c) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right b (((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp3).mp h
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
    · exact Nat.Coprime.pow_right c (((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp4).mp h
        rcases hpair with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega))
  have hcop34 : Nat.Coprime (p3 ^ b) (p4 ^ c) :=
    (Nat.Coprime.pow_right c ((hp3.coprime_iff_not_dvd).mpr (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hp3 hp4).mp h
      rcases hpair with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega))).pow_left b
  have hsm : σ (3 * 7 ^ a * p3 ^ b * p4 ^ c) = 4 * σ (7 ^ a) * σ (p3 ^ b) * σ (p4 ^ c) := by
    have : 3 * 7 ^ a * p3 ^ b * p4 ^ c = 3 * (7 ^ a * (p3 ^ b * p4 ^ c)) := by ring
    have hcop3' : Nat.Coprime 3 (7 ^ a * (p3 ^ b * p4 ^ c)) := by rwa [← mul_assoc]
    rw [this, sigma_mul_coprime hcop3', sigma_mul_coprime hcop7, sigma_mul_coprime hcop34]
    have h3s : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
    rw [h3s]; ring
  have h7g := sigma_prime_pow_mul_ge 7 a (by decide) ha
  have h3g := sigma_prime_pow_mul_ge p3 b hp3 hb
  have h4g := sigma_prime_pow_mul_ge p4 c hp4 hc
  have hprod : 4 * (8 * 7 ^ a) * ((p3 + 1) * p3 ^ b) * ((p4 + 1) * p4 ^ c) ≤
      (4 * σ (7 ^ a) * σ (p3 ^ b) * σ (p4 ^ c)) * (7 * p3 * p4) := by
    calc 4 * (8 * 7 ^ a) * ((p3 + 1) * p3 ^ b) * ((p4 + 1) * p4 ^ c)
        = 4 * ((8 * 7 ^ a) * ((p3 + 1) * p3 ^ b) * ((p4 + 1) * p4 ^ c)) := by ring
      _ ≤ 4 * ((σ (7 ^ a) * 7) * (σ (p3 ^ b) * p3) * (σ (p4 ^ c) * p4)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul h7g h3g) h4g)
      _ = (4 * σ (7 ^ a) * σ (p3 ^ b) * σ (p4 ^ c)) * (7 * p3 * p4) := by ring
  have hconst : 173 * (3 * (7 * p3 * p4)) ≤ 100 * (4 * 8 * (p3 + 1) * (p4 + 1)) := by
    rcases hpair with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rw [hsm]
  have hp_pos : 0 < 7 * p3 * p4 := by have := hp3.pos; have := hp4.pos; positivity
  have hmul := Nat.mul_le_mul_right (7 ^ a * p3 ^ b * p4 ^ c) hconst
  have h1 : 173 * (3 * 7 ^ a * p3 ^ b * p4 ^ c) * (7 * p3 * p4) =
      173 * (3 * (7 * p3 * p4)) * (7 ^ a * p3 ^ b * p4 ^ c) := by ring
  have h2 : 100 * (4 * 8 * (p3 + 1) * (p4 + 1)) * (7 ^ a * p3 ^ b * p4 ^ c) =
      100 * (4 * (8 * 7 ^ a) * ((p3 + 1) * p3 ^ b) * ((p4 + 1) * p4 ^ c)) := by ring
  have h3' : 100 * (4 * (8 * 7 ^ a) * ((p3 + 1) * p3 ^ b) * ((p4 + 1) * p4 ^ c)) ≤
      100 * (4 * σ (7 ^ a) * σ (p3 ^ b) * σ (p4 ^ c)) * (7 * p3 * p4) := by
    have := Nat.mul_le_mul_left 100 hprod
    linarith
  exact Nat.le_of_mul_le_mul_right (by linarith) hp_pos

private lemma covers_inc_pow_q7 {m0 v L : ℕ} (hm0 : 0 < m0) (hcop : ¬ 7 ∣ m0) (hv : 1 ≤ v) (hL : 1 ≤ L)
    (hcov : Covers (7 ^ v * m0).properDivisors L (σ (7 ^ v * m0) - 7 ^ v * m0 - L))
    (hLU : L ≤ σ (7 ^ v * m0) - 7 ^ v * m0 - L + 1)
    (hlow_x : ∀ x ∈ m0.properDivisors, 7 * x < m0 →
      49 * x + 2 * L ≤ (8 * σ m0 - 7 * m0) + 49 * ∑ y ∈ m0.properDivisors.filter (· < x), y)
    (hhigh_x : ∀ x ∈ m0.properDivisors, m0 < 7 * x →
      49 * x + 2 * L ≤ 8 * σ m0 + 49 * ∑ y ∈ m0.properDivisors.filter (· < x), y)
    (hm_ok : 7 * m0 + 2 * L ≤ (8 * σ m0 - 7 * m0) +
      49 * ∑ y ∈ m0.properDivisors.filter (fun y => 7 * y < m0), y) :
    Covers (7 ^ (v + 1) * m0).properDivisors L
      (σ (7 ^ (v + 1) * m0) - 7 ^ (v + 1) * m0 - L) := by
  set m := 7 ^ v * m0
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by decide) v) hm0
  have h7v_ge : 7 ≤ 7 ^ v := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
  have h7v1 : 7 ^ (v + 1) = 7 ^ v * 7 := pow_succ 7 v
  have h7v_pos : 0 < 7 ^ v := pow_pos (by decide) v
  have hσ_ge : 7 ^ v * (8 * σ m0) ≤ 7 * σ m := by
    have hcop_v : Nat.Coprime (7 ^ v) m0 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hcop).pow_left v
    rw [sigma_mul_coprime hcop_v]
    have h7g := sigma_prime_pow_mul_ge 7 v (by decide) hv
    calc 7 ^ v * (8 * σ m0) = (8 * 7 ^ v) * σ m0 := by ring
      _ ≤ (σ (7 ^ v) * 7) * σ m0 := Nat.mul_le_mul_right _ h7g
      _ = 7 * (σ (7 ^ v) * σ m0) := by ring
  have hσsub_ge : 7 ^ v * (8 * σ m0 - 7 * m0) ≤ 7 * (σ m - m) := by
    have hm_le : m ≤ σ m := self_le_sigma hm_pos
    have h7m0_le : 7 * m0 ≤ 8 * σ m0 := by have := self_le_sigma hm0; omega
    have h7m0 : 7 ^ v * (7 * m0) = 7 * m := by dsimp [m]; ring
    have hsub : 7 ^ v * (8 * σ m0 - 7 * m0) + 7 * m = 7 ^ v * (8 * σ m0) := by
      rw [← h7m0, ← mul_add, Nat.sub_add_cancel h7m0_le]
    omega
  let S := m.properDivisors
  let T₁ := m0.properDivisors.image (7 ^ (v + 1) * ·)
  let T := insert m T₁
  have hm_not_S : m ∉ S := by simp [S, Nat.mem_properDivisors]
  have hT₁_disj_S : Disjoint S T₁ := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxT
    have hvd : 7 ^ (v + 1) ∣ 7 ^ v * m0 := dvd_trans (dvd_mul_right _ y) (Nat.mem_properDivisors.mp hxS).1
    rw [pow_succ', mul_comm 7 (7 ^ v)] at hvd
    exact hcop ((Nat.mul_dvd_mul_iff_left h7v_pos).mp hvd)
  have hm_not_T₁ : m ∉ T₁ := by
    intro hmT
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hmT
    have hvd : 7 ^ (v + 1) ∣ 7 ^ v * m0 := ⟨y, heq.symm⟩
    rw [pow_succ', mul_comm 7 (7 ^ v)] at hvd
    exact hcop ((Nat.mul_dvd_mul_iff_left h7v_pos).mp hvd)
  have hdisj : Disjoint S T := Finset.disjoint_insert_right.mpr ⟨hm_not_S, hT₁_disj_S⟩
  have hST_eq : S ∪ T = (7 ^ (v + 1) * m0).properDivisors := by
    ext x
    simp only [Finset.mem_union, T, Finset.mem_insert, S, T₁, Finset.mem_image]
    constructor
    · rintro (hxS | rfl | ⟨y, hy, rfl⟩)
      · have hxD := Nat.mem_properDivisors.mp hxS
        refine Nat.mem_properDivisors.mpr ⟨dvd_trans hxD.1 ⟨7, by dsimp [m]; rw [h7v1]; ring⟩,
          lt_of_lt_of_le hxD.2 (by dsimp [m]; rw [h7v1]; nlinarith)⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨7, by dsimp [m]; rw [h7v1]; ring⟩,
          by dsimp [m]; rw [h7v1]; nlinarith⟩
      · have hyD := Nat.mem_properDivisors.mp hy
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ hyD.1,
          Nat.mul_lt_mul_of_pos_left hyD.2 (pow_pos (by decide) _)⟩
    · intro hx
      have hxD := Nat.mem_properDivisors.mp hx
      by_cases hqv : 7 ^ (v + 1) ∣ x
      · obtain ⟨y, rfl⟩ := hqv
        exact Or.inr (Or.inr ⟨y, Nat.mem_properDivisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left (pow_pos (by decide) _)).mp hxD.1,
           Nat.lt_of_mul_lt_mul_left hxD.2⟩, rfl⟩)
      · have hx0 : x ≠ 0 := fun h0 => by subst h0; exact hqv (dvd_zero _)
        have hxm : x ∣ m := by
          have hfx := (Nat.factorization_le_iff_dvd hx0 (by positivity)).mpr hxD.1
          apply (Nat.factorization_le_iff_dvd hx0 hm_pos.ne').mp
          intro p
          by_cases hpq : p = 7
          · subst hpq
            have hlt : x.factorization 7 < v + 1 := by
              by_contra hge
              exact hqv (dvd_trans (pow_dvd_pow 7 (le_of_not_gt hge)) (Nat.ordProj_dvd x 7))
            have hmq : m.factorization 7 = v := by
              dsimp [m]
              rw [Nat.factorization_mul h7v_pos.ne' hm0.ne', Finsupp.add_apply,
                (by decide : Nat.Prime 7).factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hcop, add_zero]
            omega
          · have h1 := hfx p
            have h2 : (7 ^ (v + 1) * m0).factorization p = m.factorization p := by
              dsimp [m]
              rw [Nat.factorization_mul (pow_pos (by decide) _).ne' hm0.ne',
                Nat.factorization_mul h7v_pos.ne' hm0.ne',
                Finsupp.add_apply, Finsupp.add_apply,
                (by decide : Nat.Prime 7).factorization_pow,
                (by decide : Nat.Prime 7).factorization_pow,
                Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpq]
            omega
        rcases eq_or_lt_of_le (Nat.le_of_dvd hm_pos hxm) with rfl | hlt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Nat.mem_properDivisors.mpr ⟨hxm, hlt⟩)
  have hsum_T : ∑ x ∈ T, x = m + 7 ^ (v + 1) * (σ m0 - m0) := by
    rw [Finset.sum_insert hm_not_T₁]
    congr 1
    rw [Finset.sum_image]
    · rw [← Finset.mul_sum, sum_properDivisors_eq m0 hm0]
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hab
  have hU_eq : (σ m - m - L) + ∑ x ∈ T, x = σ (7 ^ (v + 1) * m0) - 7 ^ (v + 1) * m0 - L := by
    rw [hsum_T]
    have hcop_v : Nat.Coprime (7 ^ v) m0 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hcop).pow_left v
    have hcop_v1 : Nat.Coprime (7 ^ (v + 1)) m0 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hcop).pow_left (v + 1)
    have hs1 : σ m = σ (7 ^ v) * σ m0 := sigma_mul_coprime hcop_v
    have hs2 : σ (7 ^ (v + 1) * m0) = σ (7 ^ (v + 1)) * σ m0 := sigma_mul_coprime hcop_v1
    have hss := sigma_prime_pow_add_pow 7 v (by decide)
    have hm0_le : m0 ≤ σ m0 := self_le_sigma hm0
    have hm_le : m ≤ σ m := self_le_sigma hm_pos
    have hL_le : L ≤ σ m - m := by
      by_contra hgt; push Not at hgt
      have h0 : σ m - m - L = 0 := Nat.sub_eq_zero_of_le hgt.le
      rw [h0] at hLU
      have h1dvd : 1 ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by
        have h7v : 7 ≤ 7 ^ v := h7v_ge; dsimp [m]; nlinarith⟩
      have h1le : 1 ≤ ∑ d ∈ m.properDivisors, d :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1dvd
      rw [sum_properDivisors_eq m hm_pos] at h1le
      omega
    have hmul_eq : (7 ^ (v + 1) + σ (7 ^ v)) * σ m0 = 7 ^ (v + 1) * σ m0 + σ (7 ^ v) * σ m0 := by ring
    have hq_mul : 7 ^ (v + 1) * m0 ≤ 7 ^ (v + 1) * σ m0 := Nat.mul_le_mul_left _ hm0_le
    rw [hs2, hss, hmul_eq, ← hs1, Nat.mul_sub_left_distrib]
    omega
  have hstep : ∀ x ∈ T, x ≤ ((σ m - m - L) + 1 - L) + ∑ y ∈ T.filter (· < x), y := by
    intro x hxT
    rcases Finset.mem_insert.mp hxT with rfl | hx1
    · have himg_sub : (m0.properDivisors.filter (fun y => 7 * y < m0)).image (7 ^ (v + 1) * ·) ⊆
          T.filter (· < m) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hym, hylt⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hym), ?_⟩
        dsimp [m]; rw [h7v1]
        have : 7 ^ v * 7 * y = 7 ^ v * (7 * y) := by ring
        rw [this]; exact Nat.mul_lt_mul_of_pos_left hylt h7v_pos
      have hsum_le : 7 ^ (v + 1) * ∑ y ∈ m0.properDivisors.filter (fun y => 7 * y < m0), y ≤
          ∑ y ∈ T.filter (· < m), y := by
        calc 7 ^ (v + 1) * ∑ y ∈ m0.properDivisors.filter (fun y => 7 * y < m0), y
            = ∑ y ∈ m0.properDivisors.filter (fun y => 7 * y < m0), 7 ^ (v + 1) * y := Finset.mul_sum _ _ _
          _ = ∑ z ∈ (m0.properDivisors.filter (fun y => 7 * y < m0)).image (7 ^ (v + 1) * ·), z := by
              rw [Finset.sum_image]
              intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hab
          _ ≤ ∑ y ∈ T.filter (· < m), y := Finset.sum_le_sum_of_subset himg_sub
      have hmul := Nat.mul_le_mul_left (7 ^ v) hm_ok
      have h1 : 7 ^ v * (7 * m0 + 2 * L) = 7 * m + 7 ^ v * (2 * L) := by dsimp [m]; ring
      have h2 : 7 ^ v * ((8 * σ m0 - 7 * m0) + 49 * ∑ y ∈ m0.properDivisors.filter (fun y => 7 * y < m0), y) =
          7 ^ v * (8 * σ m0 - 7 * m0) + 7 * (7 ^ (v + 1) * ∑ y ∈ m0.properDivisors.filter (fun y => 7 * y < m0), y) := by
        rw [h7v1]; ring
      have h2L : 7 * (2 * L) ≤ 7 ^ v * (2 * L) := Nat.mul_le_mul_right _ h7v_ge
      have : 7 * m ≤ 7 * (((σ m - m - L) + 1 - L) + ∑ y ∈ T.filter (· < m), y) := by omega
      exact Nat.le_of_mul_le_mul_left this (by decide)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx1
      have hne : 7 * y ≠ m0 := fun h => hcop ⟨y, h.symm⟩
      let img := (m0.properDivisors.filter (· < y)).image (7 ^ (v + 1) * ·)
      have himg_sub : img ⊆ T.filter (· < 7 ^ (v + 1) * y) := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hwm, hwlt⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwm),
          Nat.mul_lt_mul_of_pos_left hwlt (pow_pos (by decide) _)⟩
      have hsum_img : 7 ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w ≤
          ∑ z ∈ T.filter (· < 7 ^ (v + 1) * y), z := by
        calc 7 ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w
            = ∑ w ∈ m0.properDivisors.filter (· < y), 7 ^ (v + 1) * w := Finset.mul_sum _ _ _
          _ = ∑ z ∈ img, z := by
              rw [Finset.sum_image]
              intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hab
          _ ≤ ∑ z ∈ T.filter (· < 7 ^ (v + 1) * y), z := Finset.sum_le_sum_of_subset himg_sub
      have h2L : 7 * (2 * L) ≤ 7 ^ v * (2 * L) := Nat.mul_le_mul_right _ h7v_ge
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul := Nat.mul_le_mul_left (7 ^ v) (hlow_x y hy hlt)
        have h1 : 7 ^ v * (49 * y + 2 * L) = 7 * (7 ^ (v + 1) * y) + 7 ^ v * (2 * L) := by rw [h7v1]; ring
        have h2 : 7 ^ v * ((8 * σ m0 - 7 * m0) + 49 * ∑ w ∈ m0.properDivisors.filter (· < y), w) =
            7 ^ v * (8 * σ m0 - 7 * m0) + 7 * (7 ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w) := by
          rw [h7v1]; ring
        have : 7 * (7 ^ (v + 1) * y) ≤ 7 * (((σ m - m - L) + 1 - L) + ∑ z ∈ T.filter (· < 7 ^ (v + 1) * y), z) := by
          omega
        exact Nat.le_of_mul_le_mul_left this (by decide)
      · have hm_lt : m < 7 ^ (v + 1) * y := by
          dsimp [m]; rw [h7v1]
          have : 7 ^ v * 7 * y = 7 ^ v * (7 * y) := by ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left hgt h7v_pos
        have hm_in : m ∈ T.filter (· < 7 ^ (v + 1) * y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self m T₁, hm_lt⟩
        have hm_not_img : m ∉ img := fun hm' => by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm'
          exact hm_not_T₁ (Finset.mem_image.mpr ⟨w, by
            have hvd : 7 ^ (v + 1) ∣ 7 ^ v * m0 := ⟨w, hw.symm⟩
            rw [pow_succ', mul_comm 7 (7 ^ v)] at hvd
            exact absurd ((Nat.mul_dvd_mul_iff_left h7v_pos).mp hvd) hcop, hw⟩)
        have hsum_img_m : m + 7 ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w ≤
            ∑ z ∈ T.filter (· < 7 ^ (v + 1) * y), z := by
          have himg' : insert m img ⊆ T.filter (· < 7 ^ (v + 1) * y) :=
            Finset.insert_subset_iff.mpr ⟨hm_in, himg_sub⟩
          have hle : ∑ z ∈ insert m img, z ≤ ∑ z ∈ T.filter (· < 7 ^ (v + 1) * y), z :=
            Finset.sum_le_sum_of_subset himg'
          rw [Finset.sum_insert hm_not_img] at hle
          have hsum_i : ∑ z ∈ img, z = 7 ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w := by
            rw [Finset.sum_image]
            · rw [Finset.mul_sum]
            · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hab
          linarith
        have hmul := Nat.mul_le_mul_left (7 ^ v) (hhigh_x y hy hgt)
        have h1 : 7 ^ v * (49 * y + 2 * L) = 7 * (7 ^ (v + 1) * y) + 7 ^ v * (2 * L) := by rw [h7v1]; ring
        have h2 : 7 ^ v * (8 * σ m0 + 49 * ∑ w ∈ m0.properDivisors.filter (· < y), w) =
            7 ^ v * (8 * σ m0) + 7 * (7 ^ (v + 1) * ∑ w ∈ m0.properDivisors.filter (· < y), w) := by
          rw [h7v1]; ring
        have hm_le : m ≤ σ m := self_le_sigma hm_pos
        have : 7 * (7 ^ (v + 1) * y) ≤ 7 * (((σ m - m - L) + 1 - L) + ∑ z ∈ T.filter (· < 7 ^ (v + 1) * y), z) := by
          omega
        exact Nat.le_of_mul_le_mul_left this (by decide)
  have hres := covers_insert_finset_sorted S T (σ m - m - L) hcov hdisj hLU hstep
  rwa [hST_eq, hU_eq] at hres

private lemma properDivisors_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p * q * r).properDivisors = {1, p, q, r, p * q, p * r, q * r} := by
  have h1 : (p * q * r).divisors = {1, p, q, r, p * q, p * r, q * r, p * q * r} := by
    rw [Nat.divisors_mul, Nat.divisors_mul, hp.divisors, hq.divisors, hr.divisors]
    ext x
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ⟨u, hu, v, hv, rfl⟩, b, hb, rfl⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [mul_assoc, mul_comm, mul_left_comm]
    · intro h
      rcases h with h | h | h | h | h | h | h | h <;> rw [h]
      · exact ⟨1, ⟨1, by simp, 1, by simp, by simp⟩, 1, by simp, by simp⟩
      · exact ⟨p, ⟨p, by simp, 1, by simp, by simp⟩, 1, by simp, by simp⟩
      · exact ⟨q, ⟨1, by simp, q, by simp, by simp⟩, 1, by simp, by simp⟩
      · exact ⟨1, ⟨1, by simp, 1, by simp, by simp⟩, r, by simp, by simp⟩
      · exact ⟨p * q, ⟨p, by simp, q, by simp, rfl⟩, 1, by simp, by simp⟩
      · exact ⟨p, ⟨p, by simp, 1, by simp, by simp⟩, r, by simp, rfl⟩
      · exact ⟨q, ⟨1, by simp, q, by simp, by simp⟩, r, by simp, rfl⟩
      · exact ⟨p * q, ⟨p, by simp, q, by simp, rfl⟩, r, by simp, rfl⟩
  ext x
  rw [Nat.mem_properDivisors]
  have hpos : p * q * r ≠ 0 := by
    have := hp.pos; have := hq.pos; have := hr.pos; positivity
  constructor
  · intro ⟨hd, hlt⟩
    have hm : x ∈ (p * q * r).divisors := Nat.mem_divisors.mpr ⟨hd, hpos⟩
    rw [h1] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try simp
    exact absurd hlt (lt_irrefl _)
  · intro hx
    have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
    have hpq4 : 4 ≤ p * q := by nlinarith
    have hpr4 : 4 ≤ p * r := by nlinarith
    have hqr4 : 4 ≤ q * r := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨one_dvd _, by nlinarith only [hp2, hq2, hr2, hpq4]⟩
    · exact ⟨⟨q * r, by ring⟩, by have : p * 1 < p * (q * r) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hp.pos; linarith⟩
    · exact ⟨⟨p * r, by ring⟩, by have : q * 1 < q * (p * r) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hq.pos; linarith⟩
    · exact ⟨⟨p * q, by ring⟩, by have : r * 1 < r * (p * q) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hr.pos; linarith⟩
    · exact ⟨⟨r, by ring⟩, by have : (p * q) * 1 < (p * q) * r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); linarith⟩
    · exact ⟨⟨q, by ring⟩, by have : (p * r) * 1 < (p * r) * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); linarith⟩
    · exact ⟨⟨p, by ring⟩, by have : (q * r) * 1 < (q * r) * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); linarith⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma covers_base_all (p3 p4 L : ℕ) (cp3 cp4 : ℕ)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hcases : (p3 = 11 ∧ p4 = 13 ∧ L = 31 ∧ cp3 = 26 ∧ cp4 = 13) ∨
              (p3 = 11 ∧ p4 = 17 ∧ L = 68 ∧ cp3 = 54 ∧ cp4 = 13) ∨
              (p3 = 11 ∧ p4 = 19 ∧ L = 50 ∧ cp3 = 63 ∧ cp4 = 13) ∨
              (p3 = 13 ∧ p4 = 17 ∧ L = 37 ∧ cp3 = 54 ∧ cp4 = 26)) :
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      let m := 3 * 7 ^ a * p3 ^ b * p4 ^ c
      Covers m.properDivisors L (σ m - m - L) := by
  have hrange : 11 ≤ p3 ∧ p3 < p4 ∧ p4 ≤ 19 ∧ 31 ≤ L ∧ L ≤ 68 := by
    rcases hcases with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> omega
  have hbase111 : Covers (3 * 7 * p3 * p4).properDivisors L
      (σ (3 * 7 * p3 * p4) - 3 * 7 * p3 * p4 - L) := by
    rcases hcases with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
    · exact covers_3003
    · exact covers_3927
    · exact covers_4389
    · exact covers_4641
  have hggp3_base : GoodGap (3 * 7 * p4) cp3 1000 := by
    rcases hcases with ⟨rfl, rfl, _, rfl, _⟩ | ⟨rfl, rfl, _, rfl, _⟩ | ⟨rfl, rfl, _, rfl, _⟩ | ⟨rfl, rfl, _, rfl, _⟩
    · exact goodGap_273
    · exact goodGap_357
    · exact goodGap_399
    · exact goodGap_357
  have hggp4_base : GoodGap (3 * 7 * p3) cp4 1000 := by
    rcases hcases with ⟨rfl, rfl, _, _, rfl⟩ | ⟨rfl, rfl, _, _, rfl⟩ | ⟨rfl, rfl, _, _, rfl⟩ | ⟨rfl, rfl, _, _, rfl⟩
    · exact goodGap_231
    · exact goodGap_231
    · exact goodGap_231
    · exact goodGap_273
  have hpair : (p3 = 11 ∧ (p4 = 13 ∨ p4 = 17 ∨ p4 = 19)) ∨ (p3 = 13 ∧ p4 = 17) := by
    rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
  have h34_143 : 143 ≤ p3 * p4 := by
    rcases hpair with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hstep1 : ∀ a : ℕ, 1 ≤ a →
      let m := 3 * 7 ^ a * p3 * p4
      Covers m.properDivisors L (σ m - m - L) := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => simpa using hbase111
    | succ k hk ih =>
      have hm_eq : 3 * 7 ^ (k + 1) * p3 * p4 = 7 ^ (k + 1) * (3 * p3 * p4) := by ring
      have hm_eq' : 3 * 7 ^ k * p3 * p4 = 7 ^ k * (3 * p3 * p4) := by ring
      rw [hm_eq]; rw [hm_eq'] at ih
      refine covers_inc_pow_q7 (by have := hp3.pos; have := hp4.pos; positivity) ?_ hk (by omega) ih ?_ ?_ ?_ ?_
      · intro hdvd
        rcases (by decide : Nat.Prime 7).dvd_mul.mp hdvd with h1 | h2
        · rcases (by decide : Nat.Prime 7).dvd_mul.mp h1 with h3 | h4
          · norm_num at h3
          · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp3).mp h4; omega
        · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp4).mp h2; omega
      · have hσge := sigma_3_7_p3_p4_ge hp3 hp4 hpair hk le_rfl le_rfl
        have hge3003 : 3003 ≤ 7 ^ k * (3 * p3 * p4) := by
          have h7k : 7 ≤ 7 ^ k := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
          have h34 : 143 ≤ p3 * p4 := h34_143
          calc 3003 = 7 * (3 * 143) := by norm_num
            _ ≤ 7 ^ k * (3 * (p3 * p4)) := Nat.mul_le_mul h7k (Nat.mul_le_mul_left 3 h34)
            _ = 7 ^ k * (3 * p3 * p4) := by ring
        have hsm_ge : 173 * (7 ^ k * (3 * p3 * p4)) ≤ 100 * σ (7 ^ k * (3 * p3 * p4)) := by
          have heq : 3 * 7 ^ k * p3 ^ 1 * p4 ^ 1 = 7 ^ k * (3 * p3 * p4) := by ring
          rwa [heq] at hσge
        omega
      · rcases hcases with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
        · have hσ : σ (3 * 11 * 13) = 672 := by
            rw [show (3 * 11 * 13 : ℕ) = 3 * (11 * 13) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
            rw [h3, h11, h13]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 11 * 17) = 864 := by
            rw [show (3 * 11 * 17 : ℕ) = 3 * (11 * 17) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
            rw [h3, h11, h17]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 11 * 19) = 960 := by
            rw [show (3 * 11 * 19 : ℕ) = 3 * (11 * 19) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h19 : σ 19 = 20 := by rw [← pow_one 19, sigma_prime_pow 19 1 (by decide)]; norm_num
            rw [h3, h11, h19]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 13 * 17) = 1008 := by
            rw [show (3 * 13 * 17 : ℕ) = 3 * (13 * 17) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
            have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
            rw [h3, h13, h17]
          have hpd := properDivisors_three_primes (p := 3) (q := 13) (r := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
      · rcases hcases with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
        · have hσ : σ (3 * 11 * 13) = 672 := by
            rw [show (3 * 11 * 13 : ℕ) = 3 * (11 * 13) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
            rw [h3, h11, h13]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 11 * 17) = 864 := by
            rw [show (3 * 11 * 17 : ℕ) = 3 * (11 * 17) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
            rw [h3, h11, h17]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 11 * 19) = 960 := by
            rw [show (3 * 11 * 19 : ℕ) = 3 * (11 * 19) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h19 : σ 19 = 20 := by rw [← pow_one 19, sigma_prime_pow 19 1 (by decide)]; norm_num
            rw [h3, h11, h19]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 13 * 17) = 1008 := by
            rw [show (3 * 13 * 17 : ℕ) = 3 * (13 * 17) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
            have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
            rw [h3, h13, h17]
          have hpd := properDivisors_three_primes (p := 3) (q := 13) (r := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
      · rcases hcases with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
        · have hσ : σ (3 * 11 * 13) = 672 := by
            rw [show (3 * 11 * 13 : ℕ) = 3 * (11 * 13) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
            rw [h3, h11, h13]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 11 * 17) = 864 := by
            rw [show (3 * 11 * 17 : ℕ) = 3 * (11 * 17) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
            rw [h3, h11, h17]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 11 * 19) = 960 := by
            rw [show (3 * 11 * 19 : ℕ) = 3 * (11 * 19) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h11 : σ 11 = 12 := by rw [← pow_one 11, sigma_prime_pow 11 1 (by decide)]; norm_num
            have h19 : σ 19 = 20 := by rw [← pow_one 19, sigma_prime_pow 19 1 (by decide)]; norm_num
            rw [h3, h11, h19]
          have hpd := properDivisors_three_primes (p := 3) (q := 11) (r := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
        · have hσ : σ (3 * 13 * 17) = 1008 := by
            rw [show (3 * 13 * 17 : ℕ) = 3 * (13 * 17) by norm_num,
              sigma_mul_coprime (by decide), sigma_mul_coprime (by decide)]
            have h3 : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
            have h13 : σ 13 = 14 := by rw [← pow_one 13, sigma_prime_pow 13 1 (by decide)]; norm_num
            have h17 : σ 17 = 18 := by rw [← pow_one 17, sigma_prime_pow 17 1 (by decide)]; norm_num
            rw [h3, h13, h17]
          have hpd := properDivisors_three_primes (p := 3) (q := 13) (r := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hσ, hpd]; decide
  -- Now step 2 (p3^b) and step 3 (p4^c)
  intro a b c ha hb hc
  have hstep2 : ∀ b' : ℕ, 1 ≤ b' →
      let m := 3 * 7 ^ a * p3 ^ b' * p4
      Covers m.properDivisors L (σ m - m - L) := by
    intro b' hb'
    induction b', hb' using Nat.le_induction with
    | base => simpa using hstep1 a ha
    | succ k hk ih =>
      have hm_eq : 3 * 7 ^ a * p3 ^ (k + 1) * p4 = p3 ^ (k + 1) * (3 * 7 ^ a * p4) := by ring
      have hm_eq' : 3 * 7 ^ a * p3 ^ k * p4 = p3 ^ k * (3 * 7 ^ a * p4) := by ring
      rw [hm_eq]; rw [hm_eq'] at ih
      have hgg := goodGap_3_7_s_pow p4 cp3 hp4 (by omega) (by omega) (by omega) (by omega) hggp3_base a ha
      refine covers_inc_pow (by have := hp4.pos; positivity) hp3 ?_ hk (by omega) (by decide) ih hgg ?_ ?_ ?_
      · intro hdvd
        rcases hp3.dvd_mul.mp hdvd with h1 | h4
        · rcases hp3.dvd_mul.mp h1 with h3 | h7
          · have := (Nat.prime_dvd_prime_iff_eq hp3 (by decide)).mp h3; omega
          · have := hp3.dvd_of_dvd_pow h7
            have := (Nat.prime_dvd_prime_iff_eq hp3 (by decide)).mp this; omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3 hp4).mp h4; omega
      · -- cp3 * p3 ≤ 1000 * (σ/m - 1) - 2000*L/m!
        have hσge := sigma_3_7_p3_p4_ge hp3 hp4 hpair ha hk le_rfl
        have hsm_ge : 173 * (p3 ^ k * (3 * 7 ^ a * p4)) ≤ 100 * σ (p3 ^ k * (3 * 7 ^ a * p4)) := by
          convert hσge using 2 <;> ring
        have hge3003 : 3003 ≤ p3 ^ k * (3 * 7 ^ a * p4) := by
          have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
          have hpk : p3 ≤ p3 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
          have h34 : 143 ≤ p3 * p4 := h34_143
          have hmul := Nat.mul_le_mul hpk h7a
          nlinarith
        have hcp3' : p3 * cp3 * (p3 ^ k * (3 * 7 ^ a * p4)) + 1000 * (2 * L) ≤
            1000 * (σ (p3 ^ k * (3 * 7 ^ a * p4)) - p3 ^ k * (3 * 7 ^ a * p4) + 1) := by
          have h730 : 730 * (p3 ^ k * (3 * 7 ^ a * p4)) ≤ 1000 * (σ (p3 ^ k * (3 * 7 ^ a * p4)) - p3 ^ k * (3 * 7 ^ a * p4)) := by omega
          rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
          · omega
          · have hge3927 : 3927 ≤ 11 ^ k * (3 * 7 ^ a * 17) := by
              have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
              have hpk : 11 ≤ 11 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) 11)
              have hmul := Nat.mul_le_mul hpk h7a
              nlinarith
            omega
          · have hge4389 : 4389 ≤ 11 ^ k * (3 * 7 ^ a * 19) := by
              have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
              have hpk : 11 ≤ 11 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) 11)
              have hmul := Nat.mul_le_mul hpk h7a
              nlinarith
            omega
          · have hge4641 : 4641 ≤ 13 ^ k * (3 * 7 ^ a * 17) := by
              have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
              have hpk : 13 ≤ 13 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) 13)
              have hmul := Nat.mul_le_mul hpk h7a
              nlinarith
            omega
        calc cp3 * p3 ^ (k + 1) * (3 * 7 ^ a * p4) + 1000 * (2 * L)
            = p3 * cp3 * (p3 ^ k * (3 * 7 ^ a * p4)) + 1000 * (2 * L) := by rw [pow_succ]; ring
          _ ≤ 1000 * (σ (p3 ^ k * (3 * 7 ^ a * p4)) - p3 ^ k * (3 * 7 ^ a * p4) + 1) := hcp3'
      · have hσge := sigma_3_7_p3_p4_ge hp3 hp4 hpair ha hk le_rfl
        have hsm_ge : 173 * (p3 ^ k * (3 * 7 ^ a * p4)) ≤ 100 * σ (p3 ^ k * (3 * 7 ^ a * p4)) := by
          convert hσge using 2 <;> ring
        have hge3003 : 3003 ≤ p3 ^ k * (3 * 7 ^ a * p4) := by
          have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
          have hpk : p3 ≤ p3 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
          have hmul := Nat.mul_le_mul hpk h7a
          have h34 : 143 ≤ p3 * p4 := h34_143
          nlinarith
        omega
      · have hσge := sigma_3_7_p3_p4_ge hp3 hp4 hpair ha hk le_rfl
        have hsm_ge : 173 * (p3 ^ k * (3 * 7 ^ a * p4)) ≤ 100 * σ (p3 ^ k * (3 * 7 ^ a * p4)) := by
          convert hσge using 2 <;> ring
        have hge3003 : 3003 ≤ p3 ^ k * (3 * 7 ^ a * p4) := by
          have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
          have hpk : p3 ≤ p3 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
          have hmul := Nat.mul_le_mul hpk h7a
          have h34 : 143 ≤ p3 * p4 := h34_143
          nlinarith
        let y := 7 ^ (a - 1) * p4
        have hy_mem : y ∈ (3 * 7 ^ a * p4).properDivisors.filter
            (fun y => p3 ^ (k + 1) * y < p3 ^ k * (3 * 7 ^ a * p4)) := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨⟨21, ?_⟩, ?_⟩, ?_⟩
          · dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
            rw [h7a]; ring
          · dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
            rw [h7a]; nlinarith [pow_pos (by decide : 0 < 7) (a - 1), hp4.pos]
          · dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
            rw [h7a, pow_succ p3 k]
            have hpos : 0 < p3 ^ k * 7 ^ (a - 1) * p4 := by have := hp3.pos; have := hp4.pos; positivity
            have hl : p3 ^ (k + 1) * (7 ^ (a - 1) * p4) = p3 * (p3 ^ k * 7 ^ (a - 1) * p4) := by rw [pow_succ]; ring
            have hr' : p3 ^ k * (3 * (7 ^ (a - 1) * 7) * p4) = 21 * (p3 ^ k * 7 ^ (a - 1) * p4) := by ring
            rw [hr']
            have : p3 < 21 := by omega
            have := Nat.mul_lt_mul_of_pos_right this hpos
            linarith
        have hsingle : p3 ^ (k + 1) * y ≤
            ∑ z ∈ (3 * 7 ^ a * p4).properDivisors.filter (fun z => p3 ^ (k + 1) * z < p3 ^ k * (3 * 7 ^ a * p4)),
              p3 ^ (k + 1) * z :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy_mem
        have hval : 21 * (p3 ^ (k + 1) * y) = p3 * (p3 ^ k * (3 * 7 ^ a * p4)) := by
          dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
          rw [h7a, pow_succ p3 k]; ring
        have : 11 * (p3 ^ k * (3 * 7 ^ a * p4)) ≤ 21 * (p3 ^ (k + 1) * y) := by
          rw [hval]; exact Nat.mul_le_mul_right _ hrange.1
        omega
  induction c, hc using Nat.le_induction with
  | base => simpa using hstep2 b hb
  | succ k hk ih =>
    have hm_eq : 3 * 7 ^ a * p3 ^ b * p4 ^ (k + 1) = p4 ^ (k + 1) * (3 * 7 ^ a * p3 ^ b) := by ring
    have hm_eq' : 3 * 7 ^ a * p3 ^ b * p4 ^ k = p4 ^ k * (3 * 7 ^ a * p3 ^ b) := by ring
    rw [hm_eq]; rw [hm_eq'] at ih
    have hgg := goodGap_3_7_pow_r_pow p3 cp4 hp3 (by omega) (by omega) (by omega) (by omega) hggp4_base a b ha hb
    refine covers_inc_pow (by have := hp3.pos; positivity) hp4 ?_ hk (by omega) (by decide) ih hgg ?_ ?_ ?_
    · intro hdvd
      rcases hp4.dvd_mul.mp hdvd with h1 | h3p
      · rcases hp4.dvd_mul.mp h1 with h3 | h7
        · have := (Nat.prime_dvd_prime_iff_eq hp4 (by decide)).mp h3; omega
        · have := hp4.dvd_of_dvd_pow h7
          have := (Nat.prime_dvd_prime_iff_eq hp4 (by decide)).mp this; omega
      · have := hp4.dvd_of_dvd_pow h3p
        have := (Nat.prime_dvd_prime_iff_eq hp4 hp3).mp this; omega
    · have hσge := sigma_3_7_p3_p4_ge hp3 hp4 hpair ha hb hk
      have hsm_ge : 173 * (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) ≤ 100 * σ (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) := by
        convert hσge using 2 <;> ring
      have hcp4 : p4 * cp4 ≤ 442 := by
        rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> norm_num
      have hge3003 : 3003 ≤ p4 ^ k * (3 * 7 ^ a * p3 ^ b) := by
        have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
        have h3b : p3 ≤ p3 ^ b := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
        have h4k : p4 ≤ p4 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
        have h34 : 143 ≤ p3 * p4 := h34_143
        have hm1 : 3 * 7 * p3 * p4 ≤ p4 ^ k * (3 * 7 ^ a * p3 ^ b) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h7a) h3b) h4k
          linarith
        nlinarith
      calc cp4 * p4 ^ (k + 1) * (3 * 7 ^ a * p3 ^ b) + 1000 * (2 * L)
          = p4 * cp4 * (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) + 1000 * (2 * L) := by rw [pow_succ]; ring
        _ ≤ 442 * (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) + 1000 * 136 := by
            have := Nat.mul_le_mul_right (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) hcp4; omega
        _ ≤ 1000 * (σ (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) - p4 ^ k * (3 * 7 ^ a * p3 ^ b) + 1) := by omega
    · have hσge := sigma_3_7_p3_p4_ge hp3 hp4 hpair ha hb hk
      have hsm_ge : 173 * (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) ≤ 100 * σ (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) := by
        convert hσge using 2 <;> ring
      have hge3003 : 3003 ≤ p4 ^ k * (3 * 7 ^ a * p3 ^ b) := by
        have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
        have h3b : p3 ≤ p3 ^ b := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
        have h4k : p4 ≤ p4 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
        have hm1 : 3 * 7 * p3 * p4 ≤ p4 ^ k * (3 * 7 ^ a * p3 ^ b) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h7a) h3b) h4k
          linarith
        have h34 : 143 ≤ p3 * p4 := h34_143
        nlinarith
      omega
    · have hσge := sigma_3_7_p3_p4_ge hp3 hp4 hpair ha hb hk
      have hsm_ge : 173 * (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) ≤ 100 * σ (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) := by
        convert hσge using 2 <;> ring
      have hge3003 : 3003 ≤ p4 ^ k * (3 * 7 ^ a * p3 ^ b) := by
        have h7a : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
        have h3b : p3 ≤ p3 ^ b := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
        have h4k : p4 ≤ p4 ^ k := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
        have hm1 : 3 * 7 * p3 * p4 ≤ p4 ^ k * (3 * 7 ^ a * p3 ^ b) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h7a) h3b) h4k
          linarith
        have h34 : 143 ≤ p3 * p4 := h34_143
        nlinarith
      let y := 7 ^ (a - 1) * p3 ^ b
      have hy_mem : y ∈ (3 * 7 ^ a * p3 ^ b).properDivisors.filter
          (fun y => p4 ^ (k + 1) * y < p4 ^ k * (3 * 7 ^ a * p3 ^ b)) := by
        refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨⟨21, ?_⟩, ?_⟩, ?_⟩
        · dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
          rw [h7a]; ring
        · dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
          rw [h7a]; nlinarith [pow_pos (by decide : 0 < 7) (a - 1), pow_pos hp3.pos b]
        · dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
          rw [h7a, pow_succ p4 k]
          have hpos : 0 < p4 ^ k * 7 ^ (a - 1) * p3 ^ b := by have := hp3.pos; have := hp4.pos; positivity
          have hr' : p4 ^ k * (3 * (7 ^ (a - 1) * 7) * p3 ^ b) = 21 * (p4 ^ k * 7 ^ (a - 1) * p3 ^ b) := by ring
          rw [hr']
          have hlt21 : p4 < 21 := by omega
          nlinarith
      have hsingle : p4 ^ (k + 1) * y ≤
          ∑ z ∈ (3 * 7 ^ a * p3 ^ b).properDivisors.filter (fun z => p4 ^ (k + 1) * z < p4 ^ k * (3 * 7 ^ a * p3 ^ b)),
            p4 ^ (k + 1) * z :=
        Finset.single_le_sum (f := fun z => p4 ^ (k + 1) * z) (fun _ _ => Nat.zero_le _) hy_mem
      have hval : 21 * (p4 ^ (k + 1) * y) = p4 * (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) := by
        dsimp [y]; have h7a : 7 ^ a = 7 ^ (a - 1) * 7 := by rw [← pow_succ, Nat.sub_add_cancel ha]
        rw [h7a, pow_succ p4 k]; ring
      have : 13 * (p4 ^ k * (3 * 7 ^ a * p3 ^ b)) ≤ 21 * (p4 ^ (k + 1) * y) := by
        rw [hval]; exact Nat.mul_le_mul_right _ (by omega)
      omega

/- Section 5: Reflective `Bool` bounds for `δ ∈ {2, 6, 26, 30}` and large-`p₇` margin -/

private def sigmaP (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => sigmaP p k * p + 1

private lemma sigmaP_eq (p a : ℕ) (hp : p.Prime) : sigmaP p a = σ (p ^ a) := by
  induction a with
  | zero => simp [sigmaP, σ]
  | succ a ih => rw [sigmaP, ih, sigma_prime_pow_succ p a hp]

private lemma inv_geom_mono (u v : ℕ) (huv : u ≤ v) :
    ∀ f : ℕ, 1 ≤ f → sigmaP v (f - 1) * u ^ f ≤ sigmaP u (f - 1) * v ^ f := by
  intro f hf
  induction f, hf using Nat.le_induction with
  | base =>
    simp [sigmaP, huv]
  | succ k hk ih =>
    have h1 : sigmaP v k = sigmaP v (k - 1) * v + 1 := by
      cases k with | zero => omega | succ m => simp [sigmaP]
    have h2 : sigmaP u k = sigmaP u (k - 1) * u + 1 := by
      cases k with | zero => omega | succ m => simp [sigmaP]
    simp only [Nat.add_sub_cancel, h1, h2]
    have hl : (sigmaP v (k - 1) * v + 1) * u ^ (k + 1) =
        (sigmaP v (k - 1) * u ^ k) * (u * v) + u ^ (k + 1) := by rw [pow_succ]; ring
    have hr : (sigmaP u (k - 1) * u + 1) * v ^ (k + 1) =
        (sigmaP u (k - 1) * v ^ k) * (u * v) + v ^ (k + 1) := by rw [pow_succ]; ring
    rw [hl, hr]
    exact Nat.add_le_add (Nat.mul_le_mul_right (u * v) ih) (Nat.pow_le_pow_left huv (k + 1))

private def bsearchP7 (sM gap δ f : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fl + 1, lo, hi =>
    if hi < lo then true
    else if hi - lo ≤ 8 then
      (List.range (hi + 1 - lo)).all (fun i =>
        let x := lo + i
        sM * sigmaP x (f - 1) != gap * x ^ f + δ)
    else
      let loS := sigmaP lo (f - 1)
      let loP := lo ^ f
      if sM * loS ≤ gap * loP then true
      else
        let hiS := sigmaP hi (f - 1)
        let hiP := hi ^ f
        if sM * hiS > gap * hiP && (sM * hiS - gap * hiP) * loP > δ * hiP then true
        else
          let mid := lo + (hi - lo) / 2
          bsearchP7 sM gap δ f fl lo mid && bsearchP7 sM gap δ f fl (mid + 1) hi

private lemma bsearchP7_sound (sM gap δ f : ℕ) (hδ : 1 ≤ δ) (hf : 1 ≤ f) :
    ∀ fl lo hi x : ℕ, 1 ≤ lo → lo ≤ x → x ≤ hi →
      bsearchP7 sM gap δ f fl lo hi = true →
      sM * sigmaP x (f - 1) ≠ gap * x ^ f + δ := by
  intro fl
  induction fl with
  | zero => intro _ _ _ _ _ _ h; simp [bsearchP7] at h
  | succ fl ih =>
    intro lo hi x hlo1 hlox hxhi h
    unfold bsearchP7 at h
    dsimp only at h
    split_ifs at h with hlt hsmall hlow hhigh
    · omega
    · have hmem : x - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp h (x - lo) hmem
      simp only [bne_iff_ne] at hall
      have hx : lo + (x - lo) = x := by omega
      rwa [hx] at hall
    · intro heq
      have hmono := inv_geom_mono lo x hlox f hf
      have h1 : sM * (sigmaP x (f - 1) * lo ^ f) ≤ sM * (sigmaP lo (f - 1) * x ^ f) :=
        Nat.mul_le_mul_left sM hmono
      have h2 : sM * (sigmaP lo (f - 1) * x ^ f) ≤ gap * lo ^ f * x ^ f := by
        have := Nat.mul_le_mul_right (x ^ f) hlow
        linarith
      have h3 : (gap * x ^ f + δ) * lo ^ f = gap * lo ^ f * x ^ f + δ * lo ^ f := by ring
      have h4 : sM * (sigmaP x (f - 1) * lo ^ f) = (gap * x ^ f + δ) * lo ^ f := by rw [← heq]; ring
      have hpos : 0 < δ * lo ^ f := Nat.mul_pos hδ (pow_pos (by omega) f)
      omega
    · intro heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhigh
      have hmono := inv_geom_mono x hi hxhi f hf
      have h1 : sM * (sigmaP hi (f - 1) * x ^ f) ≤ sM * (sigmaP x (f - 1) * hi ^ f) :=
        Nat.mul_le_mul_left sM hmono
      have h2 : sM * (sigmaP x (f - 1) * hi ^ f) = gap * hi ^ f * x ^ f + δ * hi ^ f := by
        calc sM * (sigmaP x (f - 1) * hi ^ f) = (sM * sigmaP x (f - 1)) * hi ^ f := by ring
          _ = (gap * x ^ f + δ) * hi ^ f := by rw [heq]
          _ = gap * hi ^ f * x ^ f + δ * hi ^ f := by ring
      have h3 : (sM * sigmaP hi (f - 1) - gap * hi ^ f) * x ^ f ≤ δ * hi ^ f := by
        have hsub : (sM * sigmaP hi (f - 1) - gap * hi ^ f) * x ^ f + gap * hi ^ f * x ^ f =
            sM * sigmaP hi (f - 1) * x ^ f := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hhigh.1.le]
        have : sM * sigmaP hi (f - 1) * x ^ f = sM * (sigmaP hi (f - 1) * x ^ f) := by ring
        omega
      have h4 : (sM * sigmaP hi (f - 1) - gap * hi ^ f) * lo ^ f ≤
          (sM * sigmaP hi (f - 1) - gap * hi ^ f) * x ^ f :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlox f)
      omega
    · simp only [Bool.and_eq_true] at h
      set mid := lo + (hi - lo) / 2
      by_cases hxm : x ≤ mid
      · exact ih lo mid x hlo1 hlox hxm h.1
      · exact ih (mid + 1) hi x (by omega) (by omega) hxhi h.2

private def checkP7PowLoop (M sM gap δ p6 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fl + 1, f =>
    let p62 := p6 + 2
    if M * p62 ^ f ≥ 10 ^ 21 then true
    else
      let hi := min (sM / gap + 1) 34000000
      bsearchP7 sM gap δ f 30 p62 hi && checkP7PowLoop M sM gap δ p6 fl (f + 1)

private lemma checkP7PowLoop_sound (M sM gap δ p6 : ℕ) (hδ : 1 ≤ δ) (hgap : 0 < gap)
    (hM_ge : 969969 ≤ M) (hp6_ge : 19 ≤ p6) :
    ∀ fl f0 p7 f : ℕ, 2 ≤ f0 → f0 ≤ f → p7.Prime → p6 + 2 ≤ p7 → M * p7 ^ f < 10 ^ 21 →
      checkP7PowLoop M sM gap δ p6 fl f0 = true →
      sM * σ (p7 ^ (f - 1)) ≠ gap * p7 ^ f + δ := by
  intro fl
  induction fl with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [checkP7PowLoop] at h
  | succ fl ih =>
    intro f0 p7 f hf0 hle hp7 hp7lo hbound h
    unfold checkP7PowLoop at h
    dsimp only at h
    split_ifs at h with hover
    · have : M * (p6 + 2) ^ f0 ≤ M * p7 ^ f := by
        calc M * (p6 + 2) ^ f0 ≤ M * (p6 + 2) ^ f := Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) hle)
          _ ≤ M * p7 ^ f := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hp7lo f)
      omega
    · simp only [Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hle with rfl | hlt
      · intro heq
        have hsp := sigmaP_eq p7 (f0 - 1) hp7
        rw [← hsp] at heq
        have hp7_hi1 : p7 ≤ sM / gap + 1 := by
          have hlt' : σ (p7 ^ (f0 - 1)) * (p7 - 1) < p7 ^ f0 := by
            have := sigma_prime_pow_ratio_lt p7 (f0 - 1) hp7
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ f0)] at this
          have h1 : gap * p7 ^ f0 < sM * σ (p7 ^ (f0 - 1)) := by rw [← hsp] at *; omega
          have h2 : gap * (p7 - 1) * p7 ^ f0 < sM * p7 ^ f0 := by
            calc gap * (p7 - 1) * p7 ^ f0 = (gap * p7 ^ f0) * (p7 - 1) := by ring
              _ < (sM * σ (p7 ^ (f0 - 1))) * (p7 - 1) := Nat.mul_lt_mul_of_pos_right h1 (by have := hp7.two_le; omega)
              _ = sM * (σ (p7 ^ (f0 - 1)) * (p7 - 1)) := by ring
              _ ≤ sM * p7 ^ f0 := Nat.mul_le_mul_left sM hlt'.le
          have h3 : gap * (p7 - 1) < sM := Nat.lt_of_mul_lt_mul_right h2
          have h4 : p7 - 1 ≤ sM / gap := (Nat.le_div_iff_mul_le hgap).mpr (by linarith)
          omega
        have hp7_hi2 : p7 ≤ 34000000 := by
          have hp2 : p7 ^ 2 ≤ p7 ^ f0 := Nat.pow_le_pow_right hp7.pos hf0
          have : 969969 * p7 ^ 2 ≤ M * p7 ^ f0 := Nat.mul_le_mul hM_ge hp2
          by_contra hgt
          have : 34000001 ≤ p7 := by omega
          nlinarith
        exact bsearchP7_sound sM gap δ f0 hδ (by omega) 30 (p6 + 2) (min (sM / gap + 1) 34000000) p7
          (by omega) hp7lo (le_min hp7_hi1 hp7_hi2) h.1 heq
      · exact ih (f0 + 1) p7 f (by omega) (by omega) hp7 hp7lo hbound h.2

private def checkLeaf1 (δ lim p6 nn ns : ℕ) : Bool :=
  if ns < 2 * nn then
    let gap := 2 * nn - ns
    let ok1 := if ns > δ && (ns - δ) % gap == 0 then
        let p7 := (ns - δ) / gap
        !(p7 > p6 && nn ≤ lim / p7)
      else true
    ok1 && checkP7PowLoop nn ns gap δ p6 15 2
  else true

private lemma checkLeaf1_sound (δ p6 M sM p7 f : ℕ) (hδ : 1 ≤ δ)
    (hM_ge : 969969 ≤ M) (hp6_ge : 19 ≤ p6) (hp7 : p7.Prime) (hp7lo : p6 + 2 ≤ p7)
    (hf : 1 ≤ f) (hbound : M * p7 ^ f < 10 ^ 21) (hdef : sM < 2 * M)
    (h : checkLeaf1 δ (10 ^ 21) p6 M sM = true) :
    sM * σ (p7 ^ f) ≠ 2 * (M * p7 ^ f) + δ := by
  unfold checkLeaf1 at h
  rw [if_pos hdef] at h
  simp only [Bool.and_eq_true] at h
  set gap := 2 * M - sM
  have hgap : 0 < gap := by dsimp [gap]; omega
  rcases eq_or_lt_of_le hf with rfl | hgt
  · intro heq
    have hσ1 : σ p7 = p7 + 1 := by
      have h' := sigma_prime_pow p7 1 hp7
      rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h'
      simp at h'; omega
    rw [pow_one] at heq hbound
    rw [hσ1] at heq
    have hlin : sM = gap * p7 + δ := by
      have h1 : sM * (p7 + 1) = sM * p7 + sM := by ring
      have h2 : gap + sM = 2 * M := by dsimp [gap]; omega
      have h3 : (gap + sM) * p7 = gap * p7 + sM * p7 := by ring
      have h4 : 2 * (M * p7) = (gap + sM) * p7 := by rw [h2]; ring
      linarith only [heq, h1, h3, h4]
    have hsM_gt : sM > δ := by nlinarith
    have hmod : (sM - δ) % gap = 0 := by
      have : sM - δ = gap * p7 := by omega
      rw [this, Nat.mul_mod_right]
    have hdiv : (sM - δ) / gap = p7 := by
      have : sM - δ = gap * p7 := by omega
      rw [this, Nat.mul_div_right p7 hgap]
    have hok1 := h.1
    rw [if_pos (by simp [hsM_gt, hmod])] at hok1
    simp only [hdiv, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hok1
    rcases hok1 with h1 | h2
    · omega
    · apply h2
      exact (Nat.le_div_iff_mul_le hp7.pos).mpr (by linarith)
  · intro heq
    have hss : σ (p7 ^ f) = p7 ^ f + σ (p7 ^ (f - 1)) := by
      have := sigma_prime_pow_add_pow p7 (f - 1) hp7
      rwa [Nat.sub_add_cancel hf] at this
    rw [hss] at heq
    have hlin : sM * σ (p7 ^ (f - 1)) = gap * p7 ^ f + δ := by
      have h1 : sM * (p7 ^ f + σ (p7 ^ (f - 1))) = sM * p7 ^ f + sM * σ (p7 ^ (f - 1)) := by ring
      have h2 : 2 * (M * p7 ^ f) = (gap + sM) * p7 ^ f := by
        have hg : gap + sM = 2 * M := by dsimp [gap]; omega
        rw [hg]; ring
      have h3 : (gap + sM) * p7 ^ f = gap * p7 ^ f + sM * p7 ^ f := by ring
      linarith only [heq, h1, h2, h3]
    exact checkP7PowLoop_sound M sM gap δ p6 hδ hgap hM_ge hp6_ge 15 2 p7 f le_rfl hgt hp7 hp7lo hbound h.2 hlin

private def badMod (δ spa : ℕ) (ps : List ℕ) : Bool :=
  (δ % 3 != 0 && spa % 3 == 0) || ps.any (fun q => δ % q != 0 && spa % q == 0)

private lemma badMod_false_of_eq {δ M sM p7 f p a : ℕ} {ps : List ℕ}
    (hp_dvd : σ (p ^ a) ∣ sM) (hsM_dvd : sM ∣ σ (M * p7 ^ f))
    (heq : σ (M * p7 ^ f) = 2 * (M * p7 ^ f) + δ)
    (h3 : 3 ∣ M) (hps : ∀ q ∈ ps, q ∣ M) :
    badMod δ (σ (p ^ a)) ps = false := by
  unfold badMod
  simp only [Bool.or_eq_false_iff, List.any_eq_false]
  constructor
  · by_cases h3δ : δ % 3 = 0
    · simp [h3δ]
    · have hspa3 : σ (p ^ a) % 3 ≠ 0 := by
        intro h0
        have h1 : 3 ∣ σ (M * p7 ^ f) := dvd_trans (Nat.dvd_of_mod_eq_zero h0) (dvd_trans hp_dvd hsM_dvd)
        have h2 : 3 ∣ 2 * (M * p7 ^ f) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3 _) 2
        rw [heq] at h1
        exact h3δ (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h2).mp h1))
      simp [hspa3]
  · intro q hq
    by_cases hqδ : δ % q = 0
    · simp [hqδ]
    · have hspaq : σ (p ^ a) % q ≠ 0 := by
        intro h0
        have h1 : q ∣ σ (M * p7 ^ f) := dvd_trans (Nat.dvd_of_mod_eq_zero h0) (dvd_trans hp_dvd hsM_dvd)
        have h2 : q ∣ 2 * (M * p7 ^ f) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hps q hq) _) 2
        rw [heq] at h1
        exact hqδ (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h2).mp h1))
      simp [hspaq]

private def testExpLoop (cont : ℕ → ℕ → Bool) (lim p p7b rb sb δ : ℕ) (allPs : List ℕ) (tn td : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fl + 1, pa, spa =>
    if pa > lim / p then true else
    let pa' := pa * p
    let spa' := spa * p + 1
    if rb > (lim / p7b) / pa' then true else
    let n2 := rb * pa'
    let s2 := sb * spa'
    if s2 >= 2 * n2 then true else
    let okMod := !badMod δ spa' allPs
    let okRat := s2 * tn * p7b > 2 * n2 * td * (p7b - 1)
    let branch := if okMod && okRat then cont n2 s2 else true
    branch && testExpLoop cont lim p p7b rb sb δ allPs tn td fl pa' spa'

private lemma testExpLoop_sound (cont : ℕ → ℕ → Bool) (lim p p7b rb sb δ : ℕ)
    (allPs : List ℕ) (tn td : ℕ)
    (hp : p.Prime) (hp7b : 2 ≤ p7b) (hrb : 0 < rb) (hsb : 0 < sb)
    (fl a : ℕ) (ha : 1 ≤ a) (hfl : a ≤ fl)
    (hpa_bound : rb * p ^ a ≤ lim / p7b)
    (hdef : sb * σ (p ^ a) < 2 * (rb * p ^ a))
    (hmod : badMod δ (σ (p ^ a)) allPs = false)
    (hrat : sb * σ (p ^ a) * tn * p7b > 2 * (rb * p ^ a) * td * (p7b - 1))
    (hrun : testExpLoop cont lim p p7b rb sb δ allPs tn td fl 1 1 = true) :
    cont (rb * p ^ a) (sb * σ (p ^ a)) = true := by
  have hgen : ∀ k t, t < a → a ≤ t + k →
      testExpLoop cont lim p p7b rb sb δ allPs tn td k (p ^ t) (sigmaP p t) = true →
      cont (rb * p ^ a) (sb * σ (p ^ a)) = true := by
    intro k
    induction k with
    | zero => intro t hta hat; omega
    | succ k ih =>
      intro t hta hat h
      unfold testExpLoop at h
      have hpa_eq : p ^ t * p = p ^ (t + 1) := (pow_succ p t).symm
      have hspa_eq : sigmaP p t * p + 1 = σ (p ^ (t + 1)) := by
        rw [sigmaP_eq p t hp, ← sigma_prime_pow_succ p t hp]
      have hle_a : t + 1 ≤ a := by omega
      have hpow_le : p ^ (t + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos hle_a
      have hlim_t : ¬ (p ^ t > lim / p) := by
        intro hgt
        have h1 : p ^ t * p ≤ rb * p ^ a := by
          calc p ^ t * p = p ^ (t + 1) := hpa_eq
            _ ≤ p ^ a := hpow_le
            _ ≤ rb * p ^ a := Nat.le_mul_of_pos_left _ hrb
        have h2 : rb * p ^ a ≤ lim := le_trans hpa_bound (Nat.div_le_self _ _)
        have h3 : lim / p < p ^ t := hgt
        have h4 : lim < p ^ t * p := by
          have := Nat.lt_mul_div_succ lim hp.pos
          have : p * (lim / p + 1) ≤ p * p ^ t := Nat.mul_le_mul_left p (by omega)
          linarith
        omega
      have hrb_t : ¬ (rb > (lim / p7b) / p ^ (t + 1)) := by
        intro hgt
        have h1 : rb * p ^ (t + 1) ≤ rb * p ^ a := Nat.mul_le_mul_left rb hpow_le
        have h2 : lim / p7b < rb * p ^ (t + 1) := by
          have := Nat.lt_mul_div_succ (lim / p7b) (pow_pos hp.pos (t + 1))
          have : p ^ (t + 1) * ((lim / p7b) / p ^ (t + 1) + 1) ≤ p ^ (t + 1) * rb :=
            Nat.mul_le_mul_left _ (by omega)
          linarith
        omega
      have hdef_t : ¬ (sb * σ (p ^ (t + 1)) ≥ 2 * (rb * p ^ (t + 1))) := by
        intro hge
        have hmono := sigma_prime_pow_ratio_mono p (t + 1) a hp hle_a
        have h1 : 2 * (rb * p ^ (t + 1)) * p ^ a ≤ sb * σ (p ^ (t + 1)) * p ^ a :=
          Nat.mul_le_mul_right _ hge
        have h2 : sb * σ (p ^ (t + 1)) * p ^ a ≤ sb * σ (p ^ a) * p ^ (t + 1) := by
          have := Nat.mul_le_mul_left sb hmono
          linarith
        have h3 : sb * σ (p ^ a) * p ^ (t + 1) < 2 * (rb * p ^ a) * p ^ (t + 1) :=
          Nat.mul_lt_mul_of_pos_right hdef (pow_pos hp.pos (t + 1))
        have h4 : 2 * (rb * p ^ a) * p ^ (t + 1) = 2 * (rb * p ^ (t + 1)) * p ^ a := by ring
        omega
      simp only [if_neg hlim_t, hpa_eq, hspa_eq, if_neg hrb_t, if_neg hdef_t,
        Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hle_a with heq | hlt
      · rw [heq] at h
        have hc : (!badMod δ (σ (p ^ a)) allPs &&
            decide (sb * σ (p ^ a) * tn * p7b > 2 * (rb * p ^ a) * td * (p7b - 1))) = true := by
          simp [hmod, hrat]
        have h1 := h.1
        rw [if_pos (by simp [hmod, hrat])] at h1
        exact h1
      · have hspa_eq' : sigmaP p (t + 1) = σ (p ^ (t + 1)) := sigmaP_eq p (t + 1) hp
        exact ih (t + 1) hlt (by omega) (by rw [hspa_eq']; exact h.2)
  exact hgen fl 0 (by omega) (by omega) (by simpa [sigmaP] using hrun)

private def testExp (δ lim : ℕ) (allPs : List ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, nn, ns => checkLeaf1 δ lim (allPs.getLastD 0) nn ns
  | p :: ps, (tn, td) :: ts, nn, ns =>
    testExpLoop (testExp δ lim allPs ps ts) lim p (allPs.getLastD 0 + 2)
      (nn / p) (ns / (p + 1)) δ allPs tn td 25 1 1
  | _, _, _, _ => false

private def tailPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
    let rest := tailPairs ps
    let (tn, td) := rest.headD (1, 1)
    (tn * p, td * (p - 1)) :: rest

private def primes11to127 : List ℕ :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]

private def goDeltaFilter (δ lim : ℕ) (flt : List ℕ → Bool) :
    ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, cur, _, num, den =>
    let ps := 7 :: cur.reverse
    if flt ps then
      let p7b := cur.headD 0 + 2
      if num * 28 * p7b > den * 36 * (p7b - 1) then
        let ts := (tailPairs ps).tail ++ [(1, 1)]
        let bn := ps.foldl (· * ·) 3
        let bs := ps.foldl (fun acc p => acc * (p + 1)) 4
        testExp δ lim ps ps ts bn bs
      else true
    else true
  | _ + 1, [], _, _, _, _ => true
  | rem + 1, p :: rest, cur, curn, num, den =>
    let taken := (p :: rest).take (rem + 1)
    let p7b := taken.getLastD 0 + 2
    let tn := taken.foldl (· * ·) num
    let td := taken.foldl (fun acc q => acc * (q - 1)) den
    let mp := taken.foldl (· * ·) curn
    if tn * 28 * p7b ≤ td * 36 * (p7b - 1) || mp ≥ lim / p7b then true
    else goDeltaFilter δ lim flt rem rest (p :: cur) (curn * p) (num * p) (den * (p - 1)) &&
         goDeltaFilter δ lim flt (rem + 1) rest cur curn num den

/- Margin checker: `M < M_lim → σ(M) < 2*M → 2*M - σ(M) > gapLim` -/

private def testMarginLoop (cont : ℕ → ℕ → Bool) (mLim gapLim p rb sb tn td : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fl + 1, pa, spa =>
    if pa > mLim / p then true else
    let pa' := pa * p
    let spa' := spa * p + 1
    if rb > mLim / pa' then true else
    let n2 := rb * pa'
    let s2 := sb * spa'
    if s2 >= 2 * n2 then true else
    let okRat := s2 * tn > (2 * n2 - gapLim) * td
    let branch := if okRat then cont n2 s2 else true
    branch && testMarginLoop cont mLim gapLim p rb sb tn td fl pa' spa'

private def testMargin (mLim gapLim : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, nn, ns => if ns < 2 * nn then 2 * nn - ns > gapLim else true
  | p :: ps, (tn, td) :: ts, nn, ns =>
    testMarginLoop (testMargin mLim gapLim ps ts) mLim gapLim p
      (nn / p) (ns / (p + 1)) tn td 25 1 1
  | _, _, _, _ => false

private def goMargin (p3 p4 L : ℕ) : Bool :=
  let gapLim := (L * 1000) / 419 + 1
  let mLim := if L == 68 then 296000000000 else if L == 50 then 254000000000
              else if L == 37 then 218000000000 else 200000000000
  let p7lo := max 2 ((42 * 185 * 3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4)) / (10000 * L))
  let ps5 := primes11to127.filter (fun p => p > p4)
  ps5.all (fun p5 =>
    (ps5.filter (fun p => p > p5)).all (fun p6 =>
      let ps := [7, p3, p4, p5, p6]
      let ts := (tailPairs ps).tail ++ [(1, 1)]
      let bn := ps.foldl (· * ·) 3
      let bs := ps.foldl (fun acc p => acc * (p + 1)) 4
      let (tn0, td0) := (ps.foldl (· * ·) 1, ps.foldl (fun acc p => acc * (p - 1)) 1)
      if bn > mLim || tn0 * 4 * p7lo ≤ td0 * 6 * (p7lo - 1) then true
      else testMargin mLim gapLim ps ts bn bs))

/- Kernel-checked certificates for δ ∈ {2, 6, 26, 30} and large-p₇ margin -/

private lemma margin_11_13 : goMargin 11 13 31 = true := by decide
private lemma margin_11_17 : goMargin 11 17 68 = true := by decide
private lemma margin_11_19 : goMargin 11 19 50 = true := by decide
private lemma margin_13_17 : goMargin 13 17 37 = true := by decide

private lemma delta_2_ok : goDeltaFilter 2 (10 ^ 21) (fun _ => true) 4 primes11to127 [] 21 1 1 = true := by
  decide

private lemma delta_26_ok :
    goDeltaFilter 26 (10 ^ 21)
      (fun ps => match ps with
        | [_, p3, p4, p5, _] => p3 == 11 && p4 == 13 && (p5 == 17 || p5 == 29 || p5 == 31)
        | _ => false)
      4 primes11to127 [] 21 1 1 = true := by decide

private lemma delta_30_ok :
    goDeltaFilter 30 (10 ^ 21)
      (fun ps => match ps with
        | [_, p3, p4, p5, _] => p3 == 11 && p4 == 13 && p5 == 31
        | _ => false)
      4 primes11to127 [] 21 1 1 = true := by decide

set_option maxHeartbeats 2000000 in
private lemma delta_6_11_13 :
    goDeltaFilter 6 (10 ^ 21)
      (fun ps => match ps with | [_, p3, p4, _, _] => p3 == 11 && p4 == 13 | _ => false)
      4 primes11to127 [] 21 1 1 = true := by decide

set_option maxHeartbeats 2000000 in
private lemma delta_6_11_17 :
    goDeltaFilter 6 (10 ^ 21)
      (fun ps => match ps with | [_, p3, p4, _, _] => p3 == 11 && p4 == 17 | _ => false)
      4 primes11to127 [] 21 1 1 = true := by decide

set_option maxHeartbeats 2000000 in
private lemma delta_6_11_19 :
    goDeltaFilter 6 (10 ^ 21)
      (fun ps => match ps with | [_, p3, p4, _, _] => p3 == 11 && p4 == 19 | _ => false)
      4 primes11to127 [] 21 1 1 = true := by decide

set_option maxHeartbeats 2000000 in
private lemma delta_6_13_17 :
    goDeltaFilter 6 (10 ^ 21)
      (fun ps => match ps with | [_, p3, p4, _, _] => p3 == 13 && p4 == 17 | _ => false)
      4 primes11to127 [] 21 1 1 = true := by decide

/- Section 6: Soundness of DFS checkers, prime extraction, classification, and main theorem -/

private lemma testMarginLoop_sound (cont : ℕ → ℕ → Bool) (mLim gapLim p rb sb tn td : ℕ)
    (hp : p.Prime) (hrb : 0 < rb) (hsb : 0 < sb)
    (fl a : ℕ) (ha : 1 ≤ a) (hfl : a ≤ fl)
    (hpa_bound : rb * p ^ a ≤ mLim)
    (hdef : sb * σ (p ^ a) < 2 * (rb * p ^ a))
    (hrat : sb * σ (p ^ a) * tn > (2 * (rb * p ^ a) - gapLim) * td)
    (hrun : testMarginLoop cont mLim gapLim p rb sb tn td fl 1 1 = true) :
    cont (rb * p ^ a) (sb * σ (p ^ a)) = true := by
  have hgen : ∀ k t, t < a → a ≤ t + k →
      testMarginLoop cont mLim gapLim p rb sb tn td k (p ^ t) (sigmaP p t) = true →
      cont (rb * p ^ a) (sb * σ (p ^ a)) = true := by
    intro k
    induction k with
    | zero => intro t hta hat; omega
    | succ k ih =>
      intro t hta hat h
      unfold testMarginLoop at h
      have hpa_eq : p ^ t * p = p ^ (t + 1) := (pow_succ p t).symm
      have hspa_eq : sigmaP p t * p + 1 = σ (p ^ (t + 1)) := by
        rw [sigmaP_eq p t hp, ← sigma_prime_pow_succ p t hp]
      have hle_a : t + 1 ≤ a := by omega
      have hpow_le : p ^ (t + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos hle_a
      have hlim_t : ¬ (p ^ t > mLim / p) := by
        intro hgt
        have h1 : p ^ t * p ≤ mLim := by
          calc p ^ t * p = p ^ (t + 1) := hpa_eq
            _ ≤ p ^ a := hpow_le
            _ ≤ rb * p ^ a := Nat.le_mul_of_pos_left _ hrb
            _ ≤ mLim := hpa_bound
        have h2 := Nat.lt_mul_div_succ mLim hp.pos
        have h3 : p * (mLim / p + 1) ≤ p * p ^ t := Nat.mul_le_mul_left p (by omega)
        linarith
      have hrb_t : ¬ (rb > mLim / p ^ (t + 1)) := by
        intro hgt
        have h1 : rb * p ^ (t + 1) ≤ mLim := le_trans (Nat.mul_le_mul_left rb hpow_le) hpa_bound
        have h2 := Nat.lt_mul_div_succ mLim (pow_pos hp.pos (t + 1))
        have h3 : p ^ (t + 1) * (mLim / p ^ (t + 1) + 1) ≤ p ^ (t + 1) * rb :=
          Nat.mul_le_mul_left _ (by omega)
        linarith
      have hdef_t : ¬ (sb * σ (p ^ (t + 1)) ≥ 2 * (rb * p ^ (t + 1))) := by
        intro hge
        have hmono := sigma_prime_pow_ratio_mono p (t + 1) a hp hle_a
        have h1 : 2 * (rb * p ^ (t + 1)) * p ^ a ≤ sb * σ (p ^ (t + 1)) * p ^ a :=
          Nat.mul_le_mul_right _ hge
        have h2 : sb * σ (p ^ (t + 1)) * p ^ a ≤ sb * σ (p ^ a) * p ^ (t + 1) := by
          have := Nat.mul_le_mul_left sb hmono; linarith
        have h3 : sb * σ (p ^ a) * p ^ (t + 1) < 2 * (rb * p ^ a) * p ^ (t + 1) :=
          Nat.mul_lt_mul_of_pos_right hdef (pow_pos hp.pos (t + 1))
        have h4 : 2 * (rb * p ^ a) * p ^ (t + 1) = 2 * (rb * p ^ (t + 1)) * p ^ a := by ring
        omega
      simp only [if_neg hlim_t, hpa_eq, hspa_eq, if_neg hrb_t, if_neg hdef_t,
        Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hle_a with heq | hlt
      · rw [heq] at h
        have h1 := h.1
        rw [if_pos (by simp [hrat])] at h1
        exact h1
      · exact ih (t + 1) hlt (by omega) (by rw [sigmaP_eq p (t + 1) hp]; exact h.2)
  exact hgen fl 0 (by omega) (by omega) (by simpa [sigmaP] using hrun)

private lemma sigma_prime_pow_ge_succ_mul (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) :
    (q + 1) * q ^ (e - 1) ≤ σ (q ^ e) := by
  have h := sigma_prime_pow_mul_ge q e hq he
  have hqe : q ^ e = q ^ (e - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel he]
  have h1 : (q + 1) * q ^ (e - 1) * q = (q + 1) * q ^ e := by rw [hqe]; ring
  exact Nat.le_of_mul_le_mul_right (h1 ▸ h) hq.pos

private lemma sigma_prime_pow_mul_pred_lt_succ (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) :
    σ (q ^ e) * (q - 1) < (q + 1) * q ^ (e - 1) * q := by
  have h := sigma_prime_pow_ratio_lt q e hq
  have hqe : q ^ (e + 1) = q * q ^ (e - 1) * q := by
    rw [pow_succ, show q ^ e = q ^ (e - 1) * q by rw [← pow_succ, Nat.sub_add_cancel he]]; ring
  rw [hqe] at h
  have hlt : q * q ^ (e - 1) * q < (q + 1) * q ^ (e - 1) * q := by
    have hpos : 0 < q ^ (e - 1) * q := Nat.mul_pos (pow_pos hq.pos _) hq.pos
    nlinarith
  omega

private lemma coprime_pow_ne {q1 q2 e1 e2 : ℕ} (h1 : q1.Prime) (h2 : q2.Prime) (hne : q1 ≠ q2) :
    Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
  ((h1.coprime_iff_not_dvd).mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq h1 h2).mp h))).pow e1 e2

private lemma sigma_3_7_four (p3 p4 p5 p6 a2 a3 a4 a5 a6 : ℕ)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hord : 7 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6) :
    σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) =
      4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) := by
  have c1 : Nat.Coprime (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) (p6 ^ a6) := by
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp5 hp6 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp4 hp6 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp3 hp6 (by omega))
    exact Nat.Coprime.mul_left
      (by simpa using coprime_pow_ne (e1 := 1) (e2 := a6) (by decide) hp6 (by omega))
      (coprime_pow_ne (by decide) hp6 (by omega))
  have c2 : Nat.Coprime (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4) (p5 ^ a5) := by
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp4 hp5 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp3 hp5 (by omega))
    exact Nat.Coprime.mul_left
      (by simpa using coprime_pow_ne (e1 := 1) (e2 := a5) (by decide) hp5 (by omega))
      (coprime_pow_ne (by decide) hp5 (by omega))
  have c3 : Nat.Coprime (3 * 7 ^ a2 * p3 ^ a3) (p4 ^ a4) := by
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp3 hp4 (by omega))
    exact Nat.Coprime.mul_left
      (by simpa using coprime_pow_ne (e1 := 1) (e2 := a4) (by decide) hp4 (by omega))
      (coprime_pow_ne (by decide) hp4 (by omega))
  have c4 : Nat.Coprime (3 * 7 ^ a2) (p3 ^ a3) :=
    Nat.Coprime.mul_left
      (by simpa using coprime_pow_ne (e1 := 1) (e2 := a3) (by decide) hp3 (by omega))
      (coprime_pow_ne (by decide) hp3 (by omega))
  have c5 : Nat.Coprime 3 (7 ^ a2) := by
    simpa using (coprime_pow_ne (e1 := 1) (e2 := a2) (by decide) (by decide) (by decide))
  rw [sigma_mul_coprime c1, sigma_mul_coprime c2, sigma_mul_coprime c3,
      sigma_mul_coprime c4, sigma_mul_coprime c5]
  have h3s : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
  rw [h3s]

private lemma margin_step_bounds {n_cur s_cur M sM P tn td gapLim : ℕ}
    (hP_pos : 0 < P) (hM_eq : n_cur * P = M)
    (hs_lo : s_cur * P ≤ sM) (hs_hi : sM * td < s_cur * P * tn)
    (hdefM : sM < 2 * M) (hgap : 2 * M - sM ≤ gapLim) :
    s_cur < 2 * n_cur ∧ (2 * n_cur - gapLim) * td < s_cur * tn := by
  constructor
  · have h1 : s_cur * P < (2 * n_cur) * P := by
      have : 2 * M = (2 * n_cur) * P := by rw [← hM_eq]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  · have h1 : 2 * M - gapLim ≤ sM := by omega
    have h2 : (2 * n_cur - gapLim) * P ≤ 2 * M - gapLim := by
      rw [← hM_eq]
      by_cases hsub : gapLim ≤ 2 * n_cur
      · have hmul : (2 * n_cur - gapLim) * P + gapLim * P = 2 * (n_cur * P) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hsub]; ring
        have hgl : gapLim ≤ gapLim * P := Nat.le_mul_of_pos_right gapLim hP_pos
        omega
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hsub)]
    have h3 : (2 * n_cur - gapLim) * td * P < s_cur * tn * P := by
      calc (2 * n_cur - gapLim) * td * P = ((2 * n_cur - gapLim) * P) * td := by ring
        _ ≤ sM * td := Nat.mul_le_mul_right td (le_trans h2 h1)
        _ < s_cur * P * tn := hs_hi
        _ = s_cur * tn * P := by ring
    exact Nat.lt_of_mul_lt_mul_right h3

private lemma exp_step_bounds {n_cur s_cur M sM P tn td p7b p7 f : ℕ}
    (hP_pos : 0 < P) (htd_pos : 0 < td) (hM_eq : n_cur * P = M)
    (hs_lo : s_cur * P ≤ sM) (hs_hi : sM * td < s_cur * P * tn)
    (hdefM : sM < 2 * M) (hp7 : p7.Prime) (hp7b : 2 ≤ p7b) (hp7_ge : p7b ≤ p7)
    (hab : 2 * (M * p7 ^ f) < sM * σ (p7 ^ f)) :
    s_cur < 2 * n_cur ∧ 2 * n_cur * td * (p7b - 1) < s_cur * tn * p7b := by
  constructor
  · have h1 : s_cur * P < (2 * n_cur) * P := by
      have : 2 * M = (2 * n_cur) * P := by rw [← hM_eq]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  · have hlt_f : σ (p7 ^ f) * (p7 - 1) < p7 ^ f * p7 := by
      have := sigma_prime_pow_ratio_lt p7 f hp7; rwa [pow_succ] at this
    have hM_rat : 2 * M * (p7 - 1) < sM * p7 := by
      have h1 : 2 * M * (p7 - 1) * p7 ^ f < sM * σ (p7 ^ f) * (p7 - 1) := by
        have := Nat.mul_lt_mul_of_pos_right hab (show 0 < p7 - 1 by omega)
        linarith
      have h2 : sM * σ (p7 ^ f) * (p7 - 1) ≤ sM * (p7 ^ f * p7) := by
        have := Nat.mul_le_mul_left sM hlt_f.le; linarith
      exact Nat.lt_of_mul_lt_mul_right (show 2 * M * (p7 - 1) * p7 ^ f < sM * p7 * p7 ^ f by linarith)
    have hM_p7b : 2 * M * (p7b - 1) < sM * p7b := by
      have hmono : p7 * (p7b - 1) ≤ p7b * (p7 - 1) := by
        have : p7b - 1 + 1 = p7b := by omega
        have : p7 - 1 + 1 = p7 := by omega
        nlinarith
      have h1 : 2 * M * (p7b - 1) * p7 < sM * p7b * p7 := by
        calc 2 * M * (p7b - 1) * p7 = 2 * M * (p7 * (p7b - 1)) := by ring
          _ ≤ 2 * M * (p7b * (p7 - 1)) := Nat.mul_le_mul_left _ hmono
          _ = p7b * (2 * M * (p7 - 1)) := by ring
          _ < p7b * (sM * p7) := Nat.mul_lt_mul_of_pos_left hM_rat (by omega)
          _ = sM * p7b * p7 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have h1 : 2 * n_cur * td * (p7b - 1) * P < s_cur * tn * p7b * P := by
      calc 2 * n_cur * td * (p7b - 1) * P = 2 * (n_cur * P) * (p7b - 1) * td := by ring
        _ = 2 * M * (p7b - 1) * td := by rw [hM_eq]
        _ < sM * p7b * td := Nat.mul_lt_mul_of_pos_right hM_p7b htd_pos
        _ = (sM * td) * p7b := by ring
        _ < (s_cur * P * tn) * p7b := Nat.mul_lt_mul_of_pos_right hs_hi (by omega)
        _ = s_cur * tn * p7b * P := by ring
    exact Nat.lt_of_mul_lt_mul_right h1

set_option maxHeartbeats 2000000 in
private lemma testMargin_5_sound (mLim gapLim p3 p4 p5 p6 a2 a3 a4 a5 a6 : ℕ)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hord : 7 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6)
    (hM_le : 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 ≤ mLim)
    (hmLim_le : mLim < 7 ^ 25)
    (hdefM : σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) <
             2 * (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6))
    (hgap : 2 * (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) -
            σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) < gapLim)
    (hrun : let ps := [7, p3, p4, p5, p6]
            let ts := (tailPairs ps).tail ++ [(1, 1)]
            let bn := ps.foldl (· * ·) 3
            let bs := ps.foldl (fun acc p => acc * (p + 1)) 4
            testMargin mLim gapLim ps ts bn bs = true) : False := by
  set M := 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6
  have hsM := sigma_3_7_four p3 p4 p5 p6 a2 a3 a4 a5 a6 hp3 hp4 hp5 hp6 hord
  dsimp only [tailPairs, List.tail_cons, List.headD_cons, List.foldl_cons, List.foldl_nil,
    List.append_cons, List.nil_append, testMargin] at hrun
  have ha_le25 : ∀ q e, 7 ≤ q → q ^ e ≤ M → e ≤ 25 := by
    intro q e hq hqe
    by_contra hgt
    have h1 : 7 ^ 25 ≤ q ^ e := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hq e)
    linarith only [h1, hqe, hM_le, hmLim_le]
  have hlin_M : ∀ q e, 7 ≤ q → q ^ e ≤ M → e ≤ 25 := ha_le25
  have e2_pos : 1 ≤ 3 * 7 ^ a2 := by have := one_le_pow₀ (by decide : 1 ≤ 7) (n := a2); omega
  have e3_pos : 1 ≤ p3 ^ a3 := one_le_pow₀ hp3.pos
  have e4_pos : 1 ≤ p4 ^ a4 := one_le_pow₀ hp4.pos
  have e5_pos : 1 ≤ p5 ^ a5 := one_le_pow₀ hp5.pos
  have e6_pos : 1 ≤ p6 ^ a6 := one_le_pow₀ hp6.pos
  have ha2_25 : a2 ≤ 25 := ha_le25 7 a2 le_rfl (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (show 7 ^ a2 ≤ 3 * 7 ^ a2 by omega) e3_pos) e4_pos) e5_pos) e6_pos; simpa using this)
  have ha3_25 : a3 ≤ 25 := ha_le25 p3 a3 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      e2_pos (le_refl (p3 ^ a3))) e4_pos) e5_pos) e6_pos; simpa using this)
  have ha4_25 : a4 ≤ 25 := ha_le25 p4 a4 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul e2_pos e3_pos) (le_refl (p4 ^ a4))) e5_pos) e6_pos; simpa using this)
  have ha5_25 : a5 ≤ 25 := ha_le25 p5 a5 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul e2_pos e3_pos) e4_pos) (le_refl (p5 ^ a5))) e6_pos; simpa using this)
  have ha6_25 : a6 ≤ 25 := ha_le25 p6 a6 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e2_pos e3_pos) e4_pos) e5_pos) (le_refl (p6 ^ a6)); simpa using this)
  have lo3 := sigma_prime_pow_ge_succ_mul p3 a3 hp3 ha3
  have hi3 := sigma_prime_pow_mul_pred_lt_succ p3 a3 hp3 ha3
  have lo4 := sigma_prime_pow_ge_succ_mul p4 a4 hp4 ha4
  have hi4 := sigma_prime_pow_mul_pred_lt_succ p4 a4 hp4 ha4
  have lo5 := sigma_prime_pow_ge_succ_mul p5 a5 hp5 ha5
  have hi5 := sigma_prime_pow_mul_pred_lt_succ p5 a5 hp5 ha5
  have lo6 := sigma_prime_pow_ge_succ_mul p6 a6 hp6 ha6
  have hi6 := sigma_prime_pow_mul_pred_lt_succ p6 a6 hp6 ha6
  have heq_p : ∀ (q e : ℕ), 1 ≤ e → q ^ e = q * q ^ (e - 1) := fun q e he => by
    rw [← pow_succ', Nat.sub_add_cancel he]
  have hq3 := heq_p p3 a3 ha3; have hq4 := heq_p p4 a4 ha4; have hq5 := heq_p p5 a5 ha5; have hq6 := heq_p p6 a6 ha6
  -- Step 1: prime 7
  have hrb1 : 3 * 7 * p3 * p4 * p5 * p6 / 7 = 3 * p3 * p4 * p5 * p6 := by
    have : 3 * 7 * p3 * p4 * p5 * p6 = (3 * p3 * p4 * p5 * p6) * 7 := by ring
    rw [this, Nat.mul_div_cancel _ (by decide)]
  have hsb1 : 4 * (7 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) / (7 + 1) =
      4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
    have : 4 * (7 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) =
        (4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) * 8 := by ring
    rw [this, show (7 + 1 : ℕ) = 8 by norm_num, Nat.mul_div_cancel _ (by decide)]
  have hp3_pos := hp3.pos; have hp4_pos := hp4.pos; have hp5_pos := hp5.pos; have hp6_pos := hp6.pos
  have hts_eq : (tailPairs [7, p3, p4, p5, p6]).tail ++ [(1, 1)] =
      [(p3 * (p4 * (p5 * p6)), (p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))),
       (p4 * (p5 * p6), (p4 - 1) * ((p5 - 1) * (p6 - 1))),
       (p5 * p6, (p5 - 1) * (p6 - 1)), (p6, p6 - 1), (1, 1)] := by
    simp only [tailPairs, List.tail_cons, List.headD_cons, List.headD_nil,
      List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, trivial⟩
  have hrun' : testMargin mLim gapLim [7, p3, p4, p5, p6]
      [(p3 * (p4 * (p5 * p6)), (p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))),
       (p4 * (p5 * p6), (p4 - 1) * ((p5 - 1) * (p6 - 1))),
       (p5 * p6, (p5 - 1) * (p6 - 1)), (p6, p6 - 1), (1, 1)]
      (3 * 7 * p3 * p4 * p5 * p6) (4 * (7 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) = true := by
    rw [← hts_eq]; exact hrun
  unfold testMargin at hrun'
  rw [hrb1, hsb1] at hrun'
  have hrun := hrun'
  set n1 := 3 * p3 * p4 * p5 * p6 * 7 ^ a2
  set s1 := 4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2)
  set P1 := p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
  have hM1 : n1 * P1 = M := by
    dsimp [n1, P1, M]
    rw [show p3 ^ a3 = p3 * p3 ^ (a3 - 1) from hq3, show p4 ^ a4 = p4 * p4 ^ (a4 - 1) from hq4,
        show p5 ^ a5 = p5 * p5 ^ (a5 - 1) from hq5, show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs1_lo : s1 * P1 ≤ σ M := by
    rw [hsM]; dsimp [s1, P1]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lo3 lo4) lo5) lo6
    have := Nat.mul_le_mul_left (4 * σ (7 ^ a2)) hmul
    linarith
  have hs1_hi : σ M * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))) <
      s1 * P1 * (p3 * (p4 * (p5 * p6))) := by
    rw [hsM]; dsimp [s1, P1]
    have h34 := Nat.mul_lt_mul_of_lt_of_le hi3 hi4.le (by positivity)
    have h345 := Nat.mul_lt_mul_of_lt_of_le h34 hi5.le (by positivity)
    have h3456 := Nat.mul_lt_mul_of_lt_of_le h345 hi6.le (by positivity)
    have := Nat.mul_lt_mul_of_pos_left h3456 (Nat.mul_pos (by decide : 0 < 4) (sigma_pos (pow_pos (by decide : 0 < 7) a2)))
    linarith
  have ⟨hd1, hr1⟩ := margin_step_bounds (by positivity : 0 < P1) hM1 hs1_lo hs1_hi hdefM hgap.le
  have hstep1 := testMarginLoop_sound _ mLim gapLim 7 (3 * p3 * p4 * p5 * p6)
    (4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) (p3 * (p4 * (p5 * p6)))
    ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))) (by decide) (by positivity) (by
      have : 1 ≤ p3 - 1 := by omega
      have : 1 ≤ p4 - 1 := by omega
      have : 1 ≤ p5 - 1 := by omega
      have : 1 ≤ p6 - 1 := by omega
      positivity)
    25 a2 ha2 ha2_25 (by
      calc 3 * p3 * p4 * p5 * p6 * 7 ^ a2 = n1 := rfl
        _ ≤ n1 * P1 := Nat.le_mul_of_pos_right n1 (by positivity)
        _ = M := hM1
        _ ≤ mLim := hM_le) hd1 hr1 hrun
  -- Step 2: prime p3
  dsimp only [testMargin] at hstep1
  have hrb2 : n1 / p3 = 3 * p4 * p5 * p6 * 7 ^ a2 := by
    have : n1 = (3 * p4 * p5 * p6 * 7 ^ a2) * p3 := by dsimp [n1]; ring
    rw [this, Nat.mul_div_cancel _ hp3.pos]
  have hsb2 : s1 / (p3 + 1) = 4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) := by
    have : s1 = (4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2)) * (p3 + 1) := by dsimp [s1]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb2, hsb2] at hstep1
  set n2 := 3 * p4 * p5 * p6 * 7 ^ a2 * p3 ^ a3
  set s2 := 4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3)
  set P2 := p4 ^ (a4 - 1) * p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
  have hM2 : n2 * P2 = M := by
    dsimp [n2, P2, M]
    rw [show p4 ^ a4 = p4 * p4 ^ (a4 - 1) from hq4, show p5 ^ a5 = p5 * p5 ^ (a5 - 1) from hq5,
        show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs2_lo : s2 * P2 ≤ σ M := by
    rw [hsM]; dsimp [s2, P2]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul lo4 lo5) lo6
    have := Nat.mul_le_mul_left (4 * σ (7 ^ a2) * σ (p3 ^ a3)) hmul
    linarith
  have hs2_hi : σ M * ((p4 - 1) * ((p5 - 1) * (p6 - 1))) < s2 * P2 * (p4 * (p5 * p6)) := by
    rw [hsM]; dsimp [s2, P2]
    have h45 := Nat.mul_lt_mul_of_lt_of_le hi4 hi5.le (by positivity)
    have h456 := Nat.mul_lt_mul_of_lt_of_le h45 hi6.le (by positivity)
    have := Nat.mul_lt_mul_of_pos_left h456 (by positivity : 0 < 4 * σ (7 ^ a2) * σ (p3 ^ a3))
    linarith
  have ⟨hd2, hr2⟩ := margin_step_bounds (by positivity : 0 < P2) hM2 hs2_lo hs2_hi hdefM hgap.le
  have hstep2 := testMarginLoop_sound _ mLim gapLim p3 (3 * p4 * p5 * p6 * 7 ^ a2)
    (4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2)) (p4 * (p5 * p6))
    ((p4 - 1) * ((p5 - 1) * (p6 - 1))) hp3 (by positivity) (by
      have : 1 ≤ p4 - 1 := by omega
      have : 1 ≤ p5 - 1 := by omega
      have : 1 ≤ p6 - 1 := by omega
      positivity)
    25 a3 ha3 ha3_25 (by
      calc 3 * p4 * p5 * p6 * 7 ^ a2 * p3 ^ a3 = n2 := rfl
        _ ≤ n2 * P2 := Nat.le_mul_of_pos_right n2 (by positivity)
        _ = M := hM2
        _ ≤ mLim := hM_le) hd2 hr2 hstep1
  -- Step 3: prime p4
  have hstep3_clean : True := trivial
  have hrb3 : n2 / p4 = 3 * p5 * p6 * 7 ^ a2 * p3 ^ a3 := by
    have : n2 = (3 * p5 * p6 * 7 ^ a2 * p3 ^ a3) * p4 := by dsimp [n2]; ring
    rw [this, Nat.mul_div_cancel _ hp4.pos]
  have hsb3 : s2 / (p4 + 1) = 4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) := by
    have : s2 = (4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3)) * (p4 + 1) := by dsimp [s2]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb3, hsb3] at hstep2
  set n3 := 3 * p5 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s3 := 4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)
  set P3 := p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
  have hM3 : n3 * P3 = M := by
    dsimp [n3, P3, M]
    rw [show p5 ^ a5 = p5 * p5 ^ (a5 - 1) from hq5, show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs3_lo : s3 * P3 ≤ σ M := by
    rw [hsM]; dsimp [s3, P3]
    have hmul := Nat.mul_le_mul lo5 lo6
    have := Nat.mul_le_mul_left (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)) hmul
    linarith
  have hs3_hi : σ M * ((p5 - 1) * (p6 - 1)) < s3 * P3 * (p5 * p6) := by
    rw [hsM]; dsimp [s3, P3]
    have h56 := Nat.mul_lt_mul_of_lt_of_le hi5 hi6.le (by positivity)
    have := Nat.mul_lt_mul_of_pos_left h56 (by positivity : 0 < 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4))
    linarith
  have ⟨hd3, hr3⟩ := margin_step_bounds (by positivity : 0 < P3) hM3 hs3_lo hs3_hi hdefM hgap.le
  have hstep3 := testMarginLoop_sound _ mLim gapLim p4 (3 * p5 * p6 * 7 ^ a2 * p3 ^ a3)
    (4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3)) (p5 * p6)
    ((p5 - 1) * (p6 - 1)) hp4 (by positivity) (by positivity)
    25 a4 ha4 ha4_25 (by
      calc 3 * p5 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 = n3 := rfl
        _ ≤ n3 * P3 := Nat.le_mul_of_pos_right n3 (by positivity)
        _ = M := hM3
        _ ≤ mLim := hM_le) hd3 hr3 hstep2
  -- Step 4: prime p5
  have hrb4 : n3 / p5 = 3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have : n3 = (3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5 := by dsimp [n3]; ring
    rw [this, Nat.mul_div_cancel _ hp5.pos]
  have hsb4 : s3 / (p5 + 1) = 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) := by
    have : s3 = (4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)) * (p5 + 1) := by dsimp [s3]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb4, hsb4] at hstep3
  set n4 := 3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set s4 := 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)
  set P4 := p6 ^ (a6 - 1)
  have hM4 : n4 * P4 = M := by
    dsimp [n4, P4, M]; rw [show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs4_lo : s4 * P4 ≤ σ M := by
    rw [hsM]; dsimp [s4, P4]
    calc 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * p6 ^ (a6 - 1)
        = (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * ((p6 + 1) * p6 ^ (a6 - 1)) := by ring
      _ ≤ (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * σ (p6 ^ a6) :=
          Nat.mul_le_mul_left _ lo6
      _ = 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) := by ring
  have hs4_hi : σ M * (p6 - 1) < s4 * P4 * p6 := by
    rw [hsM]; dsimp [s4, P4]
    have hpos : 0 < 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) := by positivity
    calc 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) * (p6 - 1)
        = (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * (σ (p6 ^ a6) * (p6 - 1)) := by ring
      _ < (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * ((p6 + 1) * p6 ^ (a6 - 1) * p6) :=
          Nat.mul_lt_mul_of_pos_left hi6 hpos
      _ = 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * p6 ^ (a6 - 1) * p6 := by ring
  have ⟨hd4, hr4⟩ := margin_step_bounds (by positivity : 0 < P4) hM4 hs4_lo hs4_hi hdefM hgap.le
  have hstep4 := testMarginLoop_sound _ mLim gapLim p5 (3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)) p6
    (p6 - 1) hp5 (by positivity) (by positivity)
    25 a5 ha5 ha5_25 (by
      calc 3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 = n4 := rfl
        _ ≤ n4 * P4 := Nat.le_mul_of_pos_right n4 (by positivity)
        _ = M := hM4
        _ ≤ mLim := hM_le) hd4 hr4 hstep3
  -- Step 5: prime p6
  have hrb5 : n4 / p6 = 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    have : n4 = (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * p6 := by dsimp [n4]; ring
    rw [this, Nat.mul_div_cancel _ hp6.pos]
  have hsb5 : s4 / (p6 + 1) = 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) := by
    have : s4 = (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * (p6 + 1) := by dsimp [s4]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb5, hsb5] at hstep4
  have hstep5 := testMarginLoop_sound _ mLim gapLim p6 (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) 1 1 hp6 (by positivity) (by positivity)
    25 a6 ha6 ha6_25 hM_le (by rw [← hsM]; exact hdefM)
      (by
        rw [← hsM]
        have h1 : σ M < 2 * M := hdefM
        have h2 : 2 * M - σ M < gapLim := hgap
        have hσpos : 0 < σ M := sigma_pos (by dsimp [M]; positivity)
        change (2 * M - gapLim) * 1 < σ M * 1
        simp only [mul_one]; omega) hstep4
  rw [← hsM] at hstep5
  rw [if_pos hdefM] at hstep5
  simp only [decide_eq_true_eq] at hstep5
  exact lt_asymm hgap hstep5

set_option maxRecDepth 4096 in
private lemma mem_primes11to127 {p : ℕ} (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p ≤ 127) :
    p ∈ primes11to127 := by
  have hall : (List.range 128).all (fun q => !q.Prime || decide (q < 11) || q ∈ primes11to127) = true := by
    decide
  have h := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  simp [hp, show ¬ (p < 11) by omega] at h
  exact h

private lemma prime_ge_11 {q : ℕ} (hq : q.Prime) (h : 7 < q) : 11 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> norm_num at hq

private lemma prime_ge_13 {q : ℕ} (hq : q.Prime) (h : 11 < q) : 13 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> norm_num at hq

private lemma prime_ge_17 {q : ℕ} (hq : q.Prime) (h : 13 < q) : 17 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> norm_num at hq

private lemma prime_ge_19 {q : ℕ} (hq : q.Prime) (h : 17 < q) : 19 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> norm_num at hq

private lemma mul_lt_mul_pos {a b c d : ℕ} (h1 : a < b) (h2 : c < d) : a * c < b * d :=
  Nat.mul_lt_mul_of_lt_of_le h1 h2.le (by omega)

private lemma goMargin_sound (p3 p4 L p5 p6 p7 a2 a3 a4 a5 a6 f : ℕ)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hord : 7 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 ≤ 127)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6)
    (hL : L = 31 ∨ L = 68 ∨ L = 50 ∨ L = 37)
    (hM_le : 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 ≤
      (if L == 68 then 296000000000 else if L == 50 then 254000000000
       else if L == 37 then 218000000000 else 200000000000))
    (hp7lo : max 2 ((42 * 185 * 3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4)) / (10000 * L)) ≤ p7)
    (hab : 2 * ((3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) * p7 ^ f) <
           σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) * σ (p7 ^ f))
    (hdefM : σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) <
             2 * (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6))
    (hgap : 2 * (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) -
            σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) < (L * 1000) / 419 + 1)
    (hgo : goMargin p3 p4 L = true) : False := by
  have hp3_11 : 11 ≤ p3 := prime_ge_11 hp3 hord.1
  have hp5m : p5 ∈ primes11to127.filter (fun p => p > p4) :=
    List.mem_filter.mpr ⟨mem_primes11to127 hp5 (by omega) (by omega), by simp [hord.2.2.1]⟩
  have hp6m : p6 ∈ (primes11to127.filter (fun p => p > p4)).filter (fun p => p > p5) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_primes11to127 hp6 (by omega) hord.2.2.2.2, by simp; omega⟩,
      by simp [hord.2.2.2.1]⟩
  unfold goMargin at hgo
  have h1 := List.all_eq_true.mp hgo p5 hp5m
  have h2 := List.all_eq_true.mp h1 p6 hp6m
  dsimp only at h2
  set M := 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6
  set mLim := if L == 68 then 296000000000 else if L == 50 then 254000000000
              else if L == 37 then 218000000000 else 200000000000
  set p7lo := max 2 ((42 * 185 * 3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4)) / (10000 * L))
  have hbn_le : ([7, p3, p4, p5, p6] : List ℕ).foldl (· * ·) 3 ≤ mLim := by
    simp only [List.foldl_cons, List.foldl_nil]
    have e2 : 7 ≤ 7 ^ a2 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
    have e3 : p3 ≤ p3 ^ a3 := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
    have e4 : p4 ≤ p4 ^ a4 := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
    have e5 : p5 ≤ p5 ^ a5 := le_trans le_rfl (Nat.le_self_pow (by omega) p5)
    have e6 : p6 ≤ p6 ^ a6 := le_trans le_rfl (Nat.le_self_pow (by omega) p6)
    have : 3 * 7 * p3 * p4 * p5 * p6 ≤ M := by
      dsimp [M]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 3 e2) e3) e4) e5) e6
    exact le_trans this hM_le
  have hrat_gt : ([7, p3, p4, p5, p6] : List ℕ).foldl (· * ·) 1 * 4 * p7lo >
      ([7, p3, p4, p5, p6] : List ℕ).foldl (fun acc p => acc * (p - 1)) 1 * 6 * (p7lo - 1) := by
    simp only [List.foldl_cons, List.foldl_nil]
    have hpos3 := hp3.pos; have hpos4 := hp4.pos; have hpos5 := hp5.pos; have hpos6 := hp6.pos; have hpos7 := hp7.pos
    have hsM := sigma_3_7_four p3 p4 p5 p6 a2 a3 a4 a5 a6 hp3 hp4 hp5 hp6
      ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1⟩
    have hlt2 := sigma_prime_pow_ratio_lt 7 a2 (by decide)
    have hlt3 := sigma_prime_pow_ratio_lt p3 a3 hp3
    have hlt4 := sigma_prime_pow_ratio_lt p4 a4 hp4
    have hlt5 := sigma_prime_pow_ratio_lt p5 a5 hp5
    have hlt6 := sigma_prime_pow_ratio_lt p6 a6 hp6
    have hlt7 := sigma_prime_pow_ratio_lt p7 f hp7
    rw [pow_succ] at hlt2 hlt3 hlt4 hlt5 hlt6 hlt7
    have hprod_lt' : 3 * (σ M * ((7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) <
        4 * M * (7 * p3 * p4 * p5 * p6) := by
      have p23 := Nat.mul_lt_mul_of_lt_of_le hlt2 hlt3.le (by positivity)
      have p234 := Nat.mul_lt_mul_of_lt_of_le p23 hlt4.le (by positivity)
      have p2345 := Nat.mul_lt_mul_of_lt_of_le p234 hlt5.le (by positivity)
      have p23456 := Nat.mul_lt_mul_of_lt_of_le p2345 hlt6.le (by positivity)
      rw [hsM]; dsimp [M]
      have := Nat.mul_lt_mul_of_pos_left p23456 (by decide : 0 < 12)
      linarith
    have hp7_rat : 2 * M * (p7lo - 1) < σ M * p7lo := by
      have hM_rat : 2 * M * (p7 - 1) < σ M * p7 := by
        have h1 : 2 * M * (p7 - 1) * p7 ^ f < σ M * σ (p7 ^ f) * (p7 - 1) := by
          have h := Nat.mul_lt_mul_of_pos_right hab (show 0 < p7 - 1 by have := hp7.two_le; omega)
          calc 2 * M * (p7 - 1) * p7 ^ f = 2 * (M * p7 ^ f) * (p7 - 1) := by ring
            _ < σ M * σ (p7 ^ f) * (p7 - 1) := h
        have h2 : σ M * σ (p7 ^ f) * (p7 - 1) ≤ σ M * p7 * p7 ^ f := by
          have h := Nat.mul_le_mul_left (σ M) hlt7.le
          calc σ M * σ (p7 ^ f) * (p7 - 1) = σ M * (σ (p7 ^ f) * (p7 - 1)) := by ring
            _ ≤ σ M * (p7 ^ f * p7) := h
            _ = σ M * p7 * p7 ^ f := by ring
        exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
      have hp7lo2 : 2 ≤ p7lo := le_max_left _ _
      have hmono : p7 * (p7lo - 1) ≤ p7lo * (p7 - 1) := by
        have ha1 : p7lo - 1 + 1 = p7lo := by omega
        have hb1 : p7 - 1 + 1 = p7 := by omega
        nlinarith only [hp7lo, ha1, hb1]
      have h1 : 2 * M * (p7lo - 1) * p7 < σ M * p7lo * p7 := by
        calc 2 * M * (p7lo - 1) * p7 = 2 * M * (p7 * (p7lo - 1)) := by ring
          _ ≤ 2 * M * (p7lo * (p7 - 1)) := Nat.mul_le_mul_left _ hmono
          _ = p7lo * (2 * M * (p7 - 1)) := by ring
          _ < p7lo * (σ M * p7) := Nat.mul_lt_mul_of_pos_left hM_rat (by omega)
          _ = σ M * p7lo * p7 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hden_pos : 0 < (7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) := by
      have : 1 ≤ p3 - 1 := by omega
      have : 1 ≤ p4 - 1 := by omega
      have : 1 ≤ p5 - 1 := by omega
      have : 1 ≤ p6 - 1 := by omega
      positivity
    have hfinal : 6 * M * ((7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) * (p7lo - 1) <
        4 * M * (7 * p3 * p4 * p5 * p6) * p7lo := by
      calc 6 * M * ((7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) * (p7lo - 1)
          = 3 * (2 * M * (p7lo - 1)) * ((7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by ring
        _ < 3 * (σ M * p7lo) * ((7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp7_rat (by decide)) hden_pos
        _ = 3 * (σ M * ((7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) * p7lo := by ring
        _ < 4 * M * (7 * p3 * p4 * p5 * p6) * p7lo :=
            Nat.mul_lt_mul_of_pos_right hprod_lt' (by omega)
    have : (1 * 7 * p3 * p4 * p5 * p6 * 4 * p7lo) * M >
        (1 * (7 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * 6 * (p7lo - 1)) * M := by linarith
    exact Nat.lt_of_mul_lt_mul_right this
  have hcond_false : ¬ (([7, p3, p4, p5, p6] : List ℕ).foldl (· * ·) 3 > mLim ||
      ([7, p3, p4, p5, p6] : List ℕ).foldl (· * ·) 1 * 4 * p7lo ≤
      ([7, p3, p4, p5, p6] : List ℕ).foldl (fun acc p => acc * (p - 1)) 1 * 6 * (p7lo - 1)) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le]
    exact ⟨hbn_le, hrat_gt⟩
  rw [if_neg (by simpa [Bool.or_eq_true, decide_eq_true_eq] using hcond_false)] at h2
  have hmLim_lt : mLim < 7 ^ 25 := by
    rcases hL with rfl | rfl | rfl | rfl <;> norm_num [mLim]
  exact testMargin_5_sound mLim ((L * 1000) / 419 + 1) p3 p4 p5 p6 a2 a3 a4 a5 a6
    hp3 hp4 hp5 hp6 ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1⟩ ha2 ha3 ha4 ha5 ha6
    hM_le hmLim_lt hdefM hgap h2

set_option maxHeartbeats 2000000 in
private lemma testExp_5_sound (δ p3 p4 p5 p6 p7 a2 a3 a4 a5 a6 f : ℕ)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hord : 7 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 < p7)
    (hδ : 1 ≤ δ) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6) (hf : 1 ≤ f)
    (hbound : (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) * p7 ^ f < 10 ^ 21)
    (hdefM : σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) <
             2 * (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6))
    (heq : σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) * σ (p7 ^ f) =
           2 * ((3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) * p7 ^ f) + δ)
    (hrun : let ps := [7, p3, p4, p5, p6]
            let ts := (tailPairs ps).tail ++ [(1, 1)]
            let bn := ps.foldl (· * ·) 3
            let bs := ps.foldl (fun acc p => acc * (p + 1)) 4
            testExp δ (10 ^ 21) ps ps ts bn bs = true) : False := by
  set M := 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6
  set ps := [7, p3, p4, p5, p6]
  have hp7_ge_p62 : p6 + 2 ≤ p7 := by
    have h6odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
    have h7odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
    omega
  have hp6_ge19 : 19 ≤ p6 := by
    have h3 : 11 ≤ p3 := prime_ge_11 hp3 hord.1
    have h4 : 13 ≤ p4 := prime_ge_13 hp4 (by omega)
    have h5 : 17 ≤ p5 := prime_ge_17 hp5 (by omega)
    exact prime_ge_19 hp6 (by omega)
  have hM_ge : 969969 ≤ M := by
    have h3 : 11 ≤ p3 := prime_ge_11 hp3 hord.1
    have h4 : 13 ≤ p4 := prime_ge_13 hp4 (by omega)
    have h5 : 17 ≤ p5 := prime_ge_17 hp5 (by omega)
    have e2 : 7 ≤ 7 ^ a2 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
    have e3 : 11 ≤ p3 ^ a3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
    have e4 : 13 ≤ p4 ^ a4 := le_trans h4 (Nat.le_self_pow (by omega) p4)
    have e5 : 17 ≤ p5 ^ a5 := le_trans h5 (Nat.le_self_pow (by omega) p5)
    have e6 : 19 ≤ p6 ^ a6 := le_trans hp6_ge19 (Nat.le_self_pow (by omega) p6)
    dsimp [M]
    calc (969969 : ℕ) = 3 * 7 * 11 * 13 * 17 * 19 := by norm_num
      _ ≤ 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 3 e2) e3) e4) e5) e6
  have hM_div : M ≤ 10 ^ 21 / (p6 + 2) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have : M * (p6 + 2) ≤ M * p7 ^ f :=
      Nat.mul_le_mul_left M (le_trans hp7_ge_p62 (Nat.le_self_pow (by omega) p7))
    omega
  have hM_lt25 : M < 7 ^ 25 := by
    have : M < 10 ^ 21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right M (pow_pos hp7.pos f)) hbound
    omega
  have ha_le25 : ∀ q e, 7 ≤ q → q ^ e ≤ M → e ≤ 25 := by
    intro q e hq hqe
    by_contra hgt
    have : 7 ^ 25 ≤ q ^ e := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hq e)
    omega
  have hlin_M : ∀ q e, 7 ≤ q → q ^ e ≤ M → e ≤ 25 := ha_le25
  have e2_pos : 1 ≤ 3 * 7 ^ a2 := by have := one_le_pow₀ (by decide : 1 ≤ 7) (n := a2); omega
  have e3_pos : 1 ≤ p3 ^ a3 := one_le_pow₀ hp3.pos
  have e4_pos : 1 ≤ p4 ^ a4 := one_le_pow₀ hp4.pos
  have e5_pos : 1 ≤ p5 ^ a5 := one_le_pow₀ hp5.pos
  have e6_pos : 1 ≤ p6 ^ a6 := one_le_pow₀ hp6.pos
  have ha2_25 : a2 ≤ 25 := ha_le25 7 a2 le_rfl (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (show 7 ^ a2 ≤ 3 * 7 ^ a2 by omega) e3_pos) e4_pos) e5_pos) e6_pos; simpa using this)
  have ha3_25 : a3 ≤ 25 := ha_le25 p3 a3 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      e2_pos (le_refl (p3 ^ a3))) e4_pos) e5_pos) e6_pos; simpa using this)
  have ha4_25 : a4 ≤ 25 := ha_le25 p4 a4 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul e2_pos e3_pos) (le_refl (p4 ^ a4))) e5_pos) e6_pos; simpa using this)
  have ha5_25 : a5 ≤ 25 := ha_le25 p5 a5 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul e2_pos e3_pos) e4_pos) (le_refl (p5 ^ a5))) e6_pos; simpa using this)
  have ha6_25 : a6 ≤ 25 := ha_le25 p6 a6 (by omega) (by
    dsimp [M]; have := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e2_pos e3_pos) e4_pos) e5_pos) (le_refl (p6 ^ a6)); simpa using this)
  have hsM := sigma_3_7_four p3 p4 p5 p6 a2 a3 a4 a5 a6 hp3 hp4 hp5 hp6
    ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1⟩
  have hcopMp7 : Nat.Coprime M (p7 ^ f) := by
    dsimp [M]
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp6 hp7 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp5 hp7 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp4 hp7 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp3 hp7 (by omega))
    exact Nat.Coprime.mul_left (by simpa using coprime_pow_ne (e1 := 1) (e2 := f) (by decide) hp7 (by omega))
      (coprime_pow_ne (by decide) hp7 (by omega))
  have heq_n : σ (M * p7 ^ f) = 2 * (M * p7 ^ f) + δ := by
    rw [sigma_mul_coprime hcopMp7]; exact heq
  have hps_dvd : ∀ q ∈ ps, q ∣ M := by
    intro q hq
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) 3) _) _) _) _
    · dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _) _
    · dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _
    · dsimp [M]; exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    · dsimp [M]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have h3M : 3 ∣ M := by
    dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right 3 _) _) _) _) _
  have hsdvd : σ M ∣ σ (M * p7 ^ f) := by rw [sigma_mul_coprime hcopMp7]; exact dvd_mul_right _ _
  have hmod2 : badMod δ (σ (7 ^ a2)) ps = false :=
    badMod_false_of_eq (by rw [hsM]; exact ⟨4 * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6), by ring⟩) hsdvd heq_n h3M hps_dvd
  have hmod3 : badMod δ (σ (p3 ^ a3)) ps = false :=
    badMod_false_of_eq (by rw [hsM]; exact ⟨4 * σ (7 ^ a2) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6), by ring⟩) hsdvd heq_n h3M hps_dvd
  have hmod4 : badMod δ (σ (p4 ^ a4)) ps = false :=
    badMod_false_of_eq (by rw [hsM]; exact ⟨4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p5 ^ a5) * σ (p6 ^ a6), by ring⟩) hsdvd heq_n h3M hps_dvd
  have hmod5 : badMod δ (σ (p5 ^ a5)) ps = false :=
    badMod_false_of_eq (by rw [hsM]; exact ⟨4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p6 ^ a6), by ring⟩) hsdvd heq_n h3M hps_dvd
  have hmod6 : badMod δ (σ (p6 ^ a6)) ps = false :=
    badMod_false_of_eq (by rw [hsM]; exact ⟨4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5), by ring⟩) hsdvd heq_n h3M hps_dvd
  have hab : 2 * (M * p7 ^ f) < σ M * σ (p7 ^ f) := by omega
  have lo3 := sigma_prime_pow_ge_succ_mul p3 a3 hp3 ha3
  have hi3 := sigma_prime_pow_mul_pred_lt_succ p3 a3 hp3 ha3
  have lo4 := sigma_prime_pow_ge_succ_mul p4 a4 hp4 ha4
  have hi4 := sigma_prime_pow_mul_pred_lt_succ p4 a4 hp4 ha4
  have lo5 := sigma_prime_pow_ge_succ_mul p5 a5 hp5 ha5
  have hi5 := sigma_prime_pow_mul_pred_lt_succ p5 a5 hp5 ha5
  have lo6 := sigma_prime_pow_ge_succ_mul p6 a6 hp6 ha6
  have hi6 := sigma_prime_pow_mul_pred_lt_succ p6 a6 hp6 ha6
  have heq_p : ∀ (q e : ℕ), 1 ≤ e → q ^ e = q * q ^ (e - 1) := fun q e he => by
    rw [← pow_succ', Nat.sub_add_cancel he]
  have hq3 := heq_p p3 a3 ha3; have hq4 := heq_p p4 a4 ha4; have hq5 := heq_p p5 a5 ha5; have hq6 := heq_p p6 a6 ha6
  have hlast : ps.getLastD 0 = p6 := rfl
  dsimp only [ps, tailPairs, List.tail_cons, List.headD_cons, List.foldl_cons, List.foldl_nil,
    List.append_cons, List.nil_append, testExp, List.getLastD_cons, List.getLastD_nil] at hrun
  have hrb1 : 3 * 7 * p3 * p4 * p5 * p6 / 7 = 3 * p3 * p4 * p5 * p6 := by
    have : 3 * 7 * p3 * p4 * p5 * p6 = (3 * p3 * p4 * p5 * p6) * 7 := by ring
    rw [this, Nat.mul_div_cancel _ (by decide)]
  have hsb1 : 4 * (7 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) / (7 + 1) =
      4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
    have : 4 * (7 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) =
        (4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) * 8 := by ring
    rw [this, show (7 + 1 : ℕ) = 8 by norm_num, Nat.mul_div_cancel _ (by decide)]
  have hp3_pos := hp3.pos; have hp4_pos := hp4.pos; have hp5_pos := hp5.pos; have hp6_pos := hp6.pos
  have hts_eq : (tailPairs [7, p3, p4, p5, p6]).tail ++ [(1, 1)] =
      [(p3 * (p4 * (p5 * p6)), (p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))),
       (p4 * (p5 * p6), (p4 - 1) * ((p5 - 1) * (p6 - 1))),
       (p5 * p6, (p5 - 1) * (p6 - 1)), (p6, p6 - 1), (1, 1)] := by
    simp only [tailPairs, List.tail_cons, List.headD_cons, List.headD_nil,
      List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, trivial⟩
  have hrun' : testExp δ (10 ^ 21) [7, p3, p4, p5, p6] [7, p3, p4, p5, p6]
      [(p3 * (p4 * (p5 * p6)), (p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))),
       (p4 * (p5 * p6), (p4 - 1) * ((p5 - 1) * (p6 - 1))),
       (p5 * p6, (p5 - 1) * (p6 - 1)), (p6, p6 - 1), (1, 1)]
      (3 * 7 * p3 * p4 * p5 * p6) (4 * (7 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) = true := by
    rw [← hts_eq]; exact hrun
  unfold testExp at hrun'
  rw [hrb1, hsb1] at hrun'
  have hrun := hrun'
  set n1 := 3 * p3 * p4 * p5 * p6 * 7 ^ a2
  set s1 := 4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2)
  set P1 := p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
  have hM1 : n1 * P1 = M := by
    dsimp [n1, P1, M]
    rw [show p3 ^ a3 = p3 * p3 ^ (a3 - 1) from hq3, show p4 ^ a4 = p4 * p4 ^ (a4 - 1) from hq4,
        show p5 ^ a5 = p5 * p5 ^ (a5 - 1) from hq5, show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs1_lo : s1 * P1 ≤ σ M := by
    rw [hsM]; dsimp [s1, P1]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lo3 lo4) lo5) lo6
    have := Nat.mul_le_mul_left (4 * σ (7 ^ a2)) hmul; linarith
  have hs1_hi : σ M * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))) <
      s1 * P1 * (p3 * (p4 * (p5 * p6))) := by
    rw [hsM]; dsimp [s1, P1]
    have h34 := Nat.mul_lt_mul_of_lt_of_le hi3 hi4.le (by positivity)
    have h345 := Nat.mul_lt_mul_of_lt_of_le h34 hi5.le (by positivity)
    have h3456 := Nat.mul_lt_mul_of_lt_of_le h345 hi6.le (by positivity)
    have := Nat.mul_lt_mul_of_pos_left h3456 (Nat.mul_pos (by decide : 0 < 4) (sigma_pos (pow_pos (by decide : 0 < 7) a2)))
    linarith
  have ⟨hd1, hr1⟩ := exp_step_bounds (by positivity : 0 < P1) (by
    have : 1 ≤ p3 - 1 := by omega
    have : 1 ≤ p4 - 1 := by omega
    have : 1 ≤ p5 - 1 := by omega
    have : 1 ≤ p6 - 1 := by omega
    positivity) hM1 hs1_lo hs1_hi hdefM hp7 (by omega) hp7_ge_p62 hab
  have hstep1 := testExpLoop_sound _ (10 ^ 21) 7 (p6 + 2) (3 * p3 * p4 * p5 * p6)
    (4 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) δ ps (p3 * (p4 * (p5 * p6)))
    ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))) (by decide) (by omega) (by positivity) (by positivity)
    25 a2 ha2 ha2_25 (by
      calc 3 * p3 * p4 * p5 * p6 * 7 ^ a2 = n1 := rfl
        _ ≤ n1 * P1 := Nat.le_mul_of_pos_right n1 (by positivity)
        _ = M := hM1
        _ ≤ 10 ^ 21 / (p6 + 2) := hM_div) hd1 hmod2 hr1 hrun
  -- Step 2: p3
  dsimp only [testExp, List.getLastD_cons, List.getLastD_nil] at hstep1
  have hrb2 : n1 / p3 = 3 * p4 * p5 * p6 * 7 ^ a2 := by
    have : n1 = (3 * p4 * p5 * p6 * 7 ^ a2) * p3 := by dsimp [n1]; ring
    rw [this, Nat.mul_div_cancel _ hp3.pos]
  have hsb2 : s1 / (p3 + 1) = 4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) := by
    have : s1 = (4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2)) * (p3 + 1) := by dsimp [s1]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb2, hsb2] at hstep1
  set n2 := 3 * p4 * p5 * p6 * 7 ^ a2 * p3 ^ a3
  set s2 := 4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3)
  set P2 := p4 ^ (a4 - 1) * p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
  have hM2 : n2 * P2 = M := by
    dsimp [n2, P2, M]
    rw [show p4 ^ a4 = p4 * p4 ^ (a4 - 1) from hq4, show p5 ^ a5 = p5 * p5 ^ (a5 - 1) from hq5,
        show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs2_lo : s2 * P2 ≤ σ M := by
    rw [hsM]; dsimp [s2, P2]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul lo4 lo5) lo6
    have := Nat.mul_le_mul_left (4 * σ (7 ^ a2) * σ (p3 ^ a3)) hmul; linarith
  have hs2_hi : σ M * ((p4 - 1) * ((p5 - 1) * (p6 - 1))) < s2 * P2 * (p4 * (p5 * p6)) := by
    rw [hsM]; dsimp [s2, P2]
    have h45 := Nat.mul_lt_mul_of_lt_of_le hi4 hi5.le (by positivity)
    have h456 := Nat.mul_lt_mul_of_lt_of_le h45 hi6.le (by positivity)
    have := Nat.mul_lt_mul_of_pos_left h456 (by positivity : 0 < 4 * σ (7 ^ a2) * σ (p3 ^ a3))
    linarith
  have ⟨hd2, hr2⟩ := exp_step_bounds (by positivity : 0 < P2) (by
    have : 1 ≤ p4 - 1 := by omega
    have : 1 ≤ p5 - 1 := by omega
    have : 1 ≤ p6 - 1 := by omega
    positivity) hM2 hs2_lo hs2_hi hdefM hp7 (by omega) hp7_ge_p62 hab
  have hstep2 := testExpLoop_sound _ (10 ^ 21) p3 (p6 + 2) (3 * p4 * p5 * p6 * 7 ^ a2)
    (4 * (p4 + 1) * (p5 + 1) * (p6 + 1) * σ (7 ^ a2)) δ ps (p4 * (p5 * p6))
    ((p4 - 1) * ((p5 - 1) * (p6 - 1))) hp3 (by omega) (by positivity) (by positivity)
    25 a3 ha3 ha3_25 (by
      calc 3 * p4 * p5 * p6 * 7 ^ a2 * p3 ^ a3 = n2 := rfl
        _ ≤ n2 * P2 := Nat.le_mul_of_pos_right n2 (by positivity)
        _ = M := hM2
        _ ≤ 10 ^ 21 / (p6 + 2) := hM_div) hd2 hmod3 hr2 hstep1
  -- Step 3: p4
  have hrb3 : n2 / p4 = 3 * p5 * p6 * 7 ^ a2 * p3 ^ a3 := by
    have : n2 = (3 * p5 * p6 * 7 ^ a2 * p3 ^ a3) * p4 := by dsimp [n2]; ring
    rw [this, Nat.mul_div_cancel _ hp4.pos]
  have hsb3 : s2 / (p4 + 1) = 4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) := by
    have : s2 = (4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3)) * (p4 + 1) := by dsimp [s2]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb3, hsb3] at hstep2
  set n3 := 3 * p5 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s3 := 4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)
  set P3 := p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
  have hM3 : n3 * P3 = M := by
    dsimp [n3, P3, M]
    rw [show p5 ^ a5 = p5 * p5 ^ (a5 - 1) from hq5, show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs3_lo : s3 * P3 ≤ σ M := by
    rw [hsM]; dsimp [s3, P3]
    have hmul := Nat.mul_le_mul lo5 lo6
    have := Nat.mul_le_mul_left (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)) hmul; linarith
  have hs3_hi : σ M * ((p5 - 1) * (p6 - 1)) < s3 * P3 * (p5 * p6) := by
    rw [hsM]; dsimp [s3, P3]
    have h56 := Nat.mul_lt_mul_of_lt_of_le hi5 hi6.le (by positivity)
    have := Nat.mul_lt_mul_of_pos_left h56 (by positivity : 0 < 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4))
    linarith
  have ⟨hd3, hr3⟩ := exp_step_bounds (by positivity : 0 < P3) (by
    have : 1 ≤ p5 - 1 := by omega
    have : 1 ≤ p6 - 1 := by omega
    positivity) hM3 hs3_lo hs3_hi hdefM hp7 (by omega) hp7_ge_p62 hab
  have hstep3 := testExpLoop_sound _ (10 ^ 21) p4 (p6 + 2) (3 * p5 * p6 * 7 ^ a2 * p3 ^ a3)
    (4 * (p5 + 1) * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3)) δ ps (p5 * p6)
    ((p5 - 1) * (p6 - 1)) hp4 (by omega) (by positivity) (by positivity)
    25 a4 ha4 ha4_25 (by
      calc 3 * p5 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 = n3 := rfl
        _ ≤ n3 * P3 := Nat.le_mul_of_pos_right n3 (by positivity)
        _ = M := hM3
        _ ≤ 10 ^ 21 / (p6 + 2) := hM_div) hd3 hmod4 hr3 hstep2
  -- Step 4: p5
  have hrb4 : n3 / p5 = 3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have : n3 = (3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5 := by dsimp [n3]; ring
    rw [this, Nat.mul_div_cancel _ hp5.pos]
  have hsb4 : s3 / (p5 + 1) = 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) := by
    have : s3 = (4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)) * (p5 + 1) := by dsimp [s3]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb4, hsb4] at hstep3
  set n4 := 3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set s4 := 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)
  set P4 := p6 ^ (a6 - 1)
  have hM4 : n4 * P4 = M := by
    dsimp [n4, P4, M]; rw [show p6 ^ a6 = p6 * p6 ^ (a6 - 1) from hq6]; ring
  have hs4_lo : s4 * P4 ≤ σ M := by
    rw [hsM]; dsimp [s4, P4]
    calc 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * p6 ^ (a6 - 1)
        = (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * ((p6 + 1) * p6 ^ (a6 - 1)) := by ring
      _ ≤ (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * σ (p6 ^ a6) :=
          Nat.mul_le_mul_left _ lo6
      _ = 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) := by ring
  have hs4_hi : σ M * (p6 - 1) < s4 * P4 * p6 := by
    rw [hsM]; dsimp [s4, P4]
    have hpos : 0 < 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) := by positivity
    calc 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) * (p6 - 1)
        = (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * (σ (p6 ^ a6) * (p6 - 1)) := by ring
      _ < (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * ((p6 + 1) * p6 ^ (a6 - 1) * p6) :=
          Nat.mul_lt_mul_of_pos_left hi6 hpos
      _ = 4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * p6 ^ (a6 - 1) * p6 := by ring
  have ⟨hd4, hr4⟩ := exp_step_bounds (by positivity : 0 < P4) (by
    have : 1 ≤ p6 - 1 := by omega
    positivity) hM4 hs4_lo hs4_hi hdefM hp7 (by omega) hp7_ge_p62 hab
  have hstep4 := testExpLoop_sound _ (10 ^ 21) p5 (p6 + 2) (3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (4 * (p6 + 1) * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4)) δ ps p6
    (p6 - 1) hp5 (by omega) (by positivity) (by positivity)
    25 a5 ha5 ha5_25 (by
      calc 3 * p6 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 = n4 := rfl
        _ ≤ n4 * P4 := Nat.le_mul_of_pos_right n4 (by positivity)
        _ = M := hM4
        _ ≤ 10 ^ 21 / (p6 + 2) := hM_div) hd4 hmod5 hr4 hstep3
  -- Step 5: p6
  have hrb5 : n4 / p6 = 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    have : n4 = (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * p6 := by dsimp [n4]; ring
    rw [this, Nat.mul_div_cancel _ hp6.pos]
  have hsb5 : s4 / (p6 + 1) = 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) := by
    have : s4 = (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) * (p6 + 1) := by dsimp [s4]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hrb5, hsb5] at hstep4
  have hrat5 : σ M * 1 * (p6 + 2) > 2 * M * 1 * (p6 + 1) := by
    have hlt_f : σ (p7 ^ f) * (p7 - 1) < p7 ^ f * p7 := by
      have := sigma_prime_pow_ratio_lt p7 f hp7; rwa [pow_succ] at this
    have hM_rat : 2 * M * (p7 - 1) < σ M * p7 := by
      have h1 : 2 * M * (p7 - 1) * p7 ^ f < σ M * σ (p7 ^ f) * (p7 - 1) := by
        have h := Nat.mul_lt_mul_of_pos_right hab (show 0 < p7 - 1 by have := hp7.two_le; omega)
        calc 2 * M * (p7 - 1) * p7 ^ f = 2 * (M * p7 ^ f) * (p7 - 1) := by ring
          _ < σ M * σ (p7 ^ f) * (p7 - 1) := h
      have h2 : σ M * σ (p7 ^ f) * (p7 - 1) ≤ σ M * p7 * p7 ^ f := by
        have h := Nat.mul_le_mul_left (σ M) hlt_f.le
        calc σ M * σ (p7 ^ f) * (p7 - 1) = σ M * (σ (p7 ^ f) * (p7 - 1)) := by ring
          _ ≤ σ M * (p7 ^ f * p7) := h
          _ = σ M * p7 * p7 ^ f := by ring
      exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
    have hmono : p7 * (p6 + 1) ≤ (p6 + 2) * (p7 - 1) := by
      have hp71 : p7 - 1 + 1 = p7 := by omega
      nlinarith only [hp7_ge_p62, hp71]
    have h1 : 2 * M * (p6 + 1) * p7 < σ M * (p6 + 2) * p7 := by
      calc 2 * M * (p6 + 1) * p7 = 2 * M * (p7 * (p6 + 1)) := by ring
        _ ≤ 2 * M * ((p6 + 2) * (p7 - 1)) := Nat.mul_le_mul_left _ hmono
        _ = (p6 + 2) * (2 * M * (p7 - 1)) := by ring
        _ < (p6 + 2) * (σ M * p7) := Nat.mul_lt_mul_of_pos_left hM_rat (by omega)
        _ = σ M * (p6 + 2) * p7 := by ring
    have := Nat.lt_of_mul_lt_mul_right h1; linarith
  have hstep5 := testExpLoop_sound _ (10 ^ 21) p6 (p6 + 2) (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5)) δ ps 1 1 hp6 (by omega) (by positivity) (by positivity)
    25 a6 ha6 ha6_25 hM_div (by rw [← hsM]; exact hdefM) hmod6 (by rw [← hsM]; exact hrat5) hstep4
  rw [← hsM] at hstep5
  exact checkLeaf1_sound δ p6 M (σ M) p7 f hδ hM_ge hp6_ge19 hp7 hp7_ge_p62 hf hbound hdefM hstep5 heq

private lemma foldl_mul_eq (xs : List ℕ) (init : ℕ) : xs.foldl (· * ·) init = init * xs.prod := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih => simp [ih, mul_assoc]

private lemma foldl_pred_eq (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc q => acc * (q - 1)) init = init * (xs.map (· - 1)).prod := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih => simp [ih, mul_assoc]

private lemma foldl_succ_eq (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc q => acc * (q + 1)) init = init * (xs.map (· + 1)).prod := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih => simp [ih, mul_assoc]

private lemma getLastD_eq_getElem_of_ne_nil : ∀ (xs : List ℕ) (hne : xs ≠ []),
    xs.getLastD 0 = xs[xs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)
  | [], hne => absurd rfl hne
  | [x], _ => by simp
  | x :: y :: rest, _ => by
    have h := getLastD_eq_getElem_of_ne_nil (y :: rest) (by simp)
    simpa [List.getLastD_cons] using h

private lemma getLastD_append_of_ne : ∀ (xs ys : List ℕ), ys ≠ [] →
    (xs ++ ys).getLastD 0 = ys.getLastD 0
  | [], ys, _ => by simp
  | [x], ys, hy => by cases ys with | nil => exact absurd rfl hy | cons y r => simp
  | x :: x2 :: xr, ys, hy => by
    have := getLastD_append_of_ne (x2 :: xr) ys hy
    simpa [List.cons_append] using this

private lemma take_le_sublist : ∀ (n : ℕ) (avail pick : List ℕ),
    avail.Pairwise (· < ·) → pick.Pairwise (· < ·) → (hsub : pick.Sublist avail) → (hplen : pick.length = n) →
    ∀ i (hi : i < n),
      (avail.take n)[i]'(by
        have hsub_le := hsub.length_le
        rw [List.length_take]; exact lt_min hi (by omega)) ≤
      pick[i]'(by omega) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ i hi; omega
  | succ n ih =>
    intro avail pick hsA hsP hsub hlen i hi
    cases avail with
    | nil => cases hsub; simp at hlen
    | cons a rest =>
      cases pick with
      | nil => simp at hlen
      | cons b brest =>
        cases i with
        | zero =>
          simp only [List.take_succ_cons, List.getElem_cons_zero]
          cases hsub with
          | cons _ htl =>
            have hb_mem : b ∈ rest := htl.subset (by simp)
            exact (List.pairwise_cons.mp hsA).1 b hb_mem |>.le
          | cons_cons _ _ => exact le_rfl
        | succ j =>
          simp only [List.take_succ_cons, List.getElem_cons_succ]
          cases hsub with
          | cons _ htl =>
            have hle1 : (rest.take n)[j]'(by
              have ht := htl.length_le; simp only [List.length_cons] at hlen ht
              rw [List.length_take]; exact lt_min (by omega) (by omega)) ≤
              brest[j]'(by simp only [List.length_cons] at hlen; omega) := by
              have htl' : brest.Sublist rest := List.Sublist.trans (List.sublist_cons_self b brest) htl
              have hlen_br : brest.length = n := by simp only [List.length_cons] at hlen; omega
              exact ih rest brest (List.pairwise_cons.mp hsA).2 (List.pairwise_cons.mp hsP).2 htl' hlen_br j (by omega)
            exact hle1
          | cons_cons _ htl =>
            exact ih rest brest (List.pairwise_cons.mp hsA).2 (List.pairwise_cons.mp hsP).2
              htl (by simp at hlen; omega) j (by omega)

private lemma ratio_prod_le : ∀ (xs ys : List ℕ),
    (hlen : xs.length = ys.length) → (∀ x ∈ xs, 2 ≤ x) → (∀ y ∈ ys, 2 ≤ y) →
    (∀ i (hi : i < xs.length), xs[i] ≤ ys[i]'(by omega)) →
    ys.prod * (xs.map (· - 1)).prod ≤ xs.prod * (ys.map (· - 1)).prod := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen _ _ _
    cases ys with | nil => simp | cons _ _ => simp at hlen
  | cons x xr ih =>
    intro ys hlen hxs hys hle
    cases ys with
    | nil => simp at hlen
    | cons y yr =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hxy : x ≤ y := hle 0 (by simp)
      have hx2 : 2 ≤ x := hxs x (by simp)
      have hy2 : 2 ≤ y := hys y (by simp)
      have hhead : y * (x - 1) ≤ x * (y - 1) := by
        have hx1 : x - 1 + 1 = x := by omega
        have hy1 : y - 1 + 1 = y := by omega
        nlinarith
      have htail := ih yr hlen (fun a ha => hxs a (by simp [ha])) (fun a ha => hys a (by simp [ha]))
        (fun i hi => hle (i + 1) (by simp; omega))
      simp only [List.prod_cons, List.map_cons]
      calc (y * yr.prod) * ((x - 1) * (xr.map (· - 1)).prod)
          = (y * (x - 1)) * (yr.prod * (xr.map (· - 1)).prod) := by ring
        _ ≤ (x * (y - 1)) * (xr.prod * (yr.map (· - 1)).prod) := Nat.mul_le_mul hhead htail
        _ = (x * xr.prod) * ((y - 1) * (yr.map (· - 1)).prod) := by ring

private lemma prod_le_of_pw : ∀ (xs ys : List ℕ),
    (hlen : xs.length = ys.length) → (∀ i (hi : i < xs.length), xs[i] ≤ ys[i]'(by omega)) →
    xs.prod ≤ ys.prod := by
  intro xs
  induction xs with
  | nil => intro ys hlen _; cases ys with | nil => simp | cons _ _ => simp at hlen
  | cons x xr ih =>
    intro ys hlen hle
    cases ys with
    | nil => simp at hlen
    | cons y yr =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.prod_cons]
      exact Nat.mul_le_mul (hle 0 (by simp)) (ih yr hlen (fun i hi => hle (i + 1) (by simp; omega)))

private lemma prod_le_pow_of_mem {xs : List ℕ} {B : ℕ} (h : ∀ x ∈ xs, x ≤ B) :
    xs.prod ≤ B ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma goDeltaFilter_sound (δ : ℕ) (flt : List ℕ → Bool) :
    ∀ (avail : List ℕ) (rem : ℕ) (cur : List ℕ) (curn num den : ℕ) (pick : List ℕ),
      avail.Pairwise (· < ·) → (∀ q ∈ avail, 11 ≤ q ∧ q ≤ 127) →
      pick.Pairwise (· < ·) → pick.Sublist avail → pick.length = rem →
      curn * 127 ^ rem < 10 ^ 12 → 0 < num → 0 < den →
      (∀ q ∈ cur, 11 ≤ q ∧ q ≤ 127) →
      goDeltaFilter δ (10 ^ 21) flt rem avail cur curn num den = true →
      let ps := 7 :: (cur.reverse ++ pick)
      flt ps = true →
      let p7b := (cur.reverse ++ pick).getLastD 0 + 2
      (num * pick.prod) * 28 * p7b > (den * (pick.map (· - 1)).prod) * 36 * (p7b - 1) →
      let ts := (tailPairs ps).tail ++ [(1, 1)]
      let bn := ps.foldl (· * ·) 3
      let bs := ps.foldl (fun acc p => acc * (p + 1)) 4
      testExp δ (10 ^ 21) ps ps ts bn bs = true := by
  intro avail
  induction avail with
  | nil =>
    intro rem cur curn num den pick _ _ _ hsub hlen _ _ _ _ hgo ps hflt p7b hrat
    have hp0 : pick = [] := by cases hsub; rfl
    subst hp0
    have hr0 : rem = 0 := by simp at hlen; omega
    subst hr0
    unfold goDeltaFilter at hgo
    simp only [List.prod_nil, mul_one, List.map_nil] at hgo hflt hrat p7b ps ⊢
    rw [if_pos (by simpa [ps] using hflt)] at hgo
    have hhead_eq : cur.headD 0 = cur.reverse.getLastD 0 := by
      cases cur with
      | nil => simp
      | cons a rest => simp [List.reverse_cons, List.getLastD_concat]
    rw [hhead_eq] at hgo
    rw [if_pos (by simpa [p7b] using hrat)] at hgo
    simpa [ps, List.append_nil] using hgo
  | cons p rest ih =>
    intro rem cur curn num den pick hsA hAb hsP hsub hlen hcurn hnum hden hcurb hgo ps hflt p7b hrat
    cases rem with
    | zero =>
      have hp0 : pick = [] := List.eq_nil_of_length_eq_zero hlen
      subst hp0
      unfold goDeltaFilter at hgo
      simp only [List.prod_nil, mul_one, List.map_nil] at hgo hflt hrat p7b ps ⊢
      rw [if_pos (by simpa [ps] using hflt)] at hgo
      have hhead_eq : cur.headD 0 = cur.reverse.getLastD 0 := by
        cases cur with
        | nil => simp
        | cons a r => simp [List.reverse_cons, List.getLastD_concat]
      rw [hhead_eq] at hgo
      rw [if_pos (by simpa [p7b] using hrat)] at hgo
      simpa [ps, List.append_nil] using hgo
    | succ rem =>
      have hp_range : 11 ≤ p ∧ p ≤ 127 := hAb p (by simp)
      have hrest_s : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hsA).2
      have hrest_b : ∀ q ∈ rest, 11 ≤ q ∧ q ≤ 127 := fun q hq => hAb q (by simp [hq])
      have hp_not_mem : ∀ q ∈ pick, 11 ≤ q ∧ q ≤ 127 := fun q hq => hAb q (hsub.subset hq)
      unfold goDeltaFilter at hgo
      set taken := (p :: rest).take (rem + 1)
      have htaken_len : taken.length = rem + 1 := by
        have h := hsub.length_le; dsimp [taken]; rw [List.length_take]; simp only [List.length_cons] at h ⊢; omega
      have htaken_b : ∀ q ∈ taken, 11 ≤ q ∧ q ≤ 127 := fun q hq => hAb q (List.mem_of_mem_take hq)
      have hlast_le127 : taken.getLastD 0 ≤ 127 := by
        have hne : taken ≠ [] := by intro h; simp [h] at htaken_len
        have hlt : rem < taken.length := by omega
        have ht_eq : taken.getLastD 0 = taken[rem]'hlt := by
          rw [getLastD_eq_getElem_of_ne_nil taken hne]; congr 1; omega
        rw [ht_eq]; exact (htaken_b _ (List.getElem_mem hlt)).2
      have hmp_lt : taken.foldl (· * ·) curn < 10 ^ 21 / (taken.getLastD 0 + 2) := by
        rw [foldl_mul_eq]
        have htp : taken.prod ≤ 127 ^ (rem + 1) := by
          rw [← htaken_len]; exact prod_le_pow_of_mem (fun q hq => (htaken_b q hq).2)
        have h1 : curn * taken.prod < 10 ^ 12 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left curn htp) hcurn
        have h2 : curn * taken.prod * (taken.getLastD 0 + 2) ≤ curn * taken.prod * 129 :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (curn * taken.prod + 1) * (taken.getLastD 0 + 2) ≤ 10 ^ 21 := by
          have : (curn * taken.prod + 1) * (taken.getLastD 0 + 2) ≤ 10 ^ 12 * 129 :=
            Nat.mul_le_mul (by omega) (by omega)
          exact le_trans this (by norm_num)
        have hdiv : curn * taken.prod + 1 ≤ 10 ^ 21 / (taken.getLastD 0 + 2) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr h3
        omega
      by_cases hskip : (taken.foldl (· * ·) num * 28 * (taken.getLastD 0 + 2) ≤
          taken.foldl (fun acc q => acc * (q - 1)) den * 36 * (taken.getLastD 0 + 2 - 1) ||
          taken.foldl (· * ·) curn ≥ 10 ^ 21 / (taken.getLastD 0 + 2)) = true
      · exfalso
        rw [if_pos hskip] at hgo
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
        rcases hskip with hle | hge
        · rw [foldl_mul_eq, foldl_pred_eq] at hle
          have hlast_le : taken.getLastD 0 ≤ pick.getLastD 0 := by
            have hne_t : taken ≠ [] := by intro h; simp [h] at htaken_len
            have hne_p : pick ≠ [] := by intro h; simp [h] at hlen
            have hlt_t : rem < taken.length := by omega
            have hlt_p : rem < pick.length := by omega
            have ht_eq : taken.getLastD 0 = taken[rem]'hlt_t := by
              rw [getLastD_eq_getElem_of_ne_nil taken hne_t]; congr 1; omega
            have hp_eq : pick.getLastD 0 = pick[rem]'hlt_p := by
              rw [getLastD_eq_getElem_of_ne_nil pick hne_p]; congr 1; omega
            rw [ht_eq, hp_eq]
            exact take_le_sublist (rem + 1) (p :: rest) pick hsA hsP hsub hlen rem (by omega)
          have hpick_ne : pick ≠ [] := by intro h; simp [h] at hlen
          have hp7b_eq : p7b = pick.getLastD 0 + 2 := by
            dsimp [p7b]; rw [getLastD_append_of_ne _ _ hpick_ne]
          have hrat_sub : pick.prod * (taken.map (· - 1)).prod ≤ taken.prod * (pick.map (· - 1)).prod :=
            ratio_prod_le taken pick (by omega) (fun x hx => by have := htaken_b x hx; omega)
              (fun y hy => by have := hp_not_mem y hy; omega)
              (fun i hi => take_le_sublist (rem + 1) (p :: rest) pick hsA hsP hsub hlen i (by omega))
          have hp7_mono : p7b * (taken.getLastD 0 + 1) ≤ (taken.getLastD 0 + 2) * (p7b - 1) := by
            rw [hp7b_eq]
            have : pick.getLastD 0 + 2 - 1 = pick.getLastD 0 + 1 := by omega
            rw [this]; nlinarith
          have htden_pos : 0 < (taken.map (· - 1)).prod := by
            apply List.prod_pos
            intro x hx
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            have := htaken_b q hq; omega
          have hfac_pos : 0 < den * (taken.map (· - 1)).prod * (taken.getLastD 0 + 1) := by positivity
          have hcomb : (num * pick.prod) * 28 * p7b * (den * (taken.map (· - 1)).prod * (taken.getLastD 0 + 1)) ≤
              (den * (pick.map (· - 1)).prod) * 36 * (p7b - 1) * (den * (taken.map (· - 1)).prod * (taken.getLastD 0 + 1)) := by
            calc (num * pick.prod) * 28 * p7b * (den * (taken.map (· - 1)).prod * (taken.getLastD 0 + 1))
                = (num * den * 28) * (pick.prod * (taken.map (· - 1)).prod) * (p7b * (taken.getLastD 0 + 1)) := by ring
              _ ≤ (num * den * 28) * (taken.prod * (pick.map (· - 1)).prod) * ((taken.getLastD 0 + 2) * (p7b - 1)) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hrat_sub) hp7_mono
              _ = (num * taken.prod * 28 * (taken.getLastD 0 + 2)) * (den * (pick.map (· - 1)).prod * (p7b - 1)) := by ring
              _ ≤ (den * (taken.map (· - 1)).prod * 36 * (taken.getLastD 0 + 1)) * (den * (pick.map (· - 1)).prod * (p7b - 1)) :=
                  Nat.mul_le_mul_right _ (by simpa [Nat.add_sub_cancel] using hle)
              _ = (den * (pick.map (· - 1)).prod) * 36 * (p7b - 1) * (den * (taken.map (· - 1)).prod * (taken.getLastD 0 + 1)) := by ring
          have hcontra := Nat.le_of_mul_le_mul_right hcomb hfac_pos
          omega
        · omega
      · rw [if_neg hskip, Bool.and_eq_true] at hgo
        cases hsub with
        | cons _ htl =>
          exact ih (rem + 1) cur curn num den pick hrest_s hrest_b hsP htl hlen hcurn hnum hden hcurb hgo.2 hflt hrat
        | cons_cons _ htl =>
          rename_i p_tail
          have hpick_eq : cur.reverse ++ (p :: p_tail) = (p :: cur).reverse ++ p_tail := by
            simp [List.reverse_cons, List.append_assoc]
          have hprod_eq : num * (p :: p_tail).prod = (num * p) * p_tail.prod := by simp [mul_assoc]
          have hden_eq : den * ((p :: p_tail).map (· - 1)).prod = (den * (p - 1)) * (p_tail.map (· - 1)).prod := by
            simp [mul_assoc]
          have hcurn' : (curn * p) * 127 ^ rem < 10 ^ 12 := by
            have : (curn * p) * 127 ^ rem ≤ curn * 127 ^ (rem + 1) := by
              rw [pow_succ']
              have : curn * p * 127 ^ rem ≤ curn * 127 * 127 ^ rem :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left curn hp_range.2)
              linarith
            omega
          have hres := ih rem (p :: cur) (curn * p) (num * p) (den * (p - 1)) p_tail hrest_s hrest_b
            (List.pairwise_cons.mp hsP).2 htl (by simp at hlen; omega) hcurn'
            (Nat.mul_pos hnum (by omega)) (Nat.mul_pos hden (by omega))
            (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq'; exact hp_range; exact hcurb q hq')
            hgo.1 (by dsimp only [ps] at hflt ⊢; rwa [← hpick_eq])
            (by dsimp only [p7b] at hrat ⊢; rw [← hpick_eq, ← hprod_eq, ← hden_eq]; exact hrat)
          dsimp only [ps] at hres ⊢
          rwa [hpick_eq]

/- Small-δ bitmask coverage for δ ∈ [2, L - 1], δ ≡ 2 (mod 4) -/

private lemma pseudoperfect_of_sum_eq {n : ℕ} {T : Finset ℕ} (hn : 0 < n) (hab : n.Abundant)
    (hTsub : T ⊆ n.properDivisors) (hTsum : ∑ d ∈ T, d = σ n - 2 * n) : n.Pseudoperfect := by
  have hsumP := sum_properDivisors_eq n hn
  have hgt : 2 * n < σ n := by
    change n < ∑ i ∈ n.properDivisors, i at hab
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit := Finset.sum_sdiff (f := id) hTsub
  simp only [id_eq] at hsplit
  rw [hTsum, hsumP] at hsplit
  omega

private lemma exists_subset_sum_of_testBit (ds : List ℕ) (r : ℕ) (hnd : ds.Nodup)
    (hbit : (reachMask ds).testBit r = true) :
    ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = r := by
  obtain ⟨T, hTsub, hTle, h1⟩ := reachMask_fold_sound_nodup ds 1 r hnd hbit
  have hzero : r - ∑ d ∈ T, d = 0 := by
    by_contra hne
    rw [Nat.testBit_eq_decide_div_mod_eq] at h1
    have hdiv : 1 / 2 ^ (r - ∑ d ∈ T, d) = 0 := by
      apply Nat.div_eq_of_lt
      have : 1 ≤ r - ∑ d ∈ T, d := Nat.pos_of_ne_zero hne
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (r - ∑ d ∈ T, d) := Nat.pow_le_pow_right (by decide) this
    simp [hdiv] at h1
  exact ⟨T, hTsub, by omega⟩

set_option maxRecDepth 4096 in
private lemma small_delta_cert (n m5 L : ℕ) (ds miss : List ℕ) (r : ℕ)
    (hm5_dvd : m5 ∣ n) (hm5_lt : m5 < n) (hnd : ds.Nodup)
    (hds : ∀ d ∈ ds, d ∣ m5 ∧ d < m5)
    (hcert : (List.range L).all (fun x => decide (x < 2) || x % 4 != 2 || x ∈ miss || (reachMask ds).testBit x) = true)
    (hr_lo : 2 ≤ r) (hr_hi : r < L) (hr_mod : r % 4 = 2) (hr_not : r ∉ miss) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = r := by
  have hall := List.all_eq_true.mp hcert r (List.mem_range.mpr hr_hi)
  have hbit : (reachMask ds).testBit r = true := by
    simp [show ¬ (r < 2) by omega, hr_mod, hr_not] at hall
    exact hall
  obtain ⟨T, hTsub, hTsum⟩ := exists_subset_sum_of_testBit ds r hnd hbit
  refine ⟨T, ?_, hTsum⟩
  intro x hx
  have ⟨hdvd, hlt⟩ := hds x (List.mem_toFinset.mp (hTsub hx))
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hdvd hm5_dvd, lt_trans hlt hm5_lt⟩

set_option maxRecDepth 4096 in
private lemma small_delta_all (n p3 p4 p5 L r : ℕ)
    (hm5_dvd : 3 * 7 * p3 * p4 * p5 ∣ n) (hm5_lt : 3 * 7 * p3 * p4 * p5 < n)
    (htriple :
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 17 ∧ L = 31) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 19 ∧ L = 31) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 23 ∧ L = 31) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 29 ∧ L = 31) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 31 ∧ L = 31) ∨
      (p3 = 11 ∧ p4 = 17 ∧ p5 = 19 ∧ L = 68) ∨
      (p3 = 11 ∧ p4 = 17 ∧ p5 = 23 ∧ L = 68) ∨
      (p3 = 11 ∧ p4 = 19 ∧ p5 = 23 ∧ L = 50) ∨
      (p3 = 13 ∧ p4 = 17 ∧ p5 = 19 ∧ L = 37) ∨
      (p3 = 13 ∧ p4 = 17 ∧ p5 = 23 ∧ L = 37))
    (hr_lo : 2 ≤ r) (hr_hi : r < L) (hr_mod : r % 4 = 2) :
    (∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = r) ∨
    r = 2 ∨ r = 6 ∨
    (p3 = 11 ∧ p4 = 13 ∧ (p5 = 17 ∨ p5 = 29 ∨ p5 = 31) ∧ r = 26) ∨
    (p3 = 11 ∧ p4 = 13 ∧ p5 = 31 ∧ r = 30) := by
  rcases htriple with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · by_cases hm : r ∈ [2, 6, 26]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 31 [1,3,7,11,13,17,21] [2,6,26] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 31 [1,3,7,11,13,19,21] [2,6] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 31 [1,3,7,11,13,21,23] [2,6] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6, 26]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 31 [1,3,7,11,13,21,29] [2,6,26] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6, 26, 30]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 31 [1,3,7,11,13,21] [2,6,26,30] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 68 [1,3,7,11,17,19,21,33,51,57] [2,6] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 68 [1,3,7,11,17,21,23,33,51] [2,6] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 50 [1,3,7,11,19,21,23,33] [2,6] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 37 [1,3,7,13,17,19,21] [2,6] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm
  · by_cases hm : r ∈ [2, 6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> simp
    · left; exact small_delta_cert n _ 37 [1,3,7,13,17,21,23] [2,6] r hm5_dvd hm5_lt (by decide) (by decide) (by decide) hr_lo hr_hi hr_mod hm

/- Prime extraction and support classification -/

private lemma next_odd_prime_ge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hp3 : 3 ≤ p) :
    p + 2 ≤ q := by
  have h1 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  omega

private lemma prime_ge_next {q b : ℕ} (hq : q.Prime) (hlo : b ≤ q) :
    (q = b ∧ b.Prime) ∨ b < q := by
  rcases eq_or_lt_of_le hlo with rfl | hgt
  · exact Or.inl ⟨rfl, hq⟩
  · exact Or.inr hgt

private lemma prime_skip_comp {q k : ℕ} (hq : q.Prime) (hlo : k ≤ q) (hcomp : ¬ k.Prime) :
    k + 1 ≤ q := by
  rcases eq_or_lt_of_le hlo with rfl | hgt
  · exact absurd hq hcomp
  · omega

private lemma prime_ratio_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : a - 1 + 1 = a := by omega
  have h2 : b - 1 + 1 = b := by omega
  nlinarith

private lemma extract_seven_primes {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 7) (hv3 : n.factorization 3 = 1)
    (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) :
    ∃ p3 p4 p5 p6 p7 a2 a3 a4 a5 a6 f,
      p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧ p7.Prime ∧
      11 ≤ p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 < p7 ∧
      1 ≤ a2 ∧ 1 ≤ a3 ∧ 1 ≤ a4 ∧ 1 ≤ a5 ∧ 1 ≤ a6 ∧ 1 ≤ f ∧
      n = 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ f := by
  let L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by simp [L, hcard]
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hpw_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hmem : ∀ p, p ∈ L ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort _
  have hstr : ∀ i j (hi : i < 7) (hj : j < 7), i < j → L[i]'(by omega) < L[j]'(by omega) := by
    intro i j hi hj hij
    have hle : L[i]'(by omega) ≤ L[j]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw_le) i j (by omega) (by omega) hij
    have hne : L[i]'(by omega) ≠ L[j]'(by omega) := fun heq => by
      have h := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq
      have hval : i = j := congrArg Fin.val h
      omega
    omega
  have hpr : ∀ i (hi : i < 7), (L[i]'(by omega)).Prime := fun i hi =>
    Nat.prime_of_mem_primeFactors ((hmem _).mp (List.getElem_mem (by omega)))
  have hdvd : ∀ i (hi : i < 7), L[i]'(by omega) ∣ n := fun i hi =>
    Nat.dvd_of_mem_primeFactors ((hmem _).mp (List.getElem_mem (by omega)))
  have hge3 : ∀ i (hi : i < 7), 3 ≤ L[i]'(by omega) := by
    intro i hi
    have hp := hpr i hi
    have hne2 : L[i]'(by omega) ≠ 2 := by
      intro h2
      have h2d : 2 ∣ n := h2 ▸ hdvd i hi
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := h2d
      omega
    have := hp.two_le; omega
  have h3_in : 3 ∈ L := (hmem 3).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h3, hn.ne'⟩)
  have h7_in : 7 ∈ L := (hmem 7).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h7, hn.ne'⟩)
  have hL0 : L[0]'(by omega) = 3 := by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h3_in
    by_contra hne
    have hgt : 3 < L[0]'(by omega) := lt_of_le_of_ne (hge3 0 (by omega)) (Ne.symm hne)
    have : 0 < i := by
      by_contra h0; have : i = 0 := by omega
      subst this; rw [heq] at hgt; omega
    have hlt := hstr 0 i (by omega) (by omega) this
    omega
  have hL1 : L[1]'(by omega) = 7 := by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h7_in
    have hi_ne0 : i ≠ 0 := by intro h0; subst h0; omega
    have hge_l1 : L[1]'(by omega) ≤ 7 := by
      by_cases h1 : i = 1
      · subst h1; rw [heq]
      · have hlt := hstr 1 i (by omega) (by omega) (by omega)
        omega
    have hgt3 : 3 < L[1]'(by omega) := hL0 ▸ hstr 0 1 (by omega) (by omega) (by omega)
    have hne5 : L[1]'(by omega) ≠ 5 := fun h5eq => h5 (h5eq ▸ hdvd 1 (by omega))
    have hp1 := hpr 1 (by omega)
    interval_cases h : L[1]'(by omega)
    · norm_num at hp1
    · exact absurd rfl hne5
    · norm_num at hp1
    · rfl
  set p3 := L[2]'(by omega)
  set p4 := L[3]'(by omega)
  set p5 := L[4]'(by omega)
  set p6 := L[5]'(by omega)
  set p7 := L[6]'(by omega)
  have hp3 := hpr 2 (by omega); have hp4 := hpr 3 (by omega); have hp5 := hpr 4 (by omega)
  have hp6 := hpr 5 (by omega); have hp7 := hpr 6 (by omega)
  have hlt3 := hL1 ▸ hstr 1 2 (by omega) (by omega) (by omega)
  have hlt4 := hstr 2 3 (by omega) (by omega) (by omega)
  have hlt5 := hstr 3 4 (by omega) (by omega) (by omega)
  have hlt6 := hstr 4 5 (by omega) (by omega) (by omega)
  have hlt7 := hstr 5 6 (by omega) (by omega) (by omega)
  have hp3_11 : 11 ≤ p3 := by
    have hne8 : L[2]'(by omega) ≠ 8 := by intro h; rw [h] at hp3; norm_num at hp3
    have hne9 : L[2]'(by omega) ≠ 9 := by intro h; rw [h] at hp3; norm_num at hp3
    have hne10 : L[2]'(by omega) ≠ 10 := by intro h; rw [h] at hp3; norm_num at hp3
    dsimp [p3]; omega
  have hfac_pos : ∀ i (hi : i < 7), 1 ≤ n.factorization (L[i]'(by omega)) := by
    intro i hi
    exact Nat.Prime.factorization_pos_of_dvd (hpr i hi) hn.ne' (hdvd i hi)
  have hLeq : L = [3, 7, p3, p4, p5, p6, p7] := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi7 : i < 7 := by omega
    interval_cases i <;> simp [hL0, hL1, p3, p4, p5, p6, p7]
  have hn_eq : n = 3 * 7 ^ n.factorization 7 * p3 ^ n.factorization p3 *
      p4 ^ n.factorization p4 * p5 ^ n.factorization p5 * p6 ^ n.factorization p6 *
      p7 ^ n.factorization p7 := by
    have hprod := Nat.factorization_prod_pow_eq_self hn.ne'
    have hset : n.primeFactors = L.toFinset := by ext p; simp [hmem]
    have hfp : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        (L.map (fun p => p ^ n.factorization p)).prod := by
      rw [hset]
      simpa using (List.prod_toFinset (fun p => p ^ n.factorization p) hnd)
    have hfp' : n.factorization.prod (fun p k => p ^ k) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      simp [Finsupp.prod, Nat.support_factorization]
    rw [hfp', hfp, hLeq] at hprod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hv3, pow_one] at hprod
    linarith
  exact ⟨p3, p4, p5, p6, p7, n.factorization 7, n.factorization p3, n.factorization p4,
    n.factorization p5, n.factorization p6, n.factorization p7,
    hp3, hp4, hp5, hp6, hp7, hp3_11, hlt4, hlt5, hlt6, hlt7,
    hL1 ▸ hfac_pos 1 (by omega), hfac_pos 2 (by omega), hfac_pos 3 (by omega),
    hfac_pos 4 (by omega), hfac_pos 5 (by omega), hfac_pos 6 (by omega), hn_eq⟩

private lemma classify_p3_p4_p5_p6 {p3 p4 p5 p6 p7 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hord : 11 ≤ p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 < p7)
    (hrat : 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) <
            7 * p3 * p4 * p5 * p6 * p7) :
    ((p3 = 11 ∧ p4 = 13 ∧ p5 = 17 ∧ p6 ≤ 127) ∨
     (p3 = 11 ∧ p4 = 13 ∧ p5 = 19 ∧ p6 ≤ 83) ∨
     (p3 = 11 ∧ p4 = 13 ∧ p5 = 23 ∧ p6 ≤ 61) ∨
     (p3 = 11 ∧ p4 = 13 ∧ p5 = 29 ∧ p6 ≤ 43) ∨
     (p3 = 11 ∧ p4 = 13 ∧ p5 = 31 ∧ p6 ≤ 43) ∨
     (p3 = 11 ∧ p4 = 17 ∧ p5 = 19 ∧ p6 ≤ 43) ∨
     (p3 = 11 ∧ p4 = 17 ∧ p5 = 23 ∧ p6 ≤ 37) ∨
     (p3 = 11 ∧ p4 = 19 ∧ p5 = 23 ∧ p6 ≤ 31) ∨
     (p3 = 13 ∧ p4 = 17 ∧ p5 = 19 ∧ p6 ≤ 31) ∨
     (p3 = 13 ∧ p4 = 17 ∧ p5 = 23 ∧ p6 ≤ 29)) := by
  have kill : ∀ b3 b4 b5 b6 b7 : ℕ, 2 ≤ b3 → 2 ≤ b4 → 2 ≤ b5 → 2 ≤ b6 → 2 ≤ b7 →
      b3 ≤ p3 → b4 ≤ p4 → b5 ≤ p5 → b6 ≤ p6 → b7 ≤ p7 →
      7 * b3 * b4 * b5 * b6 * b7 ≤ 9 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1) →
      False := by
    intro b3 b4 b5 b6 b7 hb3 hb4 hb5 hb6 hb7 h3 h4 h5 h6 h7 hineq
    have m3 := prime_ratio_le hb3 h3
    have m4 := prime_ratio_le hb4 h4
    have m5 := prime_ratio_le hb5 h5
    have m6 := prime_ratio_le hb6 h6
    have m7 := prime_ratio_le hb7 h7
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m3 m4) m5) m6) m7
    have hpos : 0 < (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1) := by
      have : 1 ≤ b3 - 1 := by omega
      have : 1 ≤ b4 - 1 := by omega
      have : 1 ≤ b5 - 1 := by omega
      have : 1 ≤ b6 - 1 := by omega
      have : 1 ≤ b7 - 1 := by omega
      positivity
    have h1 : 9 * ((p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) *
        (b3 * b4 * b5 * b6 * b7) <
        7 * (p3 * p4 * p5 * p6 * p7) * (b3 * b4 * b5 * b6 * b7) := by
      have := Nat.mul_lt_mul_of_pos_right hrat (by positivity : 0 < b3 * b4 * b5 * b6 * b7)
      linarith
    have h2 : 7 * (p3 * p4 * p5 * p6 * p7) * (b3 * b4 * b5 * b6 * b7) ≤
        9 * (b3 * b4 * b5 * b6 * b7) * ((p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := by
      have hl : 7 * (b3 * b4 * b5 * b6 * b7) * (p3 * p4 * p5 * p6 * p7) ≤
          9 * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1)) * (p3 * p4 * p5 * p6 * p7) :=
        Nat.mul_le_mul_right _ (by linarith)
      have hr : 9 * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1)) * (p3 * p4 * p5 * p6 * p7) ≤
          9 * (b3 * b4 * b5 * b6 * b7) * ((p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := by
        have h9 := Nat.mul_le_mul_left 9 hm
        have hl' : 9 * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1)) * (p3 * p4 * p5 * p6 * p7) =
            9 * (p3 * (b3 - 1) * (p4 * (b4 - 1)) * (p5 * (b5 - 1)) * (p6 * (b6 - 1)) * (p7 * (b7 - 1))) := by ring
        have hr' : 9 * (b3 * (p3 - 1) * (b4 * (p4 - 1)) * (b5 * (p5 - 1)) * (b6 * (p6 - 1)) * (b7 * (p7 - 1))) =
            9 * (b3 * b4 * b5 * b6 * b7) * ((p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := by ring
        linarith only [h9, hl', hr']
      linarith only [hl, hr]
    linarith only [h1, h2]
  obtain ⟨h3lo, hlt4, hlt5, hlt6, hlt7⟩ := hord
  have hge_next : ∀ q r k : ℕ, q.Prime → r.Prime → q < r → q + 2 ≤ k →
      (∀ t ∈ Finset.Ioo q k, ¬ t.Prime) → k ≤ r := by
    intro q r k hq hr hqr _ hno
    by_contra hlt
    exact hno r (Finset.mem_Ioo.mpr ⟨hqr, by omega⟩) hr
  have hp3_le13 : p3 ≤ 13 := by
    by_contra hgt
    have h3 : 17 ≤ p3 := hge_next 13 p3 17 (by decide) hp3 (by omega) (by omega) (by decide)
    have h4 : 19 ≤ p4 := hge_next 17 p4 19 (by decide) hp4 (by omega) (by omega) (by decide)
    have h5 : 23 ≤ p5 := hge_next 19 p5 23 (by decide) hp5 (by omega) (by omega) (by decide)
    have h6 : 29 ≤ p6 := hge_next 23 p6 29 (by decide) hp6 (by omega) (by omega) (by decide)
    have h7 : 31 ≤ p7 := hge_next 29 p7 31 (by decide) hp7 (by omega) (by omega) (by decide)
    exact kill 17 19 23 29 31 (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4 h5 h6 h7 (by norm_num)
  interval_cases p3
  · -- p3 = 11
    have hp4_le19 : p4 ≤ 19 := by
      by_contra hgt
      have h4 : 23 ≤ p4 := hge_next 19 p4 23 (by decide) hp4 (by omega) (by omega) (by decide)
      have h5 : 29 ≤ p5 := hge_next 23 p5 29 (by decide) hp5 (by omega) (by omega) (by decide)
      have h6 : 31 ≤ p6 := hge_next 29 p6 31 (by decide) hp6 (by omega) (by omega) (by decide)
      have h7 : 37 ≤ p7 := hge_next 31 p7 37 (by decide) hp7 (by omega) (by omega) (by decide)
      exact kill 11 23 29 31 37 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl h4 h5 h6 h7 (by norm_num)
    interval_cases p4
    · norm_num at hp4
    · -- p3=11, p4=13
      have hp5_le31 : p5 ≤ 31 := by
        by_contra hgt
        have h5 : 37 ≤ p5 := hge_next 31 p5 37 (by decide) hp5 (by omega) (by omega) (by decide)
        have h6 : 41 ≤ p6 := hge_next 37 p6 41 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 43 ≤ p7 := hge_next 41 p7 43 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 13 37 41 43 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl h5 h6 h7 (by norm_num)
      have hp5_ge17 : 17 ≤ p5 := hge_next 13 p5 17 (by decide) hp5 (by omega) (by omega) (by decide)
      interval_cases p5
      · -- (11,13,17)
        left; refine ⟨rfl, rfl, rfl, ?_⟩
        by_contra hgt
        have h6 : 131 ≤ p6 := hge_next 127 p6 131 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 137 ≤ p7 := hge_next 131 p7 137 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 13 17 131 137 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
      · norm_num at hp5
      · -- (11,13,19)
        right; left; refine ⟨rfl, rfl, rfl, ?_⟩
        by_contra hgt
        have h6 : 89 ≤ p6 := hge_next 83 p6 89 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 97 ≤ p7 := hge_next 89 p7 97 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 13 19 89 97 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
      · norm_num at hp5
      · norm_num at hp5
      · norm_num at hp5
      · -- (11,13,23)
        right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
        by_contra hgt
        have h6 : 67 ≤ p6 := hge_next 61 p6 67 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 71 ≤ p7 := hge_next 67 p7 71 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 13 23 67 71 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
      · norm_num at hp5
      · norm_num at hp5
      · norm_num at hp5
      · norm_num at hp5
      · norm_num at hp5
      · -- (11,13,29)
        right; right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
        by_contra hgt
        have h6 : 47 ≤ p6 := hge_next 43 p6 47 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 53 ≤ p7 := hge_next 47 p7 53 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 13 29 47 53 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
      · norm_num at hp5
      · -- (11,13,31)
        right; right; right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
        by_contra hgt
        have h6 : 47 ≤ p6 := hge_next 43 p6 47 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 53 ≤ p7 := hge_next 47 p7 53 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 13 31 47 53 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
    · norm_num at hp4
    · norm_num at hp4
    · norm_num at hp4
    · -- p3=11, p4=17
      have hp5_le23 : p5 ≤ 23 := by
        by_contra hgt
        have h5 : 29 ≤ p5 := hge_next 23 p5 29 (by decide) hp5 (by omega) (by omega) (by decide)
        have h6 : 31 ≤ p6 := hge_next 29 p6 31 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 37 ≤ p7 := hge_next 31 p7 37 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 17 29 31 37 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl h5 h6 h7 (by norm_num)
      have hp5_ge19 : 19 ≤ p5 := hge_next 17 p5 19 (by decide) hp5 (by omega) (by omega) (by decide)
      interval_cases p5
      · right; right; right; right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
        by_contra hgt
        have h6 : 47 ≤ p6 := hge_next 43 p6 47 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 53 ≤ p7 := hge_next 47 p7 53 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 17 19 47 53 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
      · norm_num at hp5
      · norm_num at hp5
      · norm_num at hp5
      · right; right; right; right; right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
        by_contra hgt
        have h6 : 41 ≤ p6 := hge_next 37 p6 41 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 43 ≤ p7 := hge_next 41 p7 43 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 17 23 41 43 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
    · norm_num at hp4
    · -- p3=11, p4=19
      have hp5_le23 : p5 ≤ 23 := by
        by_contra hgt
        have h5 : 29 ≤ p5 := hge_next 23 p5 29 (by decide) hp5 (by omega) (by omega) (by decide)
        have h6 : 31 ≤ p6 := hge_next 29 p6 31 (by decide) hp6 (by omega) (by omega) (by decide)
        have h7 : 37 ≤ p7 := hge_next 31 p7 37 (by decide) hp7 (by omega) (by omega) (by decide)
        exact kill 11 19 29 31 37 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl h5 h6 h7 (by norm_num)
      have hp5_ge23 : 23 ≤ p5 := hge_next 19 p5 23 (by decide) hp5 (by omega) (by omega) (by decide)
      have hp5_eq : p5 = 23 := by omega
      subst hp5_eq
      right; right; right; right; right; right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
      by_contra hgt
      have h6 : 37 ≤ p6 := hge_next 31 p6 37 (by decide) hp6 (by omega) (by omega) (by decide)
      have h7 : 41 ≤ p7 := hge_next 37 p7 41 (by decide) hp7 (by omega) (by omega) (by decide)
      exact kill 11 19 23 37 41 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
  · norm_num at hp3
  · -- p3 = 13
    have hp4_ge17 : 17 ≤ p4 := hge_next 13 p4 17 (by decide) hp4 (by omega) (by omega) (by decide)
    have hp4_le17 : p4 ≤ 17 := by
      by_contra hgt
      have h4 : 19 ≤ p4 := hge_next 17 p4 19 (by decide) hp4 (by omega) (by omega) (by decide)
      have h5 : 23 ≤ p5 := hge_next 19 p5 23 (by decide) hp5 (by omega) (by omega) (by decide)
      have h6 : 29 ≤ p6 := hge_next 23 p6 29 (by decide) hp6 (by omega) (by omega) (by decide)
      have h7 : 31 ≤ p7 := hge_next 29 p7 31 (by decide) hp7 (by omega) (by omega) (by decide)
      exact kill 13 19 23 29 31 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl h4 h5 h6 h7 (by norm_num)
    have hp4_eq : p4 = 17 := by omega
    subst hp4_eq
    have hp5_ge19 : 19 ≤ p5 := hge_next 17 p5 19 (by decide) hp5 (by omega) (by omega) (by decide)
    have hp5_le23 : p5 ≤ 23 := by
      by_contra hgt
      have h5 : 29 ≤ p5 := hge_next 23 p5 29 (by decide) hp5 (by omega) (by omega) (by decide)
      have h6 : 31 ≤ p6 := hge_next 29 p6 31 (by decide) hp6 (by omega) (by omega) (by decide)
      have h7 : 37 ≤ p7 := hge_next 31 p7 37 (by decide) hp7 (by omega) (by omega) (by decide)
      exact kill 13 17 29 31 37 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl h5 h6 h7 (by norm_num)
    interval_cases p5
    · right; right; right; right; right; right; right; right; left; refine ⟨rfl, rfl, rfl, ?_⟩
      by_contra hgt
      have h6 : 37 ≤ p6 := hge_next 31 p6 37 (by decide) hp6 (by omega) (by omega) (by decide)
      have h7 : 41 ≤ p7 := hge_next 37 p7 41 (by decide) hp7 (by omega) (by omega) (by decide)
      exact kill 13 17 19 37 41 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)
    · norm_num at hp5
    · norm_num at hp5
    · norm_num at hp5
    · right; right; right; right; right; right; right; right; right; refine ⟨rfl, rfl, rfl, ?_⟩
      by_contra hgt
      have h6 : 31 ≤ p6 := hge_next 29 p6 31 (by decide) hp6 (by omega) (by omega) (by decide)
      have h7 : 37 ≤ p7 := hge_next 31 p7 37 (by decide) hp7 (by omega) (by omega) (by decide)
      exact kill 13 17 23 31 37 (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl h6 h7 (by norm_num)

private lemma sigma_M_ge_1875 {p3 p4 p5 p6 a2 a3 a4 a5 a6 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hord : 7 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6)
    (hcls :
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 17 ∧ p6 ≤ 127) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 19 ∧ p6 ≤ 83) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 23 ∧ p6 ≤ 61) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 29 ∧ p6 ≤ 43) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 31 ∧ p6 ≤ 43) ∨
      (p3 = 11 ∧ p4 = 17 ∧ p5 = 19 ∧ p6 ≤ 43) ∨
      (p3 = 11 ∧ p4 = 17 ∧ p5 = 23 ∧ p6 ≤ 37) ∨
      (p3 = 11 ∧ p4 = 19 ∧ p5 = 23 ∧ p6 ≤ 31) ∨
      (p3 = 13 ∧ p4 = 17 ∧ p5 = 19 ∧ p6 ≤ 31) ∨
      (p3 = 13 ∧ p4 = 17 ∧ p5 = 23 ∧ p6 ≤ 29)) :
    1875 * (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) ≤
    1000 * σ (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by
  have hsM := sigma_3_7_four p3 p4 p5 p6 a2 a3 a4 a5 a6 hp3 hp4 hp5 hp6 hord
  rw [hsM]
  have g2 := sigma_prime_pow_mul_ge 7 a2 (by decide) ha2
  have g3 := sigma_prime_pow_mul_ge p3 a3 hp3 ha3
  have g4 := sigma_prime_pow_mul_ge p4 a4 hp4 ha4
  have g5 := sigma_prime_pow_mul_ge p5 a5 hp5 ha5
  have g6 := sigma_prime_pow_mul_ge p6 a6 hp6 ha6
  have hprod : 4 * (8 * 7 ^ a2) * ((p3 + 1) * p3 ^ a3) * ((p4 + 1) * p4 ^ a4) *
      ((p5 + 1) * p5 ^ a5) * ((p6 + 1) * p6 ^ a6) ≤
      (4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6)) *
      (7 * p3 * p4 * p5 * p6) := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g2 g3) g4) g5) g6
    have := Nat.mul_le_mul_left 4 hm
    linarith
  have hconst : 1875 * (3 * (7 * p3 * p4 * p5 * p6)) ≤
      1000 * (4 * 8 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by
    rcases hcls with ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ |
      ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ |
      ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ <;> omega
  have hmul := Nat.mul_le_mul_right (7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) hconst
  have hl : 1875 * (3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) * (7 * p3 * p4 * p5 * p6) =
      1875 * (3 * (7 * p3 * p4 * p5 * p6)) * (7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by ring
  have hr : 1000 * (4 * 8 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) *
      (7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) =
      1000 * (4 * (8 * 7 ^ a2) * ((p3 + 1) * p3 ^ a3) * ((p4 + 1) * p4 ^ a4) *
      ((p5 + 1) * p5 ^ a5) * ((p6 + 1) * p6 ^ a6)) := by ring
  have h3' := Nat.mul_le_mul_left 1000 hprod
  exact Nat.le_of_mul_le_mul_right (by linarith) (by have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; positivity : 0 < 7 * p3 * p4 * p5 * p6)

private lemma sigma_base_419 {p3 p4 L a b c : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcases : (p3 = 11 ∧ p4 = 13 ∧ L = 31) ∨ (p3 = 11 ∧ p4 = 17 ∧ L = 68) ∨
              (p3 = 11 ∧ p4 = 19 ∧ L = 50) ∨ (p3 = 13 ∧ p4 = 17 ∧ L = 37)) :
    let m := 3 * 7 ^ a * p3 ^ b * p4 ^ c
    419 * σ m ≤ 1000 * (σ m - m - L) := by
  intro m
  have hcop3 : Nat.Coprime 3 (7 ^ a * p3 ^ b * p4 ^ c) := by
    refine Nat.Coprime.mul_right ?_ (by simpa using coprime_pow_ne (e1 := 1) (e2 := c) (by decide) hp4 (by rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide))
    exact Nat.Coprime.mul_right (by simpa using coprime_pow_ne (e1 := 1) (e2 := a) (by decide) (by decide) (by decide))
      (by simpa using coprime_pow_ne (e1 := 1) (e2 := b) (by decide) hp3 (by rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide))
  have hcop7 : Nat.Coprime (7 ^ a) (p3 ^ b * p4 ^ c) :=
    Nat.Coprime.mul_right
      (coprime_pow_ne (by decide) hp3 (by rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide))
      (coprime_pow_ne (by decide) hp4 (by rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide))
  have hcop34 : Nat.Coprime (p3 ^ b) (p4 ^ c) :=
    coprime_pow_ne hp3 hp4 (by rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide)
  have hsm : σ m = 4 * σ (7 ^ a) * σ (p3 ^ b) * σ (p4 ^ c) := by
    have : m = 3 * (7 ^ a * (p3 ^ b * p4 ^ c)) := by dsimp [m]; ring
    have hcop3' : Nat.Coprime 3 (7 ^ a * (p3 ^ b * p4 ^ c)) := by rwa [← mul_assoc]
    rw [this, sigma_mul_coprime hcop3', sigma_mul_coprime hcop7, sigma_mul_coprime hcop34]
    have h3s : σ 3 = 4 := by rw [← pow_one 3, sigma_prime_pow 3 1 (by decide)]; norm_num
    rw [h3s]; ring
  have g2 := sigma_prime_pow_mul_ge 7 a (by decide) ha
  have g3 := sigma_prime_pow_mul_ge p3 b hp3 hb
  have g4 := sigma_prime_pow_mul_ge p4 c hp4 hc
  have hprod : 4 * (8 * 7 ^ a) * ((p3 + 1) * p3 ^ b) * ((p4 + 1) * p4 ^ c) ≤
      (4 * σ (7 ^ a) * σ (p3 ^ b) * σ (p4 ^ c)) * (7 * p3 * p4) := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul g2 g3) g4
    have := Nat.mul_le_mul_left 4 hm
    linarith
  have hm_ge : 3 * 7 * p3 * p4 ≤ m := by
    dsimp [m]
    have e2 : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
    have e3 : p3 ≤ p3 ^ b := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
    have e4 : p4 ≤ p4 ^ c := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 e2) e3) e4
  have hσ_ge_base : 4 * 8 * (p3 + 1) * (p4 + 1) ≤ σ m := by
    rw [hsm]
    have s7 : 8 ≤ σ (7 ^ a) := by
      have h := sigma_prime_pow_mul_ge 7 a (by decide) ha
      have : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
      nlinarith [pow_pos (by decide : 0 < 7) a]
    have sp3 : p3 + 1 ≤ σ (p3 ^ b) := by
      have h := sigma_prime_pow_mul_ge p3 b hp3 hb
      have : p3 ≤ p3 ^ b := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
      have := hp3.pos; nlinarith [pow_pos hp3.pos b]
    have sp4 : p4 + 1 ≤ σ (p4 ^ c) := by
      have h := sigma_prime_pow_mul_ge p4 c hp4 hc
      have : p4 ≤ p4 ^ c := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
      have := hp4.pos; nlinarith [pow_pos hp4.pos c]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 s7) sp3) sp4
  have hgoal : 1000 * m + 1000 * L ≤ 581 * σ m := by
    have hstep : ∀ c1 c2 : ℕ, c1 + c2 = 581 →
        1000 * (3 * (7 * p3 * p4)) ≤ c1 * (4 * 8 * (p3 + 1) * (p4 + 1)) →
        1000 * L ≤ c2 * (4 * 8 * (p3 + 1) * (p4 + 1)) →
        1000 * m + 1000 * L ≤ 581 * σ m := by
      intro c1 c2 hsum hr1 hr2
      have h1 : 1000 * m * (7 * p3 * p4) ≤ c1 * σ m * (7 * p3 * p4) := by
        have hmul := Nat.mul_le_mul_right (7 ^ a * p3 ^ b * p4 ^ c) hr1
        have h3' := Nat.mul_le_mul_left c1 hprod
        rw [hsm]
        have hl : 1000 * m * (7 * p3 * p4) =
            1000 * (3 * (7 * p3 * p4)) * (7 ^ a * p3 ^ b * p4 ^ c) := by dsimp [m]; ring
        have hr : c1 * (4 * 8 * (p3 + 1) * (p4 + 1)) * (7 ^ a * p3 ^ b * p4 ^ c) =
            c1 * (4 * (8 * 7 ^ a) * ((p3 + 1) * p3 ^ b) * ((p4 + 1) * p4 ^ c)) := by ring
        linarith
      have h1000 : 1000 * m ≤ c1 * σ m :=
        Nat.le_of_mul_le_mul_right h1 (by have := hp3.pos; have := hp4.pos; positivity)
      have h1000L : 1000 * L ≤ c2 * σ m := le_trans hr2 (Nat.mul_le_mul_left c2 hσ_ge_base)
      have htot : (c1 + c2) * σ m = 581 * σ m := by rw [hsum]
      linarith
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hstep 575 6 (by norm_num) (by norm_num) (by norm_num)
    · exact hstep 569 12 (by norm_num) (by norm_num) (by norm_num)
    · exact hstep 572 9 (by norm_num) (by norm_num) (by norm_num)
    · exact hstep 576 5 (by norm_num) (by norm_num) (by norm_num)
  omega

private lemma U6_ratio_419_ok {p3 p4 L a b c : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcases : (p3 = 11 ∧ p4 = 13 ∧ L = 31) ∨ (p3 = 11 ∧ p4 = 17 ∧ L = 68) ∨
              (p3 = 11 ∧ p4 = 19 ∧ L = 50) ∨ (p3 = 13 ∧ p4 = 17 ∧ L = 37)) :
    let m := 3 * 7 ^ a * p3 ^ b * p4 ^ c
    L ≤ σ m - m - L ∧ 419 * σ m ≤ 1000 * (σ m - m - L) := by
  intro m
  have h419 := sigma_base_419 hp3 hp4 ha hb hc hcases
  have hpos : 0 < m := by dsimp [m]; have := hp3.pos; have := hp4.pos; positivity
  have hsm_pos : 3003 ≤ σ m := by
    have : 3003 ≤ m := by
      dsimp [m]
      have e2 : 7 ≤ 7 ^ a := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
      have e3 : p3 ≤ p3 ^ b := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
      have e4 : p4 ≤ p4 ^ c := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
      have : 3 * 7 * p3 * p4 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 e2) e3) e4
      rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega
    exact le_trans this (self_le_sigma hpos)
  have hL68 : L ≤ 68 := by rcases hcases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  have h419_lo : 419 * 3003 ≤ 1000 * (σ m - m - L) := le_trans (Nat.mul_le_mul_left 419 hsm_pos) h419
  have h1258 : 1258 ≤ σ m - m - L := by omega
  exact ⟨by omega, h419⟩

private lemma sublist_of_pairwise_subset : ∀ (xs ys : List ℕ), ys.Pairwise (· < ·) → xs.Pairwise (· < ·) →
    (∀ x ∈ xs, x ∈ ys) → xs.Sublist ys := by
  intro xs ys hys
  induction ys generalizing xs with
  | nil =>
    intro _ hall
    cases xs with | nil => exact List.Sublist.slnil | cons x _ => exact absurd (hall x (by simp)) (by simp)
  | cons y yr ih =>
    intro hxs hall
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xr =>
      by_cases hxy : x = y
      · subst hxy
        refine List.Sublist.cons₂ x (ih xr (List.pairwise_cons.mp hys).2 (List.pairwise_cons.mp hxs).2 ?_)
        intro z hz
        rcases List.mem_cons.mp (hall z (by simp [hz])) with hzy | hzr
        · subst hzy; exact absurd ((List.pairwise_cons.mp hxs).1 z hz) (lt_irrefl _)
        · exact hzr
      · refine List.Sublist.cons y (ih (x :: xr) (List.pairwise_cons.mp hys).2 hxs ?_)
        intro z hz
        rcases List.mem_cons.mp (hall z hz) with hzy | hzr
        · rcases List.mem_cons.mp hz with hzx | hxr
          · subst hzy; subst hzx; exact absurd rfl hxy
          · exfalso
            have hlt_zx : x < z := (List.pairwise_cons.mp hxs).1 z hxr
            have hx_in := hall x (by simp)
            rcases List.mem_cons.mp hx_in with hxy' | hxr'
            · exact hxy hxy'
            · subst hzy; exact absurd ((List.pairwise_cons.mp hys).1 x hxr') (not_lt.mpr hlt_zx.le)
        · exact hzr

end OMA.Erdos470H1Proof

set_option maxHeartbeats 800000 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1.H1 := by
  intro n hlt hodd hab hprim h3 hcard hv3 h5 h7
  open OMA.Erdos470H1Proof in
  have hn_pos : 0 < n := by
    by_contra h0; push_neg at h0
    have : n = 0 := by omega
    subst this; norm_num at h3
    change 0 < ∑ i ∈ (0 : ℕ).properDivisors, i at hab; simp at hab
  obtain ⟨p3, p4, p5, p6, p7, a2, a3, a4, a5, a6, f,
    hp3, hp4, hp5, hp6, hp7, hp3_11, hlt4, hlt5, hlt6, hlt7,
    ha2, ha3, ha4, ha5, ha6, hf, hn_eq⟩ :=
    extract_seven_primes hn_pos hodd h3 hcard hv3 h5 h7
  set m := 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4
  set M := m * p5 ^ a5 * p6 ^ a6
  have hM_eq : M = 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 := by dsimp [M, m]
  have hn_Mf : n = M * p7 ^ f := by rw [hn_eq, hM_eq]
  have hM_pos : 0 < M := by
    rw [hM_eq]; have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; positivity
  have hM_lt : M < n := by
    rw [hn_Mf]
    have h2 : 2 ≤ p7 ^ f := le_trans hp7.two_le (Nat.le_self_pow (by omega) p7)
    calc M = M * 1 := (mul_one M).symm
      _ < M * p7 ^ f := Nat.mul_lt_mul_of_pos_left (by omega) hM_pos
  have hdefM_prop : M.Deficient := hprim M (Nat.mem_properDivisors.mpr ⟨⟨p7 ^ f, hn_Mf⟩, hM_lt⟩)
  have hdefM : σ M < 2 * M := by
    change ∑ d ∈ M.properDivisors, d < M at hdefM_prop
    have := sigma_eq_sum_proper_add M hM_pos; omega
  have hcopMp7 : Nat.Coprime M (p7 ^ f) := by
    rw [hM_eq]
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp6 hp7 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp5 hp7 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp4 hp7 (by omega))
    refine Nat.Coprime.mul_left ?_ (coprime_pow_ne hp3 hp7 (by omega))
    exact Nat.Coprime.mul_left
      (by simpa using coprime_pow_ne (e1 := 1) (e2 := f) (by decide) hp7 (by omega))
      (coprime_pow_ne (by decide) hp7 (by omega))
  have hsM_eq : σ M = 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) := by
    rw [hM_eq]; exact sigma_3_7_four p3 p4 p5 p6 a2 a3 a4 a5 a6 hp3 hp4 hp5 hp6 ⟨by omega, hlt4, hlt5, hlt6⟩
  have hσn_eq : σ n = σ M * σ (p7 ^ f) := by rw [hn_Mf, sigma_mul_coprime hcopMp7]
  have h2n_lt : 2 * n < σ n := by
    change n < ∑ d ∈ n.properDivisors, d at hab
    have := sigma_eq_sum_proper_add n hn_pos; omega
  have hrat_cls : 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) <
      7 * p3 * p4 * p5 * p6 * p7 := by
    have l2 := sigma_prime_pow_ratio_lt 7 a2 (by decide)
    have l3 := sigma_prime_pow_ratio_lt p3 a3 hp3
    have l4 := sigma_prime_pow_ratio_lt p4 a4 hp4
    have l5 := sigma_prime_pow_ratio_lt p5 a5 hp5
    have l6 := sigma_prime_pow_ratio_lt p6 a6 hp6
    have l7 := sigma_prime_pow_ratio_lt p7 f hp7
    rw [pow_succ] at l2 l3 l4 l5 l6 l7
    have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; have := hp7.pos
    have p23 := Nat.mul_lt_mul_of_lt_of_le l2 l3.le (by positivity)
    have p234 := Nat.mul_lt_mul_of_lt_of_le p23 l4.le (by positivity)
    have p2345 := Nat.mul_lt_mul_of_lt_of_le p234 l5.le (by positivity)
    have p23456 := Nat.mul_lt_mul_of_lt_of_le p2345 l6.le (by positivity)
    have p234567 := Nat.mul_lt_mul_of_lt_of_le p23456 l7.le (by positivity)
    have hs_lt : σ n * (6 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) * 3 <
        n * (4 * 7 * p3 * p4 * p5 * p6 * p7) := by
      rw [hσn_eq, hsM_eq, hn_eq]
      have h12 := Nat.mul_lt_mul_of_pos_left p234567 (by decide : 0 < 12)
      calc 4 * σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) * σ (p7 ^ f) *
              (6 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) * 3
          = 12 * (σ (7 ^ a2) * (7 - 1) * (σ (p3 ^ a3) * (p3 - 1)) * (σ (p4 ^ a4) * (p4 - 1)) *
              (σ (p5 ^ a5) * (p5 - 1)) * (σ (p6 ^ a6) * (p6 - 1)) * (σ (p7 ^ f) * (p7 - 1))) := by ring
        _ < 12 * (7 ^ a2 * 7 * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) *
              (p5 ^ a5 * p5) * (p6 ^ a6 * p6) * (p7 ^ f * p7)) := h12
        _ = 3 * 7 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ f *
              (4 * 7 * p3 * p4 * p5 * p6 * p7) := by ring
    have hgt : 2 * n * (6 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) * 3 <
        σ n * (6 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) * 3 := by
      have hden_pos : 0 < 6 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) := by
        have : 1 ≤ p3 - 1 := by omega
        have : 1 ≤ p4 - 1 := by omega
        have : 1 ≤ p5 - 1 := by omega
        have : 1 ≤ p6 - 1 := by omega
        have : 1 ≤ p7 - 1 := by omega
        positivity
      have := Nat.mul_lt_mul_of_pos_right h2n_lt hden_pos
      linarith
    have hfin : (9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) * (4 * n) <
        (7 * p3 * p4 * p5 * p6 * p7) * (4 * n) := by linarith
    exact Nat.lt_of_mul_lt_mul_right hfin
  have hcls := classify_p3_p4_p5_p6 hp3 hp4 hp5 hp6 hp7 ⟨hp3_11, hlt4, hlt5, hlt6, hlt7⟩ hrat_cls
  have hδ_pos : 2 ≤ σ n - 2 * n := by
    have h4dvd : 4 ∣ σ n := by
      rw [hσn_eq, hsM_eq]; exact ⟨σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) * σ (p7 ^ f), by ring⟩
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨q, hq⟩ := h4dvd
    omega
  have hδ_mod : (σ n - 2 * n) % 4 = 2 := by
    have h4dvd : 4 ∣ σ n := by
      rw [hσn_eq, hsM_eq]; exact ⟨σ (7 ^ a2) * σ (p3 ^ a3) * σ (p4 ^ a4) * σ (p5 ^ a5) * σ (p6 ^ a6) * σ (p7 ^ f), by ring⟩
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨q, hq⟩ := h4dvd
    omega
  have hp7_19 : 19 ≤ p7 := by
    rcases hcls with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> omega
  have hδ_lt_n : σ n - 2 * n < n := by
    have hlt_f : σ (p7 ^ f) * (p7 - 1) < p7 ^ f * p7 := by
      have := sigma_prime_pow_ratio_lt p7 f hp7; rwa [pow_succ] at this
    have hσ_lt3 : σ n < 3 * n := by
      rw [hσn_eq, hn_Mf]
      have h1 : σ M * σ (p7 ^ f) * (p7 - 1) < 2 * M * (p7 ^ f * p7) := by
        calc σ M * σ (p7 ^ f) * (p7 - 1) = σ M * (σ (p7 ^ f) * (p7 - 1)) := by ring
          _ < 2 * M * (p7 ^ f * p7) := Nat.mul_lt_mul_of_lt_of_le hdefM hlt_f.le (by have := hp7.pos; positivity)
      have h2 : 2 * p7 ≤ 3 * (p7 - 1) := by omega
      have h3' : σ M * σ (p7 ^ f) * (p7 - 1) < 3 * (M * p7 ^ f) * (p7 - 1) := by
        have := Nat.mul_le_mul_right (M * p7 ^ f) h2
        linarith
      exact Nat.lt_of_mul_lt_mul_right h3'
    omega
  set δ := σ n - 2 * n
  set L := if p3 = 11 ∧ p4 = 13 then 31 else if p3 = 11 ∧ p4 = 17 then 68
           else if p3 = 11 ∧ p4 = 19 then 50 else 37
  have hL_cases : (p3 = 11 ∧ p4 = 13 ∧ L = 31) ∨ (p3 = 11 ∧ p4 = 17 ∧ L = 68) ∨
      (p3 = 11 ∧ p4 = 19 ∧ L = 50) ∨ (p3 = 13 ∧ p4 = 17 ∧ L = 37) := by
    rcases hcls with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [L]
  have htriple : (p3 = 11 ∧ p4 = 13 ∧ p5 = 17 ∧ L = 31) ∨ (p3 = 11 ∧ p4 = 13 ∧ p5 = 19 ∧ L = 31) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 23 ∧ L = 31) ∨ (p3 = 11 ∧ p4 = 13 ∧ p5 = 29 ∧ L = 31) ∨
      (p3 = 11 ∧ p4 = 13 ∧ p5 = 31 ∧ L = 31) ∨ (p3 = 11 ∧ p4 = 17 ∧ p5 = 19 ∧ L = 68) ∨
      (p3 = 11 ∧ p4 = 17 ∧ p5 = 23 ∧ L = 68) ∨ (p3 = 11 ∧ p4 = 19 ∧ p5 = 23 ∧ L = 50) ∨
      (p3 = 13 ∧ p4 = 17 ∧ p5 = 19 ∧ L = 37) ∨ (p3 = 13 ∧ p4 = 17 ∧ p5 = 23 ∧ L = 37) := by
    rcases hcls with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> simp [L]
  have hp6_127 : p6 ≤ 127 := by
    rcases hcls with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
  have hp5_31 : p5 ≤ 31 := by
    rcases hcls with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
      ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
  by_cases hsmall : δ < L
  · -- Small δ ∈ [2, L - 1], δ ≡ 2 (mod 4)
    have hm5_dvd : 3 * 7 * p3 * p4 * p5 ∣ n := by
      rw [hn_eq]
      have e2 : 7 ∣ 7 ^ a2 := dvd_pow_self 7 (by omega)
      have e3 : p3 ∣ p3 ^ a3 := dvd_pow_self p3 (by omega)
      have e4 : p4 ∣ p4 ^ a4 := dvd_pow_self p4 (by omega)
      have e5 : p5 ∣ p5 ^ a5 := dvd_pow_self p5 (by omega)
      exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_left 3 e2) e3) e4) e5) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
    have hm5_lt : 3 * 7 * p3 * p4 * p5 < n := by
      have : 3 * 7 * p3 * p4 * p5 ≤ M := by
        rw [hM_eq]
        have e2 : 7 ≤ 7 ^ a2 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
        have e3 : p3 ≤ p3 ^ a3 := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
        have e4 : p4 ≤ p4 ^ a4 := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
        have e5 : p5 ≤ p5 ^ a5 := le_trans le_rfl (Nat.le_self_pow (by omega) p5)
        exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 e2) e3) e4) e5)
          (Nat.le_mul_of_pos_right _ (pow_pos hp6.pos a6))
      exact lt_of_le_of_lt this hM_lt
    rcases small_delta_all n p3 p4 p5 L δ hm5_dvd hm5_lt htriple hδ_pos hsmall hδ_mod with
      ⟨T, hTsub, hTsum⟩ | h2 | h6 | ⟨rfl, rfl, h5c, h26⟩ | ⟨rfl, rfl, rfl, h30⟩
    · exact pseudoperfect_of_sum_eq hn_pos hab hTsub hTsum
    · -- δ = 2 excluded by delta_2_ok
      exfalso
      have hpw4 : ([p3, p4, p5, p6] : List ℕ).Pairwise (· < ·) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun _ h => by rcases h with rfl | rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl <;> omega, fun _ h => h.elim⟩
      have hsubL : [p3, p4, p5, p6].Sublist primes11to127 :=
        sublist_of_pairwise_subset [p3, p4, p5, p6] primes11to127 (by decide) hpw4
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact mem_primes11to127 hp3 hp3_11 (by omega)
            · exact mem_primes11to127 hp4 (by omega) (by omega)
            · exact mem_primes11to127 hp5 (by omega) (by omega)
            · exact mem_primes11to127 hp6 (by omega) hp6_127)
      have hrat_p : (1 * [p3, p4, p5, p6].prod) * 28 * (p6 + 2) >
          (1 * ([p3, p4, p5, p6].map (· - 1)).prod) * 36 * (p6 + 2 - 1) := by
        simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, one_mul, Nat.add_sub_cancel]
        have hp7b : p6 + 2 ≤ p7 := next_odd_prime_ge hp6 hp7 hlt7 (by omega)
        have hmono : p7 * (p6 + 1) ≤ (p6 + 2) * (p7 - 1) := by
          simpa [Nat.add_sub_cancel] using prime_ratio_le (by omega : 2 ≤ p6 + 2) hp7b
        have h1 : 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1) * p7 <
            7 * p3 * p4 * p5 * p6 * (p6 + 2) * p7 := by
          calc 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1) * p7
              = 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 * (p6 + 1)) := by ring
            _ ≤ 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * ((p6 + 2) * (p7 - 1)) :=
                Nat.mul_le_mul_left _ hmono
            _ = 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p6 + 2) := by ring
            _ < 7 * p3 * p4 * p5 * p6 * p7 * (p6 + 2) :=
                Nat.mul_lt_mul_of_pos_right hrat_cls (by omega)
            _ = 7 * p3 * p4 * p5 * p6 * (p6 + 2) * p7 := by ring
        have hlt97 := Nat.lt_of_mul_lt_mul_right h1
        have h4 := Nat.mul_lt_mul_of_pos_left hlt97 (by decide : 0 < 4)
        have hL : (p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1))) * 36 * (p6 + 1) =
            4 * (9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1)) := by ring
        have hR : p3 * (p4 * (p5 * p6)) * 28 * (p6 + 2) =
            4 * (7 * p3 * p4 * p5 * p6 * (p6 + 2)) := by ring
        rw [show p6 + 2 - 1 = p6 + 1 by omega, hL, hR]; exact h4
      have hrun := goDeltaFilter_sound 2 (fun _ => true) primes11to127 4 [] 21 1 1 [p3, p4, p5, p6]
        (by decide) (by decide) hpw4 hsubL rfl (by norm_num) (by decide) (by decide)
        (by simp) delta_2_ok rfl (by simpa using hrat_p)
      exact testExp_5_sound 2 p3 p4 p5 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
        ⟨by omega, hlt4, hlt5, hlt6, hlt7⟩ (by decide) ha2 ha3 ha4 ha5 ha6 hf
        (by rw [← hM_eq, ← hn_Mf]; exact hlt) (by rw [← hM_eq]; exact hdefM)
        (by rw [← hM_eq, ← hσn_eq, ← hn_Mf]; omega) hrun
    · -- δ = 6 excluded by delta_6_*
      exfalso
      have hpw4 : ([p3, p4, p5, p6] : List ℕ).Pairwise (· < ·) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun _ h => by rcases h with rfl | rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl <;> omega, fun _ h => h.elim⟩
      have hsubL : [p3, p4, p5, p6].Sublist primes11to127 :=
        sublist_of_pairwise_subset [p3, p4, p5, p6] primes11to127 (by decide) hpw4
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact mem_primes11to127 hp3 hp3_11 (by omega)
            · exact mem_primes11to127 hp4 (by omega) (by omega)
            · exact mem_primes11to127 hp5 (by omega) (by omega)
            · exact mem_primes11to127 hp6 (by omega) hp6_127)
      have hrat_p : (1 * [p3, p4, p5, p6].prod) * 28 * (p6 + 2) >
          (1 * ([p3, p4, p5, p6].map (· - 1)).prod) * 36 * (p6 + 2 - 1) := by
        simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, one_mul, Nat.add_sub_cancel]
        have hp7b : p6 + 2 ≤ p7 := next_odd_prime_ge hp6 hp7 hlt7 (by omega)
        have hmono : p7 * (p6 + 1) ≤ (p6 + 2) * (p7 - 1) := by
          simpa [Nat.add_sub_cancel] using prime_ratio_le (by omega : 2 ≤ p6 + 2) hp7b
        have h1 : 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1) * p7 <
            7 * p3 * p4 * p5 * p6 * (p6 + 2) * p7 := by
          calc 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1) * p7
              = 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 * (p6 + 1)) := by ring
            _ ≤ 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * ((p6 + 2) * (p7 - 1)) :=
                Nat.mul_le_mul_left _ hmono
            _ = 9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p6 + 2) := by ring
            _ < 7 * p3 * p4 * p5 * p6 * p7 * (p6 + 2) :=
                Nat.mul_lt_mul_of_pos_right hrat_cls (by omega)
            _ = 7 * p3 * p4 * p5 * p6 * (p6 + 2) * p7 := by ring
        have hlt97 := Nat.lt_of_mul_lt_mul_right h1
        have h4 := Nat.mul_lt_mul_of_pos_left hlt97 (by decide : 0 < 4)
        have hL : (p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1))) * 36 * (p6 + 1) =
            4 * (9 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1)) := by ring
        have hR : p3 * (p4 * (p5 * p6)) * 28 * (p6 + 2) =
            4 * (7 * p3 * p4 * p5 * p6 * (p6 + 2)) := by ring
        rw [show p6 + 2 - 1 = p6 + 1 by omega, hL, hR]; exact h4
      rcases hL_cases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · have hrun := goDeltaFilter_sound 6 _ primes11to127 4 [] 21 1 1 [11, 13, p5, p6]
          (by decide) (by decide) hpw4 hsubL rfl (by norm_num) (by decide) (by decide)
          (by simp) delta_6_11_13 (by simp) (by simpa using hrat_p)
        exact testExp_5_sound 6 11 13 p5 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
          ⟨by omega, hlt4, hlt5, hlt6, hlt7⟩ (by decide) ha2 ha3 ha4 ha5 ha6 hf
          (by rw [← hM_eq, ← hn_Mf]; exact hlt) (by rw [← hM_eq]; exact hdefM)
          (by rw [← hM_eq, ← hσn_eq, ← hn_Mf]; omega) hrun
      · have hrun := goDeltaFilter_sound 6 _ primes11to127 4 [] 21 1 1 [11, 17, p5, p6]
          (by decide) (by decide) hpw4 hsubL rfl (by norm_num) (by decide) (by decide)
          (by simp) delta_6_11_17 (by simp) (by simpa using hrat_p)
        exact testExp_5_sound 6 11 17 p5 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
          ⟨by omega, hlt4, hlt5, hlt6, hlt7⟩ (by decide) ha2 ha3 ha4 ha5 ha6 hf
          (by rw [← hM_eq, ← hn_Mf]; exact hlt) (by rw [← hM_eq]; exact hdefM)
          (by rw [← hM_eq, ← hσn_eq, ← hn_Mf]; omega) hrun
      · have hrun := goDeltaFilter_sound 6 _ primes11to127 4 [] 21 1 1 [11, 19, p5, p6]
          (by decide) (by decide) hpw4 hsubL rfl (by norm_num) (by decide) (by decide)
          (by simp) delta_6_11_19 (by simp) (by simpa using hrat_p)
        exact testExp_5_sound 6 11 19 p5 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
          ⟨by omega, hlt4, hlt5, hlt6, hlt7⟩ (by decide) ha2 ha3 ha4 ha5 ha6 hf
          (by rw [← hM_eq, ← hn_Mf]; exact hlt) (by rw [← hM_eq]; exact hdefM)
          (by rw [← hM_eq, ← hσn_eq, ← hn_Mf]; omega) hrun
      · have hrun := goDeltaFilter_sound 6 _ primes11to127 4 [] 21 1 1 [13, 17, p5, p6]
          (by decide) (by decide) hpw4 hsubL rfl (by norm_num) (by decide) (by decide)
          (by simp) delta_6_13_17 (by simp) (by simpa using hrat_p)
        exact testExp_5_sound 6 13 17 p5 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
          ⟨by omega, hlt4, hlt5, hlt6, hlt7⟩ (by decide) ha2 ha3 ha4 ha5 ha6 hf
          (by rw [← hM_eq, ← hn_Mf]; exact hlt) (by rw [← hM_eq]; exact hdefM)
          (by rw [← hM_eq, ← hσn_eq, ← hn_Mf]; omega) hrun
    · -- δ = 26 excluded by delta_26_ok
      exfalso
      have hpw4 : ([11, 13, p5, p6] : List ℕ).Pairwise (· < ·) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun _ h => by rcases h with rfl | rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl <;> omega, fun _ h => h.elim⟩
      have hsubL : [11, 13, p5, p6].Sublist primes11to127 :=
        sublist_of_pairwise_subset [11, 13, p5, p6] primes11to127 (by decide) hpw4
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact mem_primes11to127 hp3 hp3_11 (by omega)
            · exact mem_primes11to127 hp4 (by omega) (by omega)
            · exact mem_primes11to127 hp5 (by omega) (by omega)
            · exact mem_primes11to127 hp6 (by omega) hp6_127)
      have hrat_p : (1 * [11, 13, p5, p6].prod) * 28 * (p6 + 2) >
          (1 * ([11, 13, p5, p6].map (· - 1)).prod) * 36 * (p6 + 2 - 1) := by
        simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, one_mul, Nat.add_sub_cancel]
        have hp7b : p6 + 2 ≤ p7 := next_odd_prime_ge hp6 hp7 hlt7 (by omega)
        have hmono : p7 * (p6 + 1) ≤ (p6 + 2) * (p7 - 1) := by
          simpa [Nat.add_sub_cancel] using prime_ratio_le (by omega : 2 ≤ p6 + 2) hp7b
        have h1 : 9 * (11 - 1) * (13 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1) * p7 <
            7 * 11 * 13 * p5 * p6 * (p6 + 2) * p7 := by
          calc 9 * (11 - 1) * (13 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1) * p7
              = 9 * (11 - 1) * (13 - 1) * (p5 - 1) * (p6 - 1) * (p7 * (p6 + 1)) := by ring
            _ ≤ 9 * (11 - 1) * (13 - 1) * (p5 - 1) * (p6 - 1) * ((p6 + 2) * (p7 - 1)) :=
                Nat.mul_le_mul_left _ hmono
            _ = 9 * (11 - 1) * (13 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) * (p6 + 2) := by ring
            _ < 7 * 11 * 13 * p5 * p6 * p7 * (p6 + 2) :=
                Nat.mul_lt_mul_of_pos_right hrat_cls (by omega)
            _ = 7 * 11 * 13 * p5 * p6 * (p6 + 2) * p7 := by ring
        have hlt97 := Nat.lt_of_mul_lt_mul_right h1
        have h4 := Nat.mul_lt_mul_of_pos_left hlt97 (by decide : 0 < 4)
        have hL : (11 - 1) * ((13 - 1) * ((p5 - 1) * (p6 - 1))) * 36 * (p6 + 1) =
            4 * (9 * (11 - 1) * (13 - 1) * (p5 - 1) * (p6 - 1) * (p6 + 1)) := by ring
        have hR : 11 * (13 * (p5 * p6)) * 28 * (p6 + 2) =
            4 * (7 * 11 * 13 * p5 * p6 * (p6 + 2)) := by ring
        rw [show p6 + 2 - 1 = p6 + 1 by omega, hL, hR]; exact h4
      have hflt : (fun ps => match ps with
          | [_, p3, p4, p5, _] => p3 == 11 && p4 == 13 && (p5 == 17 || p5 == 29 || p5 == 31)
          | _ => false) [7, 11, 13, p5, p6] = true := by
        rcases h5c with rfl | rfl | rfl <;> simp
      have hrun := goDeltaFilter_sound 26 _ primes11to127 4 [] 21 1 1 [11, 13, p5, p6]
        (by decide) (by decide) hpw4 hsubL rfl (by norm_num) (by decide) (by decide)
        (by simp) delta_26_ok hflt (by simpa using hrat_p)
      exact testExp_5_sound 26 11 13 p5 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
        ⟨by omega, hlt4, hlt5, hlt6, hlt7⟩ (by decide) ha2 ha3 ha4 ha5 ha6 hf
        (by rw [← hM_eq, ← hn_Mf]; exact hlt) (by rw [← hM_eq]; exact hdefM)
        (by rw [← hM_eq, ← hσn_eq, ← hn_Mf]; omega) hrun
    · -- δ = 30 excluded by delta_30_ok
      exfalso
      have hpw4 : ([11, 13, 31, p6] : List ℕ).Pairwise (· < ·) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun _ h => by rcases h with rfl | rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl | rfl <;> omega,
          fun _ h => by rcases h with rfl <;> omega, fun _ h => h.elim⟩
      have hsubL : [11, 13, 31, p6].Sublist primes11to127 :=
        sublist_of_pairwise_subset [11, 13, 31, p6] primes11to127 (by decide) hpw4
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact mem_primes11to127 hp3 hp3_11 (by omega)
            · exact mem_primes11to127 hp4 (by omega) (by omega)
            · exact mem_primes11to127 hp5 (by omega) (by omega)
            · exact mem_primes11to127 hp6 (by omega) hp6_127)
      have hrat_p : (1 * [11, 13, 31, p6].prod) * 28 * (p6 + 2) >
          (1 * ([11, 13, 31, p6].map (· - 1)).prod) * 36 * (p6 + 2 - 1) := by
        simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, one_mul, Nat.add_sub_cancel]
        have hp7b : p6 + 2 ≤ p7 := next_odd_prime_ge hp6 hp7 hlt7 (by omega)
        have hmono : p7 * (p6 + 1) ≤ (p6 + 2) * (p7 - 1) := by
          simpa [Nat.add_sub_cancel] using prime_ratio_le (by omega : 2 ≤ p6 + 2) hp7b
        have h1 : 9 * (11 - 1) * (13 - 1) * (31 - 1) * (p6 - 1) * (p6 + 1) * p7 <
            7 * 11 * 13 * 31 * p6 * (p6 + 2) * p7 := by
          calc 9 * (11 - 1) * (13 - 1) * (31 - 1) * (p6 - 1) * (p6 + 1) * p7
              = 9 * (11 - 1) * (13 - 1) * (31 - 1) * (p6 - 1) * (p7 * (p6 + 1)) := by ring
            _ ≤ 9 * (11 - 1) * (13 - 1) * (31 - 1) * (p6 - 1) * ((p6 + 2) * (p7 - 1)) :=
                Nat.mul_le_mul_left _ hmono
            _ = 9 * (11 - 1) * (13 - 1) * (31 - 1) * (p6 - 1) * (p7 - 1) * (p6 + 2) := by ring
            _ < 7 * 11 * 13 * 31 * p6 * p7 * (p6 + 2) :=
                Nat.mul_lt_mul_of_pos_right hrat_cls (by omega)
            _ = 7 * 11 * 13 * 31 * p6 * (p6 + 2) * p7 := by ring
        have hlt97 := Nat.lt_of_mul_lt_mul_right h1
        have h4 := Nat.mul_lt_mul_of_pos_left hlt97 (by decide : 0 < 4)
        have hL : (11 - 1) * ((13 - 1) * ((31 - 1) * (p6 - 1))) * 36 * (p6 + 1) =
            4 * (9 * (11 - 1) * (13 - 1) * (31 - 1) * (p6 - 1) * (p6 + 1)) := by ring
        have hR : 11 * (13 * (31 * p6)) * 28 * (p6 + 2) =
            4 * (7 * 11 * 13 * 31 * p6 * (p6 + 2)) := by ring
        rw [show p6 + 2 - 1 = p6 + 1 by omega, hL, hR]; exact h4
      have hrun := goDeltaFilter_sound 30 _ primes11to127 4 [] 21 1 1 [11, 13, 31, p6]
        (by decide) (by decide) hpw4 hsubL rfl (by norm_num) (by decide) (by decide)
        (by simp) delta_30_ok (by simp) (by simpa using hrat_p)
      exact testExp_5_sound 30 11 13 31 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
        ⟨by omega, hlt4, hlt5, hlt6, hlt7⟩ (by decide) ha2 ha3 ha4 ha5 ha6 hf
        (by rw [← hM_eq, ← hn_Mf]; exact hlt) (by rw [← hM_eq]; exact hdefM)
        (by rw [← hM_eq, ← hσn_eq, ← hn_Mf]; omega) hrun
  · -- Large δ ≥ L: extend Covers multiplicatively from m → m * p5^a5 → M → n
    have hL_ge : L ≤ δ := le_of_not_gt hsmall
    have hm_pos : 0 < m := by dsimp [m]; have := hp3.pos; have := hp4.pos; positivity
    set U4 := σ m - m - L
    have hcov_m : Covers m.properDivisors L U4 := by
      rcases hL_cases with ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ <;>
        (dsimp only [U4]; rw [hLv])
      · exact covers_base_all 11 13 31 26 13 hp3 hp4 (by simp) a2 a3 a4 ha2 ha3 ha4
      · exact covers_base_all 11 17 68 54 13 hp3 hp4 (by simp) a2 a3 a4 ha2 ha3 ha4
      · exact covers_base_all 11 19 50 63 13 hp3 hp4 (by simp) a2 a3 a4 ha2 ha3 ha4
      · exact covers_base_all 13 17 37 54 26 hp3 hp4 (by simp) a2 a3 a4 ha2 ha3 ha4
    have hcov_md : Covers m.divisors L U4 := hcov_m.mono Nat.properDivisors_subset_divisors le_rfl le_rfl
    have ⟨hLU4, hU4_419⟩ := U6_ratio_419_ok hp3 hp4 ha2 ha3 ha4 hL_cases
    have hL_pos : 1 ≤ L := by rcases hL_cases with ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ <;> omega
    have hcop_p5 : ¬ p5 ∣ m := by
      intro hd
      dsimp [m] at hd
      rcases hp5.dvd_mul.mp hd with h1 | h4
      · rcases hp5.dvd_mul.mp h1 with h2 | h3p
        · rcases hp5.dvd_mul.mp h2 with h3d | h7d
          · have := (Nat.prime_dvd_prime_iff_eq hp5 (by decide)).mp h3d; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp5 (by decide)).mp (hp5.dvd_of_dvd_pow h7d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp5 hp3).mp (hp5.dvd_of_dvd_pow h3p); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp5 hp4).mp (hp5.dvd_of_dvd_pow h4); omega
    have hLp5 : L * (p5 + 1) ≤ U4 + 1 := by
      have hm_ge : 3 * 7 * p3 * p4 ≤ m := by
        dsimp [m]
        have e2 : 7 ≤ 7 ^ a2 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
        have e3 : p3 ≤ p3 ^ a3 := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
        have e4 : p4 ≤ p4 ^ a4 := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 e2) e3) e4
      have hsm_ge : 173 * m ≤ 100 * σ m :=
        sigma_3_7_p3_p4_ge hp3 hp4 (by rcases hL_cases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp) ha2 ha3 ha4
      rcases hL_cases with ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ <;>
        (rw [hLv] at *; omega)
    have hcov5 : Covers (m * p5 ^ a5).divisors L (U4 * σ (p5 ^ a5)) :=
      covers_mul_prime_pow hm_pos hp5 hcop_p5 hcov_md hL_pos hLp5 a5
    have hcop_p6 : ¬ p6 ∣ m * p5 ^ a5 := by
      intro hd
      rcases hp6.dvd_mul.mp hd with h1 | h5p
      · dsimp [m] at h1
        rcases hp6.dvd_mul.mp h1 with h2 | h4p
        · rcases hp6.dvd_mul.mp h2 with h3 | h3p
          · rcases hp6.dvd_mul.mp h3 with h3d | h7d
            · have := (Nat.prime_dvd_prime_iff_eq hp6 (by decide)).mp h3d; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp6 (by decide)).mp (hp6.dvd_of_dvd_pow h7d); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp6 hp3).mp (hp6.dvd_of_dvd_pow h3p); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp6 hp4).mp (hp6.dvd_of_dvd_pow h4p); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp6 hp5).mp (hp6.dvd_of_dvd_pow h5p); omega
    set U5 := U4 * σ (p5 ^ a5)
    have hLp6 : L * (p6 + 1) ≤ U5 + 1 := by
      have hU4_ge : 2160 ≤ U4 := by
        have hm_b : 3 * 7 * p3 * p4 ≤ m := by
          dsimp [m]
          have e2 : 7 ≤ 7 ^ a2 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
          have e3 : p3 ≤ p3 ^ a3 := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
          have e4 : p4 ≤ p4 ^ a4 := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 e2) e3) e4
        have hsm_ge : 173 * m ≤ 100 * σ m :=
          sigma_3_7_p3_p4_ge hp3 hp4 (by rcases hL_cases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp) ha2 ha3 ha4
        have hU4_eq : U4 = σ m - m - L := rfl
        rcases hL_cases with ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ <;>
          (rw [hU4_eq, hLv]; norm_num at hm_b; omega)
      have hs5 : p5 + 1 ≤ σ (p5 ^ a5) := by
        have h := sigma_prime_pow_mul_ge p5 a5 hp5 ha5
        have : p5 ≤ p5 ^ a5 := le_trans le_rfl (Nat.le_self_pow (by omega) p5)
        nlinarith [hp5.pos, pow_pos hp5.pos a5]
      have hU5_ge : U4 * (p5 + 1) ≤ U5 := Nat.mul_le_mul_left U4 hs5
      have hU5_lo : 2160 * 12 ≤ U5 := le_trans (Nat.mul_le_mul hU4_ge (by omega : 12 ≤ p5 + 1)) hU5_ge
      have hLp6_hi : L * (p6 + 1) ≤ 68 * 128 := by
        have hL68 : L ≤ 68 := by rcases hL_cases with ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ <;> omega
        exact Nat.mul_le_mul hL68 (by omega)
      omega
    have hcov6 : Covers M.divisors L (U5 * σ (p6 ^ a6)) :=
      covers_mul_prime_pow (Nat.mul_pos hm_pos (pow_pos hp5.pos a5)) hp6 hcop_p6 hcov5 hL_pos hLp6 a6
    set U6 := U5 * σ (p6 ^ a6)
    have hU6_419 : 419 * σ M ≤ 1000 * U6 := by
      have hsM_m : σ M = σ m * σ (p5 ^ a5) * σ (p6 ^ a6) := by
        have c5 : Nat.Coprime m (p5 ^ a5) := (hp5.coprime_iff_not_dvd.mpr hcop_p5).symm.pow_right a5
        have c6 : Nat.Coprime (m * p5 ^ a5) (p6 ^ a6) := (hp6.coprime_iff_not_dvd.mpr hcop_p6).symm.pow_right a6
        dsimp [M]; rw [sigma_mul_coprime c6, sigma_mul_coprime c5]
      rw [hsM_m]; dsimp [U6, U5]
      calc 419 * (σ m * σ (p5 ^ a5) * σ (p6 ^ a6))
          = (419 * σ m) * (σ (p5 ^ a5) * σ (p6 ^ a6)) := by ring
        _ ≤ (1000 * U4) * (σ (p5 ^ a5) * σ (p6 ^ a6)) := Nat.mul_le_mul_right _ hU4_419
        _ = 1000 * (U4 * σ (p5 ^ a5) * σ (p6 ^ a6)) := by ring
    have hLp7 : L * (p7 + 1) ≤ U6 + 1 := by
      by_contra hgt
      push_neg at hgt
      have h419_lt : 419 * σ M < 1000 * L * (p7 + 1) := by
        have h1 : 1000 * (U6 + 1) ≤ 1000 * (L * (p7 + 1)) := Nat.mul_le_mul_left 1000 (by omega)
        linarith only [hU6_419, h1]
      have h1875 : 1875 * M ≤ 1000 * σ M := by
        rw [hM_eq]; exact sigma_M_ge_1875 hp3 hp4 hp5 hp6 ⟨by omega, hlt4, hlt5, hlt6⟩ ha2 ha3 ha4 ha5 ha6 hcls
      have hp7lo : max 2 ((42 * 185 * 3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4)) / (10000 * L)) ≤ p7 := by
        apply max_le (by have := hp7.two_le; omega)
        have hM_lo : 3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4) ≤ M := by
          rw [hM_eq]
          have hp5_lo : p4 + 2 ≤ p5 := next_odd_prime_ge hp4 hp5 hlt5 (by omega)
          have hp6_lo : p4 + 4 ≤ p6 := by
            have := next_odd_prime_ge hp5 hp6 hlt6 (by omega); omega
          have e2 : 7 ≤ 7 ^ a2 := le_trans (by norm_num) (Nat.le_self_pow (by omega) 7)
          have e3 : p3 ≤ p3 ^ a3 := le_trans le_rfl (Nat.le_self_pow (by omega) p3)
          have e4 : p4 ≤ p4 ^ a4 := le_trans le_rfl (Nat.le_self_pow (by omega) p4)
          have e5 : p4 + 2 ≤ p5 ^ a5 := le_trans hp5_lo (Nat.le_self_pow (by omega) p5)
          have e6 : p4 + 4 ≤ p6 ^ a6 := le_trans hp6_lo (Nat.le_self_pow (by omega) p6)
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 3 e2) e3) e4) e5) e6
        have h777 : 42 * 185 * M * 100 ≤ 419 * σ M * 1000 := by
          have := Nat.mul_le_mul_left 419 h1875; omega
        have hmul : 42 * 185 * (3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4)) < 10000 * L * (p7 + 1) := by
          have h1 : 42 * 185 * (3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4)) * 100 ≤ 42 * 185 * M * 100 :=
            Nat.mul_le_mul_right 100 (Nat.mul_le_mul_left (42 * 185) hM_lo)
          have h2 : 419 * σ M * 1000 < 10000 * L * (p7 + 1) * 100 := by
            have := Nat.mul_lt_mul_of_pos_right h419_lt (by decide : 0 < 1000)
            linarith only [this]
          exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans h1 h777) h2)
        have hdiv : (42 * 185 * 3 * 7 * p3 * p4 * (p4 + 2) * (p4 + 4)) / (10000 * L) < p7 + 1 := by
          apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          rw [mul_comm (p7 + 1) (10000 * L)]; linarith only [hmul]
        omega
      set mLim := if L == 68 then 296000000000 else if L == 50 then 254000000000
                  else if L == 37 then 218000000000 else 200000000000
      have hM_le : M ≤ mLim := by
        by_contra hgtM
        have hMp7 : M * p7 < 10 ^ 21 := by
          have : M * p7 ≤ M * p7 ^ f := Nat.mul_le_mul_left M (Nat.le_self_pow (by omega) p7)
          rw [← hn_Mf] at this; omega
        have hquad : 1875 * 419 * M * M < 1000000 * L * (10 ^ 21 + M) := by
          have h1 : 419 * (1875 * M) * M ≤ 419 * (1000 * σ M) * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_left 419 h1875)
          have h2 : 419 * σ M * M < 1000 * L * (M * p7 + M) := by
            have h := Nat.mul_lt_mul_of_pos_right h419_lt hM_pos
            calc 419 * σ M * M < 1000 * L * (p7 + 1) * M := h
              _ = 1000 * L * (M * p7 + M) := by ring
          have h3' : 1000 * L * (M * p7 + M) ≤ 1000 * L * (10 ^ 21 + M) :=
            Nat.mul_le_mul_left _ (by omega)
          linarith only [h1, h2, h3']
        rcases hL_cases with ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩
        · have hM_lb : 200000000001 ≤ M := by simp only [mLim, hLv] at hgtM; norm_num at hgtM; omega
          rw [hLv] at hquad; nlinarith only [hquad, hM_lb]
        · have hM_lb : 296000000001 ≤ M := by simp only [mLim, hLv] at hgtM; norm_num at hgtM; omega
          rw [hLv] at hquad; nlinarith only [hquad, hM_lb]
        · have hM_lb : 254000000001 ≤ M := by simp only [mLim, hLv] at hgtM; norm_num at hgtM; omega
          rw [hLv] at hquad; nlinarith only [hquad, hM_lb]
        · have hM_lb : 218000000001 ≤ M := by simp only [mLim, hLv] at hgtM; norm_num at hgtM; omega
          rw [hLv] at hquad; nlinarith only [hquad, hM_lb]
      have hgap : 2 * M - σ M < (L * 1000) / 419 + 1 := by
        have hlt_f : σ (p7 ^ f) * (p7 - 1) < p7 ^ f * p7 := by
          have := sigma_prime_pow_ratio_lt p7 f hp7; rwa [pow_succ] at this
        have hM_rat : 2 * M * (p7 - 1) < σ M * p7 := by
          have h1 : 2 * M * (p7 - 1) * p7 ^ f < σ M * σ (p7 ^ f) * (p7 - 1) := by
            have : 2 * (M * p7 ^ f) < σ M * σ (p7 ^ f) := by rwa [← hn_Mf, ← hσn_eq]
            have h := Nat.mul_lt_mul_of_pos_right this (show 0 < p7 - 1 by have := hp7.two_le; omega)
            calc 2 * M * (p7 - 1) * p7 ^ f = 2 * (M * p7 ^ f) * (p7 - 1) := by ring
              _ < σ M * σ (p7 ^ f) * (p7 - 1) := h
          have h2 : σ M * σ (p7 ^ f) * (p7 - 1) ≤ σ M * p7 * p7 ^ f := by
            have h := Nat.mul_le_mul_left (σ M) hlt_f.le
            calc σ M * σ (p7 ^ f) * (p7 - 1) = σ M * (σ (p7 ^ f) * (p7 - 1)) := by ring
              _ ≤ σ M * (p7 ^ f * p7) := h
              _ = σ M * p7 * p7 ^ f := by ring
          exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
        have hgap_p7 : (2 * M - σ M) * (p7 - 1) < σ M := by
          have hd := Nat.sub_add_cancel (le_of_lt hdefM)
          have hp := Nat.sub_add_cancel hp7.pos
          nlinarith only [hM_rat, hd, hp]
        have hp7_ge : 17903 ≤ p7 := by
          rcases hL_cases with ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ <;>
            (rw [hLv] at hp7lo; norm_num at hp7lo; omega)
        have hmul_lt : (2 * M - σ M) * 419 * (p7 - 1) < 1000 * L * (p7 + 1) := by
          have h := Nat.mul_lt_mul_of_pos_right hgap_p7 (by decide : 0 < 419)
          calc (2 * M - σ M) * 419 * (p7 - 1) = (2 * M - σ M) * (p7 - 1) * 419 := by ring
            _ < σ M * 419 := h
            _ = 419 * σ M := by ring
            _ < 1000 * L * (p7 + 1) := h419_lt
        have hratio : 1000 * L * (p7 + 1) ≤ ((L * 1000) / 419 + 1) * 419 * (p7 - 1) := by
          rcases hL_cases with ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ <;>
            (rw [hLv]; norm_num; omega)
        have hfinal : (2 * M - σ M) * (419 * (p7 - 1)) < ((L * 1000) / 419 + 1) * (419 * (p7 - 1)) := by
          linarith only [hmul_lt, hratio]
        exact Nat.lt_of_mul_lt_mul_right hfinal
      have hgo : goMargin p3 p4 L = true := by
        rcases hL_cases with ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ | ⟨rfl, rfl, hLv⟩ <;> rw [hLv]
        · exact margin_11_13
        · exact margin_11_17
        · exact margin_11_19
        · exact margin_13_17
      exact goMargin_sound p3 p4 L p5 p6 p7 a2 a3 a4 a5 a6 f hp3 hp4 hp5 hp6 hp7
        ⟨by omega, hlt4, hlt5, hlt6, hp6_127⟩ ha2 ha3 ha4 ha5 ha6
        (by rcases hL_cases with ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ | ⟨_, _, hLv⟩ <;> simp [hLv])
        (by rwa [← hM_eq]) hp7lo
        (by rw [← hM_eq, ← hn_Mf, ← hσn_eq]; exact h2n_lt)
        (by rwa [← hM_eq]) (by rwa [← hM_eq]) hgo
    have hcop_p7 : ¬ p7 ∣ M := fun hd => by
      have h1 : Nat.Coprime M (p7 ^ 1) := by simpa using hcopMp7.coprime_dvd_right (dvd_pow_self p7 (by omega))
      exact absurd (by rw [pow_one] at h1; exact h1.symm.eq_one_of_dvd hd) (by have := hp7.two_le; omega)
    have hcov_n : Covers n.divisors L (U6 * σ (p7 ^ f)) := by
      rw [hn_Mf]; exact covers_mul_prime_pow hM_pos hp7 hcop_p7 hcov6 hL_pos hLp7 f
    have hU7_ge : δ ≤ U6 * σ (p7 ^ f) := by
      have hσ_lt : σ n * (p7 - 1) < 2 * n * p7 := by
        rw [hσn_eq, hn_Mf]
        have hlt_f : σ (p7 ^ f) * (p7 - 1) < p7 ^ f * p7 := by
          have := sigma_prime_pow_ratio_lt p7 f hp7; rwa [pow_succ] at this
        calc σ M * σ (p7 ^ f) * (p7 - 1) = σ M * (σ (p7 ^ f) * (p7 - 1)) := by ring
          _ < 2 * M * (p7 ^ f * p7) := Nat.mul_lt_mul_of_lt_of_le hdefM hlt_f.le (by have := hp7.pos; positivity)
          _ = 2 * (M * p7 ^ f) * p7 := by ring
      have hδ_419 : 1000 * δ ≤ 419 * σ n := by
        have hδp : δ * p7 < σ n := by
          have hd : δ + 2 * n = σ n := Nat.sub_add_cancel (le_of_lt h2n_lt)
          have hp : p7 - 1 + 1 = p7 := Nat.sub_add_cancel hp7.pos
          nlinarith only [hσ_lt, hd, hp]
        nlinarith only [hδp, hp7_19]
      rw [hσn_eq] at hδ_419
      have h := Nat.mul_le_mul_right (σ (p7 ^ f)) hU6_419
      linarith only [hδ_419, h]
    have hcov_prop : Covers n.properDivisors L δ :=
      covers_proper_of_divisors (hcov_n.mono Finset.Subset.rfl le_rfl hU7_ge) hδ_lt_n
    exact pseudoperfect_of_covers hn_pos hab hcov_prop hL_ge le_rfl
