import OMAStatements.S_mo_199898_c2

-- Problem: Equivalent sequences of Dirichlet series whose products do not share meromorphic continuation
-- Source: https://lefttosolve.com/p/mo-199898-c2
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Filter Topology Complex
open OMA.S_mo_199898_c2

namespace OMA.Mo199898C2

private def fSeq (n m : ℕ) : ℝ :=
  if n.Prime ∧ 1 < m ∧ n ^ Nat.log n m = m then 1 else 0

private noncomputable def gSeq (n m : ℕ) : ℝ :=
  (3 / 2 : ℝ) * fSeq n m

private lemma fSeq_nonneg (n m : ℕ) : 0 ≤ fSeq n m := by
  dsimp [fSeq]; split_ifs <;> norm_num

private lemma gSeq_nonneg (n m : ℕ) : 0 ≤ gSeq n m := by
  dsimp [gSeq]; linarith [fSeq_nonneg n m]

private lemma fSeq_not_prime {n : ℕ} (hn : ¬ n.Prime) (m : ℕ) : fSeq n m = 0 := by
  simp [fSeq, hn]

private lemma lseries_fSeq_not_prime {n : ℕ} (hn : ¬ n.Prime) (s : ℂ) :
    LSeries (fun m => (fSeq n m : ℂ)) s = 0 := by
  simp [LSeries, LSeries.term, fSeq_not_prime hn]

private lemma lseriesSummable_fSeq_not_prime {n : ℕ} (hn : ¬ n.Prime) (s : ℂ) :
    LSeriesSummable (fun m => (fSeq n m : ℂ)) s :=
  summable_zero.congr fun m => by by_cases hm : m = 0 <;> simp [LSeries.term, hm, fSeq_not_prime hn]

private lemma prime_term_eq {p : ℕ} (hp : p.Prime) (s : ℂ) (k : ℕ) :
    LSeries.term (fun m => (fSeq p m : ℂ)) s (p ^ (k + 1)) = ((p : ℂ) ^ (-s)) ^ (k + 1) := by
  have hgt : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
  have hne : p ^ (k + 1) ≠ 0 := by omega
  have hlog : Nat.log p (p ^ (k + 1)) = k + 1 := Nat.log_pow hp.one_lt (k + 1)
  have hf : fSeq p (p ^ (k + 1)) = 1 := by simp [fSeq, hp, hgt, hlog]
  rw [LSeries.term_of_ne_zero hne, hf, ofReal_one, div_eq_mul_inv, one_mul,
    Nat.cast_pow, ← cpow_neg]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hexp : ∀ (n : ℕ), ((p : ℂ) ^ n) ^ (-s) = ((p : ℂ) ^ (-s)) ^ n := by
    intro n
    rw [← ofReal_natCast p, ← ofReal_pow,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hp_pos n).ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
      ← Complex.exp_nat_mul, ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log hp_pos.le, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    congr 1; ring
  exact hexp (k + 1)

private lemma lseries_term_prime_eq_zero {p : ℕ} (hp : p.Prime) (s : ℂ) {m : ℕ}
    (hm : m ∉ Set.range (fun k : ℕ => p ^ (k + 1))) :
    LSeries.term (fun m => (fSeq p m : ℂ)) s m = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [LSeries.term]
  · have hf0 : fSeq p m = 0 := by
      dsimp [fSeq]
      rw [if_neg]
      rintro ⟨_, h1, hlog⟩
      apply hm
      have hpos_log : 0 < Nat.log p m := Nat.log_pos hp.one_lt (by
        by_contra hlt; push Not at hlt
        have := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
        rw [this, pow_zero] at hlog; omega)
      refine ⟨Nat.log p m - 1, ?_⟩
      change p ^ (Nat.log p m - 1 + 1) = m
      rwa [Nat.sub_add_cancel hpos_log]
    rw [LSeries.term_of_ne_zero hm0, hf0, ofReal_zero, zero_div]

private lemma norm_prime_cpow_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [← ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos)]
  simp only [neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

private lemma lseriesSummable_fSeq_prime {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun m => (fSeq p m : ℂ)) s := by
  let φ : ℕ → ℕ := fun k => p ^ (k + 1)
  have hφ_inj : Function.Injective φ := fun a b hab => by
    have := Nat.pow_right_injective hp.two_le hab; omega
  have hsum_k : Summable (fun k : ℕ => ((p : ℂ) ^ (-s)) ^ (k + 1)) := by
    have hlt := norm_prime_cpow_lt_one hp hs
    have hgeom : Summable (fun k : ℕ => ((p : ℂ) ^ (-s)) ^ k) :=
      summable_geometric_of_norm_lt_one hlt
    exact (hgeom.mul_left ((p : ℂ) ^ (-s))).congr fun k => by rw [pow_succ']
  refine (hφ_inj.summable_iff (f := LSeries.term (fun m => (fSeq p m : ℂ)) s) ?_).mp ?_
  · intro m hm; by_contra hnr
    exact hnr (lseries_term_prime_eq_zero hp s hm)
  · exact hsum_k.congr fun k => (prime_term_eq hp s k).symm

private lemma lseries_fSeq_prime {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 + LSeries (fun m => (fSeq p m : ℂ)) s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  let φ : ℕ → ℕ := fun k => p ^ (k + 1)
  have hφ_inj : Function.Injective φ := fun a b hab => by
    have := Nat.pow_right_injective hp.two_le hab; omega
  have htsum : LSeries (fun m => (fSeq p m : ℂ)) s =
      ∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ (k + 1) := by
    unfold LSeries
    rw [← hφ_inj.tsum_eq (fun m hm => by
      by_contra hnr; exact (Function.mem_support.mp hm) (lseries_term_prime_eq_zero hp s hnr))]
    exact tsum_congr fun k => prime_term_eq hp s k
  rw [htsum]
  set r : ℂ := (p : ℂ) ^ (-s)
  have hr : ‖r‖ < 1 := norm_prime_cpow_lt_one hp hs
  have h1 : ∑' k : ℕ, r ^ (k + 1) = r * (1 - r)⁻¹ := by
    calc ∑' k : ℕ, r ^ (k + 1)
        = ∑' k : ℕ, r * r ^ k := tsum_congr fun k => by rw [pow_succ']
      _ = r * ∑' k : ℕ, r ^ k := tsum_mul_left
      _ = r * (1 - r)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hr]
  rw [h1]
  have hne : 1 - r ≠ 0 := by
    intro h0; have : r = 1 := by linear_combination -h0
    rw [this, norm_one] at hr; exact lt_irrefl 1 hr
  field_simp [hne]; ring

private lemma lseriesSummable_fSeq_all {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    LSeriesSummable (fun m => (fSeq n m : ℂ)) s := by
  by_cases hn : n.Prime
  · exact lseriesSummable_fSeq_prime hn hs
  · exact lseriesSummable_fSeq_not_prime hn s

private lemma lseriesSummable_gSeq_all {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    LSeriesSummable (fun m => (gSeq n m : ℂ)) s := by
  have hf := lseriesSummable_fSeq_all hs n
  have h := hf.mul_left ((3 / 2 : ℝ) : ℂ)
  refine h.congr fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp [LSeries.term]
  · simp [LSeries.term_of_ne_zero hm, gSeq, mul_div_assoc]

private lemma lseries_gSeq_eq (n : ℕ) (s : ℂ) :
    LSeries (fun m => (gSeq n m : ℂ)) s = ((3 / 2 : ℝ) : ℂ) * LSeries (fun m => (fSeq n m : ℂ)) s := by
  unfold LSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp [LSeries.term]
  · simp [LSeries.term_of_ne_zero hm, gSeq, mul_div_assoc]

private lemma equivalent_fg : Equivalent fSeq gSeq := by
  refine ⟨3 / 2, by norm_num, fun s hsum n => ?_⟩
  have hs_pos : 0 < s := by
    have h2 := (hsum 2).1
    by_contra hle; push Not at hle
    have hterm_ge : ∀ k : ℕ, 1 ≤ ‖LSeries.term (fun m => (fSeq 2 m : ℂ)) (s : ℂ) (2 ^ (k + 1))‖ := by
      intro k
      rw [prime_term_eq Nat.prime_two (s : ℂ) k, norm_pow,
        show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [neg_re, ofReal_re]
      exact one_le_pow₀ (Real.one_le_rpow (by norm_num) (by linarith))
    have hinj : Function.Injective (fun k : ℕ => 2 ^ (k + 1)) := fun a b h => by
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h; omega
    have hsub := h2.norm.comp_injective hinj
    have := hsub.tendsto_atTop_zero
    have hnot : ¬ Tendsto (fun k : ℕ => ‖LSeries.term (fun m => (fSeq 2 m : ℂ)) (s : ℂ) (2 ^ (k + 1))‖)
        atTop (𝓝 0) := by
      intro ht
      obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
      linarith [hterm_ge k]
    exact hnot this
  have hre_nonneg : 0 ≤ (LSeries (fun m => (fSeq n m : ℂ)) (s : ℂ)).re := by
    by_cases hn : n.Prime
    · have h1 := lseries_fSeq_prime hn (by simpa using hs_pos : 0 < (s : ℂ).re)
      have hreal : (1 - (n : ℂ) ^ (-(s : ℂ)))⁻¹ = (((1 - (n : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
        rw [← ofReal_natCast n, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg n)]
        push_cast; rfl
      rw [hreal] at h1
      have hre := congrArg Complex.re h1
      simp only [add_re, one_re, ofReal_re] at hre
      have hlt : (n : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn.one_lt) (by linarith)
      have hpos : 0 < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by exact_mod_cast hn.pos) _
      have hinv : 1 ≤ (1 - (n : ℝ) ^ (-s))⁻¹ := by
        rw [one_le_inv₀ (by linarith)]; linarith
      linarith
    · rw [lseries_fSeq_not_prime hn]; simp
  have hge : (LSeries (fun m => (gSeq n m : ℂ)) (s : ℂ)).re =
      (3 / 2 : ℝ) * (LSeries (fun m => (fSeq n m : ℂ)) (s : ℂ)).re := by
    rw [lseries_gSeq_eq]; simp
  rw [hge]
  have hpow_lo : (3 / 2 : ℝ) ^ (-1 - s) ≤ 2 / 3 := by
    calc (3 / 2 : ℝ) ^ (-1 - s)
        ≤ (3 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 / 3 := by norm_num
  have hpow_hi : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 + s) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  constructor <;> nlinarith

private lemma prod_fSeq_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun n : ℕ => 1 + LSeries (fun m => (fSeq n m : ℂ)) s) (riemannZeta s) ∧
    product fSeq s = riemannZeta s := by
  have hz := riemannZeta_eulerProduct_hasProd hs
  have hp : HasProd (fun n : ℕ => 1 + LSeries (fun m => (fSeq n m : ℂ)) s) (riemannZeta s) := by
    rw [← (Function.Injective.hasProd_iff Subtype.val_injective (fun n hn => by
      have hnp : ¬ n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩
      rw [lseries_fSeq_not_prime hnp, add_zero]))]
    refine hz.congr_fun fun p => ?_
    exact lseries_fSeq_prime p.2 (by linarith)
  exact ⟨hp, hp.tprod_eq⟩

private lemma prod_fSeq_not_converges_lt_one {α : ℝ} (hα : α < 1) :
    ¬ ProductConvergesOn fSeq α := by
  intro hconv
  let s : ℝ := (max α 0 + 1) / 2
  have hs_α : α < s := by dsimp [s]; linarith [le_max_left α 0, max_lt hα one_pos]
  have hs_0 : 0 < s := by dsimp [s]; linarith [le_max_right α 0]
  have hs_1 : s < 1 := by dsimp [s]; linarith [max_lt hα one_pos]
  have hmult : Multipliable (fun n : ℕ => 1 + LSeries (fun m => (fSeq n m : ℂ)) (s : ℂ)) :=
    (hconv (s : ℂ) (by simpa using hs_α)).2
  let a : ℕ → ℝ := fun n => if n.Prime then (1 - (n : ℝ) ^ (-s))⁻¹ else 1
  have ha_eq : ∀ n : ℕ, 1 + LSeries (fun m => (fSeq n m : ℂ)) (s : ℂ) = (a n : ℂ) := by
    intro n; by_cases hn : n.Prime
    · rw [lseries_fSeq_prime hn (by simpa using hs_0)]
      simp only [a, if_pos hn, ← ofReal_natCast n, ← ofReal_neg,
        ← ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
    · rw [lseries_fSeq_not_prime hn]; simp [a, hn]
  have hmult_r : Multipliable a := by
    obtain ⟨L, hL⟩ := hmult
    refine ⟨L.re, ?_⟩
    have := (Complex.continuous_re.tendsto L).comp hL
    refine this.congr fun t => ?_
    change (∏ n ∈ t, (1 + LSeries (fun m => (fSeq n m : ℂ)) (s : ℂ))).re = ∏ n ∈ t, a n
    have hcast : ∏ n ∈ t, (1 + LSeries (fun m => (fSeq n m : ℂ)) (s : ℂ)) = ((∏ n ∈ t, a n : ℝ) : ℂ) := by
      simp [ha_eq]
    rw [hcast, ofReal_re]
  have ha_ge : ∀ n : ℕ, 1 ≤ a n := by
    intro n; dsimp [a]; split_ifs with hn
    · have hlt : (n : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn.one_lt) (by linarith)
      have hpos : 0 < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by exact_mod_cast hn.pos) _
      rw [one_le_inv₀ (by linarith)]; linarith
    · exact le_rfl
  obtain ⟨L, hL⟩ := hmult_r
  have hbdd : ∀ t : Finset ℕ, ∏ n ∈ t, a n ≤ L := by
    intro t
    have hev : ∀ u : Finset ℕ, t ⊆ u → ∏ n ∈ t, a n ≤ ∏ n ∈ u, a n := fun u htu => by
      calc ∏ n ∈ t, a n
          ≤ (∏ n ∈ t, a n) * ∏ n ∈ u \ t, a n :=
            le_mul_of_one_le_right (Finset.prod_nonneg fun n _ => by linarith [ha_ge n])
              (Finset.one_le_prod fun n _ => ha_ge n)
        _ = ∏ n ∈ u, a n := by
            rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset htu]
    exact ge_of_tendsto hL (Filter.eventually_atTop.mpr ⟨t, hev⟩)
  -- Lower bound ∏_{p ≤ N} (1 - p^(-s))⁻¹ by ∑_{m=1}^N 1/m.
  have hharm : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤ L := by
    intro N
    let P := Nat.primesBelow (N + 1)
    have h1 : ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (-s)) ^ k ≤ ∏ p ∈ P, a p := by
      refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => by positivity) fun p hp => ?_
      have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
      simp only [a, if_pos hpr]
      have hr0 : 0 ≤ (p : ℝ) ^ (-s) := by positivity
      have hr1 : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ => by positivity
    have h2 : ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤
        ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (-s)) ^ k := by
      rw [Finset.prod_sum]
      let emb : ℕ → ((p : ℕ) → p ∈ P → ℕ) := fun m p _ => m.factorization p
      have hmem : ∀ m ∈ Finset.Icc 1 N, emb m ∈ P.pi (fun _ => Finset.range (N + 1)) := by
        intro m hm
        rw [Finset.mem_pi]; intro p _
        rw [Finset.mem_range]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hlt : m.factorization p < m := Nat.factorization_lt p (by omega)
        dsimp [emb]; omega
      have hinj : Set.InjOn emb (Finset.Icc 1 N) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h1pos : m₁ ≠ 0 := by have := (Finset.mem_Icc.mp hm₁).1; omega
        have h2pos : m₂ ≠ 0 := by have := (Finset.mem_Icc.mp hm₂).1; omega
        have h1N : m₁ ≤ N := (Finset.mem_Icc.mp hm₁).2
        have h2N : m₂ ≤ N := (Finset.mem_Icc.mp hm₂).2
        apply Nat.eq_of_factorization_eq h1pos h2pos
        intro p
        by_cases hp : p.Prime
        · by_cases hpN : p < N + 1
          · exact congrFun (congrFun heq p) (Nat.mem_primesBelow.mpr ⟨hpN, hp⟩)
          · have h1z : m₁.factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                by have := Nat.le_of_dvd (by omega) hd; omega
            have h2z : m₂.factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                by have := Nat.le_of_dvd (by omega) hd; omega
            rw [h1z, h2z]
        · rw [Nat.factorization_eq_zero_of_not_prime m₁ hp,
              Nat.factorization_eq_zero_of_not_prime m₂ hp]
      calc ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ))
          ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            rw [one_div, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
        _ = ∑ m ∈ Finset.Icc 1 N, ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (-s)) ^ (emb m p.1 p.2) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
            have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
            have hfac : m = ∏ p ∈ P, p ^ (m.factorization p) := by
              have hself := (Nat.prod_factorization_pow_eq_self hm0).symm
              rw [Finsupp.prod] at hself
              conv_lhs => rw [hself]
              refine Finset.prod_subset (fun p hp => ?_) (fun p _ hnp => ?_)
              · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
                have hd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
                exact Nat.mem_primesBelow.mpr ⟨by have := Nat.le_of_dvd (by omega) hd; omega, hpr⟩
              · rw [Finsupp.notMem_support_iff.mp hnp, pow_zero]
            rw [Finset.prod_attach P (fun p => ((p : ℝ) ^ (-s)) ^ (m.factorization p))]
            have hrhs : ∏ p ∈ P, ((p : ℝ) ^ (-s)) ^ (m.factorization p) =
                ((∏ p ∈ P, p ^ (m.factorization p) : ℕ) : ℝ) ^ (-s) := by
              rw [Nat.cast_prod, ← Real.finsetProd_rpow P (fun i => ((i ^ m.factorization i : ℕ) : ℝ))
                (fun _ _ => Nat.cast_nonneg _) (-s)]
              refine Finset.prod_congr rfl fun p _ => ?_
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
                  ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
            rw [hrhs, ← hfac]
        _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (N + 1)),
              ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (-s)) ^ (f p.1 p.2) := by
            calc ∑ m ∈ Finset.Icc 1 N, _
                = ∑ f ∈ (Finset.Icc 1 N).image emb,
                    ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (-s)) ^ (f p.1 p.2) :=
                  (Finset.sum_image hinj).symm
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.image_subset_iff.mpr hmem)
                    (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    exact (h2.trans h1).trans (hbdd P)
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop L).exists
  have hsum_eq : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) = ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; refine ⟨m - 1, ?_, by simp only [Finset.mem_Icc] at hm; omega⟩
      simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro k _; push_cast; rfl
  linarith [hharm N]

private lemma isGLB_fSeq : IsGLB {α : ℝ | ProductConvergesOn fSeq α} 1 := by
  refine ⟨?_, ?_⟩
  · intro α hα
    by_contra hlt; push Not at hlt
    exact prod_fSeq_not_converges_lt_one hlt hα
  · intro b hb
    by_contra hlt; push Not at hlt
    let α := (b + 1) / 2
    have hα : α ∈ {α : ℝ | ProductConvergesOn fSeq α} := by
      intro s hs
      have hs1 : 1 < s.re := by dsimp [α] at hs; linarith
      exact ⟨lseriesSummable_fSeq_all (by linarith) , (prod_fSeq_eq_zeta hs1).1.multipliable⟩
    have := hb hα
    dsimp [α] at this; linarith

private lemma meromorphicAt_riemannZeta_one : MeromorphicAt riemannZeta 1 := by
  let G : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hG_cont : ContinuousAt G 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hres := Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one ε hε
    obtain ⟨δ, hδ, h⟩ := hres
    refine ⟨δ, hδ, fun z hz => ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; simp [G, hε]
    · simpa [G, hz1] using h hz1 hz
  have hG_diff : ∀ s ∈ ({1}ᶜ : Set ℂ), DifferentiableAt ℂ G s := by
    intro s hs
    have hs' : s ≠ 1 := hs
    have hev : G =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs'] with z hz
      simp [G, Set.mem_compl_singleton_iff.mp hz]
    exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs')).congr_of_eventuallyEq hev
  have hG_an : AnalyticAt ℂ G 1 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_nhdsWithin_of_forall fun s hs => hG_diff s hs) hG_cont
  have hdiv : MeromorphicAt (fun s => G s / (s - 1)) 1 :=
    hG_an.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  refine hdiv.congr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 1 := hs
  simp [G, hs', sub_ne_zero.mpr hs']

private lemma continuesPast_fSeq : ContinuesPast fSeq 1 := by
  refine ⟨1, one_pos, riemannZeta, ?_, fun s hs => (prod_fSeq_eq_zeta hs).2.symm⟩
  intro s _
  by_cases hs1 : s = 1
  · subst hs1; exact meromorphicAt_riemannZeta_one
  · exact (Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (by filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
          exact differentiableAt_riemannZeta hz)).meromorphicAt

private lemma not_continuesPast_gSeq : ¬ ContinuesPast gSeq 1 := by
  rintro ⟨δ, hδ, H, hH_mero, hH_eq⟩
  have hH_at : MeromorphicAt H 1 := hH_mero 1 (by simp [hδ])
  -- Constant lower bound c0 = exp(-2 * ∑' n, 1/n^2) > 0 for G(s)^2 / F(s)^3 on real s > 1.
  have hsq_sum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  let c0 : ℝ := Real.exp (-(2 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2))
  have hc0_pos : 0 < c0 := Real.exp_pos _
  -- Bound for real s > 1: c0 * (s - 1)^3 * (ζ s).re^3 ≤ (s - 1)^3 * (H s).re^2 ≤ (s - 1)^3 * (ζ s).re^3.
  have hbound : ∀ s : ℝ, 1 < s →
      ∃ y : ℝ, H (s : ℂ) = (y : ℂ) ∧ 0 < y ∧
      ∃ z : ℝ, riemannZeta (s : ℂ) = (z : ℂ) ∧ 0 < z ∧
      c0 * z ^ 3 ≤ y ^ 2 ∧ y ^ 2 ≤ z ^ 3 := by
    intro s hs
    have hs_re : 1 < (s : ℂ).re := by simpa using hs
    have hz_prod := (prod_fSeq_eq_zeta hs_re).1
    let fp : Nat.Primes → ℝ := fun p => (1 - (p.1 : ℝ) ^ (-s))⁻¹
    let gp : Nat.Primes → ℝ := fun p => (1 + (p.1 : ℝ) ^ (-s) / 2) * (1 - (p.1 : ℝ) ^ (-s))⁻¹
    have hfp_pos : ∀ p : Nat.Primes, 1 ≤ fp p := fun p => by
      have hlt : (p.1 : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
      have hpos : 0 < (p.1 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) _
      dsimp [fp]; rw [one_le_inv₀ (by linarith)]; linarith
    have hgp_eq : ∀ p : Nat.Primes,
        1 + LSeries (fun m => (gSeq p.1 m : ℂ)) (s : ℂ) = (gp p : ℂ) := by
      intro p
      have h1 := lseries_fSeq_prime p.2 (by linarith : 0 < (s : ℂ).re)
      have h2 := lseries_gSeq_eq p.1 (s : ℂ)
      rw [h2, show LSeries (fun m => (fSeq p.1 m : ℂ)) (s : ℂ) =
        (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹ - 1 by linear_combination h1]
      have hreal : (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹ = (((1 - (p.1 : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
        rw [← ofReal_natCast p.1, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg p.1)]
        push_cast; rfl
      rw [hreal]
      have hne : 1 - (p.1 : ℝ) ^ (-s) ≠ 0 := by
        have hlt : (p.1 : ℝ) ^ (-s) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
        linarith
      dsimp [gp]
      rw [show ((3 / 2 : ℝ) : ℂ) * ((((1 - (p.1 : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) - 1) =
          (((3 / 2 : ℝ) * ((1 - (p.1 : ℝ) ^ (-s))⁻¹ - 1) : ℝ) : ℂ) by push_cast; rfl]
      rw [show (1 : ℂ) + (((3 / 2 : ℝ) * ((1 - (p.1 : ℝ) ^ (-s))⁻¹ - 1) : ℝ) : ℂ) =
          (((1 + (3 / 2 : ℝ) * ((1 - (p.1 : ℝ) ^ (-s))⁻¹ - 1)) : ℝ) : ℂ) by push_cast; rfl]
      congr 1
      field_simp [hne]; ring
    have hfp_eq : ∀ p : Nat.Primes,
        1 + LSeries (fun m => (fSeq p.1 m : ℂ)) (s : ℂ) = (fp p : ℂ) := by
      intro p
      rw [lseries_fSeq_prime p.2 (by linarith : 0 < (s : ℂ).re)]
      dsimp [fp]
      rw [← ofReal_natCast p.1, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg p.1)]
      push_cast; rfl
    have hfp_hasProd : HasProd fp (riemannZeta (s : ℂ)).re := by
      have hz := riemannZeta_eulerProduct_hasProd hs_re
      have hre := (Complex.continuous_re.tendsto _).comp hz
      refine hre.congr fun t => ?_
      change (∏ p ∈ t, (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹).re = ∏ p ∈ t, fp p
      have hcast : ∏ p ∈ t, (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹ = ((∏ p ∈ t, fp p : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun p _ => ?_
        dsimp [fp]
        rw [← ofReal_natCast p.1, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg p.1)]
        push_cast; rfl
      rw [hcast, ofReal_re]
    set z : ℝ := (riemannZeta (s : ℂ)).re
    have hz_eq : riemannZeta (s : ℂ) = (z : ℂ) := by
      have hz := riemannZeta_eulerProduct_hasProd hs_re
      have him := (Complex.continuous_im.tendsto _).comp hz
      have hzero : (riemannZeta (s : ℂ)).im = 0 := by
        refine tendsto_nhds_unique him (tendsto_const_nhds.congr fun t => ?_)
        change 0 = (∏ p ∈ t, (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹).im
        have hcast : ∏ p ∈ t, (1 - (p.1 : ℂ) ^ (-(s : ℂ)))⁻¹ = ((∏ p ∈ t, fp p : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun p _ => ?_
          dsimp [fp]
          rw [← ofReal_natCast p.1, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg p.1)]
          push_cast; rfl
        rw [hcast, ofReal_im]
      exact Complex.ext rfl (by simp [hzero])
    have hz_pos : 0 < z := by
      have h1 : 1 ≤ z := ge_of_tendsto hfp_hasProd (Eventually.of_forall fun t =>
        Finset.one_le_prod fun p _ => hfp_pos p)
      linarith
    have hgp_ge : ∀ p : Nat.Primes, 1 ≤ gp p := fun p => by
      have h1 := hfp_pos p
      have h2 : 0 ≤ (p.1 : ℝ) ^ (-s) := by positivity
      dsimp [gp]
      nlinarith
    have hratio : ∀ p : Nat.Primes,
        Real.exp (-(2 / (p.1 : ℝ) ^ 2)) ≤ (gp p) ^ 2 / (fp p) ^ 3 ∧
        (gp p) ^ 2 / (fp p) ^ 3 ≤ 1 := by
      intro p
      set u : ℝ := (p.1 : ℝ) ^ (-s)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) _
      have hu_le : u ≤ 1 / 2 := by
        calc (p.1 : ℝ) ^ (-s)
            ≤ (2 : ℝ) ^ (-s) := by
              exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.2.two_le) (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have hu2_le : u ^ 2 ≤ 1 / (p.1 : ℝ) ^ 2 := by
        calc u ^ 2 = (p.1 : ℝ) ^ (-2 * s) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
          _ ≤ (p.1 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (by linarith)
          _ = 1 / (p.1 : ℝ) ^ 2 := by rw [Real.rpow_neg (by positivity)]; norm_cast; rw [one_div]
      have hne : 1 - u ≠ 0 := by linarith
      have hid : (gp p) ^ 2 / (fp p) ^ 3 = 1 - (3 / 4) * u ^ 2 - (1 / 4) * u ^ 3 := by
        dsimp [gp, fp]; field_simp [hne]; ring
      rw [hid]
      constructor
      · have h1 : 1 - u ^ 2 ≤ 1 - (3 / 4) * u ^ 2 - (1 / 4) * u ^ 3 := by nlinarith
        have h2 : 1 - 1 / (p.1 : ℝ) ^ 2 ≤ 1 - u ^ 2 := by linarith
        have h3 : Real.exp (-(2 / (p.1 : ℝ) ^ 2)) ≤ 1 - 1 / (p.1 : ℝ) ^ 2 := by
          set v : ℝ := 1 / (p.1 : ℝ) ^ 2
          have hv0 : 0 ≤ v := by positivity
          have hv1 : v ≤ 1 / 4 := by
            have : (4 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by
              have : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
              nlinarith
            exact one_div_le_one_div_of_le (by norm_num) this
          -- By convexity of exp, exp(-2v) ≤ 1 - v for 0 ≤ v ≤ 1/4 since exp(-1/2) ≤ 3/4.
          have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
            have h16 : (16 / 9 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hsq : (4 / 3 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by
              rw [← Real.exp_nat_mul]; norm_num; linarith
            have hpos_e : (4 / 3 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
            rw [Real.exp_neg]
            rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
          have ht : 4 * v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
            (show 0 ≤ 1 - 4 * v by linarith) (show 0 ≤ 4 * v by linarith) (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
          have heq_arg : 4 * v * -(1 / 2 : ℝ) = -(2 * v) := by ring
          rw [heq_arg] at hconv
          rw [show -(2 / (p.1 : ℝ) ^ 2) = -(2 * v) by dsimp [v]; ring]
          nlinarith
        exact h3.trans (h2.trans h1)
      · nlinarith
    have hprod_gp_bound : ∀ t : Finset Nat.Primes,
        c0 * (∏ p ∈ t, fp p) ^ 3 ≤ (∏ p ∈ t, gp p) ^ 2 ∧
        (∏ p ∈ t, gp p) ^ 2 ≤ (∏ p ∈ t, fp p) ^ 3 := by
      intro t
      have hfp_t_pos : 0 < (∏ p ∈ t, fp p) ^ 3 := by
        exact pow_pos (Finset.prod_pos fun p _ => by linarith [hfp_pos p]) 3
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      have hrat_eq : (∏ p ∈ t, (gp p) ^ 2) / (∏ p ∈ t, (fp p) ^ 3) =
          ∏ p ∈ t, (gp p) ^ 2 / (fp p) ^ 3 := (Finset.prod_div_distrib _ _).symm
      have hlo : c0 ≤ ∏ p ∈ t, (gp p) ^ 2 / (fp p) ^ 3 := by
        calc c0 = Real.exp (-(2 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)) := rfl
          _ ≤ Real.exp (-(2 * ∑ p ∈ t, 1 / (p.1 : ℝ) ^ 2)) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : ∑ p ∈ t, 1 / (p.1 : ℝ) ^ 2 =
                  ∑ n ∈ t.image Subtype.val, 1 / (n : ℝ) ^ 2 :=
                (Finset.sum_image (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)
                  (fun _ _ _ _ h => Subtype.ext h)).symm
              rw [h1]
              linarith [hsq_sum.sum_le_tsum (t.image Subtype.val) (fun n _ => by positivity)]
          _ = ∏ p ∈ t, Real.exp (-(2 / (p.1 : ℝ) ^ 2)) := by
              rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              congr 1; refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ ∏ p ∈ t, (gp p) ^ 2 / (fp p) ^ 3 :=
              Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => (hratio p).1)
      have hhi : ∏ p ∈ t, (gp p) ^ 2 / (fp p) ^ 3 ≤ 1 :=
        Finset.prod_le_one (fun p _ => div_nonneg (sq_nonneg _) (pow_nonneg (by linarith [hfp_pos p]) 3))
          (fun p _ => (hratio p).2)
      rw [← hrat_eq] at hlo hhi
      constructor
      · exact (le_div_iff₀ (Finset.prod_pos fun p _ => pow_pos (by linarith [hfp_pos p]) 3)).mp hlo
      · exact (div_le_one (Finset.prod_pos fun p _ => pow_pos (by linarith [hfp_pos p]) 3)).mp hhi
    -- Prove gp is Multipliable (monotone bounded partial products).
    have hbdd_gp : BddAbove (Set.range fun t : Finset Nat.Primes => ∏ p ∈ t, gp p) := by
      refine ⟨Real.sqrt (z ^ 3), ?_⟩
      rintro _ ⟨t, rfl⟩
      have h1 := (hprod_gp_bound t).2
      have h2 : ∏ p ∈ t, fp p ≤ z := by
        have hev : ∀ u : Finset Nat.Primes, t ⊆ u → ∏ p ∈ t, fp p ≤ ∏ p ∈ u, fp p := fun u htu => by
          calc ∏ p ∈ t, fp p
              ≤ (∏ p ∈ t, fp p) * ∏ p ∈ u \ t, fp p :=
                le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => by linarith [hfp_pos p])
                  (Finset.one_le_prod fun p _ => hfp_pos p)
            _ = ∏ p ∈ u, fp p := by
                rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset htu]
        exact ge_of_tendsto hfp_hasProd (Filter.eventually_atTop.mpr ⟨t, hev⟩)
      have h3 : (∏ p ∈ t, gp p) ^ 2 ≤ z ^ 3 :=
        h1.trans (pow_le_pow_left₀ (Finset.prod_nonneg fun p _ => by linarith [hfp_pos p]) h2 3)
      rw [Real.le_sqrt (Finset.prod_nonneg fun p _ => by linarith [hgp_ge p]) (by positivity)]
      exact h3
    have hgp_hasProd : ∃ y : ℝ, HasProd gp y := by
      refine ⟨sSup (Set.range fun t : Finset Nat.Primes => ∏ p ∈ t, gp p), ?_⟩
      set y := sSup (Set.range fun t : Finset Nat.Primes => ∏ p ∈ t, gp p)
      rw [HasProd, show (SummationFilter.unconditional Nat.Primes).filter = atTop from rfl,
        Metric.tendsto_atTop]
      intro ε hε
      have hlt : y - ε < y := by linarith
      obtain ⟨_, ⟨t0, rfl⟩, ht0⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
      refine ⟨t0, fun t ht => ?_⟩
      have hmono : ∏ p ∈ t0, gp p ≤ ∏ p ∈ t, gp p := by
        calc ∏ p ∈ t0, gp p
            ≤ (∏ p ∈ t0, gp p) * ∏ p ∈ t \ t0, gp p :=
              le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => by linarith [hgp_ge p])
                (Finset.one_le_prod fun p _ => hgp_ge p)
          _ = ∏ p ∈ t, gp p := by
              rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht]
      have hle_y : ∏ p ∈ t, gp p ≤ y := le_csSup hbdd_gp ⟨t, rfl⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨y, hy_hasProd⟩ := hgp_hasProd
    have hy_pos : 0 < y := by
      have : 1 ≤ y := ge_of_tendsto hy_hasProd (Eventually.of_forall fun t =>
        Finset.one_le_prod fun p _ => hgp_ge p)
      linarith
    have hH_val : H (s : ℂ) = (y : ℂ) := by
      rw [hH_eq (s : ℂ) hs_re]
      have hc_hp : HasProd (fun n : ℕ => 1 + LSeries (fun m => (gSeq n m : ℂ)) (s : ℂ)) (y : ℂ) := by
        rw [← (Function.Injective.hasProd_iff Subtype.val_injective (fun n hn => by
          have hnp : ¬ n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩
          rw [lseries_gSeq_eq, lseries_fSeq_not_prime hnp]; simp))]
        have hcomp : HasProd (fun p : Nat.Primes => (gp p : ℂ)) (y : ℂ) :=
          ((Complex.continuous_ofReal.tendsto y).comp hy_hasProd).congr fun t =>
            (Complex.ofReal_prod t gp)
        exact hcomp.congr_fun fun p => hgp_eq p
      exact hc_hp.tprod_eq
    have hlo_y : c0 * z ^ 3 ≤ y ^ 2 :=
      le_of_tendsto_of_tendsto ((hfp_hasProd.pow 3).const_mul c0) (hy_hasProd.pow 2)
        (Eventually.of_forall fun t => by
          dsimp only; rw [Finset.prod_pow, Finset.prod_pow]; exact (hprod_gp_bound t).1)
    have hhi_y : y ^ 2 ≤ z ^ 3 :=
      le_of_tendsto_of_tendsto (hy_hasProd.pow 2) (hfp_hasProd.pow 3)
        (Eventually.of_forall fun t => by
          dsimp only; rw [Finset.prod_pow, Finset.prod_pow]; exact (hprod_gp_bound t).2)
    exact ⟨y, hH_val, hy_pos, z, hz_eq, hz_pos, hlo_y, hhi_y⟩
  -- For real s sufficiently close to 1 (s > 1), c0/2 ≤ ‖(s - 1)^3 * (H s)^2‖ ≤ 2.
  have hres_r : Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re) (𝓝[>] 1) (𝓝 1) := by
    have hsub : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast (ne_of_gt hs.out))
    have := (Complex.continuous_re.tendsto 1).comp (riemannZeta_residue_one.comp hsub)
    refine this.congr fun s => ?_
    simp [mul_re]
  have hnorm_bounds : ∀ᶠ s : ℝ in 𝓝[>] 1,
      c0 / 2 ≤ ‖((s : ℂ) - 1) ^ 3 * (H (s : ℂ)) ^ 2‖ ∧
      ‖((s : ℂ) - 1) ^ 3 * (H (s : ℂ)) ^ 2‖ ≤ 2 := by
    have hpow : Tendsto (fun s : ℝ => ((s - 1) * (riemannZeta (s : ℂ)).re) ^ 3) (𝓝[>] 1) (𝓝 1) := by
      simpa using hres_r.pow 3
    filter_upwards [self_mem_nhdsWithin,
      hpow.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
      with s hs hIoo
    have hs1r : (1 : ℝ) < s := hs.out
    obtain ⟨y, hHy, hy_pos, z, hζz, hz_pos, hlo, hhi⟩ := hbound s hs1r
    have hnorm_eq : ‖((s : ℂ) - 1) ^ 3 * (H (s : ℂ)) ^ 2‖ = (s - 1) ^ 3 * y ^ 2 := by
      rw [hHy]
      have : ((s : ℂ) - 1) ^ 3 * (y : ℂ) ^ 2 = (((s - 1) ^ 3 * y ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg y))]
    have hcube : ((s - 1) * (riemannZeta (s : ℂ)).re) ^ 3 = (s - 1) ^ 3 * z ^ 3 := by
      rw [hζz, ofReal_re]; ring
    rw [hnorm_eq]
    have hs1 : 0 < (s - 1) ^ 3 := pow_pos (sub_pos.mpr hs1r) 3
    rw [hcube] at hIoo
    constructor <;> nlinarith [hIoo.1, hIoo.2]
  -- Compare with meromorphicOrderAt H 1.
  have hne_top : meromorphicOrderAt H 1 ≠ ⊤ := by
    intro htop
    have hzero := meromorphicOrderAt_eq_top_iff.mp htop
    have hzero_r : ∀ᶠ s : ℝ in 𝓝[>] 1, H (s : ℂ) = 0 := by
      have hsub : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
           by filter_upwards [self_mem_nhdsWithin] with s hs
              exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast (ne_of_gt hs.out))⟩
      exact hsub.eventually hzero
    obtain ⟨s, hs_b, hs_0⟩ := (hnorm_bounds.and hzero_r).exists
    rw [hs_0] at hs_b
    simp at hs_b
    linarith
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
  obtain ⟨h, hh_an, hh_ne, hh_eq⟩ := (meromorphicOrderAt_eq_int_iff hH_at).mp hm.symm
  have hh_eq_r : ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖((s : ℂ) - 1) ^ 3 * (H (s : ℂ)) ^ 2‖ = (s - 1) ^ (3 + 2 * m) * ‖h (s : ℂ) ^ 2‖ := by
    have hsub : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with s hs
            exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast (ne_of_gt hs.out))⟩
    filter_upwards [self_mem_nhdsWithin, hsub.eventually hh_eq] with s hs heq
    have hs1 : (0 : ℝ) < s - 1 := sub_pos.mpr hs.out
    have hs_ne : (s : ℂ) - 1 ≠ 0 := by exact_mod_cast hs1.ne'
    rw [heq, smul_eq_mul, mul_pow, ← mul_assoc,
      show ((s : ℂ) - 1) ^ 3 * (((s : ℂ) - 1) ^ m) ^ 2 = ((s : ℂ) - 1) ^ (3 + 2 * m) by
        rw [← zpow_natCast ((s : ℂ) - 1) 3, ← zpow_natCast (((s : ℂ) - 1) ^ m) 2,
            ← zpow_mul, ← zpow_add₀ hs_ne]; congr 1; ring]
    rw [norm_mul, norm_zpow, show ‖(s : ℂ) - 1‖ = s - 1 by
      rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg hs1.le]]
  have hh_tend : Tendsto (fun s : ℝ => ‖h (s : ℂ) ^ 2‖) (𝓝[>] 1) (𝓝 (‖h 1 ^ 2‖)) := by
    have hc : ContinuousAt (fun s : ℝ => ‖h (s : ℂ) ^ 2‖) (1 : ℝ) :=
      ((hh_an.continuousAt.comp_of_eq (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))) rfl).pow 2).norm
    exact hc.continuousWithinAt.tendsto
  have hh_pos : 0 < ‖h 1 ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hh_ne)
  have hodd : 3 + 2 * m ≠ 0 := by omega
  rcases lt_or_gt_of_ne hodd with hneg | hpos
  · -- Negative odd order: norm tends to +∞, contradicting ≤ 2.
    have hz_atTop : Tendsto (fun s : ℝ => (s - 1) ^ (3 + 2 * m)) (𝓝[>] 1) atTop := by
      have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by have hc : Continuous (fun s : ℝ => s - 1) := by fun_prop
              simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
           by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs.out⟩
      have hneg' : ∃ k : ℕ, 0 < k ∧ 3 + 2 * m = -(k : ℤ) := ⟨(-(3 + 2 * m)).toNat, by omega, by omega⟩
      obtain ⟨k, hk, heq_k⟩ := hneg'
      rw [heq_k]
      have : (fun s : ℝ => (s - 1) ^ (-(k : ℤ))) = (fun s : ℝ => ((s - 1) ^ k)⁻¹) := by
        ext s; rw [zpow_neg, zpow_natCast]
      rw [this]
      have h0 : Tendsto (fun s : ℝ => (s - 1) ^ k) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by have := (h1.mono_right nhdsWithin_le_nhds).pow k; simpa [hk.ne'] using this,
           by filter_upwards [self_mem_nhdsWithin] with s hs; exact pow_pos (sub_pos.mpr hs.out) k⟩
      exact tendsto_inv_nhdsGT_zero.comp h0
    have htop := Filter.Tendsto.atTop_mul_pos hh_pos hz_atTop hh_tend
    have htop' := htop.congr' (by filter_upwards [hh_eq_r] with s hs; exact hs.symm)
    obtain ⟨s, hs_gt, hs_b⟩ := ((htop'.eventually_gt_atTop 2).and hnorm_bounds).exists
    linarith [hs_b.2]
  · -- Positive odd order: norm tends to 0, contradicting ≥ c0/2.
    have hz_zero : Tendsto (fun s : ℝ => (s - 1) ^ (3 + 2 * m)) (𝓝[>] 1) (𝓝 0) := by
      have hpos' : ∃ k : ℕ, 0 < k ∧ 3 + 2 * m = (k : ℤ) := ⟨(3 + 2 * m).toNat, by omega, by omega⟩
      obtain ⟨k, hk, heq_k⟩ := hpos'
      rw [heq_k]
      have : (fun s : ℝ => (s - 1) ^ (k : ℤ)) = (fun s : ℝ => (s - 1) ^ k) := by
        ext s; exact zpow_natCast _ _
      rw [this]
      have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hc : Continuous (fun s : ℝ => s - 1) := by fun_prop
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [hk.ne'] using h1.pow k
    have hzero := (hz_zero.mul hh_tend).congr' (by filter_upwards [hh_eq_r] with s hs; exact hs.symm)
    rw [zero_mul] at hzero
    obtain ⟨s, hs_lt, hs_b⟩ := ((hzero.eventually (gt_mem_nhds (by linarith : 0 < c0 / 2))).and hnorm_bounds).exists
    linarith [hs_b.1]

end OMA.Mo199898C2

open OMA.S_mo_199898_c2 OMA.Mo199898C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199898_c2.main) := fun h =>
  not_continuesPast_gSeq (h fSeq gSeq fSeq_nonneg gSeq_nonneg
    ⟨1, fun _ hs => fun n => ⟨lseriesSummable_fSeq_all (by linarith) n,
      lseriesSummable_gSeq_all (by linarith) n⟩⟩
    equivalent_fg 1 isGLB_fSeq continuesPast_fSeq)
