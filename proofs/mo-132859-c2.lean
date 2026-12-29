import OMAStatements.S_mo_132859_c2

namespace OMA.P_mo_132859_c2

private lemma norm_ofReal_lt_one {r : ℝ} : ‖(r : ℂ)‖ < 1 ↔ |r| < 1 := by
  simp [Complex.norm_real]

private lemma norm_mk_lt_one_iff {u v : ℝ} :
    ‖(⟨u, v⟩ : ℂ)‖ < 1 ↔ u ^ 2 + v ^ 2 < 1 := by
  have hsq : ‖(⟨u, v⟩ : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]
  constructor
  · intro h
    nlinarith [norm_nonneg (⟨u, v⟩ : ℂ)]
  · intro h
    nlinarith [norm_nonneg (⟨u, v⟩ : ℂ)]

private lemma monic_quad_iff (b c : ℝ) :
    (∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      |c| < 1 ∧ |b| < 1 + c := by
  by_cases hd : 0 ≤ b ^ 2 - 4 * c
  · set s : ℝ := Real.sqrt (b ^ 2 - 4 * c)
    have hs : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hd
    set r₁ : ℝ := (-b + s) / 2
    set r₂ : ℝ := (-b - s) / 2
    have hsum : r₁ + r₂ = -b := by dsimp [r₁, r₂]; ring
    have hprod : r₁ * r₂ = c := by dsimp [r₁, r₂]; nlinarith [hs]
    have hfac : ∀ z : ℂ,
        z ^ 2 + (b : ℂ) * z + (c : ℂ) = (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) := by
      intro z
      have hb : (b : ℂ) = -(r₁ : ℂ) - (r₂ : ℂ) := by
        exact_mod_cast (by linarith [hsum] : b = -r₁ - r₂)
      have hc : (c : ℂ) = (r₁ : ℂ) * (r₂ : ℂ) := by exact_mod_cast hprod.symm
      rw [hb, hc]
      ring
    have hroots :
        (∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
          |r₁| < 1 ∧ |r₂| < 1 := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · exact norm_ofReal_lt_one.mp (h r₁ (by rw [hfac]; simp))
        · exact norm_ofReal_lt_one.mp (h r₂ (by rw [hfac]; simp))
      · rintro ⟨h1, h2⟩ z hz
        rw [hfac, mul_eq_zero] at hz
        rcases hz with h | h
        · rw [sub_eq_zero.mp h]
          exact norm_ofReal_lt_one.mpr h1
        · rw [sub_eq_zero.mp h]
          exact norm_ofReal_lt_one.mpr h2
    rw [hroots]
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_lt] at h1 h2 ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith [hprod]
      · nlinarith [hprod]
      · rw [abs_lt]
        constructor <;> nlinarith [hsum, hprod]
    · rintro ⟨hc, hb⟩
      simp only [abs_lt] at hc hb ⊢
      have hp1 : 0 < (1 - r₁) * (1 - r₂) := by nlinarith [hsum, hprod]
      have hp2 : 0 < (1 + r₁) * (1 + r₂) := by nlinarith [hsum, hprod]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hprod, hp1, hp2]
  · push Not at hd
    set u : ℝ := -b / 2
    set v : ℝ := Real.sqrt (4 * c - b ^ 2) / 2
    have hvpos : 0 < v := by
      dsimp [v]
      have : 0 < 4 * c - b ^ 2 := by linarith
      positivity
    have hvsq : v ^ 2 = (4 * c - b ^ 2) / 4 := by
      dsimp [v]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      ring
    have hb : b = -2 * u := by dsimp [u]; ring
    have hc : c = u ^ 2 + v ^ 2 := by dsimp [u]; linarith [hvsq]
    let w₁ : ℂ := ⟨u, v⟩
    let w₂ : ℂ := ⟨u, -v⟩
    have hfac : ∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = (z - w₁) * (z - w₂) := by
      intro z
      have hws : w₁ + w₂ = -(b : ℂ) := by
        rw [hb]; push_cast; apply Complex.ext <;> simp [w₁, w₂]
        ring
      have hwp : w₁ * w₂ = (c : ℂ) := by
        rw [hc]; push_cast; apply Complex.ext <;> simp [w₁, w₂, pow_two]
        ring
      rw [← hwp]
      have hb' : (b : ℂ) = -(w₁ + w₂) := by
        rw [hws, neg_neg]
      rw [hb']
      ring
    have hw1 : ‖w₁‖ < 1 ↔ c < 1 := by
      rw [norm_mk_lt_one_iff, ← hc]
    have hw2 : ‖w₂‖ < 1 ↔ c < 1 := by
      rw [norm_mk_lt_one_iff]
      simp only [neg_sq]
      rw [← hc]
    constructor
    · intro h
      have hclt : c < 1 := hw1.mp (h w₁ (by rw [hfac]; simp))
      have hcpos : 0 < c := by nlinarith [hc, hvpos]
      refine ⟨abs_lt.mpr ⟨by linarith, hclt⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · nlinarith [hb, hc, hvpos]
      · nlinarith [hb, hc, hvpos]
    · rintro ⟨hcabs, _⟩ z hz
      have hclt : c < 1 := (abs_lt.mp hcabs).2
      rw [hfac, mul_eq_zero] at hz
      rcases hz with h | h
      · rw [sub_eq_zero.mp h]
        exact hw1.mpr hclt
      · rw [sub_eq_zero.mp h]
        exact hw2.mpr hclt

private lemma quad_iff (a₂ a₁ a₀ : ℝ) (ha₂ : a₂ ≠ 0) :
    (∀ z : ℂ, (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
      |a₀| < |a₂| ∧ |a₁| < |a₂ + a₀| := by
  have ha₂c : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂
  have ha₂pos : 0 < |a₂| := abs_pos.mpr ha₂
  have heq :
      (∀ z : ℂ, (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        (∀ z : ℂ, z ^ 2 + ((a₁ / a₂ : ℝ) : ℂ) * z + ((a₀ / a₂ : ℝ) : ℂ) = 0 → ‖z‖ < 1) := by
    refine forall_congr' fun z => ?_
    have hmul :
        (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) =
          (a₂ : ℂ) * (z ^ 2 + ((a₁ / a₂ : ℝ) : ℂ) * z + ((a₀ / a₂ : ℝ) : ℂ)) := by
      push_cast
      field_simp [ha₂c]
    rw [hmul, mul_eq_zero, or_iff_right ha₂c]
  rw [heq, monic_quad_iff]
  have h1 : |a₀ / a₂| < 1 ↔ |a₀| < |a₂| := by
    rw [abs_div, div_lt_one ha₂pos]
  have h2 : |a₀| < |a₂| → (|a₁ / a₂| < 1 + a₀ / a₂ ↔ |a₁| < |a₂ + a₀|) := by
    intro h0
    have hpos : 0 < 1 + a₀ / a₂ := by
      have : -1 < a₀ / a₂ := (abs_lt.mp (h1.mpr h0)).1
      linarith
    have hmul : |a₂| * (1 + a₀ / a₂) = |a₂ + a₀| := by
      have hsign : |a₂| * (1 + a₀ / a₂) = |(a₂ : ℝ)| * |1 + a₀ / a₂| := by
        rw [abs_of_pos hpos]
      rw [hsign, ← abs_mul]
      congr 1
      field_simp [ha₂]
    rw [abs_div, div_lt_iff₀ ha₂pos, mul_comm, hmul]
  constructor
  · rintro ⟨hc, hb⟩
    have hc' := h1.mp hc
    exact ⟨hc', (h2 hc').mp hb⟩
  · rintro ⟨hc, hb⟩
    exact ⟨h1.mpr hc, (h2 hc).mpr hb⟩

private lemma exists_real_root_monic_cubic (a b c : ℝ) :
    ∃ r : ℝ, r ^ 3 + a * r ^ 2 + b * r + c = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + a * x ^ 2 + b * x + c
  have hcont : Continuous f := by fun_prop
  set M : ℝ := 1 + |a| + |b| + |c|
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hM2 : M ≤ M ^ 2 := by nlinarith [hM1]
  have hMsq1 : 1 ≤ M ^ 2 := by nlinarith [hM1]
  have hf_pos : 0 ≤ f M := by
    have ha : -(|a| * M ^ 2) ≤ a * M ^ 2 := by
      nlinarith [neg_abs_le a, sq_nonneg M]
    have hb : -(|b| * M) ≤ b * M := by
      nlinarith [neg_abs_le b, hM1]
    have hc : -|c| ≤ c := neg_abs_le c
    have hid : M ^ 3 - |a| * M ^ 2 - |b| * M - |c| =
        M ^ 2 + |b| * (M ^ 2 - M) + |c| * (M ^ 2 - 1) := by
      dsimp [M]; ring
    have hnn : 0 ≤ M ^ 2 + |b| * (M ^ 2 - M) + |c| * (M ^ 2 - 1) := by
      have : 0 ≤ M ^ 2 - M := by linarith
      have : 0 ≤ M ^ 2 - 1 := by linarith
      positivity
    dsimp [f]
    linarith
  have hf_neg : f (-M) ≤ 0 := by
    have ha : a * M ^ 2 ≤ |a| * M ^ 2 := by
      nlinarith [le_abs_self a, sq_nonneg M]
    have hb : -(b * M) ≤ |b| * M := by
      nlinarith [neg_le_abs b, hM1]
    have hc : c ≤ |c| := le_abs_self c
    have hid : -M ^ 3 + |a| * M ^ 2 + |b| * M + |c| =
        -(M ^ 2 + |b| * (M ^ 2 - M) + |c| * (M ^ 2 - 1)) := by
      dsimp [M]; ring
    have hnn : 0 ≤ M ^ 2 + |b| * (M ^ 2 - M) + |c| * (M ^ 2 - 1) := by
      have : 0 ≤ M ^ 2 - M := by linarith
      have : 0 ≤ M ^ 2 - 1 := by linarith
      positivity
    dsimp [f]
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-M)) (f M) := ⟨hf_neg, hf_pos⟩
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
  exact ⟨r, hr⟩

private lemma cubic_factor_abs_lt_one_imp_pos {r p q : ℝ}
    (hr : |r| < 1) (hq : |q| < 1) (hp : |p| < 1 + q) :
    |-r * q| < 1 ∧
      |(p - r) + (-r * q)| < |1 + (q - r * p)| ∧
      |(-r * q) * (p - r) - (q - r * p)| < 1 - (-r * q) ^ 2 := by
  rw [abs_lt] at hr hq hp
  have h1q_pos : 0 < 1 + q := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1p_pos : 0 < 1 + q + p := by linarith
  have h1mp_pos : 0 < 1 + q - p := by linarith
  have hrq1 : 0 < 1 + r * q := by nlinarith
  have hrq2 : 0 < 1 - r * q := by nlinarith
  have hA : 0 < 1 + (q - r * p) + ((p - r) + (-r * q)) := by
    have : 1 + (q - r * p) + ((p - r) + (-r * q)) = (1 - r) * (1 + q + p) := by ring
    rw [this]; nlinarith
  have hB : 0 < 1 + (q - r * p) - ((p - r) + (-r * q)) := by
    have : 1 + (q - r * p) - ((p - r) + (-r * q)) = (1 + r) * (1 + q - p) := by ring
    rw [this]; nlinarith
  have h1b_pos : 0 < 1 + (q - r * p) := by linarith
  have hC : 0 < 1 - (-r * q) ^ 2 + ((-r * q) * (p - r) - (q - r * p)) := by
    have hid :
        2 * (1 + q) * (1 - (-r * q) ^ 2 + ((-r * q) * (p - r) - (q - r * p))) =
          (1 - q) * ((1 + q + p) * (1 + r) * (1 + r * q) +
            (1 + q - p) * (1 - r) * (1 - r * q)) := by ring
    have hrhs : 0 < (1 - q) * ((1 + q + p) * (1 + r) * (1 + r * q) +
        (1 + q - p) * (1 - r) * (1 - r * q)) := by positivity
    nlinarith [hid, hrhs, h1q_pos]
  have hD : 0 < 1 - (-r * q) ^ 2 - ((-r * q) * (p - r) - (q - r * p)) := by
    have hid :
        2 * (1 + q) * (1 - (-r * q) ^ 2 - ((-r * q) * (p - r) - (q - r * p))) =
          (1 + q) * ((1 + q + p) * (1 - r) * (1 + r * q) +
            (1 + q - p) * (1 + r) * (1 - r * q)) := by ring
    have hrhs : 0 < (1 + q) * ((1 + q + p) * (1 - r) * (1 + r * q) +
        (1 + q - p) * (1 + r) * (1 - r * q)) := by positivity
    nlinarith [hid, hrhs, h1q_pos]
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rw [abs_of_pos h1b_pos, abs_lt]
  constructor <;> linarith

private lemma r_lt_one_of_nonneg {r p q : ℝ} (hr0 : 0 ≤ r)
    (hc : |-r * q| < 1)
    (h12 : |(p - r) + (-r * q)| < |1 + (q - r * p)|)
    (h34 : |(-r * q) * (p - r) - (q - r * p)| < 1 - (-r * q) ^ 2) :
    r < 1 := by
  by_contra hge
  push Not at hge
  have hsq12 : ((p - r) + (-r * q)) ^ 2 < (1 + (q - r * p)) ^ 2 := by
    exact sq_lt_sq.mpr h12
  have hprod : 0 < (1 - r ^ 2) * ((1 + q) ^ 2 - p ^ 2) := by
    have : (1 - r ^ 2) * ((1 + q) ^ 2 - p ^ 2) =
        (1 + (q - r * p)) ^ 2 - ((p - r) + (-r * q)) ^ 2 := by ring
    linarith
  have hr1 : 1 < r := by
    rcases eq_or_lt_of_le hge with rfl | h
    · norm_num at hprod
    · exact h
  have hclt := abs_lt.mp hc
  have hq : |q| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have h1q : 0 < 1 + q := by linarith [(abs_lt.mp hq).1]
  have h1mq : 0 < 1 - q := by linarith [(abs_lt.mp hq).2]
  have hp2 : (1 + q) ^ 2 < p ^ 2 := by
    have h1mr2 : 1 - r ^ 2 < 0 := by nlinarith
    by_contra hn
    push Not at hn
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h1mr2.le (by linarith)) hprod
  have h3 := (abs_lt.mp h34).1
  have h4 := (abs_lt.mp h34).2
  have h3' : 0 < (1 - q) * (1 + r ^ 2 * q + r * p) := by linarith
  have h4' : 0 < (1 + q) * (1 - r ^ 2 * q) - r * p * (1 - q) := by linarith
  have hpor : 1 + q < p ∨ p < -(1 + q) := by
    by_contra hn
    push Not at hn
    nlinarith [hn.1, hn.2, hp2]
  rcases hpor with hpg | hpl
  · have hdiff :
        (1 + q) * (1 - r) * (1 + r * q) -
          ((1 + q) * (1 - r ^ 2 * q) - r * p * (1 - q)) =
          (1 - q) * r * (p - (1 + q)) := by ring
    have hdp : 0 < (1 - q) * r * (p - (1 + q)) :=
      mul_pos (mul_pos h1mq (by linarith)) (by linarith)
    have hneg : (1 + q) * (1 - r) * (1 + r * q) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1q (by linarith)) (by linarith [hclt.2])
    linarith
  · have hdiff :
        (1 - q) * (1 - r) * (1 - r * q) -
          (1 - q) * (1 + r ^ 2 * q + r * p) =
          (1 - q) * r * (-(1 + q) - p) := by ring
    have hdp : 0 < (1 - q) * r * (-(1 + q) - p) :=
      mul_pos (mul_pos h1mq (by linarith)) (by linarith)
    have hneg : (1 - q) * (1 - r) * (1 - r * q) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1mq (by linarith)) (by linarith [hclt.1])
    linarith

private lemma cubic_factor_iff (r p q : ℝ) :
    (|r| < 1 ∧ |q| < 1 ∧ |p| < 1 + q) ↔
      (|-r * q| < 1 ∧
        |(p - r) + (-r * q)| < |1 + (q - r * p)| ∧
        |(-r * q) * (p - r) - (q - r * p)| < 1 - (-r * q) ^ 2) := by
  constructor
  · rintro ⟨hr, hq, hp⟩
    exact cubic_factor_abs_lt_one_imp_pos hr hq hp
  · rintro ⟨hc, h12, h34⟩
    have hr : |r| < 1 := by
      rcases le_total 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0]
        exact r_lt_one_of_nonneg hr0 hc h12 h34
      · rw [abs_of_nonpos hr0]
        apply r_lt_one_of_nonneg (p := -p) (q := q) (by linarith)
        · have : -(-r) * q = -(-r * q) := by ring
          rw [this, abs_neg]; exact hc
        · have h1 : (-p - -r) + (-(-r) * q) = -((p - r) + (-r * q)) := by ring
          have h2 : 1 + (q - -r * -p) = 1 + (q - r * p) := by ring
          rw [h1, h2, abs_neg]; exact h12
        · have h1 : (-(-r) * q) * (-p - -r) - (q - -r * -p) =
              (-r * q) * (p - r) - (q - r * p) := by ring
          have h2 : 1 - (-(-r) * q) ^ 2 = 1 - (-r * q) ^ 2 := by ring
          rw [h1, h2]; exact h34
    have hsq12 : ((p - r) + (-r * q)) ^ 2 < (1 + (q - r * p)) ^ 2 :=
      sq_lt_sq.mpr h12
    have hprod : 0 < (1 - r ^ 2) * ((1 + q) ^ 2 - p ^ 2) := by
      have : (1 - r ^ 2) * ((1 + q) ^ 2 - p ^ 2) =
          (1 + (q - r * p)) ^ 2 - ((p - r) + (-r * q)) ^ 2 := by ring
      linarith
    have h1mr2 : 0 < 1 - r ^ 2 := by
      have := abs_lt.mp hr
      nlinarith
    have hp2 : p ^ 2 < (1 + q) ^ 2 := by nlinarith
    have hclt := abs_lt.mp hc
    have h3 : 0 < (1 - q) * (1 + r ^ 2 * q + r * p) := by linarith [(abs_lt.mp h34).1]
    have h4 : 0 < (1 + q) * (1 - r ^ 2 * q) - r * p * (1 - q) := by linarith [(abs_lt.mp h34).2]
    have hrabs : |r| < 1 := hr
    have h1q_pos : 0 < 1 + q := by
      by_contra hle
      push Not at hle
      have hne : 1 + q ≠ 0 := by intro he; rw [he] at hp2; nlinarith [sq_nonneg p]
      have hneg : 1 + q < 0 := lt_of_le_of_ne hle hne
      have h1mq_pos : 0 < 1 - q := by linarith
      have hp_abs : |p| < -(1 + q) := by
        exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      have hrp : -r * p ≤ |r| * (-(1 + q)) := by
        calc -r * p ≤ |-r * p| := le_abs_self _
          _ = |r| * |p| := by rw [abs_mul, abs_neg]
          _ ≤ |r| * (-(1 + q)) := mul_le_mul_of_nonneg_left hp_abs.le (abs_nonneg r)
      have hrq_abs : -1 < |r| * q := by
        have h : |(|r| * q)| < 1 := by
          rw [abs_mul, abs_abs]
          simpa [abs_mul, abs_neg] using hc
        exact (abs_lt.mp h).1
      have hbound :
          (1 + q) * (1 - r ^ 2 * q) - r * p * (1 - q) ≤
            (1 + q) * (1 - |r|) * (1 + |r| * q) := by
        have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
        rw [hr2]
        have hdiff :
            (1 + q) * (1 - |r|) * (1 + |r| * q) -
              ((1 + q) * (1 - |r| ^ 2 * q) - r * p * (1 - q)) =
              (1 - q) * (|r| * (-(1 + q)) - (-r * p)) := by ring
        have hnn : 0 ≤ (1 - q) * (|r| * (-(1 + q)) - (-r * p)) :=
          mul_nonneg h1mq_pos.le (by linarith)
        linarith
      have hrhs_neg : (1 + q) * (1 - |r|) * (1 + |r| * q) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by linarith)) (by linarith)
      linarith
    have hp_abs : |p| < 1 + q := by
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have h1mq_pos : 0 < 1 - q := by
      by_contra hle
      push Not at hle
      have hfac_neg : 1 + r ^ 2 * q + r * p < 0 := by
        by_contra hn
        push Not at hn
        exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle hn) h3
      have hrp : -r * p ≤ |r| * (1 + q) := by
        calc -r * p ≤ |-r * p| := le_abs_self _
          _ = |r| * |p| := by rw [abs_mul, abs_neg]
          _ ≤ |r| * (1 + q) := mul_le_mul_of_nonneg_left hp_abs.le (abs_nonneg r)
      have hrq_abs : |r| * q < 1 := by
        have h : |(|r| * q)| < 1 := by
          rw [abs_mul, abs_abs]
          simpa [abs_mul, abs_neg] using hc
        exact (abs_lt.mp h).2
      have hbound :
          (1 - |r|) * (1 - |r| * q) ≤ 1 + r ^ 2 * q + r * p := by
        have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
        rw [hr2]
        have hdiff :
            1 + |r| ^ 2 * q + r * p - (1 - |r|) * (1 - |r| * q) =
              |r| * (1 + q) - (-r * p) := by ring
        linarith
      have hlhs_pos : 0 < (1 - |r|) * (1 - |r| * q) :=
        mul_pos (by linarith) (by linarith)
      linarith
    exact ⟨hrabs, abs_lt.mpr ⟨by linarith, by linarith⟩, hp_abs⟩

private lemma monic_cubic_iff (a b c : ℝ) :
    (∀ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      |c| < 1 ∧ |a + c| < |1 + b| ∧ |c * a - b| < 1 - c ^ 2 := by
  obtain ⟨r, hr⟩ := exists_real_root_monic_cubic a b c
  set p : ℝ := a + r
  set q : ℝ := b + r * p
  have ha : a = p - r := by dsimp [p]; ring
  have hb : b = q - r * p := by dsimp [q, p]; ring
  have hc : c = -r * q := by dsimp [q, p]; linarith [hr]
  have hfac : ∀ z : ℂ,
      z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) =
        (z - (r : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    intro z
    rw [ha, hb, hc]
    push_cast
    ring
  have hsplit :
      (∀ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
        |r| < 1 ∧ (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) := by
    constructor
    · intro h
      refine ⟨norm_ofReal_lt_one.mp (h r (by rw [hfac]; simp)), fun z hz => ?_⟩
      exact h z (by rw [hfac, hz, mul_zero])
    · rintro ⟨hr1, hq⟩ z hz
      rw [hfac, mul_eq_zero] at hz
      rcases hz with h | h
      · rw [sub_eq_zero.mp h]
        exact norm_ofReal_lt_one.mpr hr1
      · exact hq z h
  rw [hsplit, monic_quad_iff, ha, hb, hc]
  exact cubic_factor_iff r p q

private lemma cubic_iff (a₃ a₂ a₁ a₀ : ℝ) (ha₃ : a₃ ≠ 0) :
    (∀ z : ℂ,
      (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
      |a₀| < |a₃| ∧ |a₂ + a₀| < |a₃ + a₁| ∧ |a₀ * a₂ - a₁ * a₃| < a₃ ^ 2 - a₀ ^ 2 := by
  have ha₃c : (a₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₃
  have ha₃pos : 0 < |a₃| := abs_pos.mpr ha₃
  have ha₃sq : 0 < a₃ ^ 2 := sq_pos_of_ne_zero ha₃
  have heq :
      (∀ z : ℂ,
        (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
      (∀ z : ℂ,
        z ^ 3 + ((a₂ / a₃ : ℝ) : ℂ) * z ^ 2 + ((a₁ / a₃ : ℝ) : ℂ) * z + ((a₀ / a₃ : ℝ) : ℂ) = 0 →
          ‖z‖ < 1) := by
    refine forall_congr' fun z => ?_
    have hmul :
        (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) =
          (a₃ : ℂ) *
            (z ^ 3 + ((a₂ / a₃ : ℝ) : ℂ) * z ^ 2 +
              ((a₁ / a₃ : ℝ) : ℂ) * z + ((a₀ / a₃ : ℝ) : ℂ)) := by
      push_cast
      field_simp [ha₃c]
    rw [hmul, mul_eq_zero, or_iff_right ha₃c]
  rw [heq, monic_cubic_iff]
  have h1 : |a₀ / a₃| < 1 ↔ |a₀| < |a₃| := by
    rw [abs_div, div_lt_one ha₃pos]
  have h2 : |a₂ / a₃ + a₀ / a₃| < |1 + a₁ / a₃| ↔ |a₂ + a₀| < |a₃ + a₁| := by
    have hl : a₂ / a₃ + a₀ / a₃ = (a₂ + a₀) / a₃ := by field_simp [ha₃]
    have hr : 1 + a₁ / a₃ = (a₃ + a₁) / a₃ := by field_simp [ha₃]
    rw [hl, hr, abs_div, abs_div, div_lt_div_iff_of_pos_right ha₃pos]
  have h3 :
      |a₀ / a₃ * (a₂ / a₃) - a₁ / a₃| < 1 - (a₀ / a₃) ^ 2 ↔
        |a₀ * a₂ - a₁ * a₃| < a₃ ^ 2 - a₀ ^ 2 := by
    have hl : a₀ / a₃ * (a₂ / a₃) - a₁ / a₃ = (a₀ * a₂ - a₁ * a₃) / a₃ ^ 2 := by
      field_simp [ha₃]
    have hr : 1 - (a₀ / a₃) ^ 2 = (a₃ ^ 2 - a₀ ^ 2) / a₃ ^ 2 := by
      field_simp [ha₃]
    rw [hl, hr, abs_div, abs_of_pos ha₃sq, div_lt_div_iff_of_pos_right ha₃sq]
  rw [h1, h2, h3]

end OMA.P_mo_132859_c2

theorem OMA.solution : type_of% @OMA.S_mo_132859_c2.main :=
  ⟨OMA.P_mo_132859_c2.quad_iff, OMA.P_mo_132859_c2.cubic_iff⟩
