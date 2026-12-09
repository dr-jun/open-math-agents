import OMAStatements.S_mo_356682

open OMA.S_mo_356682 Finset Set

private lemma fraction_test {r K t w l h : ℝ} (hr : r < K) (ht : 0 < t) :
    (l ≤ mixture r K w t ∧ mixture r K w t ≤ h) ↔
      fraction r K t l ≤ w ∧ w ≤ fraction r K t h := by
  have hd : 0 < Real.exp (K*t)-Real.exp (r*t) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hr ht))
  unfold fraction mixture
  rw [div_le_iff₀ hd,le_div_iff₀ hd]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private lemma gridded (j : ℕ) (δ k : ℝ) :
    Real.exp ((j:ℝ)*δ*k) = Real.exp (δ*k)^j := by
  rw [mul_assoc,Real.exp_nat_mul]

theorem OMA.solution : type_of% @OMA.S_mo_356682.main := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro T ε L hT hε
    let K := max L 1 + 1
    let w := min (1/2) (ε/Real.exp (K*T))
    have hK : 1 < K := by dsimp [K]; linarith [le_max_right L (1:ℝ)]
    have hw : 0 < w := lt_min (by norm_num) (div_pos hε (Real.exp_pos _))
    have hbudget : w*Real.exp (K*T) ≤ ε :=
      (le_div_iff₀ (Real.exp_pos _)).mp (min_le_right _ _)
    refine ⟨K,w,hK,by dsimp [K]; linarith [le_max_left L (1:ℝ)],hw,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num),by simp [mixture],?_⟩
    intro t ht
    have hlow : Real.exp t ≤ Real.exp (K*t) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr hK)) ht.1])
    have hu : Real.exp (K*t) ≤ Real.exp (K*T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))
    have hpos := mul_nonneg hw.le (sub_nonneg.mpr hlow)
    unfold mixture
    rw [one_mul,abs_of_nonneg (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hu hw.le,
      mul_nonneg hw.le (Real.exp_pos t).le]
  · intro T r K a b lo hi hr ht
    let f := fun s => fraction r K s (lo s)
    let S := insert a (T.image f)
    have ha : a ∈ S := mem_insert_self ..
    have hf (s : ℝ) (hs : s ∈ T) : f s ∈ S :=
      mem_insert_of_mem (mem_image_of_mem _ hs)
    change _ ↔ S.max' ⟨a,ha⟩ ≤ b ∧ ∀ s ∈ T, S.max' ⟨a,ha⟩ ≤ _
    constructor
    · rintro ⟨w,hw,hdata⟩
      have hmax : S.max' ⟨a,ha⟩ ≤ w := by
        apply Finset.max'_le
        intro x hx
        rcases mem_insert.mp hx with h | h
        · simpa [h] using hw.1
        · obtain ⟨t,ht',rfl⟩ := mem_image.mp h
          exact ((fraction_test hr (ht _ ht')).mp (hdata _ ht')).1
      exact ⟨hmax.trans hw.2,fun s hs =>
        hmax.trans (((fraction_test hr (ht s hs)).mp (hdata s hs)).2)⟩
    · rintro ⟨hmax,hup⟩
      refine ⟨_,⟨S.le_max' a ha,hmax⟩,?_⟩
      intro s hs
      exact (fraction_test hr (ht s hs)).mpr ⟨S.le_max' (f s) (hf s hs),hup s hs⟩
  · intro n T δ Q lo hi hδ
    constructor
    · rintro ⟨k,a,⟨hk,hp⟩,hmax,hd⟩
      refine ⟨fun i => Real.exp (δ*k i),a,?_,?_,hmax,?_⟩
      · intro i j hij
        have he := Real.exp_injective hij
        exact hk (mul_left_cancel₀ hδ.ne' he)
      · intro i; exact ⟨(hp i).1,Real.one_lt_exp_iff.mpr (mul_pos hδ (hp i).2)⟩
      · simpa only [observed,gridded] using hd
    · rintro ⟨q,a,hq,hp,hmax,hd⟩
      let k := fun i => Real.log (q i)/δ
      have hinv (i : Fin n) : Real.exp (δ*k i) = q i := by
        change Real.exp (δ*(Real.log (q i)/δ)) = q i
        rw [show δ*(Real.log (q i)/δ) = Real.log (q i) by field_simp,
          Real.exp_log (by linarith [(hp i).2])]
      refine ⟨k,a,⟨?_,?_⟩,?_,?_⟩
      · intro i j hij
        apply hq
        rw [← hinv i,← hinv j,hij]
      · intro i; exact ⟨(hp i).1,div_pos (Real.log_pos (hp i).2) hδ⟩
      · simpa only [hinv] using hmax
      · simpa only [observed,gridded,hinv] using hd
