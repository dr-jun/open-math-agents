import OMAStatements.S_mo_449289_c2

namespace OMA.P_mo_449289_c2

open OMA.S_mo_449289_c2

private lemma two_mul_f (n : ℕ+) : 2 * (f n : ℕ) = (n : ℕ) ^ 2 + (n : ℕ) + 4 := by
  have hdvd : 2 ∣ (n : ℕ) ^ 2 + (n : ℕ) + 4 := by
    rcases Nat.even_or_odd (n : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨2 * k ^ 2 + k + 2, ?_⟩
      rw [hk]; ring
    · refine ⟨2 * k ^ 2 + 3 * k + 3, ?_⟩
      rw [hk]; ring
  change 2 * (((n : ℕ) ^ 2 + (n : ℕ) + 4) / 2) = (n : ℕ) ^ 2 + (n : ℕ) + 4
  exact Nat.mul_div_cancel' hdvd

private lemma f_val_add_one (n : ℕ+) : (f (n + 1) : ℕ) = (f n : ℕ) + (n : ℕ) + 1 := by
  have h1 := two_mul_f n
  have h2 := two_mul_f (n + 1)
  have h3 : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
  nlinarith

private lemma f_strictMono : StrictMono f := by
  intro a b hab
  change (f a : ℕ) < (f b : ℕ)
  have h1 := two_mul_f a
  have h2 := two_mul_f b
  have h3 : (a : ℕ) < (b : ℕ) := hab
  nlinarith

private lemma f_injective : Function.Injective f := f_strictMono.injective

private lemma f_le_iff {a b : ℕ+} : f a ≤ f b ↔ a ≤ b := f_strictMono.le_iff_le

private lemma f_lt_iff {a b : ℕ+} : f a < f b ↔ a < b := f_strictMono.lt_iff_lt

private lemma val_add_two_le_f (n : ℕ+) : (n : ℕ) + 2 ≤ (f n : ℕ) := by
  have h := two_mul_f n
  have hp : 1 ≤ (n : ℕ) := n.pos
  nlinarith

private lemma lt_f (n : ℕ+) : n < f n := by
  change (n : ℕ) < (f n : ℕ)
  have := val_add_two_le_f n
  omega

private lemma f_val_1 : (f 1 : ℕ) = 3 := rfl
private lemma f_val_2 : (f 2 : ℕ) = 5 := rfl
private lemma f_val_3 : (f 3 : ℕ) = 8 := rfl
private lemma f_val_5 : (f 5 : ℕ) = 17 := rfl
private lemma f_val_6 : (f 6 : ℕ) = 23 := rfl
private lemma f_val_8 : (f 8 : ℕ) = 38 := rfl
private lemma f_val_9 : (f 9 : ℕ) = 47 := rfl

private lemma f_one : f 1 = 3 := PNat.eq f_val_1

private lemma three_le_f (n : ℕ+) : 3 ≤ (f n : ℕ) := by
  have : f 1 ≤ f n := f_strictMono.monotone (by exact n.pos)
  change (f 1 : ℕ) ≤ (f n : ℕ) at this
  have h1 : (f 1 : ℕ) = 3 := by rw [f_one]; rfl
  omega

private lemma f_add_two_gt (n : ℕ+) : (f n : ℕ) + 1 < (f (n + 2) : ℕ) := by
  have h1 := two_mul_f n
  have h2 := two_mul_f (n + 2)
  have h3 : ((n + 2 : ℕ+) : ℕ) = (n : ℕ) + 2 := rfl
  nlinarith

private lemma f_lt_f_pred {a b : ℕ+} (h : a < b) : (f a : ℕ) + 1 < (f b : ℕ) := by
  have h1 := two_mul_f a
  have h2 := two_mul_f b
  have h3 : (a : ℕ) + 1 ≤ (b : ℕ) := h
  have hp : 1 ≤ (a : ℕ) := a.pos
  nlinarith

private lemma f_add_four_lt_ff {m : ℕ+} (hm : 3 ≤ (m : ℕ)) : (f m : ℕ) + 4 < (f (f m) : ℕ) := by
  have h1 := two_mul_f m
  have h2 := two_mul_f (f m)
  nlinarith

private lemma step_slack {k x y : ℕ+} (hx : (f k : ℕ) + 1 < (x : ℕ)) (hxy : x < y) :
    (f x : ℕ) + 2 * ((f (k + 1) : ℕ) - (f k : ℕ)) + 1 ≤ (f y : ℕ) := by
  have h1 := two_mul_f k
  have h3 := two_mul_f x
  have h4 := two_mul_f y
  have h6 : (x : ℕ) + 1 ≤ (y : ℕ) := hxy
  have h7 : (f (k + 1) : ℕ) - (f k : ℕ) = (k : ℕ) + 1 := by
    have := f_val_add_one k; omega
  rw [h7]
  have hy_ge : 2 * (f x : ℕ) + 2 * ((x : ℕ) + 1) ≤ 2 * (f y : ℕ) := by
    zify at h3 h4 h6 ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h6) (show (0 : ℤ) ≤ (y : ℤ) + (x : ℤ) + 1 by positivity)]
  have hxk : (k : ℕ) ^ 2 + (k : ℕ) + 4 + 4 ≤ 2 * (x : ℕ) := by omega
  have hquad : 4 * (k : ℕ) + 6 ≤ (k : ℕ) ^ 2 + (k : ℕ) + 10 := by
    zify; nlinarith [sq_nonneg ((k : ℤ) - 1)]
  omega

private lemma branch2_slack {k m y : ℕ+} (hkm : m < f (k + 1))
    (hy : (f (k + 1) : ℕ) + 1 < (y : ℕ)) :
    (f m : ℕ) + 3 + 2 * ((f (k + 1) : ℕ) - (m : ℕ)) + 1 ≤ (f y : ℕ) := by
  have h1 := two_mul_f m
  have h2 := two_mul_f (f (k + 1))
  have h3 := two_mul_f y
  have hm1 : (m : ℕ) + 1 ≤ (f (k + 1) : ℕ) := hkm
  have hy2 : (f (k + 1) : ℕ) + 2 ≤ (y : ℕ) := hy
  have hf3 : 3 ≤ (f (k + 1) : ℕ) := three_le_f (k + 1)
  have hm_pos : 1 ≤ (m : ℕ) := m.pos
  have hsub : (m : ℕ) ≤ (f (k + 1) : ℕ) := by omega
  zify [hsub] at h1 h2 h3 hm1 hy2 hf3 hm_pos ⊢
  nlinarith [sq_nonneg ((f (k + 1) : ℤ) - (m : ℤ) - 1)]

private lemma exists_block {N m : ℕ+} (hm : f N ≤ m) :
    ∃ k : ℕ+, N ≤ k ∧ f k ≤ m ∧ m < f (k + 1) := by
  have hex : ∃ t : ℕ, (m : ℕ) < (f ⟨t + 1, Nat.succ_pos t⟩ : ℕ) := by
    refine ⟨(m : ℕ), ?_⟩
    have := val_add_two_le_f ⟨(m : ℕ) + 1, Nat.succ_pos _⟩
    change (m : ℕ) + 1 + 2 ≤ _ at this
    omega
  let t := Nat.find hex
  have ht : (m : ℕ) < (f ⟨t + 1, Nat.succ_pos t⟩ : ℕ) := Nat.find_spec hex
  have ht_pos : 0 < t := by
    by_contra h0
    have hte : t = 0 := by omega
    have heq1 : (⟨t + 1, Nat.succ_pos t⟩ : ℕ+) = 1 := PNat.eq (by change t + 1 = 1; omega)
    have ht1 : (m : ℕ) < (f 1 : ℕ) := by rwa [heq1] at ht
    rw [f_val_1] at ht1
    have hN : 3 ≤ (m : ℕ) := le_trans (three_le_f N) hm
    omega
  let k : ℕ+ := ⟨t, ht_pos⟩
  have hk_add : k + 1 = ⟨t + 1, Nat.succ_pos t⟩ := by apply PNat.eq; rfl
  have hk_le : f k ≤ m := by
    by_contra hgt
    push Not at hgt
    have hspec : (m : ℕ) < (f ⟨t - 1 + 1, Nat.succ_pos _⟩ : ℕ) := by
      have : (⟨t - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := by apply PNat.eq; dsimp [k]; omega
      rw [this]; exact hgt
    have := Nat.find_min hex (show t - 1 < t by omega)
    exact this hspec
  have hNk : N ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk1 : k + 1 ≤ N := hlt
    have : f (k + 1) ≤ f N := f_strictMono.monotone hk1
    have hmlt : m < f (k + 1) := by rw [hk_add]; exact ht
    exact not_lt.mpr (le_trans this hm) hmlt
  exact ⟨k, hNk, hk_le, by rw [hk_add]; exact ht⟩

private lemma superlinear_of_lower {g : ℕ+ → ℕ+} (hlow : ∀ n, f n + 1 < g n) :
    Filter.Tendsto (fun n : ℕ+ => ((g n : ℕ) : ℝ) / ((n : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let M : ℕ := max 1 (Nat.ceil (2 * max b 0))
  refine ⟨⟨M, by positivity⟩, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hg_nat : (n : ℕ) ^ 2 ≤ 2 * (g n : ℕ) := by
    have h1 := two_mul_f n
    have h2 : (f n : ℕ) + 1 < (g n : ℕ) := hlow n
    nlinarith
  have hg_real : ((n : ℕ) : ℝ) ^ 2 ≤ 2 * ((g n : ℕ) : ℝ) := by exact_mod_cast hg_nat
  have hn_ge : ((Nat.ceil (2 * max b 0) : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by
    have : Nat.ceil (2 * max b 0) ≤ (n : ℕ) := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hb_le : 2 * b ≤ ((n : ℕ) : ℝ) := by
    have h1 : 2 * max b 0 ≤ ((Nat.ceil (2 * max b 0) : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : b ≤ max b 0 := le_max_left _ _
    linarith
  rw [le_div_iff₀ hn_pos]
  nlinarith

private lemma noFixpoint_of_lower {g : ℕ+ → ℕ+} (hlow : ∀ n, f n + 1 < g n) :
    ∀ n, g n ≠ n := by
  intro n heq
  have h1 : (f n : ℕ) + 1 < (g n : ℕ) := hlow n
  have h2 := val_add_two_le_f n
  rw [heq] at h1
  omega

private lemma f_add_one_mem_freePlaces (n : ℕ+) : f n + 1 ∈ freePlaces := by
  intro k hk
  have h1 : f n < f k := by
    rw [hk]
    change (f n : ℕ) < (f n : ℕ) + 1
    omega
  have h2 : f k < f (n + 1) := by
    rw [hk]
    change (f n : ℕ) + 1 < (f (n + 1) : ℕ)
    have := f_val_add_one n
    have hp : 1 ≤ (n : ℕ) := n.pos
    omega
  have hk1 : n < k := f_lt_iff.mp h1
  have hk2 : k < n + 1 := f_lt_iff.mp h2
  change (n : ℕ) < (k : ℕ) at hk1
  change (k : ℕ) < (n : ℕ) + 1 at hk2
  omega

private lemma clause2 : freePlaces.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ+ => f n + 1) ?_ f_add_one_mem_freePlaces
  intro a b hab
  have hab' : (f a : ℕ) + 1 = (f b : ℕ) + 1 := congrArg PNat.val hab
  exact f_injective (PNat.eq (by omega))

private lemma clause3 (g h : ℕ+ → ℕ+) (hg : IsSolution g) (hh : IsSolution h)
    (heq : ∀ m ∈ freePlaces, g m = h m) : g = h := by
  funext m
  suffices ∀ v : ℕ, ∀ m : ℕ+, (m : ℕ) = v → g m = h m from this (m : ℕ) m rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro m hm
    by_cases hf : ∃ n : ℕ+, f n = m
    · rcases hf with ⟨n, rfl⟩
      have hlt : (n : ℕ) < v := by
        rw [← hm]; exact lt_f n
      have hn : g n = h n := ih (n : ℕ) hlt n rfl
      rw [← hg.commutes n, ← hh.commutes n, hn]
    · push Not at hf
      exact heq m hf

private noncomputable def ext (N : ℕ+) (a : ℕ+ → ℕ+) (b : ℕ+ → Bool) (m : ℕ+) : ℕ+ :=
  open Classical in
  if m ≤ f N then a m
  else if h : ∃ k : ℕ+, f k = m then
    f (ext N a b (Classical.choose h))
  else
    let base : ℕ+ := max (ext N a b (m - 1) + 1) (f m + 2)
    if b m then base + 1 else base
termination_by m.val
decreasing_by
  · have hspec : f (Classical.choose h) = m := Classical.choose_spec h
    have := lt_f (Classical.choose h)
    rw [hspec] at this
    exact this
  · have h3 : 3 ≤ (f N : ℕ) := three_le_f N
    have hm' : ¬((m : ℕ) ≤ (f N : ℕ)) := by assumption
    have hm1 : (1 : ℕ+) < m := by change 1 < (m : ℕ); omega
    show ((m - 1 : ℕ+) : ℕ) < (m : ℕ)
    rw [PNat.sub_coe, if_pos hm1]
    change (m : ℕ) - 1 < (m : ℕ)
    omega

private lemma ext_le {N : ℕ+} {a : ℕ+ → ℕ+} {b : ℕ+ → Bool} {m : ℕ+} (hm : m ≤ f N) :
    ext N a b m = a m := by
  unfold ext
  rw [if_pos hm]

private lemma ext_free {N : ℕ+} {a : ℕ+ → ℕ+} {b : ℕ+ → Bool} {m : ℕ+}
    (hm : f N < m) (hfree : ¬∃ k : ℕ+, f k = m) :
    ext N a b m =
      if b m then max (ext N a b (m - 1) + 1) (f m + 2) + 1
      else max (ext N a b (m - 1) + 1) (f m + 2) := by
  conv_lhs => unfold ext
  rw [if_neg (not_le.mpr hm), dif_neg hfree]

private lemma ext_comp {N : ℕ+} {a : ℕ+ → ℕ+} {b : ℕ+ → Bool} {k : ℕ+} (hk : f N < f k) :
    ext N a b (f k) = f (ext N a b k) := by
  have hex : ∃ j : ℕ+, f j = f k := ⟨k, rfl⟩
  conv_lhs => unfold ext
  rw [if_neg (not_le.mpr hk), dif_pos hex]
  congr 1
  congr 1
  exact f_injective (Classical.choose_spec hex)

private lemma ext_inv (N : ℕ+) (a : ℕ+ → ℕ+) (b : ℕ+ → Bool)
    (hinc : ∀ n, n < f N → a n < a (n + 1))
    (hcomm : ∀ n, n ≤ N → f (a n) = a (f n))
    (hbnd : ∀ n, n ≤ f N → f n + 1 < a n ∧ a n + 1 < f (f n) ∧ a n ≠ n) :
    ∀ m : ℕ+,
      (f m + 1 < ext N a b m) ∧
      (ext N a b m + 1 < f (f m)) ∧
      (∀ k, f k = m → ext N a b m = f (ext N a b k)) ∧
      (∀ j, j + 1 = m → ext N a b j < ext N a b m) ∧
      (∀ k, f N ≤ m → f k ≤ m → m < f (k + 1) →
        (ext N a b m : ℕ) + 2 * ((f (k + 1) : ℕ) - (m : ℕ)) + 1 ≤
          (f (ext N a b (k + 1)) : ℕ)) := by
  suffices ∀ v : ℕ, ∀ m : ℕ+, (m : ℕ) = v →
      (f m + 1 < ext N a b m) ∧
      (ext N a b m + 1 < f (f m)) ∧
      (∀ k, f k = m → ext N a b m = f (ext N a b k)) ∧
      (∀ j, j + 1 = m → ext N a b j < ext N a b m) ∧
      (∀ k, f N ≤ m → f k ≤ m → m < f (k + 1) →
        (ext N a b m : ℕ) + 2 * ((f (k + 1) : ℕ) - (m : ℕ)) + 1 ≤
          (f (ext N a b (k + 1)) : ℕ)) from
    fun m => this (m : ℕ) m rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro m hm
    by_cases hle : m ≤ f N
    · have hgm : ext N a b m = a m := ext_le hle
      have hb := hbnd m hle
      refine ⟨by rw [hgm]; exact hb.1, by rw [hgm]; exact hb.2.1, ?_, ?_, ?_⟩
      · intro k hk
        have hkN : k ≤ N := by
          rw [← hk] at hle
          exact f_le_iff.mp hle
        have hkm : k ≤ f N := le_trans (le_of_lt (lt_f k)) (by rw [hk]; exact hle)
        rw [hgm, ← hk, ← hcomm k hkN, ext_le hkm]
      · intro j hj
        have hjm : j < f N := by
          have : (j : ℕ) + 1 = (m : ℕ) := congrArg PNat.val hj
          have : (m : ℕ) ≤ (f N : ℕ) := hle
          change (j : ℕ) < (f N : ℕ)
          omega
        rw [ext_le (le_of_lt hjm), hgm, ← hj]
        exact hinc j hjm
      · intro k hge hfk hfk1
        have hmN : m = f N := le_antisymm hle hge
        have hkN : k = N := by
          rw [hmN] at hfk hfk1
          have h1 : k ≤ N := f_le_iff.mp hfk
          have h2 : N < k + 1 := f_lt_iff.mp hfk1
          change (k : ℕ) ≤ (N : ℕ) at h1
          change (N : ℕ) < (k : ℕ) + 1 at h2
          exact PNat.eq (by omega)
        rw [hmN, hkN]
        have hN_le : N ≤ f N := le_of_lt (lt_f N)
        have hN1_le : N + 1 ≤ f N := by
          have := val_add_two_le_f N
          change (N : ℕ) + 1 ≤ (f N : ℕ)
          omega
        rw [ext_le le_rfl, ← hcomm N le_rfl, ext_le hN1_le]
        exact step_slack (hbnd N hN_le).1 (hinc N (lt_f N))
    · have hgt : f N < m := lt_of_not_ge hle
      have h3 : 3 ≤ (f N : ℕ) := three_le_f N
      have hm4 : 4 ≤ (m : ℕ) := by
        change (f N : ℕ) < (m : ℕ) at hgt; omega
      by_cases hex : ∃ k : ℕ+, f k = m
      · rcases hex with ⟨k, rfl⟩
        have hgm : ext N a b (f k) = f (ext N a b k) := ext_comp hgt
        have hk_lt : (k : ℕ) < v := by rw [← hm]; exact lt_f k
        have ihk := ih (k : ℕ) hk_lt k rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hgm]
          change (f (f k) : ℕ) + 1 < (f (ext N a b k) : ℕ)
          have h1 : (f k : ℕ) + 2 ≤ (ext N a b k : ℕ) := ihk.1
          have h2 : f (f k + 2) ≤ f (ext N a b k) := f_strictMono.monotone h1
          change (f (f k + 2) : ℕ) ≤ (f (ext N a b k) : ℕ) at h2
          have h3' := f_add_two_gt (f k)
          omega
        · rw [hgm]
          change (f (ext N a b k) : ℕ) + 1 < (f (f (f k)) : ℕ)
          exact f_lt_f_pred (lt_of_lt_of_le (show ext N a b k < ext N a b k + 1 by
            change (ext N a b k : ℕ) < (ext N a b k : ℕ) + 1; omega) (le_of_lt ihk.2.1))
        · intro k' hk'
          have : k' = k := f_injective hk'
          subst this; exact hgm
        · intro j hj
          have hNk : N < k := f_lt_iff.mp hgt
          have hk2 : 2 ≤ (k : ℕ) := by
            change (N : ℕ) < (k : ℕ) at hNk; have := N.pos; omega
          let k0 : ℕ+ := ⟨(k : ℕ) - 1, by omega⟩
          have hk0_add : k0 + 1 = k := PNat.eq (by change (k : ℕ) - 1 + 1 = (k : ℕ); omega)
          have hNk0 : N ≤ k0 := by
            change (N : ℕ) ≤ (k : ℕ) - 1
            change (N : ℕ) < (k : ℕ) at hNk; omega
          have hj_lt : (j : ℕ) < v := by
            rw [← hm]; have : (j : ℕ) + 1 = (f k : ℕ) := congrArg PNat.val hj; omega
          have ihj := ih (j : ℕ) hj_lt j rfl
          have hfN_j : f N ≤ j := by
            have h1 := f_val_add_one k0
            rw [hk0_add] at h1
            have h2 : (f N : ℕ) ≤ (f k0 : ℕ) := f_strictMono.monotone hNk0
            have h3' : (j : ℕ) + 1 = (f k : ℕ) := congrArg PNat.val hj
            change (f N : ℕ) ≤ (j : ℕ); omega
          have hfk0_j : f k0 ≤ j := by
            have h1 := f_val_add_one k0
            rw [hk0_add] at h1
            have h3' : (j : ℕ) + 1 = (f k : ℕ) := congrArg PNat.val hj
            change (f k0 : ℕ) ≤ (j : ℕ); omega
          have hj_fk1 : j < f (k0 + 1) := by
            rw [hk0_add, ← hj]
            change (j : ℕ) < (j : ℕ) + 1; omega
          have hslack := ihj.2.2.2.2 k0 hfN_j hfk0_j hj_fk1
          rw [hk0_add] at hslack
          rw [hgm]
          change (ext N a b j : ℕ) < (f (ext N a b k) : ℕ)
          omega
        · intro k' _ hfk' hfk1'
          have hkk' : k' = k := by
            have h1 : k' ≤ k := f_le_iff.mp hfk'
            have h2 : k < k' + 1 := f_lt_iff.mp hfk1'
            change (k' : ℕ) ≤ (k : ℕ) at h1
            change (k : ℕ) < (k' : ℕ) + 1 at h2
            exact PNat.eq (by omega)
          rw [hkk'] at hfk' hfk1' ⊢
          have hk1_lt : ((k + 1 : ℕ+) : ℕ) < v := by
            rw [← hm]
            have := val_add_two_le_f k
            change (k : ℕ) + 1 < (f k : ℕ)
            omega
          have ihk1 := ih ((k + 1 : ℕ+) : ℕ) hk1_lt (k + 1) rfl
          rw [hgm]
          exact step_slack ihk.1 (ihk1.2.2.2.1 k rfl)
      · have hgm := ext_free (a := a) (b := b) hgt hex
        have hm1_val : ((m - 1 : ℕ+) : ℕ) = (m : ℕ) - 1 := by
          rw [PNat.sub_coe, if_pos (show (1 : ℕ+) < m by change 1 < (m : ℕ); omega)]; rfl
        have hm1_add : (m - 1) + 1 = m := PNat.eq (by change ((m - 1 : ℕ+) : ℕ) + 1 = (m : ℕ); omega)
        have hm1_lt : ((m - 1 : ℕ+) : ℕ) < v := by rw [← hm]; omega
        have ihm1 := ih ((m - 1 : ℕ+) : ℕ) hm1_lt (m - 1) rfl
        have hgm_ge_b : (f m : ℕ) + 2 ≤ (ext N a b m : ℕ) := by
          rw [hgm]
          have hm_r : (f m : ℕ) + 2 ≤ ((max (ext N a b (m - 1) + 1) (f m + 2) : ℕ+) : ℕ) :=
            le_max_right (ext N a b (m - 1) + 1) (f m + 2)
          split_ifs
          · change (f m : ℕ) + 2 ≤ ((max (ext N a b (m - 1) + 1) (f m + 2) : ℕ+) : ℕ) + 1
            omega
          · exact hm_r
        have hgm_ge_p : (ext N a b (m - 1) : ℕ) + 1 ≤ (ext N a b m : ℕ) := by
          rw [hgm]
          have hm_l : (ext N a b (m - 1) : ℕ) + 1 ≤ ((max (ext N a b (m - 1) + 1) (f m + 2) : ℕ+) : ℕ) :=
            le_max_left (ext N a b (m - 1) + 1) (f m + 2)
          split_ifs
          · change (ext N a b (m - 1) : ℕ) + 1 ≤ ((max (ext N a b (m - 1) + 1) (f m + 2) : ℕ+) : ℕ) + 1
            omega
          · exact hm_l
        have hgm_le : (ext N a b m : ℕ) ≤ (ext N a b (m - 1) : ℕ) + 2 ∨
            (ext N a b m : ℕ) ≤ (f m : ℕ) + 3 := by
          rw [hgm]
          rcases le_total (ext N a b (m - 1) + 1) (f m + 2) with h1 | h1
          · right
            rw [max_eq_right h1]
            split_ifs
            · change (f m : ℕ) + 2 + 1 ≤ (f m : ℕ) + 3; omega
            · change (f m : ℕ) + 2 ≤ (f m : ℕ) + 3; omega
          · left
            rw [max_eq_left h1]
            split_ifs
            · change (ext N a b (m - 1) : ℕ) + 1 + 1 ≤ (ext N a b (m - 1) : ℕ) + 2; omega
            · change (ext N a b (m - 1) : ℕ) + 1 ≤ (ext N a b (m - 1) : ℕ) + 2; omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change (f m : ℕ) + 1 < (ext N a b m : ℕ); omega
        · change (ext N a b m : ℕ) + 1 < (f (f m) : ℕ)
          rcases hgm_le with hle' | hle'
          · have hup := ihm1.2.1
            change (ext N a b (m - 1) : ℕ) + 1 < (f (f (m - 1)) : ℕ) at hup
            have hfm_lt : f (m - 1) < f m :=
              f_strictMono (by change ((m - 1 : ℕ+) : ℕ) < (m : ℕ); omega)
            have hff_lt := f_lt_f_pred hfm_lt
            omega
          · have hff := f_add_four_lt_ff (m := m) (by omega)
            omega
        · intro k hk; exact absurd ⟨k, hk⟩ hex
        · intro j hj
          have hjm : j = m - 1 := by
            have : (j : ℕ) + 1 = (m : ℕ) := congrArg PNat.val hj
            exact PNat.eq (by omega)
          subst hjm
          change (ext N a b (m - 1) : ℕ) < (ext N a b m : ℕ)
          omega
        · intro k _ hfk hfk1
          have hfk_lt : f k < m := lt_of_le_of_ne hfk (fun heq => hex ⟨k, heq⟩)
          have hfk_m1 : f k ≤ m - 1 := by
            change (f k : ℕ) < (m : ℕ) at hfk_lt
            change (f k : ℕ) ≤ ((m - 1 : ℕ+) : ℕ); omega
          have hm1_fk1 : m - 1 < f (k + 1) := by
            change ((m - 1 : ℕ+) : ℕ) < (f (k + 1) : ℕ)
            change (m : ℕ) < (f (k + 1) : ℕ) at hfk1; omega
          have hfN_m1 : f N ≤ m - 1 := by
            change (f N : ℕ) < (m : ℕ) at hgt
            change (f N : ℕ) ≤ ((m - 1 : ℕ+) : ℕ); omega
          have hslack := ihm1.2.2.2.2 k hfN_m1 hfk_m1 hm1_fk1
          rcases hgm_le with hle' | hle'
          · change (m : ℕ) < (f (k + 1) : ℕ) at hfk1
            omega
          · have hk1_lt : ((k + 1 : ℕ+) : ℕ) < v := by
              rw [← hm]
              have := val_add_two_le_f k
              change (k : ℕ) + 1 < (m : ℕ)
              change (f k : ℕ) < (m : ℕ) at hfk_lt
              omega
            have ihk1 := ih ((k + 1 : ℕ+) : ℕ) hk1_lt (k + 1) rfl
            have hb2 := branch2_slack hfk1 ihk1.1
            omega

private lemma ext_isSolution (N : ℕ+) (a : ℕ+ → ℕ+) (b : ℕ+ → Bool)
    (hinc : ∀ n, n < f N → a n < a (n + 1))
    (hcomm : ∀ n, n ≤ N → f (a n) = a (f n))
    (hbnd : ∀ n, n ≤ f N → f n + 1 < a n ∧ a n + 1 < f (f n) ∧ a n ≠ n) :
    IsSolution (ext N a b) := by
  have hinv := ext_inv N a b hinc hcomm hbnd
  have hlow : ∀ n, f n + 1 < ext N a b n := fun n => (hinv n).1
  exact {
    superlinear := superlinear_of_lower hlow
    increasing := fun n => (hinv (n + 1)).2.2.2.1 n rfl
    commutes := fun n => ((hinv (f n)).2.2.1 n rfl).symm
    lower := hlow
    upper := fun n => (hinv n).2.1
    noFixpoint := noFixpoint_of_lower hlow
  }

private def baseSeq (n : ℕ+) : ℕ+ :=
  if n = 1 then 5 else if n = 2 then 9 else 17

private lemma baseSeq_inc : ∀ n, n < f 1 → baseSeq n < baseSeq (n + 1) := by
  intro n hn
  rw [f_one] at hn
  change (n : ℕ) < 3 at hn
  have hp : 1 ≤ (n : ℕ) := n.pos
  have : n = 1 ∨ n = 2 := by
    rcases (show (n : ℕ) = 1 ∨ (n : ℕ) = 2 by omega) with h | h
    · left; exact PNat.eq h
    · right; exact PNat.eq h
  rcases this with rfl | rfl <;> decide

private lemma baseSeq_comm : ∀ n, n ≤ 1 → f (baseSeq n) = baseSeq (f n) := by
  intro n hn
  have h1 : n = 1 := PNat.eq (le_antisymm hn n.pos)
  subst h1
  rw [f_one]
  apply PNat.eq
  have hb1 : baseSeq 1 = 5 := by decide
  have hb3 : baseSeq 3 = 17 := by decide
  rw [hb1, hb3]
  exact f_val_5

private lemma baseSeq_bnd : ∀ n, n ≤ f 1 →
    f n + 1 < baseSeq n ∧ baseSeq n + 1 < f (f n) ∧ baseSeq n ≠ n := by
  intro n hn
  rw [f_one] at hn
  change (n : ℕ) ≤ 3 at hn
  have hp : 1 ≤ (n : ℕ) := n.pos
  have : n = 1 ∨ n = 2 ∨ n = 3 := by
    rcases (show (n : ℕ) = 1 ∨ (n : ℕ) = 2 ∨ (n : ℕ) = 3 by omega) with h | h | h
    · left; exact PNat.eq h
    · right; left; exact PNat.eq h
    · right; right; exact PNat.eq h
  rcases this with rfl | rfl | rfl
  · have hb : baseSeq 1 = 5 := by decide
    rw [hb]; refine ⟨?_, ?_, by decide⟩
    · change (f 1 : ℕ) + 1 < 5; rw [f_val_1]; omega
    · change 5 + 1 < (f (f 1) : ℕ); rw [f_one, f_val_3]; omega
  · have hb : baseSeq 2 = 9 := by decide
    rw [hb]; refine ⟨?_, ?_, by decide⟩
    · change (f 2 : ℕ) + 1 < 9; rw [f_val_2]; omega
    · change 9 + 1 < (f (f 2) : ℕ); rw [show f 2 = (5 : ℕ+) from PNat.eq f_val_2, f_val_5]; omega
  · have hb : baseSeq 3 = 17 := by decide
    rw [hb]; refine ⟨?_, ?_, by decide⟩
    · change (f 3 : ℕ) + 1 < 17; rw [f_val_3]; omega
    · change 17 + 1 < (f (f 3) : ℕ); rw [show f 3 = (8 : ℕ+) from PNat.eq f_val_3, f_val_8]; omega

private lemma ext_agree_lt {N : ℕ+} {a : ℕ+ → ℕ+} {b₁ b₂ : ℕ+ → Bool} {M : ℕ+}
    (hagree : ∀ m : ℕ+, m < M → b₁ m = b₂ m) :
    ∀ m : ℕ+, m < M → ext N a b₁ m = ext N a b₂ m := by
  suffices ∀ v : ℕ, ∀ m : ℕ+, (m : ℕ) = v → m < M → ext N a b₁ m = ext N a b₂ m from
    fun m hm => this (m : ℕ) m rfl hm
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro m hm hlt
    by_cases hle : m ≤ f N
    · rw [ext_le hle, ext_le hle]
    · have hgt : f N < m := lt_of_not_ge hle
      by_cases hex : ∃ k : ℕ+, f k = m
      · rcases hex with ⟨k, rfl⟩
        rw [ext_comp hgt, ext_comp hgt]
        congr 1
        have hk_lt : (k : ℕ) < v := by rw [← hm]; exact lt_f k
        exact ih (k : ℕ) hk_lt k rfl (lt_trans (lt_f k) hlt)
      · rw [ext_free hgt hex, ext_free hgt hex, hagree m hlt]
        have h3 : 3 ≤ (f N : ℕ) := three_le_f N
        have hm4 : 4 ≤ (m : ℕ) := by change (f N : ℕ) < (m : ℕ) at hgt; omega
        have hm1_val : ((m - 1 : ℕ+) : ℕ) = (m : ℕ) - 1 := by
          rw [PNat.sub_coe, if_pos (show (1 : ℕ+) < m by change 1 < (m : ℕ); omega)]; rfl
        have hm1_lt : ((m - 1 : ℕ+) : ℕ) < v := by rw [← hm]; omega
        have hm1_M : m - 1 < M := lt_trans (show m - 1 < m by change ((m - 1 : ℕ+) : ℕ) < (m : ℕ); omega) hlt
        rw [ih ((m - 1 : ℕ+) : ℕ) hm1_lt (m - 1) rfl hm1_M]

private lemma pnat_mk_eq_aleph0 : Cardinal.mk ℕ+ = Cardinal.aleph0 := by
  have e : ℕ+ ≃ ℕ := {
    toFun := fun n => (n : ℕ) - 1
    invFun := fun k => ⟨k + 1, Nat.succ_pos k⟩
    left_inv := fun n => PNat.eq (by change (n : ℕ) - 1 + 1 = (n : ℕ); have := n.pos; omega)
    right_inv := fun k => by change k + 1 - 1 = k; omega
  }
  rw [Cardinal.mk_congr e, Cardinal.mk_nat]

private lemma clause1 : Cardinal.mk {g : ℕ+ → ℕ+ // IsSolution g} = Cardinal.continuum := by
  apply le_antisymm
  · calc Cardinal.mk {g : ℕ+ → ℕ+ // IsSolution g}
        ≤ Cardinal.mk (ℕ+ → ℕ+) := Cardinal.mk_le_of_injective Subtype.val_injective
      _ = Cardinal.aleph0 ^ Cardinal.aleph0 := by
          rw [Cardinal.mk_arrow, pnat_mk_eq_aleph0]; simp
      _ = 2 ^ Cardinal.aleph0 := Cardinal.aleph0_power_aleph0
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  · let bitOf : (ℕ+ → Bool) → ℕ+ → Bool := fun t m =>
      open Classical in
      if h : ∃ n : ℕ+, f n + 1 = m then t (Classical.choose h) else false
    let φ : (ℕ+ → Bool) → {g : ℕ+ → ℕ+ // IsSolution g} := fun t =>
      ⟨ext 1 baseSeq (bitOf t), ext_isSolution 1 baseSeq (bitOf t) baseSeq_inc baseSeq_comm baseSeq_bnd⟩
    have hinj : Function.Injective φ := by
      intro t₁ t₂ heq
      by_contra hne
      have hex : ∃ k : ℕ, t₁ ⟨k + 1, Nat.succ_pos k⟩ ≠ t₂ ⟨k + 1, Nat.succ_pos k⟩ := by
        by_contra hall
        push Not at hall
        apply hne
        funext n
        have : n = ⟨(n : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
          PNat.eq (by change (n : ℕ) = (n : ℕ) - 1 + 1; have := n.pos; omega)
        rw [this]
        exact hall ((n : ℕ) - 1)
      let k := Nat.find hex
      let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      have htn : t₁ n ≠ t₂ n := Nat.find_spec hex
      have hagree : ∀ m : ℕ+, m < f n + 1 → bitOf t₁ m = bitOf t₂ m := by
        intro m hm
        dsimp [bitOf]
        split_ifs with h
        · have hr : f (@Classical.choose ℕ+ _ h) + 1 = m := @Classical.choose_spec ℕ+ _ h
          have hfr : f (@Classical.choose ℕ+ _ h) < f n := by
            change (f (@Classical.choose ℕ+ _ h) : ℕ) < (f n : ℕ)
            change (m : ℕ) < (f n : ℕ) + 1 at hm
            have := congrArg PNat.val hr
            change (f (@Classical.choose ℕ+ _ h) : ℕ) + 1 = (m : ℕ) at this
            omega
          have hrn : @Classical.choose ℕ+ _ h < n := f_lt_iff.mp hfr
          have hr_lt : ((@Classical.choose ℕ+ _ h : ℕ+) : ℕ) - 1 < k := by
            change ((@Classical.choose ℕ+ _ h : ℕ+) : ℕ) < k + 1 at hrn
            have := (@Classical.choose ℕ+ _ h).pos; omega
          have hreq : (@Classical.choose ℕ+ _ h : ℕ+) =
              ⟨((@Classical.choose ℕ+ _ h : ℕ+) : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
            PNat.eq (by
              change ((@Classical.choose ℕ+ _ h : ℕ+) : ℕ) =
                ((@Classical.choose ℕ+ _ h : ℕ+) : ℕ) - 1 + 1
              have := (@Classical.choose ℕ+ _ h).pos; omega)
          have hmin := Nat.find_min hex hr_lt
          push Not at hmin
          rw [hreq]; exact hmin
        · rfl
      have hpred : ext 1 baseSeq (bitOf t₁) (f n) = ext 1 baseSeq (bitOf t₂) (f n) :=
        ext_agree_lt hagree (f n) (by change (f n : ℕ) < (f n : ℕ) + 1; omega)
      have hfree : ¬∃ j : ℕ+, f j = f n + 1 := fun ⟨j, hj⟩ => f_add_one_mem_freePlaces n j hj
      have hgt : f 1 < f n + 1 := by
        have h1 : f 1 ≤ f n := f_strictMono.monotone n.pos
        change (f 1 : ℕ) < (f n : ℕ) + 1
        change (f 1 : ℕ) ≤ (f n : ℕ) at h1
        omega
      have hval := congrFun (congrArg Subtype.val heq) (f n + 1)
      dsimp [φ] at hval
      rw [ext_free hgt hfree, ext_free hgt hfree] at hval
      have hm1 : f n + 1 - 1 = f n := by apply PNat.eq; rw [PNat.sub_coe]; simp
      rw [hm1, hpred] at hval
      have hbit : ∀ t, bitOf t (f n + 1) = t n := by
        intro t
        have he : ∃ j : ℕ+, f j + 1 = f n + 1 := ⟨n, rfl⟩
        dsimp [bitOf]
        rw [dif_pos he]
        congr 1
        have := Classical.choose_spec he
        have : (f (Classical.choose he) : ℕ) + 1 = (f n : ℕ) + 1 := congrArg PNat.val this
        exact f_injective (PNat.eq (by omega))
      rw [hbit t₁, hbit t₂] at hval
      have hval' := congrArg PNat.val hval
      cases h1 : t₁ n <;> cases h2 : t₂ n <;> rw [h1, h2] at hval' htn
      · exact htn rfl
      · simp at hval'
      · simp at hval'
      · exact htn rfl
    calc Cardinal.continuum
        = 2 ^ Cardinal.aleph0 := Cardinal.two_power_aleph0.symm
      _ = Cardinal.mk (ℕ+ → Bool) := by
          rw [Cardinal.mk_arrow, Cardinal.mk_bool, pnat_mk_eq_aleph0]; simp
      _ ≤ Cardinal.mk {g : ℕ+ → ℕ+ // IsSolution g} := Cardinal.mk_le_of_injective hinj

private noncomputable def pair (M : ℕ+) (init : ℕ+ → ℕ+ × ℕ+) (x : ℕ+) : ℕ+ × ℕ+ :=
  open Classical in
  if x ≤ M then init x
  else if h : ∃ k : ℕ+, f k = x then
    let p := pair M init (Classical.choose h)
    (f p.1, f p.2)
  else
    let p := pair M init (x - 1)
    let v : ℕ+ := max (max p.1 p.2 + 1) (f x + 2)
    (v, v)
termination_by x.val
decreasing_by
  · have hspec : f (Classical.choose h) = x := Classical.choose_spec h
    have := lt_f (Classical.choose h)
    rw [hspec] at this
    exact this
  · have hx' : ¬((x : ℕ) ≤ (M : ℕ)) := by assumption
    have hM := M.pos
    have hx1 : (1 : ℕ+) < x := by change 1 < (x : ℕ); omega
    show ((x - 1 : ℕ+) : ℕ) < (x : ℕ)
    rw [PNat.sub_coe, if_pos hx1]
    change (x : ℕ) - 1 < (x : ℕ)
    omega

private lemma pair_le {M : ℕ+} {init : ℕ+ → ℕ+ × ℕ+} {x : ℕ+} (hx : x ≤ M) :
    pair M init x = init x := by
  unfold pair; rw [if_pos hx]

private lemma pair_free {M : ℕ+} {init : ℕ+ → ℕ+ × ℕ+} {x : ℕ+}
    (hx : M < x) (hfree : ¬∃ k : ℕ+, f k = x) :
    pair M init x =
      (max (max (pair M init (x - 1)).1 (pair M init (x - 1)).2 + 1) (f x + 2),
       max (max (pair M init (x - 1)).1 (pair M init (x - 1)).2 + 1) (f x + 2)) := by
  conv_lhs => unfold pair
  rw [if_neg (not_le.mpr hx), dif_neg hfree]

private lemma pair_comp {M : ℕ+} {init : ℕ+ → ℕ+ × ℕ+} {k : ℕ+} (hk : M < f k) :
    pair M init (f k) = (f (pair M init k).1, f (pair M init k).2) := by
  have hex : ∃ j : ℕ+, f j = f k := ⟨k, rfl⟩
  conv_lhs => unfold pair
  rw [if_neg (not_le.mpr hk), dif_pos hex]
  have hjk : Classical.choose hex = k := f_injective (Classical.choose_spec hex)
  rw [hjk]

private lemma pair_isSolution (M : ℕ+) (init : ℕ+ → ℕ+ × ℕ+) (hM3 : f 1 ≤ M)
    (hinc : ∀ j, j + 1 ≤ M → max (init j).1 (init j).2 < min (init (j + 1)).1 (init (j + 1)).2)
    (hcomm : ∀ k, f k ≤ M → (init (f k)).1 = f (init k).1 ∧ (init (f k)).2 = f (init k).2)
    (hbnd : ∀ x, x ≤ M →
      f x + 1 < (init x).1 ∧ f x + 1 < (init x).2 ∧
      (init x).1 + 1 < f (f x) ∧ (init x).2 + 1 < f (f x))
    (hslackM : ∀ k, f k ≤ M → M < f (k + 1) →
      (max (init M).1 (init M).2 : ℕ) + 2 * ((f (k + 1) : ℕ) - (M : ℕ)) ≤
        (f (min (init (k + 1)).1 (init (k + 1)).2) : ℕ)) :
    IsSolution (fun x => (pair M init x).1) ∧
    IsSolution (fun x => (pair M init x).2) ∧
    (∀ x, M < x → x ∈ freePlaces → (pair M init x).1 = (pair M init x).2) := by
  let g : ℕ+ → ℕ+ := fun x => (pair M init x).1
  let h : ℕ+ → ℕ+ := fun x => (pair M init x).2
  have hinv : ∀ x : ℕ+,
      (f x + 1 < g x ∧ f x + 1 < h x) ∧
      (g x + 1 < f (f x) ∧ h x + 1 < f (f x)) ∧
      (∀ k, f k = x → g x = f (g k) ∧ h x = f (h k)) ∧
      (∀ j, j + 1 = x → max (g j) (h j) < min (g x) (h x)) ∧
      (∀ k, M ≤ x → f k ≤ x → x < f (k + 1) →
        (max (g x) (h x) : ℕ) + 2 * ((f (k + 1) : ℕ) - (x : ℕ)) ≤
          (f (min (g (k + 1)) (h (k + 1))) : ℕ)) := by
    suffices ∀ v : ℕ, ∀ x : ℕ+, (x : ℕ) = v →
        (f x + 1 < g x ∧ f x + 1 < h x) ∧
        (g x + 1 < f (f x) ∧ h x + 1 < f (f x)) ∧
        (∀ k, f k = x → g x = f (g k) ∧ h x = f (h k)) ∧
        (∀ j, j + 1 = x → max (g j) (h j) < min (g x) (h x)) ∧
        (∀ k, M ≤ x → f k ≤ x → x < f (k + 1) →
          (max (g x) (h x) : ℕ) + 2 * ((f (k + 1) : ℕ) - (x : ℕ)) ≤
            (f (min (g (k + 1)) (h (k + 1))) : ℕ)) from
      fun x => this (x : ℕ) x rfl
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro x hx
      by_cases hle : x ≤ M
      · have hgx : g x = (init x).1 := by dsimp [g]; rw [pair_le hle]
        have hhx : h x = (init x).2 := by dsimp [h]; rw [pair_le hle]
        have hb := hbnd x hle
        refine ⟨⟨by rw [hgx]; exact hb.1, by rw [hhx]; exact hb.2.1⟩,
          ⟨by rw [hgx]; exact hb.2.2.1, by rw [hhx]; exact hb.2.2.2⟩, ?_, ?_, ?_⟩
        · intro k hk
          have hkM : k ≤ M := le_trans (le_of_lt (lt_f k)) (by rw [hk]; exact hle)
          have hgk : g k = (init k).1 := by dsimp [g]; rw [pair_le hkM]
          have hhk : h k = (init k).2 := by dsimp [h]; rw [pair_le hkM]
          rw [hgx, hhx, hgk, hhk, ← hk]
          exact hcomm k (by rw [hk]; exact hle)
        · intro j hj
          have hjM : j ≤ M := by
            have : (j : ℕ) + 1 = (x : ℕ) := congrArg PNat.val hj
            have : (x : ℕ) ≤ (M : ℕ) := hle
            change (j : ℕ) ≤ (M : ℕ); omega
          have hgj : g j = (init j).1 := by dsimp [g]; rw [pair_le hjM]
          have hhj : h j = (init j).2 := by dsimp [h]; rw [pair_le hjM]
          rw [hgj, hhj, hgx, hhx, ← hj]
          exact hinc j (by rw [hj]; exact hle)
        · intro k hge hfk hfk1
          have hxM : x = M := le_antisymm hle hge
          rw [hxM] at hfk hfk1 ⊢
          have hk1M : k + 1 ≤ M := by
            have h1 : k + 1 < f k := by
              have := val_add_two_le_f k; change (k : ℕ) + 1 < (f k : ℕ); omega
            exact le_trans (le_of_lt h1) hfk
          have hgk1 : g (k + 1) = (init (k + 1)).1 := by dsimp [g]; rw [pair_le hk1M]
          have hhk1 : h (k + 1) = (init (k + 1)).2 := by dsimp [h]; rw [pair_le hk1M]
          have hgM : g M = (init M).1 := by dsimp [g]; rw [pair_le le_rfl]
          have hhM : h M = (init M).2 := by dsimp [h]; rw [pair_le le_rfl]
          rw [hgM, hhM, hgk1, hhk1]
          exact hslackM k hfk hfk1
      · have hgt : M < x := lt_of_not_ge hle
        have hM_ge3 : 3 ≤ (M : ℕ) := le_trans (three_le_f 1) hM3
        have hx4 : 4 ≤ (x : ℕ) := by change (M : ℕ) < (x : ℕ) at hgt; omega
        by_cases hex : ∃ k : ℕ+, f k = x
        · rcases hex with ⟨k, rfl⟩
          have hpc := pair_comp (init := init) hgt
          have hgx : g (f k) = f (g k) := by dsimp [g, h]; rw [hpc]
          have hhx : h (f k) = f (h k) := by dsimp [g, h]; rw [hpc]
          have hk_lt : (k : ℕ) < v := by rw [← hx]; exact lt_f k
          have ihk := ih (k : ℕ) hk_lt k rfl
          have hlow_f : ∀ y : ℕ+, f k + 1 < y → f (f k) + 1 < f y := by
            intro y hy
            have h1 : (f k : ℕ) + 2 ≤ (y : ℕ) := hy
            have h2 : f (f k + 2) ≤ f y := f_strictMono.monotone h1
            change (f (f k + 2) : ℕ) ≤ (f y : ℕ) at h2
            have h3 := f_add_two_gt (f k)
            change (f (f k) : ℕ) + 1 < (f y : ℕ); omega
          have hup_f : ∀ y : ℕ+, y + 1 < f (f k) → f y + 1 < f (f (f k)) := by
            intro y hy
            exact f_lt_f_pred (lt_of_lt_of_le (show y < y + 1 by
              change (y : ℕ) < (y : ℕ) + 1; omega) (le_of_lt hy))
          refine ⟨⟨by rw [hgx]; exact hlow_f _ ihk.1.1, by rw [hhx]; exact hlow_f _ ihk.1.2⟩,
            ⟨by rw [hgx]; exact hup_f _ ihk.2.1.1, by rw [hhx]; exact hup_f _ ihk.2.1.2⟩,
            ?_, ?_, ?_⟩
          · intro k' hk'
            have : k' = k := f_injective hk'
            subst this; exact ⟨hgx, hhx⟩
          · intro j hj
            have hjk : (j : ℕ) < v := by
              rw [← hx]; have : (j : ℕ) + 1 = (f k : ℕ) := congrArg PNat.val hj; omega
            have ihj := ih (j : ℕ) hjk j rfl
            have hk2 : 2 ≤ (k : ℕ) := by
              have h3 : (f 1 : ℕ) < (f k : ℕ) := lt_of_le_of_lt hM3 hgt
              have h1 : 1 < k := f_lt_iff.mp h3
              change 1 < (k : ℕ) at h1; omega
            let k0 : ℕ+ := ⟨(k : ℕ) - 1, by omega⟩
            have hk0_add : k0 + 1 = k := PNat.eq (by change (k : ℕ) - 1 + 1 = (k : ℕ); omega)
            have hMj : M ≤ j := by
              change (M : ℕ) < (f k : ℕ) at hgt
              have : (j : ℕ) + 1 = (f k : ℕ) := congrArg PNat.val hj
              change (M : ℕ) ≤ (j : ℕ); omega
            have hfk0_j : f k0 ≤ j := by
              have h1 := f_val_add_one k0; rw [hk0_add] at h1
              have : (j : ℕ) + 1 = (f k : ℕ) := congrArg PNat.val hj
              change (f k0 : ℕ) ≤ (j : ℕ); omega
            have hj_fk1 : j < f (k0 + 1) := by
              rw [hk0_add, ← hj]; change (j : ℕ) < (j : ℕ) + 1; omega
            have hslack := ihj.2.2.2.2 k0 hMj hfk0_j hj_fk1
            rw [hk0_add] at hslack
            have hmin_eq : min (g (f k)) (h (f k)) = f (min (g k) (h k)) := by
              rw [hgx, hhx]; exact (f_strictMono.monotone.map_min).symm
            rw [hmin_eq]
            change (max (g j) (h j) : ℕ) < (f (min (g k) (h k)) : ℕ)
            omega
          · intro k' _ hfk' hfk1'
            have hkk' : k' = k := by
              have h1 : k' ≤ k := f_le_iff.mp hfk'
              have h2 : k < k' + 1 := f_lt_iff.mp hfk1'
              change (k' : ℕ) ≤ (k : ℕ) at h1
              change (k : ℕ) < (k' : ℕ) + 1 at h2
              exact PNat.eq (by omega)
            rw [hkk'] at hfk' hfk1' ⊢
            have hk1_lt : ((k + 1 : ℕ+) : ℕ) < v := by
              rw [← hx]; have := val_add_two_le_f k; change (k : ℕ) + 1 < (f k : ℕ); omega
            have ihk1 := ih ((k + 1 : ℕ+) : ℕ) hk1_lt (k + 1) rfl
            have hmax_val : max (g (f k) : ℕ) (h (f k) : ℕ) = (f (max (g k) (h k)) : ℕ) := by
              rw [hgx, hhx]
              rcases le_total (g k) (h k) with h1 | h1
              · rw [max_eq_right h1,
                  max_eq_right (show (f (g k) : ℕ) ≤ (f (h k) : ℕ) from f_strictMono.monotone h1)]
              · rw [max_eq_left h1,
                  max_eq_left (show (f (h k) : ℕ) ≤ (f (g k) : ℕ) from f_strictMono.monotone h1)]
            rw [hmax_val]
            have hlow_max : f k + 1 < max (g k) (h k) :=
              lt_of_lt_of_le ihk.1.1 (le_max_left _ _)
            have hlt_cross : max (g k) (h k) < min (g (k + 1)) (h (k + 1)) :=
              ihk1.2.2.2.1 k rfl
            have := step_slack hlow_max hlt_cross
            omega
        · have hpf := pair_free (init := init) hgt hex
          have hgx : g x = max (max (g (x - 1)) (h (x - 1)) + 1) (f x + 2) := by
            dsimp [g, h]; rw [hpf]
          have hhx : h x = max (max (g (x - 1)) (h (x - 1)) + 1) (f x + 2) := by
            dsimp [g, h]; rw [hpf]
          have hx1_val : ((x - 1 : ℕ+) : ℕ) = (x : ℕ) - 1 := by
            rw [PNat.sub_coe, if_pos (show (1 : ℕ+) < x by change 1 < (x : ℕ); omega)]; rfl
          have hx1_lt : ((x - 1 : ℕ+) : ℕ) < v := by rw [← hx]; omega
          have ihx1 := ih ((x - 1 : ℕ+) : ℕ) hx1_lt (x - 1) rfl
          have hgh_eq : g x = h x := by rw [hgx, hhx]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · rw [hgx]; exact lt_of_lt_of_le (show f x + 1 < f x + 2 by
              change (f x : ℕ) + 1 < (f x : ℕ) + 2; omega) (le_max_right _ _)
          · rw [← hgh_eq, hgx]; exact lt_of_lt_of_le (show f x + 1 < f x + 2 by
              change (f x : ℕ) + 1 < (f x : ℕ) + 2; omega) (le_max_right _ _)
          · by_cases hcase : max (g (x - 1)) (h (x - 1)) + 1 ≤ f x + 2
            · rw [hgx, max_eq_right hcase]
              have := f_add_four_lt_ff (m := x) (by omega)
              change (f x : ℕ) + 2 + 1 < (f (f x) : ℕ); omega
            · rw [hgx, max_eq_left (le_of_not_ge hcase)]
              have hup : max (g (x - 1)) (h (x - 1)) + 1 < f (f (x - 1)) := by
                rcases max_choice (g (x - 1)) (h (x - 1)) with h1 | h1
                · rw [h1]; exact ihx1.2.1.1
                · rw [h1]; exact ihx1.2.1.2
              have hfx_lt : f (x - 1) < f x :=
                f_strictMono (by change ((x - 1 : ℕ+) : ℕ) < (x : ℕ); omega)
              have hff_lt := f_lt_f_pred hfx_lt
              change (max (g (x - 1)) (h (x - 1)) : ℕ) + 1 + 1 < (f (f x) : ℕ)
              change (max (g (x - 1)) (h (x - 1)) : ℕ) + 1 < (f (f (x - 1)) : ℕ) at hup
              omega
          · rw [← hgh_eq]
            by_cases hcase : max (g (x - 1)) (h (x - 1)) + 1 ≤ f x + 2
            · rw [hgx, max_eq_right hcase]
              have := f_add_four_lt_ff (m := x) (by omega)
              change (f x : ℕ) + 2 + 1 < (f (f x) : ℕ); omega
            · rw [hgx, max_eq_left (le_of_not_ge hcase)]
              have hup : max (g (x - 1)) (h (x - 1)) + 1 < f (f (x - 1)) := by
                rcases max_choice (g (x - 1)) (h (x - 1)) with h1 | h1
                · rw [h1]; exact ihx1.2.1.1
                · rw [h1]; exact ihx1.2.1.2
              have hfx_lt : f (x - 1) < f x :=
                f_strictMono (by change ((x - 1 : ℕ+) : ℕ) < (x : ℕ); omega)
              have hff_lt := f_lt_f_pred hfx_lt
              change (max (g (x - 1)) (h (x - 1)) : ℕ) + 1 + 1 < (f (f x) : ℕ)
              change (max (g (x - 1)) (h (x - 1)) : ℕ) + 1 < (f (f (x - 1)) : ℕ) at hup
              omega
          · intro k hk; exact absurd ⟨k, hk⟩ hex
          · intro j hj
            have hjx : j = x - 1 := by
              have : (j : ℕ) + 1 = (x : ℕ) := congrArg PNat.val hj
              exact PNat.eq (by omega)
            subst hjx
            rw [← hgh_eq, min_self, hgx]
            exact lt_of_lt_of_le (show max (g (x - 1)) (h (x - 1)) < max (g (x - 1)) (h (x - 1)) + 1 by
              change (max (g (x - 1)) (h (x - 1)) : ℕ) < (max (g (x - 1)) (h (x - 1)) : ℕ) + 1; omega)
              (le_max_left _ _)
          · intro k _ hfk hfk1
            have hfk_lt : f k < x := lt_of_le_of_ne hfk (fun heq => hex ⟨k, heq⟩)
            have hfk_x1 : f k ≤ x - 1 := by
              change (f k : ℕ) < (x : ℕ) at hfk_lt
              change (f k : ℕ) ≤ ((x - 1 : ℕ+) : ℕ); omega
            have hx1_fk1 : x - 1 < f (k + 1) := by
              change ((x - 1 : ℕ+) : ℕ) < (f (k + 1) : ℕ)
              change (x : ℕ) < (f (k + 1) : ℕ) at hfk1; omega
            have hM_x1 : M ≤ x - 1 := by
              change (M : ℕ) < (x : ℕ) at hgt
              change (M : ℕ) ≤ ((x - 1 : ℕ+) : ℕ); omega
            have hslack : max (g (x - 1) : ℕ) (h (x - 1) : ℕ) + 2 * ((f (k + 1) : ℕ) - ((x - 1 : ℕ+) : ℕ)) ≤
                (f (min (g (k + 1)) (h (k + 1))) : ℕ) :=
              ihx1.2.2.2.2 k hM_x1 hfk_x1 hx1_fk1
            rw [← hgh_eq, max_self, hgx]
            by_cases hcase : max (g (x - 1)) (h (x - 1)) + 1 ≤ f x + 2
            · rw [max_eq_right hcase]
              have hk1_lt : ((k + 1 : ℕ+) : ℕ) < v := by
                rw [← hx]; have := val_add_two_le_f k
                change (f k : ℕ) < (x : ℕ) at hfk_lt; change (k : ℕ) + 1 < (x : ℕ); omega
              have ihk1 := ih ((k + 1 : ℕ+) : ℕ) hk1_lt (k + 1) rfl
              have hlow_min : f (k + 1) + 1 < min (g (k + 1)) (h (k + 1)) :=
                lt_min ihk1.1.1 ihk1.1.2
              have hb2 := branch2_slack hfk1 hlow_min
              change (f x : ℕ) + 2 + 2 * ((f (k + 1) : ℕ) - (x : ℕ)) ≤ _
              omega
            · rw [max_eq_left (le_of_not_ge hcase)]
              have hmax_p : ((max (g (x - 1)) (h (x - 1)) : ℕ+) : ℕ) = max (g (x - 1) : ℕ) (h (x - 1) : ℕ) := by
                rcases le_total (g (x - 1)) (h (x - 1)) with h1 | h1
                · rw [max_eq_right h1, max_eq_right (show (g (x - 1) : ℕ) ≤ (h (x - 1) : ℕ) from h1)]
                · rw [max_eq_left h1, max_eq_left (show (h (x - 1) : ℕ) ≤ (g (x - 1) : ℕ) from h1)]
              change ((max (g (x - 1)) (h (x - 1)) : ℕ+) : ℕ) + 1 + 2 * ((f (k + 1) : ℕ) - (x : ℕ)) ≤ _
              rw [hmax_p]
              change (x : ℕ) < (f (k + 1) : ℕ) at hfk1
              omega
  have hg_low : ∀ x, f x + 1 < g x := fun x => (hinv x).1.1
  have hh_low : ∀ x, f x + 1 < h x := fun x => (hinv x).1.2
  refine ⟨?_, ?_, ?_⟩
  · exact {
      superlinear := superlinear_of_lower hg_low
      increasing := fun n =>
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le ((hinv (n + 1)).2.2.2.1 n rfl) (min_le_left _ _))
      commutes := fun n => ((hinv (f n)).2.2.1 n rfl).1.symm
      lower := hg_low
      upper := fun n => (hinv n).2.1.1
      noFixpoint := noFixpoint_of_lower hg_low
    }
  · exact {
      superlinear := superlinear_of_lower hh_low
      increasing := fun n =>
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le ((hinv (n + 1)).2.2.2.1 n rfl) (min_le_right _ _))
      commutes := fun n => ((hinv (f n)).2.2.1 n rfl).2.symm
      lower := hh_low
      upper := fun n => (hinv n).2.1.2
      noFixpoint := noFixpoint_of_lower hh_low
    }
  · intro x hx hfree
    have hne : ¬∃ k : ℕ+, f k = x := fun ⟨k, hk⟩ => hfree k hk
    have hpf := pair_free (init := init) hx hne
    rw [hpf]

private lemma clause4 (m : ℕ+) (hm : m ∈ freePlaces) :
    ∃ g h : ℕ+ → ℕ+, IsSolution g ∧ IsSolution h ∧ g m ≠ h m ∧
      ∀ k ∈ freePlaces, k ≠ m → g k = h k := by
  have hne3 : (m : ℕ) ≠ 3 := by
    intro h3
    exact hm 1 (by rw [f_one]; exact PNat.eq h3.symm)
  by_cases h1 : (m : ℕ) = 1
  · have hm1 : m = 1 := PNat.eq h1
    subst hm1
    let init : ℕ+ → ℕ+ × ℕ+ := fun x =>
      if x = 1 then (5, 6) else if x = 2 then (9, 9) else (17, 23)
    have hres := pair_isSolution 3 init (by rw [f_one])
      (by
        intro j hj
        have h : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by have := j.pos; change (j : ℕ) + 1 ≤ 3 at hj; omega
        rcases h with h | h
        · have : j = 1 := PNat.eq h; subst this; decide
        · have : j = 2 := PNat.eq h; subst this; decide)
      (by
        intro k hk
        have h : (k : ℕ) = 1 := by
          by_contra hk1; have hk2 : 2 ≤ k := by change 2 ≤ (k : ℕ); have := k.pos; omega
          have := f_strictMono.monotone hk2
          change (f 2 : ℕ) ≤ (f k : ℕ) at this
          rw [f_val_2] at this
          change (f k : ℕ) ≤ 3 at hk; omega
        have : k = 1 := PNat.eq h; subst this
        rw [f_one]; dsimp [init]
        exact ⟨PNat.eq f_val_5.symm, PNat.eq f_val_6.symm⟩)
      (by
        intro x hx
        have : x = 1 ∨ x = 2 ∨ x = 3 := by
          have := x.pos; change (x : ℕ) ≤ 3 at hx
          rcases (show (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 by omega) with h | h | h
          · left; exact PNat.eq h
          · right; left; exact PNat.eq h
          · right; right; exact PNat.eq h
        rcases this with rfl | rfl | rfl <;> dsimp [init]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · change (f 1 : ℕ) + 1 < 5; rw [f_val_1]; omega
          · change (f 1 : ℕ) + 1 < 6; rw [f_val_1]; omega
          · change 5 + 1 < (f (f 1) : ℕ); rw [f_one, f_val_3]; omega
          · change 6 + 1 < (f (f 1) : ℕ); rw [f_one, f_val_3]; omega
        · refine ⟨?_, ?_, ?_, ?_⟩
          · change (f 2 : ℕ) + 1 < 9; rw [f_val_2]; omega
          · change (f 2 : ℕ) + 1 < 9; rw [f_val_2]; omega
          · change 9 + 1 < (f (f 2) : ℕ); rw [show f 2 = (5 : ℕ+) from PNat.eq f_val_2, f_val_5]; omega
          · change 9 + 1 < (f (f 2) : ℕ); rw [show f 2 = (5 : ℕ+) from PNat.eq f_val_2, f_val_5]; omega
        · refine ⟨?_, ?_, ?_, ?_⟩
          · change (f 3 : ℕ) + 1 < 17; rw [f_val_3]; omega
          · change (f 3 : ℕ) + 1 < 23; rw [f_val_3]; omega
          · change 17 + 1 < (f (f 3) : ℕ); rw [show f 3 = (8 : ℕ+) from PNat.eq f_val_3, f_val_8]; omega
          · change 23 + 1 < (f (f 3) : ℕ); rw [show f 3 = (8 : ℕ+) from PNat.eq f_val_3, f_val_8]; omega)
      (by
        intro k hk _
        have : k = 1 := by
          have hk_le : f k ≤ f 1 := by rw [f_one]; exact hk
          exact PNat.eq (le_antisymm (f_le_iff.mp hk_le) k.pos)
        subst this
        dsimp [init]
        change 23 + 2 * ((f 2 : ℕ) - 3) ≤ (f 9 : ℕ)
        rw [f_val_2, f_val_9]; omega)
    refine ⟨_, _, hres.1, hres.2.1, ?_, ?_⟩
    · rw [pair_le (by decide : (1 : ℕ+) ≤ 3)]; decide
    · intro k hk hkne
      by_cases hle : k ≤ 3
      · have hk2 : k = 2 := by
          have hkpos : 1 ≤ (k : ℕ) := k.pos
          change (k : ℕ) ≤ 3 at hle
          have hk1 : (k : ℕ) ≠ 1 := fun h => hkne (PNat.eq h)
          have hk3 : (k : ℕ) ≠ 3 := fun h => hk 1 (by rw [f_one]; exact PNat.eq h.symm)
          exact PNat.eq (by change (k : ℕ) = 2; omega)
        subst hk2; rw [pair_le (by decide : (2 : ℕ+) ≤ 3)]; decide
      · exact hres.2.2 k (lt_of_not_ge hle) hk
  · by_cases h2 : (m : ℕ) = 2
    · have hm2 : m = 2 := PNat.eq h2
      subst hm2
      let init : ℕ+ → ℕ+ × ℕ+ := fun x =>
        if x = 1 then (5, 5) else if x = 2 then (9, 10) else (17, 17)
      have hres := pair_isSolution 3 init (by rw [f_one])
        (by
          intro j hj
          have h : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by have := j.pos; change (j : ℕ) + 1 ≤ 3 at hj; omega
          rcases h with h | h
          · have : j = 1 := PNat.eq h; subst this; decide
          · have : j = 2 := PNat.eq h; subst this; decide)
        (by
          intro k hk
          have h : (k : ℕ) = 1 := by
            by_contra hk1; have hk2 : 2 ≤ k := by change 2 ≤ (k : ℕ); have := k.pos; omega
            have := f_strictMono.monotone hk2
            change (f 2 : ℕ) ≤ (f k : ℕ) at this
            rw [f_val_2] at this
            change (f k : ℕ) ≤ 3 at hk; omega
          have : k = 1 := PNat.eq h; subst this
          rw [f_one]; dsimp [init]
          exact ⟨PNat.eq f_val_5.symm, PNat.eq f_val_5.symm⟩)
        (by
          intro x hx
          have : x = 1 ∨ x = 2 ∨ x = 3 := by
            have := x.pos; change (x : ℕ) ≤ 3 at hx
            rcases (show (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 by omega) with h | h | h
            · left; exact PNat.eq h
            · right; left; exact PNat.eq h
            · right; right; exact PNat.eq h
          rcases this with rfl | rfl | rfl <;> dsimp [init]
          · refine ⟨?_, ?_, ?_, ?_⟩
            · change (f 1 : ℕ) + 1 < 5; rw [f_val_1]; omega
            · change (f 1 : ℕ) + 1 < 5; rw [f_val_1]; omega
            · change 5 + 1 < (f (f 1) : ℕ); rw [f_one, f_val_3]; omega
            · change 5 + 1 < (f (f 1) : ℕ); rw [f_one, f_val_3]; omega
          · refine ⟨?_, ?_, ?_, ?_⟩
            · change (f 2 : ℕ) + 1 < 9; rw [f_val_2]; omega
            · change (f 2 : ℕ) + 1 < 10; rw [f_val_2]; omega
            · change 9 + 1 < (f (f 2) : ℕ); rw [show f 2 = (5 : ℕ+) from PNat.eq f_val_2, f_val_5]; omega
            · change 10 + 1 < (f (f 2) : ℕ); rw [show f 2 = (5 : ℕ+) from PNat.eq f_val_2, f_val_5]; omega
          · refine ⟨?_, ?_, ?_, ?_⟩
            · change (f 3 : ℕ) + 1 < 17; rw [f_val_3]; omega
            · change (f 3 : ℕ) + 1 < 17; rw [f_val_3]; omega
            · change 17 + 1 < (f (f 3) : ℕ); rw [show f 3 = (8 : ℕ+) from PNat.eq f_val_3, f_val_8]; omega
            · change 17 + 1 < (f (f 3) : ℕ); rw [show f 3 = (8 : ℕ+) from PNat.eq f_val_3, f_val_8]; omega)
        (by
          intro k hk _
          have : k = 1 := by
            have hk_le : f k ≤ f 1 := by rw [f_one]; exact hk
            exact PNat.eq (le_antisymm (f_le_iff.mp hk_le) k.pos)
          subst this
          dsimp [init]
          change 17 + 2 * ((f 2 : ℕ) - 3) ≤ (f 9 : ℕ)
          rw [f_val_2, f_val_9]; omega)
      refine ⟨_, _, hres.1, hres.2.1, ?_, ?_⟩
      · rw [pair_le (by decide : (2 : ℕ+) ≤ 3)]; decide
      · intro k hk hkne
        by_cases hle : k ≤ 3
        · have hk1 : k = 1 := by
            have hkpos : 1 ≤ (k : ℕ) := k.pos
            change (k : ℕ) ≤ 3 at hle
            have hk2' : (k : ℕ) ≠ 2 := fun h => hkne (PNat.eq h)
            have hk3 : (k : ℕ) ≠ 3 := fun h => hk 1 (by rw [f_one]; exact PNat.eq h.symm)
            exact PNat.eq (by change (k : ℕ) = 1; omega)
          subst hk1; rw [pair_le (by decide : (1 : ℕ+) ≤ 3)]; decide
        · exact hres.2.2 k (lt_of_not_ge hle) hk
    · have hm4 : 4 ≤ (m : ℕ) := by have := m.pos; omega
      have hfm_gt : f 1 < m := by rw [f_one]; change 3 < (m : ℕ); omega
      let g0 : ℕ+ → ℕ+ := ext 1 baseSeq (fun _ => false)
      have hinv0 := ext_inv 1 baseSeq (fun _ => false) baseSeq_inc baseSeq_comm baseSeq_bnd
      let init : ℕ+ → ℕ+ × ℕ+ := fun x => if x = m then (g0 m, g0 m + 1) else (g0 x, g0 x)
      have hres := pair_isSolution m init (le_of_lt hfm_gt)
        (by
          intro j hj
          have hjm : j ≠ m := fun heq => by
            rw [heq] at hj; change (m : ℕ) + 1 ≤ (m : ℕ) at hj; omega
          have hinc0 : g0 j < g0 (j + 1) := (hinv0 (j + 1)).2.2.2.1 j rfl
          dsimp [init]
          rw [if_neg hjm, max_self]
          by_cases hjp : j + 1 = m
          · rw [if_pos hjp]
            have hle : g0 m ≤ g0 m + 1 := by change (g0 m : ℕ) ≤ (g0 m : ℕ) + 1; omega
            dsimp only
            rw [min_eq_left hle]
            rwa [hjp] at hinc0
          · rw [if_neg hjp]; dsimp only; rw [min_self]; exact hinc0)
        (by
          intro k hk
          have hfkm : f k ≠ m := hm k
          have hkm : k ≠ m := fun heq => by
            rw [heq] at hk; have := lt_f m; change (m : ℕ) < (f m : ℕ) at this
            change (f m : ℕ) ≤ (m : ℕ) at hk; omega
          dsimp [init]
          rw [if_neg hfkm, if_neg hkm]
          have hc := (hinv0 (f k)).2.2.1 k rfl
          exact ⟨hc, hc⟩)
        (by
          intro x _
          dsimp [init]
          have h0 := hinv0 x
          by_cases hxm : x = m
          · rw [if_pos hxm, hxm]
            have hfree : ¬∃ k : ℕ+, f k = m := fun ⟨k, hk⟩ => hm k hk
            have hgm_eq : g0 m = max (g0 (m - 1) + 1) (f m + 2) := by
              dsimp [g0]; rw [ext_free hfm_gt hfree]; simp
            have hup2 : g0 m + 1 + 1 < f (f m) := by
              have hm1_val : ((m - 1 : ℕ+) : ℕ) = (m : ℕ) - 1 := by
                rw [PNat.sub_coe, if_pos (show (1 : ℕ+) < m by change 1 < (m : ℕ); omega)]; rfl
              by_cases hcase : g0 (m - 1) + 1 ≤ f m + 2
              · rw [hgm_eq, max_eq_right hcase]
                have := f_add_four_lt_ff (m := m) (by omega)
                change (f m : ℕ) + 2 + 1 + 1 < (f (f m) : ℕ); omega
              · rw [hgm_eq, max_eq_left (le_of_not_ge hcase)]
                have hup1 := (hinv0 (m - 1)).2.1
                have hfx_lt : f (m - 1) < f m := f_strictMono (by change ((m - 1 : ℕ+) : ℕ) < (m : ℕ); omega)
                have hff_lt := f_lt_f_pred hfx_lt
                change (g0 (m - 1) : ℕ) + 1 + 1 + 1 < (f (f m) : ℕ)
                change (g0 (m - 1) : ℕ) + 1 < (f (f (m - 1)) : ℕ) at hup1
                omega
            have h0m := hinv0 m
            exact ⟨h0m.1, lt_trans h0m.1 (show g0 m < g0 m + 1 by change (g0 m : ℕ) < (g0 m : ℕ) + 1; omega),
              h0m.2.1, hup2⟩
          · rw [if_neg hxm]; exact ⟨h0.1, h0.1, h0.2.1, h0.2.1⟩)
        (by
          intro k hk hk1
          have hk1m : k + 1 ≠ m := fun heq => by
            have h1 := val_add_two_le_f k
            rw [← heq] at hk
            change (f k : ℕ) ≤ (k : ℕ) + 1 at hk
            omega
          dsimp [init]
          rw [if_pos rfl, if_neg hk1m]
          dsimp only
          rw [min_self]
          have hmax : max (g0 m) (g0 m + 1) = g0 m + 1 :=
            max_eq_right (le_of_lt (show g0 m < g0 m + 1 by change (g0 m : ℕ) < (g0 m : ℕ) + 1; omega))
          have hslack : (g0 m : ℕ) + 2 * ((f (k + 1) : ℕ) - (m : ℕ)) + 1 ≤ (f (g0 (k + 1)) : ℕ) :=
            (hinv0 m).2.2.2.2 k (le_of_lt hfm_gt) hk hk1
          change max (g0 m : ℕ) ((g0 m : ℕ) + 1) + 2 * ((f (k + 1) : ℕ) - (m : ℕ)) ≤ (f (g0 (k + 1)) : ℕ)
          omega)
      refine ⟨_, _, hres.1, hres.2.1, ?_, ?_⟩
      · rw [pair_le le_rfl]; dsimp [init]; rw [if_pos rfl]
        intro heq; have := congrArg PNat.val heq; simp at this
      · intro k hk hkne
        by_cases hle : k ≤ m
        · rw [pair_le hle]; dsimp [init]; rw [if_neg hkne]
        · exact hres.2.2 k (lt_of_not_ge hle) hk

private lemma clause5 (N : ℕ+) (a : ℕ+ → ℕ+)
    (hinc : ∀ n, n < f N → a n < a (n + 1))
    (hcomm : ∀ n, n ≤ N → f (a n) = a (f n))
    (hbnd : ∀ n, n ≤ f N → f n + 1 < a n ∧ a n + 1 < f (f n) ∧ a n ≠ n) :
    ∃ g : ℕ+ → ℕ+, IsSolution g ∧ ∀ n, n ≤ f N → g n = a n :=
  ⟨ext N a (fun _ => false), ext_isSolution N a _ hinc hcomm hbnd, fun _ hn => ext_le hn⟩

private theorem main_proof :
    Cardinal.mk {g : ℕ+ → ℕ+ // IsSolution g} = Cardinal.continuum ∧
    freePlaces.Infinite ∧
    (∀ g h : ℕ+ → ℕ+, IsSolution g → IsSolution h → (∀ m ∈ freePlaces, g m = h m) → g = h) ∧
    (∀ m ∈ freePlaces, ∃ g h : ℕ+ → ℕ+, IsSolution g ∧ IsSolution h ∧ g m ≠ h m ∧
      ∀ k ∈ freePlaces, k ≠ m → g k = h k) ∧
    (∀ (N : ℕ+) (a : ℕ+ → ℕ+),
      (∀ n, n < f N → a n < a (n + 1)) →
      (∀ n, n ≤ N → f (a n) = a (f n)) →
      (∀ n, n ≤ f N → f n + 1 < a n ∧ a n + 1 < f (f n) ∧ a n ≠ n) →
      ∃ g : ℕ+ → ℕ+, IsSolution g ∧ ∀ n, n ≤ f N → g n = a n) :=
  ⟨clause1, clause2, clause3, clause4, clause5⟩

end OMA.P_mo_449289_c2

theorem OMA.solution : type_of% @OMA.S_mo_449289_c2.main :=
  OMA.P_mo_449289_c2.main_proof
