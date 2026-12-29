import OMAStatements.S_mo_348907

namespace OMA.P_mo_348907

open OMA.S_mo_348907

private def prefOK (d n : ℕ) (w : List (Fin d)) : Bool :=
  (List.finRange d).all fun j =>
    (w.count j ≤ n) && (List.finRange d).all fun l => !(decide (j ≤ l)) || decide (w.count j ≤ w.count l)

private def validWords (d n : ℕ) : ℕ → List (List (Fin d))
  | 0 => [[]]
  | m + 1 =>
    (validWords d n m).flatMap fun w =>
      ((List.finRange d).map fun s => w ++ [s]).filter (prefOK d n)

private lemma mem_words (d : ℕ) : ∀ (m : ℕ) (w : List (Fin d)), w ∈ words d m ↔ w.length = m := by
  intro m
  induction m with
  | zero => intro w; simp [words]
  | succ k ih =>
    intro w
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨u, hu, s, rfl⟩
      have := (ih u).mp hu
      simp [this]
    · intro hlen
      have hne : w ≠ [] := by intro h; simp [h] at hlen
      refine ⟨w.dropLast, (ih _).mpr (by simp [hlen]), w.getLast hne, List.dropLast_append_getLast hne⟩

private lemma prefOK_take_mono {d n : ℕ} {w : List (Fin d)} (h : prefOK d n w = true)
    (j : Fin d) : w.count j ≤ n := by
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  exact hj.1

private lemma count_le_of_prefix {d : ℕ} {u w : List (Fin d)} (h : u <+: w) (j : Fin d) :
    u.count j ≤ w.count j := by
  obtain ⟨t, rfl⟩ := h
  simp [List.count_append]

private lemma mem_validWords (d n : ℕ) : ∀ (m : ℕ) (w : List (Fin d)),
    w ∈ validWords d n m ↔
      w.length = m ∧ ∀ t ≤ m, prefOK d n (w.take t) = true := by
  intro m
  induction m with
  | zero =>
    intro w
    simp only [validWords, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨rfl, fun t ht => ?_⟩
      have : t = 0 := by omega
      subst this
      simp [prefOK]
    · rintro ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    intro w
    simp only [validWords, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨u, hu, ⟨s, rfl⟩, hok⟩
      obtain ⟨hulen, huok⟩ := (ih u).mp hu
      refine ⟨by simp [hulen], fun t ht => ?_⟩
      by_cases htk : t ≤ k
      · have htk' : (u ++ [s]).take t = u.take t := by
          rw [List.take_append_of_le_length (by omega)]
        rw [htk']; exact huok t htk
      · have hteq : t = k + 1 := by omega
        subst hteq
        have htk' : (u ++ [s]).take (k + 1) = u ++ [s] := by
          rw [List.take_of_length_le (by simp [hulen])]
        rwa [htk']
    · rintro ⟨hlen, hok⟩
      have hne : w ≠ [] := by intro h; simp [h] at hlen
      have hu_eq : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      have hdl_len : w.dropLast.length = k := by simp [hlen]
      refine ⟨w.dropLast, (ih _).mpr ⟨hdl_len, fun t ht => ?_⟩, ⟨w.getLast hne, hu_eq⟩, ?_⟩
      · have htk : w.dropLast.take t = w.take t := by
          conv_rhs => rw [← hu_eq]
          rw [List.take_append_of_le_length (by omega)]
        rw [htk]; exact hok t (by omega)
      · have := hok (k + 1) le_rfl
        rwa [List.take_of_length_le (by omega)] at this

private lemma isPath_iff_all_prefOK (d n : ℕ) (w : List (Fin d)) (hlen : w.length = d * n) :
    isPath d n w = true ↔
      (∀ t ≤ d * n, prefOK d n (w.take t) = true) ∧
      (∀ j : Fin d, w.count j = n) := by
  simp only [isPath, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_finRange,
    forall_true_left, beq_iff_eq, hlen, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, h2⟩
    simp only [prefOK, List.all_eq_true, List.mem_finRange, forall_true_left, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    intro j
    refine ⟨?_, fun l => h1 t (by omega) j l⟩
    calc (w.take t).count j ≤ w.count j := count_le_of_prefix (List.take_prefix t w) j
      _ = n := h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht j l => ?_, h2⟩
    have hj := List.all_eq_true.mp (h1 t (by omega)) j (List.mem_finRange j)
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hj
    exact hj.2 l

private lemma nodup_validWords (d n : ℕ) : ∀ m : ℕ, (validWords d n m).Nodup := by
  intro m
  induction m with
  | zero => simp [validWords]
  | succ k ih =>
    simp only [validWords]
    rw [List.nodup_flatMap]
    refine ⟨fun w _ => List.Nodup.filter _ (List.Nodup.map (fun a b h => by simpa using h) (List.nodup_finRange d)), ?_⟩
    exact ih.pairwise_of_forall_ne fun w1 _ w2 _ hne => by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx1 hx2
      simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and] at hx1 hx2
      obtain ⟨⟨s1, rfl⟩, _⟩ := hx1
      obtain ⟨⟨s2, heq⟩, _⟩ := hx2
      exact hne (by
        have := congrArg List.dropLast heq
        simpa using this.symm)

private lemma nodup_words (d : ℕ) : ∀ m : ℕ, (words d m).Nodup := by
  intro m
  induction m with
  | zero => simp [words]
  | succ k ih =>
    simp only [words]
    rw [List.nodup_flatMap]
    refine ⟨fun w _ => List.Nodup.map (fun a b h => by simpa using h) (List.nodup_finRange d), ?_⟩
    exact ih.pairwise_of_forall_ne fun w1 _ w2 _ hne => by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx1 hx2
      simp only [List.mem_map, List.mem_finRange, true_and] at hx1 hx2
      obtain ⟨s1, rfl⟩ := hx1
      obtain ⟨s2, heq⟩ := hx2
      exact hne (by
        have := congrArg List.dropLast heq
        simpa using this.symm)

private def Nfast (d n k : ℕ) : ℕ :=
  ((validWords d n (d * n)).filter fun w =>
    ((List.finRange d).all fun j => w.count j == n) && (asc w == k)).length

private lemma N_eq_Nfast (d n k : ℕ) : N d n k = Nfast d n k := by
  unfold N Nfast
  have h1 := ((nodup_words d (d * n)).filter (fun w => isPath d n w && (asc w == k)))
  have h2 := ((nodup_validWords d n (d * n)).filter (fun w =>
    ((List.finRange d).all fun j => w.count j == n) && (asc w == k)))
  have hperm : ((words d (d * n)).filter fun w => isPath d n w && (asc w == k)).Perm
      ((validWords d n (d * n)).filter fun w =>
        ((List.finRange d).all fun j => w.count j == n) && (asc w == k)) := by
    rw [List.perm_ext_iff_of_nodup h1 h2]
    intro w
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, mem_words, mem_validWords,
      List.all_eq_true, List.mem_finRange, forall_true_left]
    constructor
    · rintro ⟨hlen, hpath, hasc⟩
      obtain ⟨hpref, hcnt⟩ := (isPath_iff_all_prefOK d n w hlen).mp hpath
      exact ⟨⟨hlen, hpref⟩, hcnt, hasc⟩
    · rintro ⟨⟨hlen, hpref⟩, hcnt, hasc⟩
      exact ⟨hlen, (isPath_iff_all_prefOK d n w hlen).mpr ⟨hpref, hcnt⟩, hasc⟩
  exact hperm.length_eq

private lemma val_2_1_0 : Nfast 2 1 0 = 1 := by decide
private lemma val_2_2_0 : Nfast 2 2 0 = 1 := by decide
private lemma val_2_2_1 : Nfast 2 2 1 = 1 := by decide
private lemma val_2_3_0 : Nfast 2 3 0 = 1 := by decide
private lemma val_2_3_1 : Nfast 2 3 1 = 3 := by decide
private lemma val_2_3_2 : Nfast 2 3 2 = 1 := by decide
private lemma val_2_4_0 : Nfast 2 4 0 = 1 := by decide
private lemma val_2_4_1 : Nfast 2 4 1 = 6 := by decide
private lemma val_2_4_2 : Nfast 2 4 2 = 6 := by decide
private lemma val_2_4_3 : Nfast 2 4 3 = 1 := by decide
private lemma val_2_5_0 : Nfast 2 5 0 = 1 := by decide
private lemma val_2_5_1 : Nfast 2 5 1 = 10 := by decide
private lemma val_2_5_2 : Nfast 2 5 2 = 20 := by decide
private lemma val_2_5_3 : Nfast 2 5 3 = 10 := by decide
private lemma val_2_5_4 : Nfast 2 5 4 = 1 := by decide
private lemma val_3_1_0 : Nfast 3 1 0 = 1 := by decide
private lemma val_3_2_0 : Nfast 3 2 0 = 1 := by decide
private lemma val_3_2_1 : Nfast 3 2 1 = 3 := by decide
private lemma val_3_2_2 : Nfast 3 2 2 = 1 := by decide

private lemma proof :
    (∀ n ∈ Finset.Icc 2 5, ∀ k ∈ Finset.range ((2 - 1) * (n - 1) + 1),
      (n + 2 - 1).choose 2 * N 2 n k =
        ∑ h ∈ Finset.range 3, ((2 - 1) * (n - 1) - k + h).choose h * (n + k + 2 - h - 1).choose (2 - h) *
          (if h ≤ k then N 2 (n - 1) (k - h) else 0)) ∧
    (∀ n ∈ Finset.Icc 2 2, ∀ k ∈ Finset.range ((3 - 1) * (n - 1) + 1),
      (n + 3 - 1).choose 3 * N 3 n k =
        ∑ h ∈ Finset.range 4, ((3 - 1) * (n - 1) - k + h).choose h * (n + k + 3 - h - 1).choose (3 - h) *
          (if h ≤ k then N 3 (n - 1) (k - h) else 0)) := by
  simp only [N_eq_Nfast]
  constructor
  · intro n hn k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have hk' := Finset.mem_range.mp hk
    interval_cases n <;> interval_cases k <;>
      simp [Finset.sum_range_succ, val_2_1_0, val_2_2_0, val_2_2_1, val_2_3_0, val_2_3_1, val_2_3_2,
        val_2_4_0, val_2_4_1, val_2_4_2, val_2_4_3, val_2_5_0, val_2_5_1, val_2_5_2, val_2_5_3,
        val_2_5_4, Nat.choose] <;> decide
  · intro n hn k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have hk' := Finset.mem_range.mp hk
    interval_cases n <;> interval_cases k <;>
      simp [Finset.sum_range_succ, val_3_1_0, val_3_2_0, val_3_2_1, val_3_2_2, Nat.choose] <;> decide

end OMA.P_mo_348907

theorem OMA.solution : type_of% @OMA.S_mo_348907.main :=
  OMA.P_mo_348907.proof
