import OMAStatements.S_mo_293764

namespace OMA.P_mo_293764

open OMA.S_mo_293764 ArithmeticFunction

private def sigmaF (k n : ℕ) : ℕ :=
  (((List.range n).map (· + 1)).filter (fun d => n % d == 0)).foldl (fun acc d => acc + d ^ k) 0

private lemma foldl_add_eq (acc : ℕ) (l : List ℕ) (f : ℕ → ℕ) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma sigmaF_eq_sigma (k n : ℕ) (hn : 1 ≤ n) :
    sigmaF k n = ArithmeticFunction.sigma k n := by
  unfold sigmaF
  rw [foldl_add_eq, zero_add]
  rw [ArithmeticFunction.sigma_apply]
  have hnodup : (((List.range n).map (· + 1)).filter (fun d => n % d == 0)).Nodup := by
    refine List.Nodup.filter _ ?_
    exact (List.nodup_range).map (fun a b h => by omega)
  have hset : (((List.range n).map (· + 1)).filter (fun d => n % d == 0)).toFinset = n.divisors := by
    ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq,
      Nat.mem_divisors, ne_eq]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hdvd⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hdvd, by omega⟩
    · rintro ⟨hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨d - 1, by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
  rw [← hset, List.sum_toFinset _ hnodup]

private def convF (k l n : ℕ) : ℤ :=
  ((List.range (n - 1)).map (fun i =>
    let m := i + 1
    (sigmaF k m : ℤ) * (sigmaF l (n - m) : ℤ))).sum

private lemma convF_eq_conv (k l n : ℕ) (hn : 1 ≤ n) :
    convF k l n = conv k l n := by
  unfold convF conv
  have hnodup : (List.range (n - 1)).Nodup := List.nodup_range
  have hbij : ((List.range (n - 1)).map (fun i =>
      (sigmaF k (i + 1) : ℤ) * (sigmaF l (n - (i + 1)) : ℤ))).sum =
      ∑ i ∈ Finset.range (n - 1), (sigmaF k (i + 1) : ℤ) * (sigmaF l (n - (i + 1)) : ℤ) := by
    rw [← List.sum_toFinset (fun i => (sigmaF k (i + 1) : ℤ) * (sigmaF l (n - (i + 1)) : ℤ)) hnodup]
    congr 1; ext i; simp
  rw [hbij]
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega
  · intro a _ b _ h; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; simp only [Finset.mem_range] at hi
    rw [sigmaF_eq_sigma k (i + 1) (by omega), sigmaF_eq_sigma l (n - (i + 1)) (by omega)]

private def checkOne (n : ℕ) : Bool :=
  (12 * convF 1 1 n == 5 * (sigmaF 3 n : ℤ) + (1 - 6 * (n : ℤ)) * (sigmaF 1 n : ℤ)) &&
  (240 * convF 1 3 n == 21 * (sigmaF 5 n : ℤ) - 10 * (3 * (n : ℤ) - 1) * (sigmaF 3 n : ℤ) - (sigmaF 1 n : ℤ))

private lemma check_1_15 : ∀ i ∈ List.range 15, checkOne (i + 1) = true := by decide
private lemma check_16_30 : ∀ i ∈ List.range 15, checkOne (i + 16) = true := by decide
private lemma check_31_45 : ∀ i ∈ List.range 15, checkOne (i + 31) = true := by decide
private lemma check_46_60 : ∀ i ∈ List.range 15, checkOne (i + 46) = true := by decide

private lemma proof : ∀ n ∈ Finset.Icc 1 60,
    12 * conv 1 1 n = 5 * ((ArithmeticFunction.sigma 3 n : ℕ) : ℤ) + (1 - 6 * (n : ℤ)) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) ∧
    240 * conv 1 3 n = 21 * ((ArithmeticFunction.sigma 5 n : ℕ) : ℤ) - 10 * (3 * (n : ℤ) - 1) * ((ArithmeticFunction.sigma 3 n : ℕ) : ℤ)
      - ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hchk : checkOne n = true := by
    by_cases h1 : n ≤ 15
    · have := check_1_15 (n - 1) (List.mem_range.mpr (by omega)); simpa [show n - 1 + 1 = n by omega] using this
    · by_cases h2 : n ≤ 30
      · have := check_16_30 (n - 16) (List.mem_range.mpr (by omega)); simpa [show n - 16 + 16 = n by omega] using this
      · by_cases h3 : n ≤ 45
        · have := check_31_45 (n - 31) (List.mem_range.mpr (by omega)); simpa [show n - 31 + 31 = n by omega] using this
        · have := check_46_60 (n - 46) (List.mem_range.mpr (by omega)); simpa [show n - 46 + 46 = n by omega] using this
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at hchk
  rw [← convF_eq_conv 1 1 n hn.1, ← convF_eq_conv 1 3 n hn.1,
      ← sigmaF_eq_sigma 1 n hn.1, ← sigmaF_eq_sigma 3 n hn.1, ← sigmaF_eq_sigma 5 n hn.1]
  exact hchk

end OMA.P_mo_293764

theorem OMA.solution : type_of% @OMA.S_mo_293764.main :=
  OMA.P_mo_293764.proof
