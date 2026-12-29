import OMAStatements.S_mo_362193

namespace OMA.P_mo_362193

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, b, m =>
    if b = 0 then 1 % m
    else if b % 2 = 1 then powModFuel fuel (a * a % m) (b / 2) m * a % m
    else powModFuel fuel (a * a % m) (b / 2) m

private lemma powModFuel_eq (fuel a b m : ℕ) (hb : b < 2 ^ fuel) :
    powModFuel fuel a b m = a ^ b % m := by
  induction fuel generalizing a b with
  | zero =>
    have hb0 : b = 0 := by norm_num at hb; omega
    subst hb0; simp [powModFuel]
  | succ f ih =>
    unfold powModFuel
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp only [hb0, ↓reduceIte]
      have hhalf : b / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ]; ring
        omega
      by_cases hodd : b % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [ih (a * a % m) (b / 2) hhalf]
        have heq : b = 2 * (b / 2) + 1 := by omega
        calc (a * a % m) ^ (b / 2) % m * a % m
            = (a * a) ^ (b / 2) % m * a % m := by rw [← Nat.pow_mod]
          _ = (a * a) ^ (b / 2) * a % m := by rw [Nat.mod_mul_mod]
          _ = a ^ (2 * (b / 2) + 1) % m := by rw [pow_succ, pow_mul, sq]
          _ = a ^ b % m := by rw [← heq]
      · simp only [hodd, ↓reduceIte]
        rw [ih (a * a % m) (b / 2) hhalf]
        have heq : b = 2 * (b / 2) := by omega
        calc (a * a % m) ^ (b / 2) % m
            = (a * a) ^ (b / 2) % m := by rw [← Nat.pow_mod]
          _ = a ^ (2 * (b / 2)) % m := by rw [pow_mul, sq]
          _ = a ^ b % m := by rw [← heq]

private def hasRep (k p : ℕ) : Bool :=
  (List.range 6).any fun y =>
    (List.range 23).any fun x => x * x + k * y * y == p

private lemma hasRep_iff (k p : ℕ) (hk : 27 ≤ k) (hp : p < 500) :
    hasRep k p = true ↔ ∃ x y : ℕ, p = x ^ 2 + k * y ^ 2 := by
  constructor
  · intro h
    simp only [hasRep, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨y, _, x, _, hxy⟩ := h
    exact ⟨x, y, by rw [← hxy]; ring⟩
  · rintro ⟨x, y, hxy⟩
    have hx : x < 23 := by
      by_contra hge
      have h23 : 23 * 23 ≤ x * x := Nat.mul_le_mul (show 23 ≤ x by omega) (show 23 ≤ x by omega)
      have hx2 : x ^ 2 = x * x := by ring
      omega
    have hy : y < 6 := by
      by_contra hge
      have h36 : 36 ≤ y * y := Nat.mul_le_mul (show 6 ≤ y by omega) (show 6 ≤ y by omega)
      have hky : 27 * 36 ≤ k * (y * y) := Nat.mul_le_mul hk h36
      have hky' : k * y ^ 2 = k * (y * y) := by ring
      omega
    simp only [hasRep, List.any_eq_true, beq_iff_eq]
    exact ⟨y, List.mem_range.mpr hy, x, List.mem_range.mpr hx, by rw [hxy]; ring⟩

private def okPrime (d k p : ℕ) : Bool :=
  if p % d == 1 then
    ((powModFuel 10 2 ((p - 1) / d) p == 1) == hasRep k p)
  else true

private def isPr (p : ℕ) : Bool :=
  2 ≤ p && (List.range 23).all fun d => !(2 ≤ d && d < p && p % d == 0)

private lemma isPr_of_prime {p : ℕ} (hp : p.Prime) : isPr p = true := by
  simp only [isPr, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨⟨hd2, hdp⟩, hdvd⟩ := h
  have := (Nat.prime_def_lt.mp hp).2 d hdp (Nat.dvd_of_mod_eq_zero hdvd)
  omega

private def checkOne (d k p : ℕ) : Bool := !isPr p || okPrime d k p

private def checkRange (d k start len : ℕ) : Bool :=
  (List.range len).all fun i => checkOne d k (start + i)

private lemma c3_0 : checkRange 3 27 0 50 = true := by decide
private lemma c4_0 : checkRange 4 64 0 50 = true := by decide
private lemma c3_50 : checkRange 3 27 50 50 = true := by decide
private lemma c4_50 : checkRange 4 64 50 50 = true := by decide
private lemma c3_100 : checkRange 3 27 100 50 = true := by decide
private lemma c4_100 : checkRange 4 64 100 50 = true := by decide
private lemma c3_150 : checkRange 3 27 150 50 = true := by decide
private lemma c4_150 : checkRange 4 64 150 50 = true := by decide
private lemma c3_200 : checkRange 3 27 200 50 = true := by decide
private lemma c4_200 : checkRange 4 64 200 50 = true := by decide
private lemma c3_250 : checkRange 3 27 250 50 = true := by decide
private lemma c4_250 : checkRange 4 64 250 50 = true := by decide
private lemma c3_300 : checkRange 3 27 300 50 = true := by decide
private lemma c4_300 : checkRange 4 64 300 50 = true := by decide
private lemma c3_350 : checkRange 3 27 350 50 = true := by decide
private lemma c4_350 : checkRange 4 64 350 50 = true := by decide
private lemma c3_400 : checkRange 3 27 400 50 = true := by decide
private lemma c4_400 : checkRange 4 64 400 50 = true := by decide
private lemma c3_450 : checkRange 3 27 450 50 = true := by decide
private lemma c4_450 : checkRange 4 64 450 50 = true := by decide

private lemma all_ok (d k : ℕ)
    (h0 : checkRange d k 0 50 = true) (h1 : checkRange d k 50 50 = true)
    (h2 : checkRange d k 100 50 = true) (h3 : checkRange d k 150 50 = true)
    (h4 : checkRange d k 200 50 = true) (h5 : checkRange d k 250 50 = true)
    (h6 : checkRange d k 300 50 = true) (h7 : checkRange d k 350 50 = true)
    (h8 : checkRange d k 400 50 = true) (h9 : checkRange d k 450 50 = true)
    (p : ℕ) (hp : p < 500) : checkOne d k p = true := by
  have step : ∀ s, checkRange d k s 50 = true → s ≤ p → p < s + 50 → checkOne d k p = true := by
    intro s hs hlo hhi
    have := List.all_eq_true.mp hs (p - s) (List.mem_range.mpr (by omega))
    rwa [show s + (p - s) = p by omega] at this
  by_cases c0 : p < 50
  · exact step 0 h0 (by omega) c0
  by_cases c1 : p < 100
  · exact step 50 h1 (by omega) c1
  by_cases c2 : p < 150
  · exact step 100 h2 (by omega) c2
  by_cases c3 : p < 200
  · exact step 150 h3 (by omega) c3
  by_cases c4 : p < 250
  · exact step 200 h4 (by omega) c4
  by_cases c5 : p < 300
  · exact step 250 h5 (by omega) c5
  by_cases c6 : p < 350
  · exact step 300 h6 (by omega) c6
  by_cases c7 : p < 400
  · exact step 350 h7 (by omega) c7
  by_cases c8 : p < 450
  · exact step 400 h8 (by omega) c8
  exact step 450 h9 (by omega) hp

private lemma proof :
    (∀ p : ℕ, p < 500 → p.Prime → p % 3 = 1 →
      (2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2)) ∧
    (∀ p : ℕ, p < 500 → p.Prime → p % 4 = 1 →
      (2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 64 * y ^ 2)) := by
  have go : ∀ d k, 27 ≤ k → 1 ≤ d → (∀ p < 500, checkOne d k p = true) →
      ∀ p < 500, p.Prime → p % d = 1 →
        (2 ^ ((p - 1) / d) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + k * y ^ 2) := by
    intro d k hk hd hchk p hlt hp hmod
    have h1 := hchk p hlt
    simp only [checkOne, isPr_of_prime hp, Bool.not_true, Bool.false_or, okPrime, hmod,
      beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h1
    have hpow : powModFuel 10 2 ((p - 1) / d) p = 2 ^ ((p - 1) / d) % p := by
      apply powModFuel_eq
      have : (p - 1) / d ≤ p - 1 := Nat.div_le_self _ _
      norm_num; omega
    rw [← hpow, ← hasRep_iff k p hk hlt]
    rw [← h1]
    simp [beq_iff_eq]
  exact ⟨go 3 27 (by omega) (by omega) (all_ok 3 27 c3_0 c3_50 c3_100 c3_150 c3_200 c3_250 c3_300 c3_350 c3_400 c3_450),
         go 4 64 (by omega) (by omega) (all_ok 4 64 c4_0 c4_50 c4_100 c4_150 c4_200 c4_250 c4_300 c4_350 c4_400 c4_450)⟩

end OMA.P_mo_362193

theorem OMA.solution : type_of% @OMA.S_mo_362193.main :=
  OMA.P_mo_362193.proof
