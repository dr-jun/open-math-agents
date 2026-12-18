import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
namespace OddWeirdSubproblems

open Finset

/-- Multiplication by a new prime gives an affine equation for the excess over twice the number. -/
theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

/-- A core subset sum may be extended by one multiple of the new prime to
represent the excess of the squarefree extension. -/
theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

/-- A certified interval of core subset sums excludes all supported prime extensions. -/
theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

/-- A proper-divisor interval may be shifted by the core before adjoining the prime. -/
theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def fastTwoPow (n : ℕ) : ℕ := (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16)

theorem fastTwoPow_eq (n : ℕ) : fastTwoPow n = 2 ^ n := by
  change (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16) = 2 ^ n
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := fastTwoPow (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, fastTwoPow_eq, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

/-- Verify that each next divisor touches the current interval, then extend. -/
def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (hnodup : (ds ++ ws).Nodup)
    (hdiv : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (hbit : bitIntervalOk ds a b = true)
    (hgrow : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have hnd := (List.nodup_append.mp hnodup).1
  have hc := cover_of_growIntervalOk hnodup (cover_of_bitIntervalOk hnd hbit) hgrow
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hc x hlo hhi
  exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp (ht hd))), hs⟩

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (hsmall : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (hab : a ≤ b) (hb' : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hd
  have hc := cover_mono hsmall (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup hnd] at hb' ⊢
  exact cover_mono hsub (subsetSumIntervalReflect hc hab hb')

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

/-- Multiplying by any prime propagates the proper-divisor gap bound,
including when the prime already divides the core. -/
theorem GapUpTo.mul_prime {u q g : ℕ} (hg : GapUpTo u g) (hu : 0 < u) (hq : q.Prime) :
    GapUpTo (u * q) (max (q * g) (2 * u - ∑ d ∈ u.divisors, d)) := by
  let G := max (q * g) (2 * u - ∑ d ∈ u.divisors, d)
  have hle : q * g ≤ G := le_max_left _ _
  have hult : u < u * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hu
  have hsub : u.properDivisors ⊆ (u * q).properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans (dvd_mul_right u q), hlt.trans hult⟩
  have hsum (d : ℕ) : (∑ x ∈ u.properDivisors.filter (· < d), x) ≤
      ∑ x ∈ (u * q).properDivisors.filter (· < d), x := by
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub hx, hlt⟩
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  rcases (Nat.dvd_prime hq).mp hb with hb | hb
  · subst b
    simp only [mul_one]
    have hal := Nat.le_of_dvd hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have hsumu : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem fun d hd => (Nat.mem_properDivisors.mp hd).2
      have hs := hsum u
      rw [hsumu] at hs
      omega
    · have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne hal h⟩
      exact (hg a hap).trans (Nat.add_le_add ((Nat.le_mul_of_pos_left g hq.pos).trans hle) (hsum a))
  · subst b
    have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp hdlt⟩
    rw [mul_comm a q]
    have hscaled : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hylt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyu⟩ := Nat.mem_properDivisors.mp hy
      refine Finset.mem_filter.mpr ⟨?_, Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
      rw [mul_comm u q]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyu hq.pos⟩
    have hsumScaled := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hscaled
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hsumScaled
    exact (Nat.mul_le_mul_left q (hg a hap)).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add hle hsumScaled)

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

private theorem le_gap_add_sum_smaller_of_prefixGapBound {ds : List ℕ} {g d : ℕ}
    (hg : PrefixGapBound g ds) (hd : d ∈ ds) :
    d ≤ g + (ds.filter (fun x => decide (x < d))).sum := by
  induction ds generalizing g with
  | nil => simp at hd
  | cons w ds ih =>
    rcases hg with ⟨hw, htail⟩
    by_cases h : w < d
    · have hmem : d ∈ ds := (List.mem_cons.mp hd).resolve_left (by omega)
      simpa [List.filter_cons, h, Nat.add_assoc] using ih htail hmem
    · exact ((Nat.le_of_not_gt h).trans hw).trans (Nat.le_add_right _ _)

/-- A gap certificate in any order, including prime-power layers, bounds
the gap after sorting the same proper divisors. -/
theorem PrefixGapBound.gapUpTo {ds : List ℕ} {n g : ℕ} (hg : PrefixGapBound g ds)
    (hnd : ds.Nodup) (hds : ds.toFinset = n.properDivisors) : GapUpTo n g := by
  intro d hd
  rw [← hds, sum_filtered_toFinset_eq_listSum hnd]
  exact le_gap_add_sum_smaller_of_prefixGapBound hg (List.mem_toFinset.mp (hds.symm ▸ hd))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Saturating at most \(r\) fresh prime factors above \(t\) bounds the
deficiency of the current prefix. -/
theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

/-- The bound on the next prime and the accompanying lower bound on the sum
of the proper divisors, written without rational denominators. -/
theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

/-- The fresh-prime budget for a deficient prefix, given a saturated upper
bound from its smallest possible new prime. -/
theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

/-- The divisor-sum ratio of a fresh cofactor with at most (r) prime
factors is at most the product obtained by saturating each at (t). -/
theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

/-- Apply the budget to an actual abundant coprime extension whose fresh
primes are at least (t). -/
theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)

/-- Read the full layers in exponent order, then the final proper-divisor layer. -/
def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)

/-- The maximum of the first and last full layer bounds and the final proper
layer bound. Here `s` is the sum of all divisors of the cofactor `u`. -/
def layeredGapBound (u p s g : ℕ) : ℕ → ℕ
  | 0 => g
  | e + 1 =>
    let f := max g (2 * u - s)
    max (max f (p ^ e * f - s * ((p ^ e - 1) / (p - 1))))
      (p ^ (e + 1) * g - s * ((p ^ (e + 1) - 1) / (p - 1)))

private theorem mem_primeLayers {p e d : ℕ} {full : List ℕ} :
    d ∈ primeLayers p full e ↔ ∃ j < e, ∃ b ∈ full, d = p ^ j * b := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    simp only [primeLayers, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨j, hj.trans (Nat.lt_succ_self _), b, hb, rfl⟩
      · exact ⟨e, Nat.lt_succ_self _, b, hb, rfl⟩
    · rintro ⟨j, hj, b, hb, rfl⟩
      by_cases h : j = e
      · subst j
        exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inl ⟨j, by omega, b, hb, rfl⟩

private theorem nodup_append_primeLayer {p e : ℕ} {full tail : List ℕ} (hp : 0 < p)
    (hfull : ∀ b ∈ full, ¬ p ∣ b) (hprev : (primeLayers p full e).Nodup) (htail : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hprev, htail.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' hd' heq
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hd'
  have hpow : p ^ (j + 1) ∣ p ^ e * b' :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hj)).trans (dvd_mul_right _ _)
  rw [← heq, pow_succ] at hpow
  exact hfull b hb ((Nat.mul_dvd_mul_iff_left (pow_pos hp j)).mp hpow)

/-- The layered list enumerates the proper divisors exactly once. -/
theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have hu' : u ∉ ds := fun h => Nat.self_notMem_properDivisors (hds ▸ List.mem_toFinset.mpr h)
  have hfull : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← hds]
    ext d
    simp [full]
  have hfullNd : full.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd, by simp, ?_⟩
    intro b hb c hc hbc
    rw [List.mem_singleton.mp hc] at hbc
    exact hu' (hbc ▸ hb)
  have hfullDvd (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    Nat.dvd_of_mem_divisors (hfull ▸ List.mem_toFinset.mpr hb)
  have hfresh (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := fun hd => hpu (hd.trans (hfullDvd b hb))
  have hprev (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos hfresh ih hfullNd
  refine ⟨nodup_append_primeLayer hp.pos hfresh (hprev e) hnd, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have hbu := hfullDvd b hb
      refine ⟨?_, ?_⟩
      · simpa only [mul_comm u (p ^ e)] using mul_dvd_mul (pow_dvd_pow p hj.le) hbu
      · calc
          _ ≤ p ^ j * u := Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hbu)
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := mul_comm _ _
    · obtain ⟨hbu, hlt⟩ := Nat.mem_properDivisors.mp (hds ▸ List.mem_toFinset.mpr hb)
      rw [mul_comm u (p ^ e)]
      exact ⟨mul_dvd_mul_left _ hbu, Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos e)⟩
  · rintro ⟨hdiv, hlt⟩
    obtain ⟨b, q, hbu, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases hje : j = e
    · subst j
      have hbu' : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨hbu, (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp hlt⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (hds.symm ▸ hbu'), mul_comm _ _⟩
    · have hbu' : b ∈ u.divisors := Nat.mem_divisors.mpr ⟨hbu, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (hfull.symm ▸ hbu'), mul_comm _ _⟩

private theorem prefixGapBound_mono {G H : ℕ} {ds : List ℕ}
    (h : PrefixGapBound G ds) (hGH : G ≤ H) : PrefixGapBound H ds := by
  induction ds generalizing G H with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := h
    exact ⟨hd.trans hGH, ih htail (Nat.add_le_add_right hGH d)⟩

private theorem prefixGapBound_append {G : ℕ} {xs ys : List ℕ}
    (hx : PrefixGapBound G xs) (hy : PrefixGapBound (G + xs.sum) ys) :
    PrefixGapBound G (xs ++ ys) := by
  induction xs generalizing G with
  | nil => simpa using hy
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := hx
    refine ⟨hd, ih htail ?_⟩
    simpa only [List.sum_cons, add_assoc] using hy

private theorem sum_scaledList (v : ℕ) (ds : List ℕ) : (ds.map (v * ·)).sum = v * ds.sum := by
  simpa only [List.map_id, id_eq] using List.sum_map_mul_left ds id v

private theorem sum_primeLayers (p : ℕ) (full : List ℕ) (e : ℕ) :
    (primeLayers p full e).sum = full.sum * ∑ j ∈ range e, p ^ j := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    rw [primeLayers, List.sum_append, ih, sum_scaledList, sum_range_succ, Nat.mul_add,
      mul_comm (p ^ e) full.sum]

private theorem prefixGapBound_primeLayers {p H f : ℕ} {full : List ℕ} {e : ℕ}
    (hfull : PrefixGapBound f full)
    (hbound : ∀ j < e, p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H) :
    PrefixGapBound H (primeLayers p full e) := by
  induction e with
  | zero => trivial
  | succ e ih =>
    rw [primeLayers]
    refine prefixGapBound_append (ih (fun j hj => hbound j (hj.trans (Nat.lt_succ_self _)))) ?_
    have hb := hbound e (Nat.lt_succ_self _)
    exact prefixGapBound_mono (hfull.scale (p ^ e)) (by rw [sum_primeLayers]; omega)

/-- Within the full layers the difference is monotone in one direction,
according to which of `s` and `(p - 1) * f` is greater. -/
private theorem layerGap_le_endpoints {p s f e j : ℕ} (hp : 1 ≤ p) (hj : j ≤ e) :
    p ^ j * f - s * (∑ i ∈ range j, p ^ i) ≤
      max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) := by
  let F (i : ℕ) := p ^ i * f - s * (∑ k ∈ range i, p ^ k)
  change F j ≤ max f (F e)
  have hF0 : F 0 = f := by simp [F]
  have hF (i : ℕ) : F (i + 1) =
      (p ^ i * f + p ^ i * ((p - 1) * f)) -
        (s * (∑ k ∈ range i, p ^ k) + p ^ i * s) := by
    have hpf : f + (p - 1) * f = p * f := by
      calc
        _ = (1 + (p - 1)) * f := by rw [Nat.add_mul, one_mul]
        _ = _ := by rw [show 1 + (p - 1) = p by omega]
    dsimp only [F]
    rw [sum_range_succ, Nat.mul_add, mul_comm s (p ^ i), ← Nat.mul_add, hpf,
      pow_succ, mul_assoc]
  by_cases h : s ≤ (p - 1) * f
  · have hm : Monotone F := monotone_nat_of_le_succ fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) h
      rw [hF i]
      unfold F
      omega
    exact (hm hj).trans (le_max_right _ _)
  · have hm : Antitone F := antitone_nat_of_succ_le fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) (Nat.le_of_not_ge h)
      rw [hF i]
      unfold F
      omega
    have hh := hm (Nat.zero_le j)
    rw [hF0] at hh
    exact hh.trans (le_max_left _ _)

/-- The layered enumeration is duplicate-free, contains exactly the proper
divisors of `u * p ^ e`, and has the endpoint bound computed by `layeredGapBound`. -/
theorem layeredGapBound_sound {u p e g : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors)
    (hgap : PrefixGapBound g ds) :
    let ws := primePowerProperDivisorList u p e ds
    ws.Nodup ∧ ws.toFinset = (u * p ^ e).properDivisors ∧
      PrefixGapBound (layeredGapBound u p (∑ d ∈ u.divisors, d) g e) ws := by
  obtain ⟨hn, hd⟩ := primePowerProperDivisorList_spec (e := e) hu hp hpu hnd hds
  refine ⟨hn, hd, ?_⟩
  cases e with
  | zero => simpa [layeredGapBound, primePowerProperDivisorList, primeLayers] using hgap
  | succ e =>
    let full := ds ++ [u]
    let s := ∑ d ∈ u.divisors, d
    let f := max g (2 * u - s)
    let H := layeredGapBound u p s g (e + 1)
    have hT : ds.sum = ∑ d ∈ u.properDivisors, d := by
      rw [← hds, sum_toFinset_of_nodup hnd]
    have hs : s = ds.sum + u := by
      rw [hT]
      exact Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hfullsum : full.sum = s := by simp [full, hs]
    have hfull : PrefixGapBound f full := by
      apply prefixGapBound_append (prefixGapBound_mono hgap (le_max_left g (2 * u - s)))
      refine ⟨?_, trivial⟩
      have hf : 2 * u - s ≤ f := le_max_right _ _
      omega
    have hends : max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_left _ _
    have hproperEnd : p ^ (e + 1) * g - s * (∑ i ∈ range (e + 1), p ^ i) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_right _ _
    have hb (j : ℕ) (hj : j < e + 1) : p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H := by
      rw [hfullsum]
      exact (layerGap_le_endpoints hp.one_lt.le (Nat.le_of_lt_succ hj)).trans hends
    change PrefixGapBound H (primeLayers p full (e + 1) ++ ds.map (p ^ (e + 1) * ·))
    apply prefixGapBound_append (prefixGapBound_primeLayers hfull hb)
    exact prefixGapBound_mono (hgap.scale (p ^ (e + 1))) (by rw [sum_primeLayers, hfullsum]; omega)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def chooseSlot (b : Box) : Option ℕ :=
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (b.remaining == 0 || key < b.next) && key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def replay (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replay witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replay witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replay witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replay witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replay_closes {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replay witness fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replay] at h
  | succ fuel ih =>
    rw [replay] at h
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        have hb := Option.bind_eq_some_iff.mp hs
        obtain ⟨j, _, hj⟩ := hb
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

def replayWithCuts (witness : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayWithCuts witness cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayWithCuts witness cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replayWithCuts_closes {witness : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayWithCuts witness cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replayWithCuts] at h
  | succ fuel ih =>
    rw [replayWithCuts] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def growPrefix (a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, d :: ds =>
    if a + d ≤ b + 1 then d :: growPrefix a (b + d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := fastTwoPow (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

def bitWitness : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, x =>
    if (subsetBits ws).testBit x then bitWitness ws x
    else w :: bitWitness ws (x - w)

def peelGrowth (a : ℕ) : List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, x => ([], x)
  | w :: ws, b, x =>
    if b - w < x then
      let (ds, y) := peelGrowth a ws (b - w) (x - w)
      (w :: ds, y)
    else peelGrowth a ws (b - w) x

/-- Recover an actual subset from the bitset and translated central interval.
Every proposed subset is checked independently by `witnessOk`. -/
def intervalWitness (ds : List ℕ) (x : ℕ) : Option (List ℕ) :=
  let short := smallPrefix 1024 ds
  let bits := subsetBits short
  if bits.testBit x then some (bitWitness short x)
  else
    let a := effectiveLow bits short.sum
    let b := short.sum - a
    if b < a then none
    else
      let extra := growPrefix a b (ds.drop short.length)
      let high := b + extra.sum
      if a ≤ x && x ≤ high then
        let (ws, y) := peelGrowth a extra.reverse high x
        if bits.testBit y then some (ws ++ bitWitness short y) else none
      else none

def cofactorWitness (fs : Coordinates) (p i target : ℕ) : Option (List ℕ) :=
  let rest := fs.eraseIdx i
  let ds := sortedDivisors rest
  let shifts := [0, p] ++ rest.map (fun t => p * t.1)
  shifts.findSome? (fun w =>
    if w ≤ target then
      (intervalWitness ds (target - w)).map (fun chosen =>
        if w = 0 then chosen else w :: chosen)
    else none)

def hintedWitness (fs : Coordinates) (i h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[i]?
  let scaled := p * h
  if target < scaled then none
  else
    let ds := sortedDivisors (fs.eraseIdx i)
    let chosen ← intervalWitness ds (target - scaled)
    pure (if scaled = 0 then chosen else scaled :: chosen)

def hintedWitnessOk (fs : Coordinates) (i h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match hintedWitness fs i h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem hintedWitnessOk_closes {b : Box} {i h : ℕ}
    (hok : hintedWitnessOk b.minimum i h = true) : b.Closed := by
  unfold hintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

def suggestedWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  fs.zipIdx.reverse.findSome? (fun ((p, _), i) => cofactorWitness fs p i target)

def automaticWitnessOk (fs : Coordinates) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match suggestedWitness fs (s - 2 * n) with
  | none => false
  | some ds => witnessOk n s (sortDivisors 30 ds)

theorem automaticWitnessOk_closes {b : Box} (h : automaticWitnessOk b.minimum = true) :
    b.Closed := by
  change (match suggestedWitness b.minimum (divisorSum b.minimum - 2 * number b.minimum) with
    | none => false
    | some ds => witnessOk (number b.minimum) (divisorSum b.minimum) (sortDivisors 30 ds)) = true at h
  split at h
  · contradiction
  · exact witnessOk_closes h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Compute only divisors that could take part in a small subset sum. -/
def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

def largestDivisorSearch : Coordinates → ℕ → ℕ
  | [], B => if B = 0 then 0 else 1
  | (p, e) :: fs, B =>
    if B = 0 then 0
    else if p ^ e * number fs ≤ B then p ^ e * number fs
    else if fs.isEmpty then p ^ cappedExponent p B e
    else
      let lo := cappedExponent p (B / number fs) e
      let hi := cappedExponent p B e
      (List.range (hi + 1 - lo)).foldl (fun best j =>
        let w := p ^ (lo + j)
        max best (w * largestDivisorSearch fs (B / w))) 0

/-- Select a large divisor without forming and sorting the divisor list.
Higher primes lead the exponent search, and a whole feasible tail returns
its product immediately. The returned weights are verified by the caller. -/
def largestDivisorUpTo (fs : Coordinates) (B : ℕ) : ℕ :=
  largestDivisorSearch fs.reverse B

/-- Suggest a small witness by subtracting descending divisors until the
remainder can be represented in the short, computed bitset. -/
def greedyWitness (fs : Coordinates) (seed : List ℕ) (bits : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, cap, target =>
    if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
    else
      let d := largestDivisorUpTo fs (min cap target)
      if d ≤ seed.sum then none
      else
        (greedyWitness fs seed bits fuel (d - 1) (target - d)).map (d :: ·)

def sparseHintedWitness (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let rest := fs.eraseIdx slot
  let shift := h * p
  if target < shift then none else
    let ds := sortDivisors 20 (divisorsAtMost rest 1024)
    let seed := smallPrefix 1024 ds
    let target := target - shift
    let chosen ← greedyWitness rest seed (subsetBits seed) 64 (number rest) target
    pure (if shift = 0 then chosen else shift :: chosen)

def sparseHintedWitnessOk (fs : Coordinates) (slot h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match sparseHintedWitness fs slot h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem sparseHintedWitnessOk_closes {b : Box} {slot h : ℕ}
    (hok : sparseHintedWitnessOk b.minimum slot h = true) : b.Closed := by
  unfold sparseHintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

/-- Suggest only those adjoining weights needed by a specified interval
endpoint. The additional strict lower bound keeps them above the seed. -/
def sparseGrowth (fs : Coordinates) (low seedMax target : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, hi, previous =>
    if target ≤ hi then some [] else
      let bound := hi + 1 - low
      let value := largestDivisorUpTo fs (min (number fs - 1) bound)
      if value ≤ seedMax || value ≤ previous then none
      else (sparseGrowth fs low seedMax target fuel (hi + value) value).map (value :: ·)

def sparseIntervalWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  let ds := sortDivisors 20 (divisorsAtMost fs 1024)
  let seed := smallPrefix 1024 ds
  let bits := subsetBits seed
  if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
  else
    let low := effectiveLow bits seed.sum
    let high := seed.sum - low
    if target < low || high < low then none else do
      let growth ← sparseGrowth fs low (seed.getLast?.getD 0) target 64 high 0
      let (large, rest) := peelGrowth low growth.reverse (high + growth.sum) target
      if bits.testBit rest then some (large ++ bitWitness seed rest) else none

def sparseWitnessHint (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let shift := p * h
  if target < shift then none else
    let ds ← sparseIntervalWitness (fs.eraseIdx slot) (target - shift)
    pure (if shift = 0 then ds else shift :: ds)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Return the largest weight at most the cap and the unexamined tail. -/
def takeLargestWeight (cap : ℕ) : List ℕ → ℕ → ℕ × List ℕ
  | [], best => (best, [])
  | d :: ds, best =>
    if d ≤ cap then takeLargestWeight cap ds d else (best, d :: ds)

def scanGrowth (low target : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, high, ds =>
    if target ≤ high then some []
    else
      let (d, rest) := takeLargestWeight (high + 1 - low) ds 0
      if d = 0 then none
      else (scanGrowth low target fuel (high + d) rest).map (d :: ·)

/-- Reuse the sorted divisor list across all growth steps of one interval.
The caller checks the resulting weights and overlap inequalities. -/
def sortedGrowth (fs : Coordinates) (low seedMax target high : ℕ) : Option (List ℕ) :=
  if target ≤ high then some [] else
    let ds := (sortedDivisors fs).dropWhile (· ≤ seedMax)
    scanGrowth low target 96 high (ds.takeWhile (· < number fs))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def coordinateGap : Coordinates → ℕ
  | [] => 0
  | (p, e) :: xs => layeredGapBound (number xs) p (divisorSum xs) (coordinateGap xs) e

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem coordinateGap_sound {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∃ ds : List ℕ, ds.Nodup ∧ ds.toFinset = (number fs).properDivisors ∧
      PrefixGapBound (coordinateGap fs) ds := by
  induction fs with
  | nil => exact ⟨[], by simp [number, PrefixGapBound]⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    have htail : PrimeCoordinates xs :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have hp := hv.1 (p, e) (by simp)
    have hf := hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp htail.1
      (fun x hx => Nat.ne_of_lt ((List.pairwise_cons.mp hv.2).1 x hx)))
    obtain ⟨ds, hn, hd, hg⟩ := ih htail
    refine ⟨primePowerProperDivisorList (number xs) p e ds, ?_⟩
    simpa only [coordinateGap, number_cons, mul_comm (p ^ e), ← divisorSum_eq htail] using
      layeredGapBound_sound (e := e) (number_pos htail.1) hp hf hn hd hg

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

private theorem properSum_coordinatePower {rest : Coordinates} {p : ℕ}
    (hv : PrimeCoordinates rest) (hp : p.Prime) (hf : ¬ p ∣ number rest) (e : ℕ) :
    ∑ d ∈ (number rest * p ^ e).properDivisors, d =
      divisorSum rest * powerSum p e - number rest * p ^ e := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest * p ^ e)
  rw [((hp.coprime_iff_not_dvd.mpr hf).symm.pow_right e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, ← powerSum_eq_sum, ← divisorSum_eq hv] at hs
  omega

def liftCoverOk (fs : Coordinates) (p e a : ℕ) (data : CentralCoverData) : Bool :=
  let rest := fs.erase (p, e)
  let u := number rest
  let s := divisorSum rest
  let m := u * p ^ a
  let T := s * powerSum p a - m
  let v := p ^ (a + 1)
  data.ok m T &&
    decide (a ≤ e ∧ 0 < data.low ∧
      v * coordinateGap rest + 2 * data.low ≤ T + 1 ∧
      m + 2 * data.low ≤ T + v * (s - u) + 1)

/-- A small central certificate at one exponent verifies the interval for
the original core. The cofactor gap bound is evaluated arithmetically. -/
theorem liftCoverOk_sound {fs : Coordinates} {p e a : ℕ} {data : CentralCoverData}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) (h : liftCoverOk fs p e a data = true) :
    Covered (number fs).properDivisors data.low (divisorSum fs - number fs - data.low) := by
  obtain ⟨hrest, hp, hf, hnum⟩ := erase_coordinate hv hm
  let rest := fs.erase (p, e)
  obtain ⟨ds, hd, hds, hgap⟩ := coordinateGap_sound hrest
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsum := properSum_coordinatePower hrest hp hf a
  have hcover := CentralCoverData.sound hsum h.1
  have hcofactor : ∑ d ∈ (number rest).properDivisors, d = divisorSum rest - number rest := by
    have ht := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest)
    rw [← divisorSum_eq hrest] at ht
    dsimp [rest] at ht ⊢
    omega
  have hraised := cover_raise_coprime_prime_power_add (a := a)
    (number_pos hrest.1) hp hf h.2.2.1 hd hds hgap
    (by rw [hsum]; exact hcover) (by rw [hsum]; exact h.2.2.2.1)
    (by rw [hsum, hcofactor]; exact h.2.2.2.2) (e - a)
  rw [Nat.add_sub_of_le h.2.1, ← hnum] at hraised
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hT
  rw [show divisorSum fs - number fs = ∑ d ∈ (number fs).properDivisors, d by omega]
  exact hraised

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

/-- The two initial rational budget tests, cleared of denominators. -/
def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

/-- Follow the actual prime-power tail of a primitive abundant completion.
Every unfinished prefix is deficient, which supplies the fresh-prime bound
at each step. The two division-free budget inequalities remain valid as the
prefix grows. -/
theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover


end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

/-- Append the fresh prime first, then the old full number, then the
remaining scaled proper divisors. The three budgets persist at all powers. -/
theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems
end

section
/-! Integer budgets for switching between two orders of adjacent divisor layers. -/

namespace OddWeirdSubproblems

/-- Sufficient conditions at the box minimum for either of the two central
interval lifts to apply at every later deficient prefix. -/
def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A jump covers every possible head prime in the skipped interval. -/
theorem close_jump_next {ss : List Slot} {p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).Closed)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem forall₂_append_singleton {ss : List Slot} {s : Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits (ss ++ [s]) xs) :
    ∃ as x, xs = as ++ [x] ∧ List.Forall₂ Slot.Fits ss as ∧ s.Fits x := by
  induction ss generalizing xs with
  | nil =>
    simp only [List.nil_append, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h
    obtain ⟨x, _, hx, rfl, rfl⟩ := h
    exact ⟨[], x, rfl, .nil, hx⟩
  | cons t ss ih =>
    simp only [List.cons_append, List.forall₂_cons_left_iff] at h
    obtain ⟨x, xs, hx, hxs, rfl⟩ := h
    obtain ⟨as, y, rfl, ht, hy⟩ := ih hxs
    exact ⟨x :: as, y, rfl, .cons hx ht, hy⟩

/-- When the fresh prime is small, the minimum with exponent one is already
nondeficient. A pseudoperfect certificate for that minimum closes the entire
box, including all greater exponents of the fresh or old primes. -/
theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_empty_of_composites {ss : List Slot} {r lo hi : ℕ}
    (h : ((List.range (hi - lo)).all (fun i => decide ((lo + i).minFac ≠ lo + i))) = true) :
    HeadRangeClosed ss r lo hi := by
  intro q hlo hhi hp _
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have hbad := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hbad
  exact (hbad hp.minFac_eq).elim

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem headRange_nondeficient_prefix {ss : List Slot} {r lo hi m s : ℕ}
    (hr : 0 < r) (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hcut : (2 * m - s) * (hi - 1) ≤ s) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi _ _
  apply close_nondeficient_squarefree_prefix hr
  rw [hm, hs, Nat.mul_add, Nat.mul_one]
  have hq : q ≤ hi - 1 := by omega
  have h₁ := (Nat.mul_le_mul_left (2 * m - s) hq).trans hcut
  have h₂ := Nat.mul_le_mul_right q (show 2 * m ≤ 2 * m - s + s by omega)
  rw [Nat.add_mul] at h₂
  omega

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem sigma_after_head (ss : List Slot) (q : ℕ) :
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = divisorSum (ss.map Slot.minimum) * (1 + q) := by
  rw [List.map_append, divisorSum_append]
  simp [divisorSum, powerSum, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add] 
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def zeroRun : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits &&& (2 ^ mid - 1) = 0 then zeroRun fuel bits mid
    else zeroRun fuel bits lo

def bitRunsAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, bits, offset =>
    if bits = 0 then []
    else
      let first := zeroRun 11 bits 0
      let start := bits >>> first
      let mask := 2 ^ (1025 - (offset + first)) - 1
      let missing := mask ^^^ (start &&& mask)
      let count := if missing = 0 then 1025 - (offset + first) else zeroRun 11 missing 0
      let low := offset + first
      let next := low + count
      if count = 0 then []
      else (low, next - 1) :: bitRunsAux fuel (start >>> count) next

def bitRuns (bits size : ℕ) : List (ℕ × ℕ) :=
  bitRunsAux size (bits &&& (2 ^ size - 1)) 0 |>.map (fun (a, b) => (a, min b (size - 1)))

def makeCoverage (fs : Coordinates) : CoreCoverage :=
  let proper := (sortedDivisors fs).dropLast
  let small := smallPrefix 1024 proper
  let bits := subsetBits small
  let a := effectiveLow bits small.sum
  let b := small.sum - a
  let growing := if a ≤ b then growPrefix a b (proper.drop small.length) else []
  ⟨proper, small, growing, a, b, if a ≤ b then [⟨0, a, b + growing.sum⟩] else []⟩

def IntervalSource.endpoints (c : CoreCoverage) (t : IntervalSource) : ℕ × ℕ :=
  if t.kind = 2 then (c.proper.sum - t.high, c.proper.sum - t.low)
  else (t.low, t.high)

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

theorem intervalSource_ok_covers {n : ℕ} {c : CoreCoverage} {t : IntervalSource}
    (h : t.ok n c = true) :
    Covered n.properDivisors (t.endpoints c).1 (t.endpoints c).2 := by
  unfold IntervalSource.ok at h
  by_cases h0 : t.kind = 0
  · simp only [if_pos h0, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false]
    have hcv := cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2
    intro x hx hy
    exact hcv x (h.2.1.trans hx) (hy.trans h.2.2)
  by_cases h1 : t.kind = 1
  · simp only [if_neg h0, if_pos h1, Bool.and_eq_true] at h
    simpa only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false] using
      (cover_of_validated_bits h.1 h.2)
  by_cases h2 : t.kind = 2
  · simp only [if_neg h0, if_neg h1, if_pos h2, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, if_pos h2]
    apply cover_reflected_bits h.1.1.1.1 _ (tightlySorted_nodup h.1.1.1.2) h.1.2 h.2.1 h.2.2
    intro x hx
    apply List.mem_toFinset.mpr
    have hx' := List.mem_toFinset.mp hx
    rw [h.1.1.2] at hx'
    exact List.mem_of_mem_take hx'
  · simp [h0, h1, h2] at h

structure SweepInterval where
  source : IntervalSource
  multiple : ℕ
  shift : ℕ
  remainUntil : ℕ

def sweepIntervalOk (n s first stop : ℕ) (c : CoreCoverage) (a : SweepInterval) : Bool :=
  let (low, high) := a.source.endpoints c
  let slope := 2 * n - s + a.multiple
  a.source.ok n c &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ low + a.shift + slope * (stop - 1) ≤ s)

theorem sweepIntervalOk_closes {ss : List Slot} {first stop : ℕ}
    {c : CoreCoverage} {a : SweepInterval}
    (h : sweepIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop c a = true) : HeadRangeClosed ss 0 first stop := by
  dsimp [sweepIntervalOk] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (intervalSource_ok_covers h.1) h.2.2.2.2.1 h.2.2.2.2.2

def bestSweepFrom (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) (sources : List IntervalSource) : Option SweepInterval :=
  ([0, 1] ++ ss.map Slot.prime).foldl (fun best h =>
    sources.foldl (fun best source =>
      let (lo, hi) := IntervalSource.endpoints c source
      let slope := 2 * n - s + h
      [0, n].foldl (fun best shift =>
        let endAt := min stop ((s - (lo + shift)) / slope + 1)
        if first < endAt && lo + shift ≤ s && s ≤ hi + shift + slope * first &&
          (best.map SweepInterval.remainUntil).getD first < endAt
        then some ⟨source, h, shift, endAt⟩
        else best) best) best) none

def bestSweepInterval (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) : Option SweepInterval :=
  (bestSweepFrom n s first stop ss c c.central).orElse (fun _ =>
    let runs := bitRuns (subsetBits c.small) (c.small.sum + 1)
    let sources := runs.map (fun (l, h) => ⟨1, l, h⟩) ++
      runs.map (fun (l, h) => ⟨2, l, h⟩)
    bestSweepFrom n s first stop ss c sources)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def minimumAutoOk (fallback : ℕ → List ℕ) (b : Box) : Bool :=
  minimumOk fallback b || automaticWitnessOk b.minimum

theorem minimumAutoOk_closes {fallback : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumAutoOk fallback b = true) : b.Closed := by
  rcases Bool.or_eq_true_iff.mp h with hm | hw
  · exact minimumOk_closes hnondef hm
  · exact automaticWitnessOk_closes hw

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

def sweepStep (fallback : ℕ → List ℕ) (ss : List Slot)
    (c : CoreCoverage) (first stop : ℕ) : Option ℕ :=
  let fs := ss.map Slot.minimum
  let n := number fs
  let s := divisorSum fs
  match bestSweepInterval n s first stop ss c with
  | some a =>
    if sweepIntervalOk n s first a.remainUntil c a then some a.remainUntil else none
  | none =>
    if first % 2 = 0 || first.minFac ≠ first then some (first + 1)
    else
      let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
      if 2 * number b.minimum ≤ divisorSum b.minimum && minimumAutoOk fallback b
      then some (first + 1)
      else none

theorem sweepStep_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {first stop next : ℕ}
    (h : sweepStep fallback ss c first stop = some next) :
    HeadRangeClosed ss 0 first next := by
  unfold sweepStep at h
  dsimp only at h
  split at h
  · next a ha =>
    split at h
    · have eq := Option.some.inj h
      rw [← eq]
      exact sweepIntervalOk_closes ‹_›
    · contradiction
  · split at h
    · next hc =>
      have eq := Option.some.inj h
      rw [← eq]
      apply headRange_single
      intro hp ho
      have hc' : first % 2 = 0 ∨ first.minFac ≠ first := by simpa using hc
      rcases hc' with he | hn
      · obtain ⟨k, hk⟩ := ho
        omega
      · exact (hn hp.minFac_eq).elim
    · split at h
      · next hb =>
        have eq := Option.some.inj h
        rw [← eq]
        apply headRange_single
        intro _ _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact minimumAutoOk_closes hb.1 hb.2
      · contradiction

def sweepReplay (fallback : ℕ → List ℕ) (ss : List Slot) (c : CoreCoverage)
    (stop : ℕ) : ℕ → ℕ → Bool
  | 0, first => decide (stop ≤ first)
  | fuel + 1, first =>
    if stop ≤ first then true
    else match sweepStep fallback ss c first stop with
    | none => false
    | some next => decide (first < next) && sweepReplay fallback ss c stop fuel next

theorem sweepReplay_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {fuel first stop : ℕ}
    (h : sweepReplay fallback ss c stop fuel first = true) :
    HeadRangeClosed ss 0 first stop := by
  induction fuel generalizing first with
  | zero =>
    simp only [sweepReplay, decide_eq_true_eq] at h
    intro q hqlo hqhi
    omega
  | succ fuel ih =>
    rw [sweepReplay] at h
    split at h
    · intro q hqlo hqhi
      omega
    split at h
    · contradiction
    · next next hstep =>
      exact headRange_join (sweepStep_sound hstep) (ih (Bool.and_eq_true_iff.mp h).2)

def closeSweepOk (fallback : ℕ → List ℕ) (ss : List Slot) (fuel first stop : ℕ) : Bool :=
  let fs := ss.map Slot.minimum
  let c := makeCoverage fs
  match bestDeletionBound ss stop with
  | some (i, jump) =>
    if first < jump then
      let ds := decrement fs i
      let z := number ds
      let t := divisorSum ds
      decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (jump - 1) ≤ t) &&
        sweepReplay fallback ss c stop fuel jump
    else sweepReplay fallback ss c stop fuel first
  | none => sweepReplay fallback ss c stop fuel first

theorem closeSweepOk_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {fuel first stop : ℕ} (h : closeSweepOk fallback ss fuel first stop = true) :
    HeadRangeClosed ss 0 first stop := by
  unfold closeSweepOk at h
  dsimp only at h
  split at h
  · next i jump heq =>
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact headRange_join (headRange_decrement_nondeficient h.1.1 rfl rfl h.1.2.1 h.1.2.2)
        (sweepReplay_sound h.2)
    · exact sweepReplay_sound h
  · exact sweepReplay_sound h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

theorem sweep_threshold_closes {ss : List Slot} {p r : ℕ} {fallback : ℕ → List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      closeSweepOk fallback ss 5000 p (nextThreshold b) = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact closeSweepOk_sound (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def wideReplay (fallback : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumAutoOk fallback b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then closeSweepOk fallback b.slots 5000 b.next (nextThreshold b) else true) &&
      wideReplay fallback cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        wideReplay fallback cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          wideReplay fallback cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem wideReplay_closes {fallback : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : wideReplay fallback cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [wideReplay] at h
  | succ fuel ih =>
    rw [wideReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumAutoOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply sweep_threshold_closes (fallback := fallback) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A supplied seed and its adjoining weights certify an interval without
recomputing or sorting every proper divisor of the core. -/
structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

def literalSweepOk (ss : List Slot) (stop : ℕ) : ℕ → List SweepAction → Bool
  | first, [] => decide (stop ≤ first)
  | first, a :: acts =>
    sweepActionOk ss first a && literalSweepOk ss stop (a.stop first) acts

theorem literalSweepOk_closes {ss : List Slot} {first stop : ℕ} {acts : List SweepAction}
    (h : literalSweepOk ss stop first acts = true) : HeadRangeClosed ss 0 first stop := by
  induction acts generalizing first with
  | nil =>
    simp only [literalSweepOk, decide_eq_true_eq] at h
    intro q hlo hhi
    omega
  | cons a acts ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    exact headRange_join (sweepActionOk_closes ha) (ih ht)

structure LiteralInputs where
  point : Box → List ℕ
  sweep : Box → List SweepAction

theorem literal_threshold_closes {ss : List Slot} {p r : ℕ} {acts : List SweepAction}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      literalSweepOk ss (nextThreshold b) p acts = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact literalSweepOk_closes (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

def literalReplay (inputs : LiteralInputs) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk (fun _ => inputs.point b) b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then literalSweepOk b.slots (nextThreshold b) b.next (inputs.sweep b) else true) &&
      literalReplay inputs cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        literalReplay inputs cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if mayBeOddPrime b.next then
          literalReplay inputs cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem literalReplay_closes {inputs : LiteralInputs} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : literalReplay inputs cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [literalReplay] at h
  | succ fuel ih =>
    rw [literalReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply literal_threshold_closes (acts := inputs.sweep ⟨ss, p, r + 1⟩) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Recover a short interval proof using a selected shift and endpoint. The
arithmetic checker subsequently verifies every generated divisor and sum. -/
def recoverInterval (fs : Coordinates) (first h shift : ℕ) : Option LiteralInterval :=
  let n := number fs
  let s := divisorSum fs
  let d := 2 * n - s
  let candidates := sortDivisors 20 (divisorsAtMost fs (min 1024 (n - 1)))
  let seed := smallPrefix 1024 candidates
  let lo := effectiveLow (subsetBits seed) seed.sum
  let hi := seed.sum - lo
  let goal := s - (shift + (d + h) * first)
  (sparseGrowth fs lo (seed.getLast?.getD 0) goal 96 hi 0).map (fun ds =>
    ⟨seed, ds, lo, hi, h, shift⟩)

theorem recoverInterval_closes {ss : List Slot} {first stop h shift : ℕ}
    (hcheck : match recoverInterval (ss.map Slot.minimum) first h shift with
      | none => false
      | some cert => sweepActionOk ss first (.interval stop cert)) :
    HeadRangeClosed ss 0 first stop := by
  split at hcheck
  · contradiction
  · exact sweepActionOk_closes (by simpa using hcheck)

def packedIndexWitness (fs : Coordinates) (slot h : ℕ) : List ℕ :=
  let n := number fs
  let s := divisorSum fs
  (sparseHintedWitness fs slot h (s - 2 * n)).getD [] |> sortDivisors 30

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Read a bounded base-128 natural number from a byte list. -/
def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

/-- Read a backward copy with the overlap semantics used by LZ compressors. -/
def copyFromBuffer : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, buf => some buf
  | n + 1, distance, buf => do
    if distance = 0 || buf.size < distance then none else
      let byte ← buf[buf.size - distance]?
      copyFromBuffer n distance (buf.push byte)

/-- Token 0 is followed by a run of literal bytes, token 1 by a backward
distance and copy length. The checker validates the resulting mathematical
certificates regardless of how this byte stream was produced. -/
def expandTokens : ℕ → List ℕ → Array ℕ → Option (Array ℕ)
  | 0, [], buf => some buf
  | 0, _, _ => none
  | _ + 1, [], buf => some buf
  | fuel + 1, token :: rest, buf =>
    if token = 0 then do
      let (n, bytes) ← readVarNat 64 rest
      if bytes.length < n then none else
        expandTokens fuel (bytes.drop n) (buf ++ (bytes.take n).toArray)
    else if token = 1 then do
      let (distance, rest) ← readVarNat 64 rest
      let (n, tail) ← readVarNat 64 rest
      let buf ← copyFromBuffer n distance buf
      expandTokens fuel tail buf
    else none

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

/-- Use one packed natural for the backward-copy window. The replay checks
the values obtained from the decoder before using them as certificates. -/
def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

def decodeSweep : ℕ → List ℕ → Option (List SweepAction × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (action, rest) ← decodeSweepAction bs
    let (actions, rest) ← decodeSweep n rest
    pure (action :: actions, rest)

def decodeWitnessRows : ℕ → ℕ → List ℕ → Option (List (ℕ × List ℕ) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (ds, rest) ← readLengthPrefixed rest
    let (rows, rest) ← decodeWitnessRows count value rest
    pure ((value, ds) :: rows, rest)

def decodeSweepRows :
    ℕ → ℕ → List ℕ → Option (List ((ℕ × ℕ) × List SweepAction) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (first, rest) ← readVarNat 64 rest
    let (size, rest) ← readVarNat 64 rest
    let (acts, rest) ← decodeSweep size rest
    let (rows, rest) ← decodeSweepRows count value rest
    pure (((value, first), acts) :: rows, rest)

/-- The typed checker receives the decoded data and verifies every rule. A
missing row gives an empty payload and can pass only when that payload itself
justifies the requested closure. -/
def unpackedInputs (raw : List ℕ) : Option LiteralInputs := do
  let (pointCount, rest) ← readVarNat 64 raw
  let (points, rest) ← decodeWitnessRows pointCount 0 rest
  let (sweepCount, rest) ← readVarNat 64 rest
  let (sweeps, []) ← decodeSweepRows sweepCount 0 rest | none
  pure ⟨fun b => (points.lookup (number b.minimum)).getD [],
    fun b => (sweeps.lookup (number b.minimum, b.next)).getD []⟩

def packedInputs (count value : ℕ) : Option LiteralInputs := do
  let data ← expandTokens count (bytesFromNat count value) #[]
  unpackedInputs data.toList

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Decode the factor and shift hint for a sparse point witness. -/
def decodePoint (b : Box) (data : List ℕ) : Option (List ℕ × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  pure (packedIndexWitness fs i h, rest)

/-- The old rules close a minimum without using a payload when the number
is perfect, an extension is required, or a deletion is nondeficient. -/
def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

def decodeStreamAction (b : Box) (first top : ℕ) (bs : List ℕ) :
    Option (SweepAction × List ℕ) := do
  let (tag, rest) ← readVarNat 64 bs
  if tag = 0 then
    let (gap, rest) ← readVarNat 64 rest
    pure (.composite (first + gap), rest)
  else if tag = 1 then
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) rest
    pure (.point ds, rest)
  else
    let selector := (tag - 2) / 2
    let useCore := selector % 2
    let j := selector / 2
    let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
    let n := number b.minimum
    let s := divisorSum b.minimum
    let shift := if useCore = 0 then 0 else n
    let candidates := sortDivisors 20 (divisorsAtMost b.minimum (min 1024 (n - 1)))
    let seed := smallPrefix 1024 candidates
    let lo := effectiveLow (subsetBits seed) seed.sum
    let hi := seed.sum - lo
    let slope := 2 * n - s + h
    let stop := min top ((s - shift - lo) / slope + 1)
    if (tag - 2) % 2 = 0 then
      let goal := s - (shift + slope * first)
      let ds ← sortedGrowth b.minimum lo (seed.getLast?.getD 0) goal hi
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)
    else
      let (ds, rest) ← decodeRankDivisors b.minimum rest
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

def streamReplay (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else do
      let (closed, data) ← prune.verify b data
      if closed then some data
      else if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
      else if b.upperNum ≤ 2 * b.upperDen then some data
      else if 0 < b.remaining && b.next < nextThreshold b then
        (if b.remaining = 1 then consumeWholeSweep readSweep b (nextThreshold b) data else some data).bind
          (streamReplay readPoint readSweep prune cut fuel {b with next := nextThreshold b})
      else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
      | some (i, s) => do
        if s.fixed then none else
          let data ← streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with fixed := true}} data
          streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
      | none =>
        match b.remaining with
        | 0 => none
        | r + 1 => do
          let data ← streamReplay readPoint readSweep prune cut fuel ⟨b.slots, b.next + 2, r + 1⟩ data
          if mayBeOddPrime b.next then
            streamReplay readPoint readSweep prune cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
          else some data

theorem stream_threshold_closes {readSweep : SweepVerifier} {ss : List Slot} {p r : ℕ} {data : List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 → ∃ tail,
      let b : Box := ⟨ss, p, 1⟩
      consumeWholeSweep readSweep b (nextThreshold b) data = some tail)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero =>
    obtain ⟨tail, h⟩ := hcheck rfl
    exact consumeWholeSweep_closes h q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

theorem streamReplay_closes
    {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : streamReplay readPoint readSweep prune cut fuel b data = some tail) :
    b.Closed := by
  induction fuel generalizing b data tail with
  | zero => simp [streamReplay] at h
  | succ fuel ih =>
    rw [streamReplay] at h
    split at h
    · exact hcut b ‹_›
    obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
    cases closed
    · simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact consumeMinimum_closes ‹_› h
      next hnondef =>
        split at h
        · exact close_of_upperNum_le hlo ‹_›
        split at h
        next hguard =>
          obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => exact (Nat.lt_irrefl 0 hr).elim
          | succ r =>
            have hnd : divisorSum (ss.map Slot.minimum) <
                2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
            have hs : ∃ mid,
                (if r + 1 = 1 then consumeWholeSweep readSweep ⟨ss, p, r + 1⟩
                  (nextThreshold ⟨ss, p, r + 1⟩) input else some input) = some mid ∧
                streamReplay readPoint readSweep prune cut fuel ⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ mid = some tail :=
              Option.bind_eq_some_iff.mp h
            obtain ⟨mid, hmid, hend⟩ := hs
            apply stream_threshold_closes (readSweep := readSweep) (data := input) hnd _
              (ih (hlo.trans hnext) (nextThreshold_odd _) hend)
            intro heq
            subst r
            exact ⟨mid, by simpa using hmid⟩
        next =>
          split at h
          next i s hs =>
            have hi : b.slots[i]? = some s := by
              obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
              cases hg : b.slots[j]? <;> simp_all
            split at h
            · contradiction
            · have hf : s.fixed = false := by simp_all
              obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
              exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
          next =>
            rcases b with ⟨ss, p, r⟩
            cases r with
            | zero => contradiction
            | succ r =>
              obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
              have hodd' : Odd (p + 2) := by
                obtain ⟨k, hk⟩ := hodd
                exact ⟨k + 1, by dsimp at hk; omega⟩
              have hlo' : 1 < p + 2 := by dsimp at hlo; omega
              apply close_split_next hodd (ih hlo' hodd' hskip)
              intro hp
              exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
    · exact prune.sound hprune

theorem checkUnpackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : streamReplay readPoint readSweep prune cut fuel b (bytesFromNat count value) = some []) : b.Closed :=
  streamReplay_closes hcut hlo hodd h

def checkPacked (readPoint : PointReplay) (readSweep : SweepVerifier)
    (cut : Box → Bool) (fuel : ℕ) (b : Box) (count value : ℕ) (prune : BranchPruning := .none) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some raw => match streamReplay readPoint readSweep prune cut fuel b raw with
    | some [] => true
    | _ => false

theorem checkPackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep cut fuel b count value prune = true) : b.Closed := by
  unfold checkPacked at h
  split at h
  · contradiction
  · split at h
    · exact streamReplay_closes hcut hlo hodd ‹_›
    · contradiction

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

theorem checkPackedCuts {readPoint : PointReplay} {readSweep : SweepVerifier}
    {b : Box} {cuts : List Box} (prune : BranchPruning) (hcuts : ClosedCuts cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep (fun q => cuts.any (boxEqual q)) fuel b count value prune = true) :
    b.Closed := by
  apply checkPackedBlock (readSweep := readSweep) (prune := prune) _ hlo hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  have hqc := (boxEqual_iff_eq q c).mp he
  subst c
  exact hcuts.closedOfMem hc

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

def centralCoverFromGrowth (fs : Coordinates) (growth : List ℕ) : CentralCoverData :=
  let ds := divisorsAtMost fs (min 1024 (number fs - 1))
  let seed := smallPrefix 1024 (sortDivisors 20 ds)
  let low := effectiveLow (subsetBits seed) seed.sum
  ⟨seed, growth, low, seed.sum - low⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

def liftedSweepStep (b : Box) (first stop h shift p e a : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  liftCoverOk fs p e a data &&
    decide (s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧
      (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem liftedSweepStep_closes {b : Box} {first stop h shift p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : liftedSweepStep b first stop h shift p e a data = true) :
    HeadRangeClosed b.slots 0 first stop := by
  simp only [liftedSweepStep, Bool.and_eq_true, decide_eq_true_eq] at hok
  apply headRange_of_valid_core
  intro hv
  exact headRange_squarefree rfl rfl hok.2.1 hok.2.2.1 hok.2.2.2.1
    (liftCoverOk_sound hv hmem hok.1) hok.2.2.2.2.1 hok.2.2.2.2.2

def readCentralCover (guided : Bool) (fs : Coordinates) (input : List ℕ) :
    Option (CentralCoverData × List ℕ) :=
  if guided then do
    let (growth, tail) ← decodeRankDivisors fs input
    pure (centralCoverFromGrowth fs growth, tail)
  else some (buildCentralCover fs, input)

private def certifiedLiftedAction (b : Box) (first top selector : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (slot, rest) ← readVarNat 64 data
  let (gap, rest) ← readVarNat 64 rest
  let (p, e) ← b.minimum[slot / 8]?
  let base := (p, slot % 8) :: b.minimum.erase (p, e)
  let (cert, rest) ← readCentralCover (decide (32 ≤ selector)) base rest
  let j := (selector % 32) / 2
  let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
  let shift := (selector % 2) * number b.minimum
  let stop := min top (first + gap)
  if liftedSweepStep b first stop h shift p e (slot % 8) cert then some (stop, rest) else none

private theorem certifiedLiftedAction_sound {b : Box} {first top selector stop : ℕ} {data tail : List ℕ}
    (hc : certifiedLiftedAction b first top selector data = some (stop, tail)) :
    HeadRangeClosed b.slots 0 first stop := by
  unfold certifiedLiftedAction at hc
  obtain ⟨⟨slot, rest⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨gap, rest'⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨p, e⟩, hslot, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨cert, rest''⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  have hm := List.mem_of_getElem? hslot
  generalize hok : liftedSweepStep b first (min top (first + gap)) _ _ p e (slot % 8) cert = ok at hc
  cases ok
  · contradiction
  · have he : min top (first + gap) = stop := by simpa using congrArg (Option.map Prod.fst) hc
    exact he ▸ liftedSweepStep_closes hm hok

def liftedSweep : SweepVerifier where
  run b first top data := do
    let (tag, rest) ← readVarNat 64 data
    if tag < 32 then (SweepVerifier.ofActions decodeStreamAction).run b first top data
    else certifiedLiftedAction b first top (tag - 32) rest
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact (SweepVerifier.ofActions decodeStreamAction).sound h
    · exact certifiedLiftedAction_sound h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append hmatch.1 ys

/-- In particular, the fixed modulus persists at each intermediate prefix
formed by adjoining the first \(j\) coordinates of the fresh tail. -/
theorem paletteModulus_dvd_take {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) (j : ℕ) :
    paletteModulus b ∣ 2 * number (xs ++ ys.take j) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys.take j) :=
  paletteModulus_dvd_append hmatch.1 (ys.take j)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

/-- Central coverage, low subset sums, and the arithmetic budgets exclude
every weird completion of the box. -/
theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

def paletteBudgetsOk : Box → ℕ → CentralCoverData → Bool :=
  paletteBudgetsOkWith false

theorem paletteBudgetsOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOk b G data = true) : b.Closed :=
  paletteBudgetsOkWith_closes hdata hok

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

def paletteWithOk (b : Box) (G : ℕ) (data : CentralCoverData) : Bool :=
  data.ok (number b.minimum) (divisorSum b.minimum - number b.minimum) && paletteBudgetsOk b G data

theorem paletteWithOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hok : paletteWithOk b G data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  exact ⟨CentralCoverData.sound (properSum_of_validCoordinates hv) hdata, CentralCoverData.seed_sound hdata⟩

def paletteLiftOk (b : Box) (G p e a : ℕ) (data : CentralCoverData) : Bool :=
  liftCoverOk b.minimum p e a data && paletteBudgetsOk b G data

theorem paletteLiftOk_closes {b : Box} {G p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : paletteLiftOk b G p e a data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  have hc := liftCoverOk_sound hv hmem hdata
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at hdata
  obtain ⟨_, _, _, heq⟩ := erase_coordinate hv hmem
  obtain ⟨hsnd, hsub⟩ := CentralCoverData.seed_sound hdata.1
  have hdiv : number (b.minimum.erase (p, e)) * p ^ a ∣ number b.minimum := by
    rw [heq]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p hdata.2.1)
  exact ⟨hc, hsnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdiv)⟩

def paletteOk (b : Box) (G : ℕ) : Bool := paletteWithOk b G (buildCentralCover b.minimum)

theorem paletteOk_closes {b : Box} {G : ℕ} (h : paletteOk b G = true) : b.Closed :=
  paletteWithOk_closes h

end OddWeirdSubproblems
end

section
/-! Build a central interval from a short prefix of a box's known factors. -/

namespace OddWeirdSubproblems

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data


theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

def prefixPaletteOk : Box → ℕ → ℕ → Bool := prefixPaletteOkWith false

theorem prefixPaletteOk_closes {b : Box} {G k : ℕ} (hok : prefixPaletteOk b G k = true) :
    b.Closed := prefixPaletteOkWith_closes hok

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open scoped BigOperators

/-- The prime factorization of `n` as an increasing list of prime and exponent pairs. -/
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/
theorem exists_primeCoordinates {n : ℕ} (hn : n ≠ 0) :
    ∃ xs : List (ℕ × ℕ),
      xs.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 ∧ (Odd n → Odd x.1)) ∧
      xs.length = n.primeFactors.card ∧
      (xs.map (fun x => x.1 ^ x.2)).prod = n ∧
      (xs.map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
        ArithmeticFunction.sigma 1 n := by
  refine ⟨primeCoordinates n, primeCoordinates_pairwise n, ?_,
    primeCoordinates_length n, primeCoordinates_prod hn, primeCoordinates_sigma hn⟩
  intro x hx
  exact ⟨(primeCoordinates_prime_pos hx).1, (primeCoordinates_prime_pos hx).2,
    fun ho => primeCoordinates_odd ho hx⟩

/-- The first two coordinates in the branch with exact valuation one at three
and a factor of five. All remaining coordinates start at seven. -/
theorem primeCoordinates_three_one_five {n : ℕ} (hodd : Odd n)
    (hthree : n.factorization 3 = 1) (hfive : 5 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, 1) :: (5, n.factorization 5) :: xs ∧
      0 < n.factorization 5 ∧ ∀ x ∈ xs, 7 ≤ x.1 := by
  have hn : n ≠ 0 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hthree]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hfive, hn⟩
  have h5' : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  let tail := (n.primeFactors.erase 3).erase 5
  have htail (p : ℕ) (hp : p ∈ tail) : 7 ≤ p := by
    have ⟨hp5, hp'⟩ := Finset.mem_erase.mp hp
    have ⟨hp3, hp''⟩ := Finset.mem_erase.mp hp'
    have hp1 := (Nat.prime_of_mem_primeFactors hp'').one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp'')
    omega
  have h3bound : ∀ p ∈ insert 5 tail, 3 ≤ p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · decide
    · exact (by decide : 3 ≤ 7).trans (htail p hp)
  have h5bound : ∀ p ∈ tail, 5 ≤ p := fun p hp => (by decide : 5 ≤ 7).trans (htail p hp)
  have hn3 : 3 ∉ insert 5 tail := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · contradiction
    · have := htail 3 h
      omega
  have hn5 : 5 ∉ tail := by
    intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have hfac : n.primeFactors = insert 3 (insert 5 tail) := by
    rw [show insert 5 tail = n.primeFactors.erase 3 from Finset.insert_erase h5',
      Finset.insert_erase h3]
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_,
    Nat.Prime.factorization_pos_of_dvd (by decide) hn hfive, ?_⟩
  · rw [primeCoordinates, hfac, Finset.sort_insert (· ≤ ·) h3bound hn3,
      Finset.sort_insert (· ≤ ·) h5bound hn5]
    simp [hthree]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

/-- The ordered prime coordinates of an odd multiple of three begin with
the exact valuation at three. -/
theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The product of the least possible distinct odd primes after the slots. -/
def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

/-- A root with no fixed coordinates covers every odd integer of the given
support, and the lower product bound rules out sufficiently long supports. -/
theorem noPrimitiveWeirdBelow_of_roots {B k : ℕ}
    (hsize : B ≤ tailMinimum 3 (k + 1))
    (hroots : ∀ r ≤ k, (⟨[], 3, r⟩ : Box).ClosedBelow B)
    {n : ℕ} (hn : n < B) (ho : Odd n) (hw : n.Weird)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨ys, horder, hprime, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hlocal (x : ℕ × ℕ) (hx : x ∈ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 :=
    ⟨(hprime x hx).1, (hprime x hx).2.2 ho, (hprime x hx).2.1⟩
  have ht : TailFits 3 ys := by
    apply tailFits_of_sorted (by decide : 2 < 3) _ hlocal horder
    intro x hx
    have hp := ((hlocal x hx).1.one_lt)
    obtain ⟨a, ha⟩ := (hlocal x hx).2.1
    omega
  have heq : number ys = n := hprod
  have hlength : ys.length ≤ k := by
    by_contra! hl
    have hmono : ∀ s t : ℕ, s ≤ t → ∀ p : ℕ, 0 < p →
        tailMinimum p s ≤ tailMinimum p t := by
      intro s t h
      induction h with
      | refl => intros; rfl
      | @step t h ih =>
        intro p hp
        exact (ih p hp).trans (by
          rw [tailMinimum]
          exact (tailMinimum_mono (show p ≤ p + 2 by omega) t).trans
            (Nat.le_mul_of_pos_left _ hp))
    have hh := hsize.trans ((hmono _ _ (by omega) 3 (by decide)).trans
      (tailMinimum_le_number ht))
    omega
  exact hroots ys.length hlength [] ys ⟨.nil, ht, rfl⟩
    ⟨fun x hx => (hprime x hx).1, horder⟩ (heq.symm ▸ hn)
    (heq.symm ▸ hw) (heq.symm ▸ hproper)

def replayBelow (B : ℕ) (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ number b.minimum * tailMinimum b.next b.remaining then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayBelow B witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayBelow B witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayBelow B witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayBelow B witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

theorem replayBelow_closes {B : ℕ} {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayBelow B witness fuel b = true) :
    b.ClosedBelow B := by
  induction fuel generalizing b with
  | zero => simp [replayBelow] at h
  | succ fuel ih =>
    rw [replayBelow] at h
    split at h
    · exact closeBelow_of_minimum_ge ‹_›
    split at h
    · exact closedBelow_of_closed (minimumOk_closes ‹_› h) B
    split at h
    · exact closedBelow_of_closed (close_of_upperNum_le hlo ‹_›) B
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

def gapOk (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun j => decide ((lo + j).minFac ≠ lo + j))

def floorSteps : List ℕ → Bool
  | p :: q :: ps => gapOk (p + 2) q && floorSteps (q :: ps)
  | _ => true

theorem no_prime_of_gapOk {lo hi q : ℕ} (h : gapOk lo hi = true)
    (hlo : lo ≤ q) (hhi : q < hi) (hp : q.Prime) : False := by
  simp only [gapOk, List.all_eq_true, decide_eq_true_eq] at h
  have hn := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hn
  exact hn hp.minFac_eq

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem tailFits_gap {p q : ℕ} {xs : Coordinates} (h : gapOk p q = true) (ht : TailFits p xs) :
    TailFits q xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, hx⟩ := ht
    have hq : q ≤ r := Nat.le_of_not_gt fun hlt => no_prime_of_gapOk h hlo hlt hprime
    exact ⟨hq, hpos, hprime, hodd, he, hx⟩

theorem rankFloor_of_steps {p : ℕ} {ps : List ℕ} {xs : Coordinates}
    (hsteps : floorSteps (p :: ps) = true) (ht : TailFits p xs) : RankFloor (p :: ps) xs := by
  induction ps generalizing p xs with
  | nil =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨ht.1, trivial⟩
  | cons r ps ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, _, _, _, _, ht⟩ := ht
      obtain ⟨hg, hnext⟩ := Bool.and_eq_true_iff.mp hsteps
      refine ⟨hpq, ih hnext ?_⟩
      exact tailFits_gap hg (tailFits_weaken (by omega : p + 2 ≤ q + 2) ht)

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

private def roughFloors : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- Fang's two starting primes are sufficient below 10^21. The bound uses
the smallest possible ordered support and the limiting prime-power indices. -/
theorem smallOddAbundant_has_three_or_five {n : ℕ} (hn : n < 10 ^ 21)
    (ho : Odd n) (ha : n.Abundant) : 3 ∣ n ∨ 5 ∣ n := by
  by_contra! h
  obtain ⟨xs, horder, hcoord, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hnumber : number xs = n := hprod
  have ht : TailFits 7 xs := by
    apply tailFits_of_sorted (by decide : 2 < 7) _ _ horder
    · intro x hx
      have hprime := (hcoord x hx).1
      have ho' := (hcoord x hx).2.2 ho
      have hd : x.1 ∣ n := by
        have hpow : x.1 ^ x.2 ∣ number xs := by
          apply List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
        have he := (hcoord x hx).2.1
        exact (dvd_pow_self _ he.ne').trans (hnumber ▸ hpow)
      have h3 : x.1 ≠ 3 := fun eq => h.1 (eq ▸ hd)
      have h5 : x.1 ≠ 5 := fun eq => h.2 (eq ▸ hd)
      have hp := hprime.one_lt
      obtain ⟨k, hk⟩ := ho'
      omega
    · intro x hx
      obtain ⟨hp, he, hodd⟩ := hcoord x hx
      exact ⟨hp, hodd ho, he⟩
  have hlen : xs.length ≤ roughFloors.length := by
    by_contra! hl
    have hr : RankFloor (roughFloors ++ [61]) xs :=
      rankFloor_of_steps (by decide +kernel) ht
    have hb := number_ge_floor_product hr (by simp; omega) (fun x hx =>
      ⟨(hcoord x hx).1, (hcoord x hx).2.1⟩)
    have hh : 10 ^ 21 ≤ (roughFloors ++ [61]).prod := by decide +kernel
    rw [hnumber] at hb
    omega
  have hr : RankFloor roughFloors xs := rankFloor_of_steps (by decide +kernel) ht
  have hbound := floorIndex_upper hr hlen (by
    intro p hp
    simp only [roughFloors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hrat : (roughFloors.map limitingIndex).prod < 2 := by decide +kernel
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hcoord x hx).1, horder⟩,
    hnumber, ← Nat.abundancyIndex] at hbound
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (hbound.trans hrat.le)

theorem support_lt_of_floor_product {p B n : ℕ} {ps : List ℕ}
    (hn : n < B) (ho : Odd n) (hp : 2 < p)
    (hfloor : ∀ q ∈ n.primeFactors, p ≤ q)
    (hsteps : floorSteps (p :: ps) = true)
    (hprod : B ≤ (p :: ps).prod) :
    n.primeFactors.card < (p :: ps).length := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits p xs := by
    apply tailFits_of_sorted hp _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨q, e⟩ := x
    exact hfloor q (mem_primeCoordinates.mp hx).1
  have hr := rankFloor_of_steps hsteps ht
  have hlen : xs.length = n.primeFactors.card := primeCoordinates_length n
  have heq : number xs = n := primeCoordinates_prod ho.pos.ne'
  by_contra! hc
  have h := number_ge_floor_product hr (by omega) (fun x hx =>
    ⟨(hlocal x hx).1, (hlocal x hx).2.2⟩)
  omega

private def floorTo61 : List ℕ := 5 :: roughFloors ++ [61]

theorem oddBelow10Pow21_primeFactors_card_le_sixteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) : n.primeFactors.card ≤ 16 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 3 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hmin := hprime.one_lt
    omega
  have h := support_lt_of_floor_product (ps := floorTo61) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h17 : n.primeFactors.card < 17 := by simpa [floorTo61, roughFloors] using h
  omega

theorem coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n) : n.primeFactors.card ≤ 15 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 5 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hd
    have hmin := hprime.one_lt
    have hneq : q ≠ 3 := fun heq => h3 (heq ▸ hd)
    omega
  have h := support_lt_of_floor_product (ps := roughFloors ++ [61]) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h16 : n.primeFactors.card < 16 := by simpa [roughFloors] using h
  omega

theorem coprimeThree_oddAbundant_primeFactors_card_ge_seven {n : ℕ} (ho : Odd n)
    (ha : n.Abundant) (h3 : ¬ 3 ∣ n) : 7 ≤ n.primeFactors.card := by
  by_contra! hc
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17, 19] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 6 := by
    have h := primeCoordinates_length n
    change xs.length = n.primeFactors.card at h
    omega
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  have hlt : ([5, 7, 11, 13, 17, 19].map limitingIndex).prod < 2 := by decide +kernel
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (h.trans hlt.le)

/-- Exact ranked bound using the five smallest permitted prime divisors. -/
theorem oddCoprimeThreeAtMostFive_abundancyIndex_le {n : ℕ} (ho : Odd n)
    (h3 : ¬ 3 ∣ n) (hc : n.primeFactors.card ≤ 5) :
    n.abundancyIndex ≤ (5 / 4) * (7 / 6) * (11 / 10) * (13 / 12) * (17 / 16) := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 5 := (primeCoordinates_length n).symm ▸ hc
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  exact h.trans (by decide +kernel)

end OddWeirdSubproblems
end

section
/-! Certified dynamic lower bounds for the distinct primes in a tail. -/

namespace OddWeirdSubproblems

/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems
end

section
/-! Propagate a divisor interval using the size bound on each fresh prime. -/

namespace OddWeirdSubproblems

open Finset

/-- The next prime is at most the supplied ceiling, since its suffix
contains as many prime factors at least that large as there are floors. -/
def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

/-- A checked table of suffix ceilings verifies the existing interval-lift
inequalities even when the new prime exponents are larger than one. -/
theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (hfits : List.Forall₂ Slot.Fits ss xs)
    (hfixed : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction hfits with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hfixed s (by simp))).symm
    simp [he, ih (fun t ht => hfixed t (List.mem_cons_of_mem _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (hok : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  have hmod := paletteModulus_dvd_of_matches hmatch
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfixed, hdata⟩, hliftlow⟩, hlowmod⟩, hP, hodd, hG, hC, hCm, hpre, hCT,
    hratio⟩, hknown⟩, hfresh⟩ := hok
  have he := fixed_core_eq hmatch.1 hfixed
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have hvmin := primeCoordinates_left hv
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvmin hdata hpre hC hG hliftlow hknown
  have hT := properSum_of_validCoordinates hvmin
  have htail : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize le_rfl le_rfl hCT hratio hfresh
  have hdense := (lowDensityOk_sound hnd hliftlow).mono hseed
  have hfull := knownTailLiftOk_sound hv hC hG (hT.symm ▸ hCT) hdense (hT.symm ▸ hcover) htail
  have hdiv : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact dvd_mul_right _ _
  have hsub := properDivisors_subset_of_dvd hw.1.pos hdiv
  apply hw.2
  rw [divisorSum_eq hv] at hmod
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Nat.le_of_dvd hw.1.pos hdiv)) hfull _ hmod.1 hmod.2
  intro x hx hdx
  obtain ⟨s, hss, hsum⟩ := lowModulusOk_sound hnd hlowmod x hx hdx
  exact ⟨s, hss.trans (hseed.trans hsub), hsum⟩


end OddWeirdSubproblems
end

section
/-! Exclude a small abundance excess by restricting the cofactor to one residue class. -/

namespace OddWeirdSubproblems

/-- If a fixed divisor-sum factor divides both values of the abundance
equation, the two cofactors agree modulo that factor divided by its gcd
with the coefficient. The first member of this class at or above the
cofactor floor gives a lower bound. -/
theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

/-- The bound rejects a hole when its first available residue exceeds
the cofactor ceiling. -/
theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)


end OddWeirdSubproblems
end

section
/-! Bounded divisor palettes with certified exclusion of missing low excesses. -/

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

/-- The interval hypotheses for the core and every tail position, together
with one certified cofactor residue for each missing low excess. -/
def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega


end OddWeirdSubproblems
end

section
namespace Rank12ParentReplay
open OddWeirdSubproblems

inductive Tree where
  | size | ratio | primitive
  | palette (k gap : Nat) (ceilings residues : List Nat)
  | exponent (index : Nat) (fixed raised : Tree)
  | prime (taken skipped : Tree)
  | composite (skipped : Tree)
  | cr (k : Nat) (skipped : Tree)
  | cut (index : Nat)

def checkComposites (f : Box → Bool) : Nat → Box → Bool
  | 0, b => f b
  | _ + 1, ⟨_, _, 0⟩ => false
  | k + 1, ⟨ss, p, r + 1⟩ => decide (¬ Nat.Prime p) && checkComposites f k ⟨ss, p + 2, r + 1⟩

theorem checkComposites_sound {f : Box → Bool}
    (hf : ∀ b, 1 < b.next → Odd b.next → f b = true → b.ClosedBelow (10^21))
    (k : Nat) (b : Box) (hp : 1 < b.next) (ho : Odd b.next)
    (ok : checkComposites f k b = true) : b.ClosedBelow (10^21) := by
  induction k generalizing b with
  | zero => exact hf b hp ho ok
  | succ k ih =>
    obtain ⟨ss, p, _ | r⟩ := b
    · contradiction
    · have hp' : 1 < p + 2 := by omega
      have ho' : Odd (p + 2) := by rcases ho with ⟨j, hj⟩; exact ⟨j + 1, by dsimp at hj; omega⟩
      obtain ⟨hn, h⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ih _ hp' ho' h) (fun hprime => (of_decide_eq_true hn hprime).elim)

def check (cuts : List Box) : Tree → Box → Bool
  | .size, b => decide (10^21 ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod)
  | .ratio, b => decide (rankedUpperNum b ≤ 2 * rankedUpperDen b)
  | .primitive, b => decide (0 < b.remaining ∧ 2 * number b.minimum ≤ divisorSum b.minimum)
  | .palette k g cs rs, b => cofactorPaletteOk (10^21) b g k cs rs
  | .exponent i fixed raised, b =>
    match b.slots[i]? with
    | none => false
    | some s => !s.fixed &&
      check cuts fixed {b with slots := b.slots.set i {s with fixed := true}} &&
      check cuts raised {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
  | .prime taken skipped, ⟨ss,p,r+1⟩ =>
    check cuts taken ⟨ss ++ [⟨p,1,false⟩],p+2,r⟩ && check cuts skipped ⟨ss,p+2,r+1⟩
  | .composite skipped, ⟨ss,p,r+1⟩ =>
    decide (¬ Nat.Prime p) && check cuts skipped ⟨ss,p+2,r+1⟩
  | .cr k skipped, b => checkComposites (check cuts skipped) k b
  | .prime .., ⟨_,_,0⟩ | .composite .., ⟨_,_,0⟩ => false
  | .cut i, b =>
    match cuts[i]? with
    | some c => boxEqual b c
    | none => false

theorem sound {cuts : List Box} (closed : ∀ c ∈ cuts, c.ClosedBelow (10^21))
    (t : Tree) (b : Box) (hp : 1 < b.next) (ho : Odd b.next)
    (ok : check cuts t b = true) : b.ClosedBelow (10^21) := by
  induction t generalizing b with
  | size => exact closeBelow_of_ranked_minimum_ge ho (of_decide_eq_true ok)
  | ratio => exact closedBelow_of_closed (close_of_ranked_upper hp ho (of_decide_eq_true ok)) _
  | primitive =>
    obtain ⟨hr,h⟩ := of_decide_eq_true ok
    exact closedBelow_of_closed (close_minimum_with_tail hr h) _
  | palette k g cs rs => exact cofactorPaletteOk_closes ok
  | exponent i fixed raised ihf ihr =>
    simp only [check] at ok
    split at ok
    next => contradiction
    next s hs =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨hf,h₁⟩,h₂⟩ := ok
      apply closeBelow_split_slot hs (by simpa using hf)
      · exact ihf _ hp ho h₁
      · exact ihr _ hp ho h₂
  | prime taken skipped iht ihs =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ihs _ hp' ho' h₂) (fun _ => iht _ hp' ho' h₁)
  | composite skipped ih =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨hn,h⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ih _ hp' ho' h) (fun hprime => (of_decide_eq_true hn hprime).elim)
  | cr k s ih => exact checkComposites_sound ih k b hp ho ok
  | cut i =>
    simp only [check] at ok
    split at ok
    next c h =>
      have heq := (boxEqual_iff_eq b c).mp ok
      subst c
      exact closed b (List.mem_of_getElem? h)
    next => contradiction

end Rank12ParentReplay
end

namespace RankTwelveExport
open OddWeirdSubproblems
abbrev RawBox := List (ℕ × ℕ × Bool) × ℕ × ℕ
def decode (b : RawBox) : Box :=
  ⟨b.1.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), b.2.1, b.2.2⟩
def fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
def closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
theorem tail_iff (ys : Coordinates) (p : ℕ) :
    (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) p ↔ TailFits p ys := by
  induction ys generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    simp only [List.foldr_cons, TailFits, ih]
theorem fitsBox_iff (b : RawBox) (xs ys : Coordinates) :
    fitsBox b xs ys ↔ (decode b).Matches xs ys := by
  simp only [fitsBox, decode, Box.Matches, List.forall₂_map_left_iff, Slot.Fits, tail_iff]
theorem closed_iff (b : RawBox) :
    closed b ↔ (decode b).ClosedBelow (10^21) := by
  unfold closed Box.ClosedBelow
  simp only [fitsBox_iff, PrimeCoordinates, number]
end RankTwelveExport

open OddWeirdSubproblems Rank12ParentReplay RankTwelveExport

namespace RankTwelveCertificate
private abbrev S := Tree.size
private abbrev R := Tree.ratio
private abbrev V := Tree.primitive
private abbrev U := Tree.cut
private abbrev C := Tree.composite
private abbrev K := Tree.cr
private abbrev P := Tree.prime
private abbrev E := Tree.exponent
private abbrev Z := Tree.palette
private abbrev Q (t : Tree) : Tree := .prime .primitive t
private abbrev L (cs rs : List Nat) : Tree := .palette 2 2 cs rs
private abbrev F (cs rs : List Nat) (t : Tree) : Tree := .exponent 5 (.palette 2 2 cs rs) t
private abbrev G (cs rs : List Nat) (t : Tree) : Tree := .exponent 4 (.palette 2 2 cs rs) t
private abbrev D (cs rs : List Nat) (t : Tree) : Tree := .exponent 3 (.palette 2 2 cs rs) t
private abbrev B (cs : List Nat) : Tree := .palette 2 2 cs []
private abbrev J (cs : List Nat) : Tree := .exponent 5 (.palette 2 2 cs []) .size
private abbrev W (cs : List Nat) : Tree := .exponent 4 (.palette 2 2 cs []) .size
private abbrev M (a b : Tree) : Tree := .cr 2 (.prime a b)
private abbrev N (a b : Tree) : Tree := .composite (.prime a b)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_1 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 2 (G [10921,85304,40203771] [] (E 4 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (M (L [5350,106425] [67438366253,80290843013]) (M (L [5290,103283] [48227753855,1280343789]) (P (L [5270,100300] [13696786665,18358416161]) (M (L [5213,96731] [29162220261,56171948563]) (N (L [5176,94680] [86189665285,21942658057]) (P (L [5158,90802] [96333354769,1217005227]) (K 4 (P (L [5069,83704] [56017842843,86971322657]) (K 6 (P (L [4952,78859] [45274949339,101105731267]) (N (L [4920,77347] [29377443439,58539403521]) (P (L [4904,75883] [95554198539,124952523851]) (N (L [4873,71757] [47185676165,122123726353]) (K 6 (P (L [4769,67498] [76767528941,50605395427]) (M (L [4726,64386] [101704955397,60304612135]) (K 4 (P (L [4658,62172] [7265340207,79918742277]) (P (L [4644,61115] [16701229171,51407283727]) (N (L [4618,59413] [109463670807,13344244491]) (M (L [4579,57146] [103948783909,84986725767]) (K 3 (P (L [4529,55001] [89425616785,57538124557]) (M (L [4492,53260] [48614501437,5534567191]) (M (L [4457,51869] [48543064671,4748762765]) (N (L [4433,50536] [100889492937,51334525075]) (M (L [4399,48754] [63960995195,42039761375]) (K 3 (P (L [4354,47295] [104663508847,92848700085]) (N (L [4333,45907] [41590624507,60578158115]) (K 3 (P (L [4290,43935] [118737514869,115356529173]) (K 4 (P (L [4239,42683] [22120981257,111024556673]) (P (L [4228,41494] [120381338185,1132348495]) (K 4 (P (L [4179,40344] [30714334713,73245207535]) (P (L [4169,39609] [27822452949,41434508131]) (M (L [4141,38715] [80786619825,94815395151]) (N (L [4122,37853] [85433043729,13619820941]) (M (L [4094,36693] [128197032757,87104988787]) (K 3 (P (L [4058,35738] [113793448025,60971793889]) (N (L [4041,35275] [7190695173,79097646903]) (P (L [4032,34822] [93458734547,101902419939]) (N (L [4015,33658] [42512184409,70715317037]) (K 5 (P (L [3964,32276] [64372876415,46570454795]) (K 3 (P (L [3931,31487] [100535035509,47435493367]) (N (L [3915,30730] [112111301837,42468185821]) (K 3 (P (L [3884,29997] [115616781453,81028461597]) (N (L [3868,29408] [16848615753,53028536129]) (M (L [3846,28392] [4693058575,51623644325]) (K 5 (P (L [3801,27632] [127495173891,79384541261]) (P (L [3794,26610] [80207135227,88441064573]) (K 8 (P (L [3730,25442] [130118618691,108242434061]) (M (L [3710,24712] [93377444401,101008228333]) (K 4 (P (L [3676,24009] [119492444945,123660760009]) (M (L [3656,23503] [23043100865,121167872361]) (M (L [3637,23174] [24427784617,4093156479]) (P (L [3631,22852] [100574713609,47871952467]) (M (L [3612,22229] [42203816607,67323271215]) (K 4 (P (L [3581,21630] [116991808567,96153759851]) (M (L [3563,21196] [100413256771,46095927249]) (M (L [3545,20914] [3325288987,36578178857]) (P (L [3539,20639] [25548715567,16423396929]) (M (L [3521,20234] [82185677023,110205024329]) (M (L [3504,19907] [66704538053,72218732813]) (N (L [3493,19714] [2584974703,28434721733]) (P (L [3487,19276] [64989257901,53350651141]) (K 5 (P (L [3454,18615] [71511381007,125094005307]) (K 4 (P (L [3427,18267] [73079036659,10031980325]) (P (L [3421,18098] [41781369655,62676354743]) (N (L [3411,17821] [11871740805,130589148855]) (M (L [3395,17496] [100101892343,42670918541]) (M (L [3380,17284] [6234822303,68583045333]) (P (L [3375,16925] [411296551,4524262061]) (K 5 (P (L [3344,16525] [55842831943,85046202757]) (N (L [3334,16283] [52190575873,44871385987]) (M (L [3320,15953] [58899488493,118669424807]) (K 3 (P (L [3300,15543] [47878167633,129741132501]) (K 4 (P (L [3277,15149] [39834337497,41259001005]) (K 3 (P (L [3258,14769] [97793685211,17280640089]) (K 4 (P (L [3236,14404] [87784881319,39490034431]) (K 3 (P (L [3218,14129] [14023156543,21948484819]) (M (L [3204,13899] [22752851879,117975133515]) (M (L [3191,13712] [49960344671,20338842765]) (N (L [3183,13493] [28679083079,50857439561]) (K 3 (P (L [3166,13243] [74531015795,26003750821]) (M (L [3153,13069] [94913528825,117905156997]) (N (L [3145,12865] [63989421575,42352451555]) (K 3 (P (L [3129,12666] [76227461125,44664649451]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (W [351,493,1343])))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_2 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨181,1,true⟩],399,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (N (K 3 (F [55719,7590987] [] (L [2782,18930] [400242217,403107007]))) (K 3 (P (K 4 (F [55172,7264882] [] (L [2728,17762] [322956537,352876003]))) (K 4 (P (F [54509,7057807] [] (L [2662,16844] [416994489,587381999])) (P (K 4 (F [54380,6861302] [187886264645,41373053863] (L [2650,16297] [341784165,559979911]))) (K 4 (P (F [53745,6671150] [] (L [2588,15478] [433782945,772055015])) (P (K 2 (F [53621,6549580] [307380466209,256730903043] (L [2576,15126] [83626965,119985139]))) (M (C (F [53253,6401734] [] (L [2541,14582] [89047753,179613807]))) (N (K 2 (F [53012,6259157] [] (L [2518,14129] [437917953,17628627]))) (M (K 3 (F [52657,6067410] [] (L [2485,13513] [600692801,208329003]))) (K 3 (P (C (F [52194,5909473] [211995950825,133798723027] (L [2441,12931] [712436281,637595807]))) (N (F [51967,5832893] [] (L [2420,12652] [146706541,13948999])) (P (C (F [51855,5757952] [221256013575,206862600141] (L [2409,12436] [446776689,115074723]))) (N (K 5 (F [51632,5565619] [] (L [2389,11917] [521073025,132422943]))) (K 5 (P (K 3 (F [50981,5337052] [] (L [2329,11142] [706983145,577611311]))) (K 3 (P (C (F [50561,5206615] [278760261679,333865276453] (L [2291,10691] [656171965,18688331]))) (N (K 3 (F [50354,5081405] [] (L [2272,10349] [22662369,249286059]))) (K 3 (P (C (F [49949,4960179] [] (L [2236,9940] [524515233,170287231]))) (N (K 2 (F [49750,4862730] [] (L [2218,9667] [115692453,472705507]))) (M (K 5 (F [49456,4694727] [] (L [2192,9223] [119693221,516713955]))) (K 5 (P (F [48883,4569056] [] (L [2141,8769] [512791609,41327367])) (P (K 8 (F [48790,4400144] [179642205931,299449811545] (L [2133,8413] [22295977,245255747]))) (K 8 (P (K 2 (F [47971,4207085] [92712976693,152738703639] (L [2062,7776] [220166461,22096643]))) (M (K 4 (F [47707,4086235] [65487581203,282011904385] (L [2039,7470] [116796633,484851487]))) (K 4 (P (K 2 (F [47277,3970108] [] (L [2003,7127] [190644049,497261587]))) (M (K 2 (F [47024,3886380] [] (L [1981,6902] [497906753,677505427]))) (M (F [46776,3831929] [] (L [1960,6734] [586044253,47194975])) (P (K 2 (F [46694,3778800] [39402965625] (L [1954,6617] [665967905,126443671]))) (M (K 4 (F [46450,3675801] [98681750233,160801586307] (L [1933,6370] [190434161,494952819]))) (K 4 (P (K 2 (F [46053,3576622] [] (L [1900,6093] [670289293,173978939]))) (M (K 2 (F [45820,3504970] [] (L [1881,5910] [388685721,275985551]))) (M (F [45589,3458315] [] (L [1862,5773] [14524749,159772239])) (P (K 2 (F [45514,3412736] [258239759433,432903811003] (L [1856,5678] [10428693,114715623]))) (M (K 2 (F [45288,3345929] [279378754423,155089234205] (L [1838,5512] [559097389,550690947]))) (M (C (F [45066,3291700] [362823258781,61890676479] (L [1820,5369] [213456657,748200275]))) (N (F [44920,3259793] [] (L [1808,5283] [306988481,177227387])) (P (K 5 (F [44847,3187468] [] (L [1802,5149] [422722945,650395015]))) (K 5 (P (K 4 (F [44418,3078070] [399649070207,351787349621] (L [1768,4878] [118676721,505532455]))) (K 4 (P (F [44071,3020625] [] (L [1740,4712] [712849845,642145011])) (P (C (F [44002,2992613] [416075993219,455692001057] (L [1735,4654] [496557861,662667615]))) (N (K 2 (F [43866,2946785] [] (L [1724,4554] [274406329,618735191]))) (M (K 2 (F [43664,2893125] [] (L [1708,4430] [769682981,467398031]))) (M (F [43465,2858110] [] (L [1693,4337] [146897081,16044939])) (P (K 5 (F [43399,2798655] [364996930861,308176459687] (L [1688,4233] [436014265,796599535]))) (K 5 (P (C (F [43010,2732512] [236595616329,445990440323] (L [1657,4060] [443073997,74345111]))) (N (K 2 (F [42883,2692505] [] (L [1648,3977] [719969177,720457663]))) (M (K 3 (F [42694,2637953] [] (L [1633,3862] [563893597,603449235]))) (K 3 (P (K 4 (F [42446,2570217] [408890308147,69483458481] (L [1614,3719] [146055557,6788175]))) (K 4 (P (K 3 (F [42142,2504965] [] (L [1591,3573] [283466773,718400075]))) (K 3 (P (K 4 (F [41904,2442253] [] (L [1573,3444] [458056281,239150235]))) (K 4 (P (K 3 (F [41611,2381785] [] (L [1551,3312] [626297613,489981935]))) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_3 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨193,1,true⟩],391,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 3 (P (C (F [54231,7334192] [59852107177,319017327931] (L [2721,18474] [133579053,616716691]))) (N (K 3 (F [53959,7119008] [] (L [2694,17753] [169810913,162614259]))) (K 3 (P (K 4 (F [53429,6813180] [] (L [2641,16658] [23000689,253007579]))) (K 4 (P (F [52788,6618980] [] (L [2578,15797] [160881605,64391871])) (P (K 4 (F [52662,6434693] [24403855353,268442408883] (L [2566,15284] [217965401,692313627]))) (K 4 (P (F [52048,6256364] [] (L [2507,14515] [349470497,433563899])) (P (K 2 (F [51927,6142353] [176468585045,90897659855] (L [2495,14185] [748216017,556500159]))) (M (C (F [51571,6003699] [] (L [2461,13675] [455433733,746506603]))) (N (K 2 (F [51338,5869986] [] (L [2439,13250] [388327169,8334399]))) (M (K 3 (F [50994,5690162] [] (L [2406,12672] [485643805,226164503]))) (K 3 (P (C (F [50545,5542045] [213374947693,4034277407] (L [2364,12127] [233683449,12559263]))) (N (F [50326,5470226] [] (L [2343,11866] [195017469,439886375])) (P (C (F [50217,5399944] [258619896307,75402266161] (L [2333,11662] [560415873,196004359]))) (N (K 5 (F [50001,5219570] [] (L [2313,11176] [526386181,674330639]))) (K 5 (P (K 3 (F [49371,5005214] [] (L [2255,10449] [46889309,515782399]))) (K 3 (P (C (F [48964,4882887] [221643318203,357603443753] (L [2218,10026] [318555221,93495863]))) (N (K 3 (F [48764,4765463] [] (L [2200,9705] [269657181,408270315]))) (K 3 (P (C (F [48371,4651774] [] (L [2165,9322] [465031181,852078531]))) (N (K 2 (F [48179,4560384] [] (L [2148,9066] [349479133,433658895]))) (M (K 5 (F [47894,4402827] [] (L [2122,8649] [36509381,401603191]))) (K 5 (P (F [47339,4284970] [] (L [2073,8224] [10562249,116184739])) (P (K 8 (F [47249,4126560] [94632209415,147374072749] (L [2066,7890] [66819325,735012575]))) (K 8 (P (K 2 (F [46456,3945505] [275965567169,262794034075] (L [1997,7292] [420266825,359670615]))) (M (K 4 (F [46200,3832169] [149695107103,244884823685] (L [1975,7005] [719476845,240369267]))) (K 4 (P (K 2 (F [45784,3723262] [] (L [1939,6684] [460078085,797594475]))) (M (K 2 (F [45539,3644739] [] (L [1919,6473] [308178029,831999643]))) (M (F [45298,3593675] [] (L [1899,6315] [57808505,635893555])) (P (K 2 (F [45219,3543849] [17537276333] (L [1892,6206] [648153021,308460095]))) (M (K 4 (F [44983,3447253] [178497753701,484975175983] (L [1872,5974] [797007293,240551303]))) (K 4 (P (K 2 (F [44598,3354242] [] (L [1840,5714] [369597357,654959359]))) (M (K 2 (F [44372,3287045] [] (L [1822,5543] [594932225,575684231]))) (M (F [44149,3243290] [] (L [1803,5414] [142924661,719518379])) (P (K 2 (F [44076,3200545] [49021836581,25943161407] (L [1797,5325] [165271809,112684115]))) (M (K 2 (F [43858,3137892] [490186184931,207918450881] (L [1780,5169] [74302101,817323111]))) (M (C (E 5 (P (L [3087035] [520443438857,489589070547]) (P (L [3077060] [522144939059,508305572769]) (K 5 (P (L [3018542] [457456119623,320257434661]) (K 4 (P (L [2971451] [28066119737,308727317107]) (P (L [2962209] [237227533131,515387361689]) (N (L [2943895] [321532248263,395681476765]) (M (L [2916846] [102912859213,84983699967]) (M (L [2890289] [212401533819,242301369257]) (P (L [2881544] [359867640757,293841918511]) (K 5 (P (L [2830164] [113078882545,196809956619]) (N (L [2813442] [130196827317,385107349111]) (M (L [2788727] [165079222915,245284825001]) (K 3 (P (L [2756440] [328333435819,470494539881]) (K 4 (P (L [2717119] [352029245973,207619575887]) R))))))))))))))))))) (L [1762,5035] [783528485,92284415]))) (N (F [43501,3057112] [] (L [1751,4954] [839909717,712477967])) (P (K 5 (F [43430,2989284] [] (L [1745,4829] [225963729,780295235]))) (K 5 (P (K 4 (F [43015,2886687] [537289529899,521418551449] (L [1712,4574] [573126837,335824963]))) (K 4 (P (F [42679,2832814] [] (L [1685,4419] [345383925,388611607])) (P (C (F [42612,2806544] [433674747839,377554526645] (L [1680,4364] [65796377,723760147]))) (N (K 2 (F [42480,2763565] [] (L [1670,4271] [579896357,410289683]))) (M (K 2 (F [42285,2713242] [] (L [1654,4155] [353092585,473406867]))) (M (F [42092,2680404] [] (L [1639,4067] [14745825,162204075])) (P (K 5 (F [42028,2624645] [235839763993,336412545907] (L [1634,3970] [25276809,278044899]))) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_4 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨211,1,true⟩],283,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (P (K 4 (F [61431,12879766] [245623013885,55640507295] (L [3651,45511] [318085711,703647773]))) (K 4 (P (K 6 (F [60373,11872879] [] (L [3527,40521] [699952671,245359253]))) (K 6 (P (C (F [58980,11185703] [4162268391] (L [3366,36435] [699021615,235117637]))) (N (F [58600,10971280] [] (L [3322,35277] [552143703,482990637])) (P (C (F [58412,10763622] [51475590615,273657281741] (L [3301,34388] [506800535,915980805]))) (N (K 6 (F [58043,10178289] [] (L [3260,32108] [534518575,289114229]))) (K 6 (P (K 2 (F [56802,9574236] [144009105421,37370233071] (L [3122,28925] [257727823,39711005]))) (M (K 4 (F [56294,9132773] [240571671359,126795781685] (L [3066,27100] [813398255,561495661]))) (K 4 (P (F [55477,8818752] [] (L [2978,25414] [907890423,669144493])) (P (C (F [55318,8668858] [] (L [2961,24839] [95155247,114942701]))) (N (K 2 (F [55003,8427386] [] (L [2927,23873] [557371807,540499781]))) (M (K 3 (F [54542,8105905] [] (L [2878,22579] [126683511,461753605]))) (K 3 (P (K 2 (F [53944,7801662] [227730892673,104813138187] (L [2815,21257] [44196823,486165053]))) (M (K 2 (F [53508,7554644] [16200704257] (L [2770,20253] [752903175,827814797]))) (M (C (F [53083,7357394] [] (L [2726,19412] [328572431,819001693]))) (N (K 2 (F [52805,7168258] [] (L [2698,18716] [129420007,491855061]))) (M (K 3 (F [52396,6915473] [] (L [2656,17777] [304088623,549679805]))) (K 3 (P (C (F [51866,6708527] [295347830779,282086327625] (L [2603,16898] [668844711,834936709]))) (N (K 3 (F [51607,6511699] [] (L [2577,16238] [119788791,385911685]))) (K 3 (P (K 4 (F [51099,6231960] [] (L [2526,15237] [436345951,140980381]))) (K 4 (P (F [50486,6054327] [] (L [2466,14449] [157738719,803360893])) (P (K 4 (F [50366,5885761] [] (L [2454,13980] [891300247,486652557]))) (K 4 (P (F [49778,5722646] [] (L [2397,13277] [333197311,869875373])) (P (K 2 (F [49663,5618360] [108493089567,384651951349] (L [2386,12975] [769165031,74930197]))) (M (C (F [49322,5491535] [] (L [2354,12509] [108631687,263183541]))) (N (K 2 (F [49099,5369229] [] (L [2332,12120] [894986879,527205509]))) (M (K 3 (F [48770,5204745] [] (L [2301,11591] [454712767,343015357]))) (K 3 (P (C (F [48341,5069264] [70597537527,349824535469] (L [2261,11092] [28070255,308772805]))) (N (F [48131,5003571] [] (L [2241,10853] [874517607,302043517])) (P (C (F [48027,4939286] [132889741409,164770253227] (L [2232,10668] [562724727,599381901]))) (N (K 5 (F [47821,4774299] [] (L [2212,10223] [923825871,844434421]))) (K 5 (P (K 3 (F [47218,4578229] [] (L [2157,9557] [544724263,401376797]))) (K 3 (P (C (F [46829,4466338] [355535821497,273283414003] (L [2122,9171] [519592751,124930165]))) (N (K 3 (F [46638,4358931] [] (L [2104,8877] [757903375,882816997]))) (K 3 (P (C (F [46262,4254940] [] (L [2071,8526] [748974271,784596853]))) (N (K 2 (F [46078,4171346] [] (L [2054,8292] [327081207,802598229]))) (M (K 5 (F [45805,4027231] [] (L [2030,7912] [759193375,897006997]))) (K 5 (P (F [45275,3919427] [] (L [1983,7522] [59861367,658475037])) (P (K 8 (F [45188,3774531] [294968232973,315181352399] (L [1975,7217] [692266375,160809997]))) (K 8 (P (K 2 (F [44430,3608921] [204057852683,224569824825] (L [1910,6670] [611419399,203258277]))) (M (K 4 (F [44186,3505254] [62865628677,180914686679] (L [1889,6408] [34867775,383545525]))) (K 4 (P (K 2 (F [43787,3405637] [] (L [1855,6114] [74552743,820080173]))) (M (K 2 (F [43553,3333814] [] (L [1835,5921] [121164119,401040293]))) (M (F [43323,3287105] [] (L [1816,5776] [112492271,305649965])) (P (K 2 (F [43247,3241530] [8138491583] (L [1809,5676] [731754407,595178349]))) (M (K 4 (F [43022,3153175] [214102100671,200882390389] (L [1791,5464] [702103863,269022365]))) (K 4 (P (K 2 (F [42654,3068098] [] (L [1760,5226] [96940303,134578317]))) (M (K 2 (F [42437,3006633] [] (L [1742,5070] [273848711,217040773]))) (M (F [42224,2966612] [] (L [1725,4952] [123733175,429299909])) (P (K 2 (F [42154,2927513] [492253726183,366488131325] (L [1719,4871] [856266367,101279877]))) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_5 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨223,1,true⟩],333,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (M (K 4 (F [54758,8641323] [168150821939,185843171249] (L [2982,25641] [978070851,913715041]))) (K 4 (P (F [53964,8344200] [] (L [2896,24046] [928568859,369193129])) (P (C (F [53809,8202372] [] (L [2880,23502] [936183691,452956281]))) (N (K 2 (F [53503,7973894] [] (L [2847,22588] [301118819,358787713]))) (M (K 3 (F [53054,7669713] [] (L [2800,21364] [491421459,483103889]))) (K 3 (P (K 2 (F [52473,7381842] [34907366413,21682663567] (L [2739,20114] [189005699,110049825]))) (M (K 2 (F [52049,7148116] [14656129373] (L [2695,19163] [212566715,369221001]))) (M (C (F [51635,6961481] [] (L [2652,18368] [126966555,412125673]))) (N (K 2 (F [51365,6782522] [] (L [2624,17708] [816608419,122134721]))) (M (K 3 (F [50967,6543340] [] (L [2584,16820] [54921819,604140009]))) (K 3 (P (C (F [50451,6347530] [211335626991,365524097221] (L [2532,15988] [162831659,806641817]))) (N (K 3 (F [50199,6161294] [] (L [2506,15364] [388875267,339602209]))) (K 3 (P (K 4 (F [49705,5896608] [] (L [2457,14417] [518190611,777564561]))) (K 4 (P (F [49109,5728534] [] (L [2399,13671] [899692299,51550969])) (P (K 4 (F [48992,5569039] [229117833639,27525884205] (L [2387,13228] [71846875,790315625]))) (K 4 (P (F [48420,5414700] [] (L [2332,12563] [229020611,550213857])) (P (K 2 (F [48308,5316027] [180391171091,275199716049] (L [2321,12277] [730376579,158090913]))) (M (C (F [47977,5196026] [] (L [2289,11836] [960760371,723299761]))) (N (K 2 (F [47760,5080302] [] (L [2269,11467] [802441371,950803625]))) (M (K 3 (F [47440,4924669] [] (L [2238,10968] [6893539,75828929]))) (K 3 (P (C (F [47023,4796478] [303371489163,180758759801] (L [2199,10495] [911574899,182259569]))) (N (F [46818,4734321] [] (L [2180,10269] [223100075,485087961])) (P (C (F [46717,4673494] [94828627693,129492935727] (L [2171,10093] [596064387,649669665]))) (N (K 5 (F [46516,4517386] [] (L [2152,9673] [255170283,837860249]))) (K 5 (P (K 3 (F [45930,4331867] [] (L [2098,9043] [322184227,590507201]))) (K 3 (P (C (F [45551,4225997] [13238509029,145623599319] (L [2064,8677] [619504915,907515473]))) (N (K 3 (F [45365,4124369] [] (L [2047,8399] [297631931,320431945]))) (K 3 (P (C (F [45000,4025975] [] (L [2014,8068] [860588075,605910937]))) (N (K 2 (F [44821,3946879] [] (L [1998,7846] [478268723,338423793]))) (M (K 5 (F [44556,3810519] [] (L [1974,7486] [33962891,373591801]))) (K 5 (P (F [44040,3708516] [] (L [1929,7118] [241826355,691077041])) (P (K 8 (F [43956,3571418] [292273446345,119719687587] (L [1922,6828] [683080059,622335625]))) (K 8 (P (K 2 (F [43218,3414719] [66128651583,193812681269] (L [1858,6311] [182287179,36146105]))) (M (K 4 (F [42980,3316630] [102598556545,49565072523] (L [1837,6063] [565529995,313791353]))) (K 4 (P (K 2 (F [42593,3222374] [] (L [1804,5785] [586287339,542122137]))) (M (K 2 (F [42365,3154416] [] (L [1785,5602] [24455467,269010137]))) (M (F [42141,3110221] [] (L [1766,5466] [617770451,888436369])) (P (K 2 (F [42067,3067098] [19039713779] (L [1760,5371] [587998363,560943401]))) R))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_6 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨223,1,true⟩],243,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨223,1,true⟩],333,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_5,(by simp)⟩) (K 4 (P (K 2 (F [63450,15665086] [] (L [4004,62410] [568639003,347990441]))) (M (K 2 (F [62705,14950329] [] (L [3911,58172] [845370915,438522177]))) (M (K 2 (F [61985,14283400] [] (L [3822,54309] [581996115,494918673]))) (M (F [61290,13861750] [] (L [3736,51530] [228866219,548515545])) (P (K 2 (F [61063,13461410] [90867456301,196184770799] (L [3709,49673] [636832067,113607713]))) (M (C (F [60399,12982357] [177895746263,41003692221] (L [3629,46867] [62892411,691816521]))) (N (F [59967,12707112] [] (L [3577,45221] [862050835,622001297])) (P (K 4 (F [59755,12186685] [255556354329,15121630739] (L [3552,43062] [415991003,637875305]))) (K 4 (P (K 6 (F [58726,11233980] [] (L [3430,38341] [287736283,211579817]))) (K 6 (P (C (F [57372,10583781] [24445161467] (L [3274,34474] [406055659,528586521]))) (N (F [57001,10380897] [] (L [3232,33379] [740098675,265033969])) (P (C (F [56819,10184413] [43779445051,172438875913] (L [3211,32538] [835001171,324454993]))) (N (K 6 (F [56459,9630578] [] (L [3171,30380] [248197387,761158393]))) (K 6 (P (K 2 (E 5 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (N (L [6537245] [42503432499,140681622065]) (K 5 (P (L [6373472] [128782230295,109179991549]) (K 3 (P (L [6268775] [270966647695,38927905829]) (N (L [6217705] [129628971739,118494147433]) (K 3 (P (L [6118022] [102659903763,148690535121]) (N (L [6069370] [159027101183,115017435893]) (M (L [5997826] [229715864829,238881565151]) (K 5 (P (L [5859680] [263948774913,288587440651]) (P (L [5837272] [32327720379,28748788745]) (K 8 (P (L [5643056] [101940047325,140772114303]) (M (L [5581158] [118748171235,325661477313]) (K 4 (P (L [5480957] [223416636109,169590049231]) (M (L [5422546] [174590720211,286217245201]) (M (L [5365366] [111859095121,249881640059]) (P (L [5346573] [102308453515,144824582393]) (M (L [5290976] [140331369673,236220524707]) (K 4 (P (L [5200840] [130701994107,130297393481]) (M (L [5148218] [165758137401,189058834291]) (M (L [5096650] [80610328479,233001342421]) (P (L [5079689] [186393566001,89192413467]) (M (L [5029478] [9545781143,105003592573]) (M (L [4980250] [230733418197,250074652199]) (N (L [4947963] [85145407649,282887213291]) (P (L [4931976] [202622996315,267716146921]) (K 5 (P (L [4838182] [131948008319,144003549813]) (K 4 (P (L [4762704] [218614915465,116771122147]) (P (L [4747890] [19177934467,210957279137]) (N (L [4718537] [211030515183,33342719045]) (M (L [4675181] [33900606317,46050534063]) (M (L [4632615] [214627595379,72910601201]) (P (L [4618598] [110630337445,236365305623]) (K 5 (P (L [4536245] [87288236393,306458329475]) (N (L [4509443] [103187727765,154496599143]) (M (L [4469829] [298969199643,20099841833]) (K 3 (P (L [4418080] [319631875923,247389280913]) (K 4 (P (L [4355054] [157472542781,97917293471]) (K 3 (P (L [4305914] [205484788597,299195862023]) (K 4 (P (L [4246027] [173532576423,274577663533]) (K 3 (P (L [4199303] [159483915807,120042396757]) (M (L [4164929] [65873924637,70900900159]) (M (L [4131114] [242699454755,54844918913]) (N (L [4108874] [204879997071,292543155237]) (K 3 (P (L [4065104] [266240790407,313799611085]) (M (L [4032884] [120348402245,16407882999]) (N (L [4011686] [145486345105,292925254459]) (K 3 (P (L [3969952] [270209858057,30603219811]) (N (L [3949409] [40900289589,123047050055]) (K 6 (P (L [3879153] [314698639603,193123681393]) (K 4 (P (L [3830481] [277121237469,106628393343]) (K 5 (P (L [3773663] [45544650209,174135016875]) (P (L [3764356] [168356033691,217635693481]) (K 4 (P (L [3718506] [265835294981,309339161399]) (P (L [3709469] [86868010175,301835841077]) (N (L [3691527] [5425471115,59680182265]) (P (L [3682621] [165489089981,186099312671]) (K 4 (P (L [3638728] [77419844655,197906020357]) (K 6 (P (L [3579007] [10241493989,112656433879]) (N (L [3562302] [266110223153,312363371291]) (P (L [3554008] [88935057515,324573361817]) (N (L [3537535] [324101657751,296556881021]) (K 6 (P (L [3481064] [244388259469,73421770767]) (N (L [3465259] [137170997529,201456431123]) (P (L [3457410] [94291272083,56635586641]) (N (L [3441819] [60701399167,14003119989]) (K 9 (P (L [3365924] [323514540603,290098592393]) (N (L [3351145] [197235733479,208456255725]) (K 3 (P (L [3321973] [296527634015,320098755349]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [3036,27368] [982948411,967368201]))) (U 0))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_7 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 2 (E 4 (P (C (F [54789,10682899] [290591039335,205430248493] (L [3291,38566] [267908267,556046745]))) (N (F [54398,10456406] [] (L [3245,37211] [1101712291,164114241])) (P (K 4 (F [54205,10028157] [263131263561,178331297059] (L [3222,35435] [460897035,287979001]))) (K 4 (P (K 6 (F [53272,9244197] [] (L [3112,31550] [155032459,509884953]))) (K 6 (P (C (F [52043,8709163] [27802533643] (L [2970,28368] [183110971,818748585]))) (N (F [51707,8542214] [] (L [2932,27466] [818679299,637167617])) (P (C (F [51542,8380532] [30891913867,339811052537] (L [2913,26774] [919867139,554761761]))) (N (K 6 (F [51216,7924793] [] (L [2876,24999] [171799931,694327145]))) (K 6 (P (K 2 (F [50121,7454479] [117315756345,99783112179] (L [2754,22521] [1098438091,128098041]))) (M (K 4 (F [49673,7110757] [331412391171,8910186849] (L [2705,21100] [188803091,881361905]))) (K 4 (P (F [48952,6866261] [] (L [2627,19787] [259649835,465203993])) (P (C (F [48811,6749554] [] (L [2612,19339] [1111595003,272824073]))) (N (K 2 (F [48534,6561544] [] (L [2583,18587] [479249523,489856369]))) (M (K 3 (F [48127,6311240] [] (L [2540,17580] [831501155,778208033]))) (K 3 (P (K 2 (F [47599,6074357] [248834616189,97578390111] (L [2484,16551] [62371635,686087985]))) (M (K 2 (F [47215,5882029] [12351357965] (L [2444,15769] [881768267,135674169]))) (M (C (F [46840,5728451] [] (L [2406,15114] [1016586635,423204121]))) (N (K 2 (F [46594,5581190] [] (L [2380,14572] [985952627,86230033]))) (M (K 3 (F [46234,5384372] [] (L [2344,13841] [157034315,531905369]))) (K 3 (P (C (F [45765,5223244] [137446647551,84519440437] (L [2296,13156] [1114085723,300221993]))) (N (K 3 (F [45537,5069995] [] (L [2274,12643] [498007379,696192785]))) (K 3 (P (K 4 (F [45089,4852190] [] (L [2229,11863] [574836259,345838369]))) (K 4 (P (F [44548,4713886] [] (L [2176,11250] [962460955,1023293737])) (P (K 4 (F [44442,4582641] [432403562039,216036161821] (L [2165,10885] [442129003,81530649]))) (K 4 (P (F [43923,4455639] [] (L [2115,10337] [716778451,711730385])) (P (K 2 (F [43822,4374443] [153169957667,128364865345] (L [2105,10102] [500069235,718873201]))) (M (C (F [43521,4275697] [] (L [2077,9739] [897239331,305855873]))) (N (K 2 (F [43324,4180470] [] (L [2058,9436] [1173323979,951842809]))) (M (K 3 (F [43034,4052403] [] (L [2030,9025] [261011059,480177457]))) (K 3 (P (C (F [42655,3946917] [88125283803,421851901865] (L [1995,8636] [729096419,847228033]))) (N (F [42470,3895769] [] (L [1978,8450] [337461979,125665481])) (P (C (F [42378,3845717] [57563813469,78502895615] (L [1969,8306] [328306931,24959953]))) (N (K 5 (F [42196,3717259] [] (L [1952,7959] [1131683835,493801225]))) (K 5 (P (K 3 (F [41664,3564599] [] (L [1903,7441] [237093427,217083505]))) (K 3 (P (C (F [41321,3477480] [454736374997,334977062183] (L [1872,7140] [251324707,373627585]))) (N (K 3 (F [41152,3393854] [] (L [1857,6912] [658801963,73989017]))) (K 3 (P (C (F [40821,3312887] [] (L [1827,6639] [198779611,991103625]))) R)))))))))))))))))))))))))))))))))))))))))))))))))) (W [1453,3328,39420]))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_8 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (E 4 (P (F [53805,10229913] [] (L [3209,36405] [1023805989,265280643])) (P (K 4 (F [53615,9810941] [32933484683,15264975177] (L [3187,34667] [453135065,97114499]))) (K 4 (P (K 6 (F [52692,9043962] [] (L [3078,30866] [348296385,165731823]))) (K 6 (P (C (F [51476,8520517] [20089297377] (L [2937,27754] [331942453,1207681375]))) (N (F [51144,8357184] [] (L [2900,26871] [772258905,1163791131])) (P (C (F [50981,8199004] [15684740073,172532140803] (L [2881,26194] [686406125,219410551]))) (N (K 6 (F [50658,7753137] [] (L [2845,24457] [308278137,947373899]))) (K 6 (P (K 2 (F [49575,7293010] [180980266619,368175689097] (L [2724,22033] [576299121,230076311]))) (M (K 4 (F [49132,6956733] [345589233377,84635757379] (L [2676,20643] [757189513,998027819]))) (K 4 (P (F [48419,6717533] [] (L [2599,19358] [667579281,12315267])) (P (C (F [48280,6603354] [] (L [2584,18920] [624839729,764022999]))) (N (K 2 (F [48005,6419416] [] (L [2555,18185] [22914925,252064175]))) (M (K 3 (F [47603,6174534] [] (L [2512,17199] [981647197,1023376735]))) (K 3 (P (K 2 (F [47081,5942782] [6778286663,74561153293] (L [2457,16192] [1053873021,596017995]))) (M (K 2 (F [46701,5754620] [39883940487] (L [2418,15427] [513883453,765346767]))) (M (C (F [46330,5604369] [] (L [2379,14787] [713374357,516061103]))) (N (K 2 (F [46087,5460298] [] (L [2354,14256] [199782253,975761979]))) (M (K 3 (F [45730,5267743] [] (L [2318,13541] [1099836701,1101618475]))) (K 3 (P (C (F [45267,5110105] [73138114989,318225828887] (L [2271,12871] [1104456205,1152433019]))) (N (K 3 (F [45041,4960175] [] (L [2249,12369] [711323633,493503139]))) (K 3 (P (K 4 (F [44598,4747089] [] (L [2205,11606] [863728185,948110407]))) (K 4 (P (F [44063,4611780] [] (L [2152,11006] [995243385,1172934803])) (P (K 4 (F [43958,4483378] [255762656061,235300900231] (L [2142,10649] [1095088473,1049387967]))) (K 4 (P (F [43445,4359127] [] (L [2092,10113] [515261325,780503359])) (P (K 2 (F [43344,4279690] [20666826681,227335093491] (L [2083,9883] [1165165305,598390315]))) (M (C (F [43047,4183083] [] (L [2054,9528] [23977505,263752555]))) (N (K 2 (F [42852,4089918] [] (L [2036,9232] [1049090265,543407679]))) (M (K 3 (F [42565,3964625] [] (L [2008,8829] [453121833,96968947]))) (K 3 (P (C (F [42191,3861425] [448782505393,459775525467] (L [1973,8449] [888442029,1219962691]))) (N (F [42007,3811385] [] (L [1956,8267] [793274009,173114471])) (P (C (F [41917,3762416] [176335843239,238889092461] (L [1948,8126] [380854953,523876071]))) (N (K 5 (F [41737,3636740] [] (L [1931,7787] [931017037,466444975]))) (K 5 (P (K 3 (F [41211,3487387] [] (L [1882,7280] [556371485,10872315]))) (K 3 (P (C (F [40871,3402156] [151147139919,470099962405] (L [1852,6985] [310363737,970315499]))) (N (K 3 (E 5 R (L [1836,6762] [850071085,797882307]))) R))))))))))))))))))))))))))))))))))))))))))))))) (W [1432,3232,36931]))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_9 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨283,1,false⟩],285,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 4 (E 4 (P (K 6 (F [52130,8852217] [] (L [3045,30212] [897088567,1130479653]))) (K 6 (P (C (F [50928,8339870] [29540619295] (L [2906,27165] [748730847,746758245]))) (N (F [50599,8180000] [] (L [2869,26302] [872985535,865346301])) (P (C (F [50437,8025174] [331109592287,114754130245] (L [2850,25639] [726862207,506203205]))) (N (K 6 (F [50118,7588759] [] (L [2814,23939] [997071615,982079669]))) (K 6 (P (K 2 (F [49047,7138388] [249493766965,257990120711] (L [2695,21566] [1228908367,1035856917]))) (M (K 4 (F [48608,6809240] [224132127447,355972566637] (L [2647,20205] [72456871,797025581]))) (K 4 (P (F [47903,6575112] [] (L [2571,18948] [1049203703,307319125])) (P (C (F [47765,6463353] [] (L [2556,18519] [1087755911,731393413]))) (N (K 2 (F [47494,6283316] [] (L [2527,17799] [604603631,409572381]))) (M (K 3 (F [47095,6043625] [] (L [2485,16834] [1168849767,375212317]))) (K 3 (P (K 2 (F [46579,5816787] [170683863209,40152205635] (L [2431,15849] [1022863431,17576133]))) (M (K 2 (F [46203,5632614] [7594893881] (L [2392,15100] [1088828119,743187701]))) (M (C (F [45836,5485548] [] (L [2354,14473] [917136007,102787981]))) (N (K 2 (F [45596,5344532] [] (L [2329,13954] [688079351,79591789]))) (M (K 3 (F [45243,5156060] [] (L [2293,13254] [745875279,715346997]))) (K 3 (P (C (F [44785,5001763] [489307574131,414493537681] (L [2247,12598] [396178287,613320621]))) (N (K 3 (F [44561,4855012] [] (L [2225,12107] [1180544191,503850981]))) (K 3 (P (K 4 (F [44123,4646444] [] (L [2181,11360] [9256375,101820125]))) (K 4 (P (F [43593,4514004] [] (L [2129,10773] [61759807,679357877])) (P (K 4 (F [43489,4388324] [384759607579,18386866857] (L [2119,10423] [961356351,589211765]))) (K 4 (P (F [42982,4266707] [] (L [2070,9899] [338502887,1227104733])) (P (K 2 (F [42882,4188954] [247643558599,15455823549] (L [2060,9674] [136635839,254780717]))) (M (C (F [42588,4094395] [] (L [2032,9326] [542745351,977344813]))) (N (K 2 (F [42396,4003206] [] (L [2014,9036] [701143423,223296581]))) (M (K 3 (F [42111,3880570] [] (L [1987,8642] [517315719,697618861]))) (K 3 (P (C (F [41741,3779557] [313709938831,20718596165] (L [1952,8270] [790245191,1203416029]))) (N (F [41560,3730578] [] (L [1935,8092] [717129151,399139589])) (P (C (F [41470,3682647] [145516638089,442340879843] (L [1927,7953] [1220121767,939204317]))) (N (K 5 (F [41292,3559636] [] (L [1910,7622] [504287127,554304349]))) (K 5 (P (K 3 (F [40771,3413450] [] (L [1862,7126] [137336103,262483621]))) R))))))))))))))))))))))))))))))))))))))))) (W [1411,3098,31279]))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_10 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],333,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (M (K 4 (E 4 (P (F [43897,5521533] [] (L [2356,15912] [1014448441,760083663])) (P (C (F [43771,5427682] [] (L [2343,15552] [1260579773,496428547]))) (N (K 2 (F [43523,5276494] [] (L [2316,14947] [1045753785,1104442447]))) (M (K 3 (F [43157,5075210] [] (L [2277,14137] [634772393,1040296787]))) (K 3 (P (K 2 (F [42684,4884720] [434159380323,402294325057] (L [2228,13309] [1122278289,460662107]))) (M (K 2 (F [42340,4730059] [41274518827] (L [2192,12681] [784877229,1205900099]))) (M (C (F [42003,4606558] [] (L [2157,12154] [70270289,772973179]))) (N (K 2 (F [41783,4488138] [] (L [2135,11718] [185627501,556352627]))) (M (K 3 (F [41460,4329866] [] (L [2102,11130] [568608669,312495823]))) (K 3 (P (C (F [41040,4200294] [256126704233,452398331235] (L [2059,10580] [832252389,241476975]))) (N (K 3 (F [40835,4077058] [] (L [2039,10167] [493698229,974030867]))) (K 3 (P (K 4 (F [40433,3901910] [] (L [1999,9540] [649538637,1202725471]))) (K 4 (P (F [39948,3790691] [] (L [1951,9046] [83581461,919396071])) (P (K 4 (F [39853,3685150] [279352485361,565269134779] (L [1942,8753] [1415141593,711058683]))) (K 4 (P (F [39388,3583021] [] (L [1897,8313] [675831869,6401139])) (P (K 2 (F [39297,3517727] [199233801349,257385865871] (L [1888,8124] [154780281,217033207]))) (M (C (F [39027,3438320] [] (L [1862,7832] [359110741,979118383]))) (N (K 2 (F [38851,3361743] [] (L [1845,7588] [105670141,1162371551]))) R))))))))))))))))))))))) (W [1256,2391,16384]))) (K 4 (P (G [8659,43136,5271265] [] (G [1232,2315,15190] [328442039127,428414844441] S)) (P (C (G [8643,42768,5095067] [] (W [1227,2289,14599]))) (N (K 2 (G [8610,42168,4845173] [] (G [1218,2244,13725] [435759253061,399534738599] S))) (M (K 3 (G [8562,41356,4585378] [] (G [1204,2182,12772] [563106026423,513871836273] S))) (K 3 (P (K 2 (E 4 (P (K 2 (F [40572,4343405] [49812140141] (L [2100,11644] [278619755,1447413881]))) (M (C (F [40250,4230000] [] (L [2067,11160] [1080433099,562940121]))) (N (K 2 (F [40039,4121260] [] (L [2045,10760] [221997427,824568273]))) (M (K 3 (F [39729,3975926] [] (L [2014,10220] [1158905547,1426137049]))) (K 3 (P (C (F [39327,3856946] [392889959775,459430181013] (L [1973,9715] [1511127451,448367721]))) (N (K 3 (F [39130,3743783] [] (L [1954,9336] [553986035,1241636113]))) (K 3 (P (K 4 (F [38746,3582953] [] (L [1915,8760] [1245531107,761614785]))) (K 4 (P (F [38280,3480826] [] (L [1870,8307] [278804859,1449450025])) (P (K 4 (F [38189,3383912] [650015088727,324723526717] (L [1861,8037] [621943627,371766201]))) (K 4 (P (E 5 R (L [1818,7633] [1514939379,490298929])) R)))))))))))))) (W [1187,2117,11834]))) (M (K 2 (E 4 (P (C (F [39925,4161957] [] (L [2050,10981] [40256919]))) (N (K 2 (F [39716,4054966] [] (L [2029,10587] [111125615]))) (M (K 3 (F [39408,3911970] [] (L [1998,10056] [19877303]))) (K 3 (P (C (F [39009,3794904] [49926507535] (L [1957,9558] [134793259]))) (N (K 3 (F [38814,3683562] [] (L [1938,9185] [115201295]))) (K 3 (P (K 4 (F [38433,3525318] [] (L [1900,8619] [101431307]))) (K 4 (P (F [37971,3424834] [] (L [1855,8173] [81228367])) (P (K 4 (F [37881,3329479] [42164281295] (L [1846,7908] [75661127]))) R))))))))))) (W [1174,2067,11158]))) (M (C (G [8408,39400,3990772] [] (W [1161,2023,10529]))) (N (K 2 (G [8379,38890,3809830] [] (G [1153,1987,9947] [369849933043,189930125789] S))) (M (K 3 (G [8336,38199,3638815] [] (G [1141,1936,9354] [225485505643,479977321379] S))) (K 3 (P (C (E 4 (P (K 3 (F [37623,3460878] [] (L [1878,8630] [225831545,734890031]))) (K 3 (P (K 4 (F [37253,3312200] [] (L [1842,8098] [39345877,432804647]))) R))) (W [1126,1888,8717]))) (N (K 3 (G [8252,37067,3279161] [] (G [1119,1851,8177] [629551418485,548509740749] S))) R))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_11 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],309,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],333,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_10,(by simp)⟩) (N (G [8981,48113,7302650] [] (G [1325,2728,23481] [258811847055,288101408241] S)) (P (C (E 4 (P (K 6 (F [47656,6861402] [] (L [2676,21644] [791080061,421478359]))) (K 6 (P (K 2 (F [46637,6454197] [299621149279,88556813221] (L [2563,19499] [529955029,309237111]))) (M (K 4 (F [46220,6156597] [156460129701,321673435983] (L [2517,18268] [169422261,483577819]))) (K 4 (P (F [45549,5944909] [] (L [2445,17132] [419148685,470434379])) (P (C (F [45418,5843863] [] (L [2431,16744] [522474149,226947431]))) (N (K 2 (F [45160,5681081] [] (L [2403,16093] [685444645,639555835]))) (M (K 3 (F [44781,5464364] [] (L [2363,15221] [1373408353,1306821363]))) (K 3 (P (K 2 (F [44291,5259267] [430378463275,163381019801] (L [2311,14330] [277717997,294763863]))) (M (K 2 (F [43933,5092747] [18816895491] (L [2274,13653] [508446829,72646911]))) (M (C (F [43584,4959777] [] (L [2238,13086] [95934945,1055284395]))) (N (K 2 (F [43356,4832276] [] (L [2215,12616] [1319141609,709887179]))) (M (K 3 (F [43020,4661868] [] (L [2181,11984] [768354101,171492799]))) (K 3 (P (C (F [42584,4522361] [365262940409,173025537627] (L [2137,11391] [892247869,154257195]))) (N (K 3 (F [42371,4389676] [] (L [2115,10946] [737380009,1210844839]))) (K 3 (P (K 4 (F [41955,4201098] [] (L [2074,10271] [1140034837,119779739]))) (K 4 (P (F [41451,4081351] [] (L [2025,9740] [832470325,876771263])) (P (K 4 (F [41353,3967718] [167385286769,94073266627] (L [2015,9424] [951583417,806948223]))) (K 4 (P (F [40870,3857758] [] (L [1968,8950] [251407405,5347351])) (P (K 2 (F [40776,3787457] [246054037725,310798012703] (L [1959,8747] [338774157,966381623]))) (M (C (F [40496,3701961] [] (L [1932,8432] [757071989,47389567]))) (N (K 2 (F [40313,3619512] [] (L [1915,8170] [401154385,272497079]))) (M (K 3 (F [40043,3508630] [] (L [1889,7814] [581022877,870983439]))) (K 3 (P (C (F [39690,3417299] [432459746541,332562243239] (L [1856,7477] [1221106889,1011572311]))) (N (F [39518,3373014] [] (L [1840,7316] [909995521,349481367])) R)))))))))))))))))))))))))))))))) (W [1320,2693,21921]))) (N (K 6 (G [8924,46342,6372756] [] (G [1308,2602,20103] [329409995309,79040666591] S))) (K 6 (P (K 2 (E 4 (P (K 4 (F [44946,5821798] [321478312119,83843502893] (L [2448,17275] [1018890207,993538045]))) (K 4 (P (F [44293,5621621] [] (L [2377,16200] [517400103,1313863605])) (P (C (F [44166,5526069] [] (L [2364,15834] [1121222423,660013245]))) (N (K 2 (F [43915,5372140] [] (L [2337,15218] [1334923495,92366685]))) (M (K 3 (F [43547,5167208] [] (L [2298,14393] [513097471,1266534653]))) (K 3 (P (K 2 (F [43070,4973265] [189558039449,474204623635] (L [2248,13551] [830608159,381614693]))) (M (K 2 (F [42722,4815800] [46958985897] (L [2212,12910] [94664127,1041305397]))) (M (C (F [42382,4690061] [] (L [2177,12374] [1413475839,956442469]))) (N (K 2 (F [42160,4569494] [] (L [2154,11930] [152822255,221865629]))) (M (K 3 (F [41834,4408353] [] (L [2121,11332] [424568791,292719173]))) (K 3 (P (C (F [41410,4276432] [546791494659,207173320769] (L [2078,10771] [1083267407,242508069]))) (N (K 3 (F [41203,4150962] [] (L [2057,10351] [684666407,235434597]))) (K 3 (P (K 4 (F [40798,3972639] [] (L [2017,9713] [1058971343,1434430541]))) (K 4 (P (F [40308,3859405] [] (L [1969,9210] [292291159,296844397])) (P (K 4 (F [40213,3751950] [13198404715,145182451865] (L [1959,8911] [478462039,885544901]))) (K 4 (P (F [39743,3647970] [] (L [1914,8463] [567887407,410044773])) (P (K 2 (F [39651,3581492] [199998475335,300131941533] (L [1905,8271] [808992911,143846965]))) (M (C (F [39380,3500646] [] (L [1879,7974] [1275662015,899669581]))) (N (K 2 (F [39201,3422681] [] (L [1862,7726] [1056718647,1409650885]))) R))))))))))))))))))))))))) (W [1271,2470,17588]))) (U 0)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_12 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],213,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨223,1,true⟩],243,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨271,1,false⟩],273,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨277,1,false⟩],279,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨283,1,false⟩],285,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],309,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_6,(List.forall_mem_cons.mpr ⟨node_7,(List.forall_mem_cons.mpr ⟨node_8,(List.forall_mem_cons.mpr ⟨node_9,(List.forall_mem_cons.mpr ⟨node_11,(by simp)⟩)⟩)⟩)⟩)⟩) (K 5 (P (C (E 4 (P (F [66720,19439196] [] (L [4428,85635] [983199883,970134393])) (P (C (F [66428,18938616] [] (L [4389,82701] [679428187,582165033]))) (N (K 2 (F [65855,18146205] [] (L [4314,77880] [315008243,511571377]))) (M (F [65023,17543841] [] (F [4206,73405] [51942563861379,6645468015649] (L [272,307] [24734509,272079599]))) (P (K 4 (F [64753,16705092] [] (L [4171,69315] [494441795,516327585]))) (U 0)))))) (G [1654,4467,87171] [] (W [272,299,390])))) (N (G [9975,65840,18604895] [] (G [1635,4369,81959] [24409202733,41023107737] (W [268,290,361]))) (P (C (G [9946,64987,17670758] [] (G [1625,4294,77164] [] (W [265,283,336])))) (N (K 2 (G [9889,63612,16790887] [] (G [1607,4167,72063] [115934089799,77099894219] (W [261,273,309])))) (M (G [9805,62548,15586759] [] (G [1580,4045,65216] [72975577407,46406260683] (L [254,261,272] [4317535,3541705]))) (P (K 4 (G [9778,61034,14495080] [] (W [1571,3931,60145]))) (K 4 (P (K 2 (G [9646,59104,13282563] [] (G [1529,3730,52918] [80736870793,54092382161] S))) (M (K 2 (G [9571,57740,12393767] [] (G [1505,3601,48224] [159509935245,6046752339] S))) (M (K 2 (G [9497,56437,11753499] [] (G [1482,3480,44690] [183102310103,183128042569] S))) (M (G [9426,55598,11159459] [] (G [1460,3389,41484] [221602906181,203079259785] S)) (P (U 1) (M (U 2) (N (G [9290,53232,9671283] [] (G [1418,3175,34417] [16784225645,184626482095] S)) (P (U 3) (K 4 (P (K 6 (G [9162,50051,8055233] [] (G [1379,2924,27492] [85951791035,188252401637] S))) (K 6 (P (C (E 4 (P (F [48581,7540521] [] (L [2754,24246] [108336421])) (P (C (F [48426,7397799] [6813884829] (L [2737,23635] [111413157]))) (N (K 6 (F [48119,6995501] [] (F [2702,22067] [5132233343421] S))) (K 6 (P (K 2 (F [47091,6580338] [21330654895] (J [2588,19880]))) (M (K 4 (F [46670,6276922] [11562282565] (L [2542,18625] [41978077]))) (K 4 (P (F [45992,6061096] [] (L [2469,17467] [81777301])) (P (C (F [45860,5958075] [] (L [2454,17071] [33989117]))) (N (K 2 (F [45600,5792112] [] (L [2427,16408] [9680885]))) (M (K 3 (F [45217,5571159] [] (L [2386,15518] [23418397]))) (K 3 (P (K 2 (F [44721,5362054] [17815166507] (L [2334,14610] [117619093]))) (M (K 2 (F [44360,5192279] [] (L [2296,13920] [38104061]))) (M (C (F [44008,5056711] [] (L [2260,13342] [99333669]))) (N (K 2 (F [43777,4926718] [] (L [2236,12863] [63061861]))) (M (K 3 (F [43438,4752980] [] (L [2202,12218] [57221357]))) (K 3 (P (C (F [42998,4610746] [32580615609] (L [2158,11613] [15110685]))) (N (K 3 (F [42783,4475467] [] (L [2136,11160] [46252901]))) (K 3 (P (K 4 (F [42363,4283204] [] (L [2094,10472] [42092341]))) (K 4 (P (F [41854,4161117] [] (L [2044,9931] [84346165])) (P (K 4 (F [41755,4045263] [27606659025] (L [2035,9608] [103866869]))) (K 4 (P (F [41268,3933154] [] (L [1987,9125] [18451101])) (P (K 2 (F [41172,3861479] [4182014661] (L [1978,8917] [81563581]))) (M (C (F [40890,3774312] [] (L [1951,8597] [106096517]))) (N (K 2 (F [40705,3690252] [] (L [1933,8330] [119025853]))) (M (K 3 (F [40432,3577203] [] (L [1908,7967] [20607189]))) (K 3 (P (C (F [40076,3484087] [8660338621] (L [1874,7623] [36184661]))) (N (F [39902,3438936] [] (L [1858,7459] [69354797])) (P (C (F [39816,3394753] [52770097227] (L [1850,7332] [119555997]))) R))))))))))))))))))))))))))))))))))) (W [1337,2772,24561]))) (U 4))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_13 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],183,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨193,1,true⟩],391,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨211,1,true⟩],283,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],213,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_3,(List.forall_mem_cons.mpr ⟨node_4,(List.forall_mem_cons.mpr ⟨node_12,(by simp)⟩)⟩)⟩) (K 4 (P (G [10566,78185,31030416] [] (G [1834,5657,162462] [152327137567,63776889097] (W [318,409,850]))) (P (C (E 4 (Q (Q (K 5 (Q (K 5 (Q (N (F [71718,22460832] [] (L [4760,98946] [573909229,344431275])) (P (C (F [71404,21882442] [] (L [4718,95556] [461348593,811570063]))) (N (K 2 (F [70788,20966859] [] (L [4637,89986] [206978729,571460235]))) (M (F [69894,20270863] [] (L [4521,84815] [541414345,839640443])) (P (K 4 (F [69604,19301738] [] (L [4483,80090] [88427141,120045659]))) (K 4 (P (K 2 (F [68203,18100074] [] (L [4304,72111] [36656441,403220851]))) (M (K 2 (F [67402,17274215] [] (L [4204,67214] [77165661,848822271]))) (M (K 2 (F [66629,16503618] [] (L [4108,62751] [567434453,273208739]))) (M (F [65882,16016426] [] (L [4016,59540] [367692393,634004755])) (P (K 2 (F [65638,15553858] [189740372915,231771409073] (L [3987,57394] [360346349,553198271]))) (M (C (F [64923,15000340] [77919173513,145998396715] (L [3900,54152] [256671301,265425635]))) (N (F [64460,14682311] [] (L [3845,52250] [835045865,658975595])) (P (K 4 (F [64231,14080988] [225936382071,63765989501] (L [3818,49756] [527200077,683283495]))) (K 4 (P (K 6 (F [63126,12980194] [] (L [3687,44301] [814012209,427605379]))) (K 6 (P (C (F [61670,12228929] [4788934229] (L [3519,39833] [502102345,407208443]))) (N (F [61272,11994508] [] (L [3474,38567] [201246561,508406387])) (P (C (F [61076,11767483] [180668373349,113221050223] (L [3452,37595] [233974789,15764003]))) (N (K 6 (F [60689,11127559] [] (L [3408,35102] [252527253,219841107]))) (K 6 (P (K 2 (F [59392,10467170] [177067100439,249253543965] (L [3264,31622] [189763181,382089207]))) (M (K 4 (F [58861,9984534] [172320590277,166346428071] (L [3206,29627] [546758845,45777051]))) (K 4 (P (F [58006,9641226] [] (L [3113,27784] [96096705,204410863])) (P (C (F [57840,9477353] [] (L [3096,27155] [95649501,199491619]))) (N (K 2 (F [57511,9213360] [] (L [3061,26100] [20955401,230509411]))) (M (K 3 (F [57029,8861896] [] (L [3009,24684] [426253533,425524403]))) (K 3 (P (K 2 (F [56404,8529278] [58736583571,18549890769] (L [2944,23240] [355202797,496619199]))) (M (K 2 (F [55948,8259222] [18310935355] (L [2896,22142] [259863841,300543575]))) (M (C (F [55503,8043576] [] (L [2851,21223] [834936777,657775627]))) (N (K 2 (F [55213,7836801] [] (L [2821,20461] [764094029,731158291]))) (M (K 3 (F [54785,7560440] [] (L [2777,19435] [68058961,748648571]))) (U 0)))))))))))))))))))))))))))))))))))))))))) (G [1822,5541,154315] [] (W [315,398,799])))) (N (G [10458,75816,27242235] [] (G [1797,5401,138285] [161245478903,59296589673] (W [308,384,701]))) (P (K 5 (G [10423,73257,24066011] [] (G [1785,5193,120934] [] (W [305,368,607])))) (K 5 (P (K 5 (E 4 (P (C (F [69203,21097516] [45467471345,82711457627] (L [4634,94607] [157928503,805448517]))) (N (F [68591,20544742] [] (L [4552,90505] [696672199,209274061])) (P (C (F [68290,20015693] [] (L [4512,87404] [391955063,584445629]))) (N (K 2 (F [67702,19178217] [] (L [4435,82309] [21140815,232548965]))) (M (F [66847,18541595] [] (L [4323,77579] [852794143,63085413])) (P (K 4 (F [66569,17655144] [] (L [4288,73257] [720529487,471704229]))) (K 4 (P (K 2 (F [65229,16555991] [] (L [4117,65960] [577149207,758051181]))) (M (K 2 (F [64463,15800585] [] (L [4021,61480] [806546359,486124805]))) (M (K 2 (F [63724,15095726] [] (L [3929,57398] [819145543,624715829]))) (M (F [63009,14650096] [] (L [3841,54461] [580410543,793925877])) (P (K 2 (F [62776,14226988] [20635545505,226991000555] (L [3813,52498] [24572215,270294365]))) (M (C (F [62092,13720690] [40465387539,186088588481] (L [3730,49533] [186449703,187416701]))) (N (F [61649,13429792] [] (L [3677,47792] [190194751,228612229])) (U 1))))))))))))))) (G [1716,4764,99988] [] (G [288,327,473] [15843408895543,8341329681565] S)))) (U 2)))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem box_0 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,false⟩, ⟨163,1,false⟩],165,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨173,1,false⟩],175,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩, ⟨181,1,true⟩],399,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨163,1,true⟩],183,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_1,(List.forall_mem_cons.mpr ⟨node_2,(List.forall_mem_cons.mpr ⟨node_13,(by simp)⟩)⟩)⟩) (C (E 2 (E 3 (P (K 2 (G [11050,88316,43574147] [] (G [2006,6834,260923] [72988142099,62986608733] (W [364,528,1562])))) (M (U 0) (M (G [10797,83398,36414934] [] (G [1915,6233,203435] [91290384625,12888551329] (W [339,465,1136]))) (P (K 4 (E 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (P (K 2 (F [70428,19300079] [] (L [4445,76892] [426245605,689144275]))) (M (K 2 (F [69601,18419467] [] (L [4341,71671] [562539317,588552155]))) (M (K 2 (F [68802,17597780] [] (F [4242,66911] [10951589799893,9386980772607] S))) (M (F [68030,17078289] [] (L [4147,63488] [176927549,346380087])) (P (K 2 (F [67779,16585053] [75428077703,176981090317] (L [4117,61199] [322607933,349041359]))) (M (C (F [67041,15994837] [152358847197,119319586871] (L [4028,57743] [298796205,87112351]))) (N (F [66562,15655724] [] (L [3970,55714] [775163657,527685467])) (P (K 4 (F [66326,15014534] [191566330651,62655904505] (L [3942,53054] [213359889,747135827]))) (K 4 (P (K 6 (F [65185,13840759] [] (L [3808,47238] [486745877,554735791]))) (K 6 (P (C (F [63681,13039687] [18257208465] (L [3634,42474] [724308125,768186091]))) (N (F [63270,12789724] [] (F [3587,41124] [58385611801301,21299247808647] S)) (P (C (F [63068,12547648] [120227177881,66637939371] (L [3564,40088] [642230789,665246871]))) (N (K 6 (F [62669,11865298] [] (L [3519,37429] [137512981,712731315]))) (K 6 (P (K 2 (F [61329,11161126] [114573638299,198027581161] (L [3370,33719] [82728965,110107139]))) (M (K 4 (F [60781,10646492] [134204943777,124403987107] (L [3310,31591] [766146061,428491911]))) (K 4 (P (F [59898,10280424] [] (L [3215,29626] [380501465,185958735])) (P (C (F [59726,10105686] [] (L [3197,28956] [36331241,399643651]))) (N (K 2 (F [59387,9824190] [] (L [3160,27830] [38516801,423684811]))) (M (K 3 (F [58889,9449425] [] (L [3108,26321] [344708333,592145759]))) (K 3 (P (K 2 (F [58243,9094755] [50013187815,255777642797] (L [3040,24781] [121018549,531292563]))) (M (K 2 (F [57773,8806795] [19212842359] (L [2991,23610] [264951173,514728475]))) (M (C (F [57314,8576852] [] (L [2944,22630] [275412265,629800487]))) (N (K 2 (F [57014,8356367] [] (F [2913,21818] [26497431567289,56180986220683] S))) (M (K 3 (F [56572,8061684] [] (L [2868,20724] [228464293,113372795]))) (K 3 (P (C (F [55999,7820437] [109513500613,249554204399] (L [2810,19698] [312120673,233681499]))) (U 1)))))))))))))))))))))))))))))))))))))))))))))))))) (G [1901,6001,186593] [] (G [336,446,1030] [827751600993,9105267610923] S)))) (U 2))))) (E 3 (Z 3 2 [1084,2022,6917,267326] []) (D [303,370,541,1640] [] S))) (E 2 (B [2127,4968,26628,3961286]) (E 2 (B [1168,2234,8028,360116]) (E 2 (B [641,1004,2420,32737]) (E 2 (D [352,451,729,2976] [55927500857,35626791589] S) (E 2 (B [193,203,220,270]) S))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_14 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨193,1,true⟩],265,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (M (F [62520,14423632] [] (L [3811,53619] [303838189,503509841])) (P (K 2 (F [62289,14007065] [202998289077,173970020551] (L [3783,51686] [595438643,872404597]))) (M (C (F [61610,13508593] [4434800351,48782803861] (L [3701,48767] [436180217,66798657]))) (N (F [61170,13222192] [] (L [3649,47054] [50669487,557364357])) (P (K 4 (F [60954,12680669] [58292988801,103760405083] (L [3623,44808] [135766845,547198549]))) (K 4 (P (K 6 (F [59905,11689346] [] (L [3499,39895] [409165219,715870425]))) (K 6 (P (C (F [58523,11012792] [19407434819] (L [3340,35872] [333021011,824520883]))) (N (F [58145,10801684] [] (L [3297,34732] [71448717,785935887])) (P (C (F [57959,10597236] [215555261547,291279509309] (L [3276,33856] [383339777,431790563]))) (N (K 6 (F [57592,10020951] [] (L [3234,31611] [310025207,571567039]))) (K 6 (P (K 2 (F [56361,9426236] [242940530361,159141036595] (L [3097,28478] [233683081,678040399]))) (M (K 4 (F [55857,8991597] [223261997099,217085827053] (L [3042,26681] [552993365,405506539]))) (K 4 (P (F [55046,8682430] [] (L [2955,25021] [105785425,217402929])) (P (C (F [54889,8534853] [] (L [2938,24455] [609666961,82679349]))) (N (K 2 (F [54577,8297114] [] (L [2904,23504] [692686677,49659479]))) (M (K 3 (F [54119,7980603] [] (L [2856,22230] [14296501,157261511]))) (K 3 (P (K 2 (F [53526,7681063] [184921570293,293061660583] (L [2794,20929] [305344253,520076545]))) (M (K 2 (F [53093,7437863] [3487145377] (L [2749,19940] [253840813,899775451]))) (M (C (F [52671,7243663] [] (L [2705,19112] [260603519,27928471]))) (N (K 2 (F [52396,7057450] [] (L [2677,18426] [723839839,392344261]))) (M (K 3 (F [51990,6808573] [] (L [2636,17502] [563794025,524313799]))) (K 3 (P (C (F [51463,6604825] [325782488139,194187345357] (L [2582,16636] [146089393,660746577]))) (N (K 3 (F [51206,6411040] [] (L [2557,15987] [873846773,149947043]))) (K 3 (P (K 4 (F [50703,6135626] [] (L [2507,15001] [574403435,641017309]))) (K 4 (P (F [50094,5960739] [] (L [2447,14226] [803990713,327767129])) (P (K 4 (F [49975,5794778] [332752214187,66467194749] (L [2435,13764] [547645239,346677153]))) (K 4 (P (F [49392,5634184] [] (L [2379,13072] [233828823,679643561])) (P (K 2 (F [49278,5531511] [243565790215,215223205781] (L [2368,12774] [250009089,857626487]))) (M (C (F [48940,5406646] [] (L [2335,12315] [603341797,13102545]))) (N (K 2 (F [48718,5286231] [] (L [2314,11932] [291858205,371730017]))) (M (K 3 (F [48392,5124289] [] (L [2283,11412] [945538511,938556161]))) (K 3 (P (C (F [47966,4990902] [26813983067,294953813737] (L [2243,10921] [797856677,260292733]))) (N (F [47758,4926225] [] (L [2224,10685] [673013895,779495623])) (P (C (F [47654,4862933] [400914658453,19522741543] (L [2214,10503] [845469311,784031707]))) (N (K 5 (F [47450,4700497] [] (L [2195,10065] [691079391,31979333]))) (K 5 (P (K 3 (F [46852,4507458] [] (L [2140,9410] [710813695,249056677]))) (K 3 (P (C (F [46465,4397296] [222702233581,140906909151] (L [2105,9029] [16235097,178586067]))) (N (K 3 (F [46276,4291550] [] (L [2088,8740] [561680463,501064617]))) (K 3 (P (C (F [45903,4189167] [] (L [2054,8395] [561257643,496413597]))) (N (K 2 (F [45720,4106865] [] (L [2038,8164] [753114965,714370647]))) (M (K 5 (F [45450,3964977] [] (L [2014,7789] [33510549,368616039]))) (K 5 (P (F [44924,3858840] [] (L [1968,7406] [193807135,239404993])) (P (K 8 (F [44838,3716184] [115354468169,277243040051] (L [1960,7105] [859227609,935372985]))) (K 8 (P (K 2 (F [44085,3553134] [341621613967,167815539313] (L [1895,6567] [447812857,194757697]))) (M (K 4 (F [43843,3451069] [361068437745,341988657539] (L [1874,6309] [44256227,486818497]))) (K 4 (P (K 2 (F [43448,3352992] [] (L [1840,6019] [639006141,405410329]))) (M (K 2 (F [43215,3282279] [] (L [1821,5829] [76862349,845485839]))) (M (F [42987,3236293] [] (L [1802,5687] [558584357,467007451])) (P (K 2 (F [42912,3191422] [3646754427] (L [1795,5589] [586912939,778621853]))) (M (K 4 (F [42688,3104433] [474437261639,296486325337] (L [1777,5380] [53123445,584357895]))) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_15 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨211,1,true⟩, ⟨307,1,false⟩],309,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (E 5 (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (N (L [7071783] [2750788179]) (M (L [6977283] [13482700145]) (K 3 (P (L [6855142] [14260347177]) (N (L [6795662] [11498822421]) (P (L [6766307] [11073951999]) (N (L [6708351] [10607114379]) (K 5 (P (L [6540292] [2967159535]) (K 3 (P (L [6432854] [28601477159]) (N (L [6380448] [8024788483]) (K 3 (P (L [6278156] [27681578763]) (N (L [6228231] [8236265207]) (M (L [6154813] [11836501909]) (K 5 (P (L [6013052] [15898474393]) (P (L [5990057] [23089740339]) (K 8 (P (L [5790758] [14722039429]) (M (L [5727239] [4239139147]) (K 4 (P (L [5624416] [14403104341]) (M (L [5564476] [23454879291]) (M (L [5505800] [7637103081]) (P (L [5486515] [5632835043]) (M (L [5429463] [6828719489]) (K 4 (P (L [5336968] [28464049651]) (M (L [5282968] [16018763377]) (M (L [5230050] [6094561287]) (P (L [5212646] [13974903049]) (M (L [5161120] [4440192303]) (M (L [5110604] [22533617949]) (N (L [5077472] [25062273465]) (P (L [5061066] [26665148451]) (K 5 (P (L [4964818] [13035181255]) (K 4 (P (L [4887363] [13961032305]) (P (L [4872162] [17970112155]) (N (L [4842040] [12041585735]) (M (L [4797550] [14103518757]) (M (L [4753869] [4177697291]) (P (L [4739486] [27423735133]) (K 5 (P (L [4654978] [27666104177]) (N (L [4627474] [8300500685]) (M (L [4586823] [18443757363]) (K 3 (P (L [4533719] [26861624203]) (K 4 (P (L [4469044] [4464322581]) (K 3 (P (L [4418618] [26506354685]) (K 4 (P (L [4357163] [14741775567]) (K 3 (P (L [4309216] [25531474999]) (M (L [4273943] [20938077973]) (M (L [4239242] [6742185803]) (N (L [4216420] [20539370759]) (K 3 (P (L [4171505] [10027070479]) (M (L [4138441] [12395396445]) (N (L [4116688] [3846018233]) (K 3 (P (L [4073862] [27676143441]) (N (L [4052781] [13299941533]) (K 6 (P (L [3980686] [25829109051]) (K 4 (P (L [3930740] [27539361173]) (K 5 (P (L [3872435] [28311886697]) (P (L [3862885] [23815237427]) (K 4 (P (L [3815834] [22960915053]) (P (L [3806561] [20266639431]) (N (L [3788150] [10996113875]) (P (L [3779011] [23961715957]) (K 4 (P (L [3733969] [22847905943]) (K 6 (P (L [3672684] [4721019725]) (N (L [3655542] [18651779241]) (P (L [3647031] [13080675539]) (N (L [3630127] [17582727455]) (K 6 (P (L [3572178] [19216831941]) (N (L [3555959] [16171851537]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [3194,32812] [612241445,530464447]))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_16 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨211,1,true⟩, ⟨373,1,false⟩],375,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 2 (E 5 (P (L [6803353] [5107286045]) (N (L [6732300] [23137355433]) (M (L [6628460] [28293545779]) (K 3 (P (L [6494889] [21258745875]) (N (L [6430102] [3336635831]) (K 3 (P (L [6304330] [5248420343]) (K 4 (P (L [6153868] [20729884741]) (P (L [6124634] [19044743691]) (K 4 (P (L [5982531] [24720692481]) (P (L [5954898] [20465605383]) (M (L [5873510] [6251194449]) (N (L [5820476] [28971462125]) (M (L [5742697] [26000387351]) (K 3 (P (L [5642168] [34469137343]) (N (L [5593212] [34170055891]) (P (L [5569051] [4712226793]) (N (L [5521351] [26805019181]) (K 5 (P (L [5383029] [4848411993]) (K 3 (P (L [5294601] [24910094505]) (N (L [5251468] [26354030501]) (K 3 (P (L [5167276] [6133643541]) (N (L [5126184] [12445293937]) (M (L [5065758] [8361550123]) (K 5 (P (L [4949080] [22677163647]) (P (L [4930154] [18355460637]) (K 8 (P (L [4766120] [10531366899]) (M (L [4713840] [9837396213]) (K 4 (P (L [4629211] [571697499]) (M (L [4579877] [17863140349]) (M (L [4531583] [17612989335]) (P (L [4515711] [11455760997]) (M (L [4468753] [17125065151]) (K 4 (P (L [4392625] [20367002725]) (M (L [4348180] [8244277471]) (M (L [4304626] [22952323753]) (P (L [4290301] [30480637207]) (M (L [4247892] [2667623801]) (M (L [4206314] [16578171731]) (N (L [4179045] [33279998879]) (P (L [4165542] [27663202061]) (K 5 (P (L [4086324] [24351296089]) (K 4 (P (L [4022575] [12782562431]) (P (L [4010063] [16570168677]) (N (L [3985272] [16359048361]) (M (L [3948653] [2964259435]) (M (L [3912702] [21236026589]) (P (L [3900863] [17980508971]) (K 5 (P (L [3831309] [6741880671]) (N (L [3808672] [31992298411]) (M (L [3775213] [27078548149]) (K 3 (P (L [3731506] [16436700661]) (K 4 (P (L [3678275] [4616938019]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [2629,18239] [1024191897,925791787]))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_17 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨211,1,true⟩],223,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨211,1,true⟩, ⟨307,1,false⟩],309,2⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨211,1,true⟩, ⟨373,1,false⟩],375,2⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_15,(List.forall_mem_cons.mpr ⟨node_16,(by simp)⟩)⟩) (P (C (F [65672,18999420] [5114639239,56261031629] (L [4397,85199] [852943277,76088875]))) (N (F [65091,18501619] [] (L [4320,81504] [577668961,150167123])) (P (C (F [64806,18025182] [] (L [4282,78712] [81771089,899481979]))) (N (K 2 (F [64247,17270991] [] (L [4209,74124] [789147661,408369007]))) (M (F [63436,16697680] [] (L [4103,69864] [115838265,240189007])) (P (K 4 (F [63172,15899384] [] (L [4069,65972] [312002833,329935439]))) (K 4 (P (K 2 (F [61901,14909539] [] (L [3907,59400] [869180729,254700847]))) (M (K 2 (F [61174,14229256] [] (L [3815,55366] [194160261,67699055]))) (M (K 2 (F [60472,13594494] [] (L [3728,51690] [747288733,981952707]))) (M (F [59794,13193180] [] (L [3645,49045] [815553909,698837735])) (P (K 2 (F [59573,12812150] [245538799511,169616683837] (L [3618,47277] [524485641,599182511]))) (M (C (F [58924,12356201] [8709111181,95800222991] (L [3540,44607] [546590305,842333815]))) (N (F [58503,12094232] [] (L [3490,43039] [725869505,746341199])) (P (K 4 (F [58296,11598905] [34649300139,87477239657] (L [3465,40985] [677816785,217761279]))) (K 4 (P (K 6 (F [57293,10692151] [] (L [3347,36491] [104633281,116934183]))) (K 6 (P (U 0) (N (F [55610,9880214] [] (L [3153,31769] [127905885,372932827])) (P (C (F [55432,9693206] [292862370505,299311903547] (L [3133,30968] [516103253,506976243]))) (N (K 6 (F [55081,9166083] [] (L [3093,28915] [535728593,722854983]))) (K 6 (P (K 2 (F [53904,8622102] [139775580107,164337007353] (L [2962,26048] [506629733,402767523]))) (M (K 4 (F [53422,8224541] [281535979449,300873494707] (L [2910,24405] [817008273,714835739]))) (K 4 (P (F [52646,7941749] [] (L [2826,22886] [95142945,12540487])) (P (C (F [52495,7806762] [] (L [2810,22368] [728485853,775121027]))) (N (K 2 (F [52197,7589303] [] (L [2778,21499] [926014301,879870139]))) (M (K 3 (F [51759,7299793] [] (L [2731,20333] [603509761,434415923]))) (K 3 (P (K 2 (F [51192,7025806] [200740323447,305524847197] (J [2672,19143]))) (M (U 1) (M (C (F [50375,6625720] [] (L [2587,17482] [463893161,966697139]))) (N (K 2 (F [50111,6455393] [] (L [2560,16854] [334580765,578292691]))) (M (K 3 (F [49723,6227747] [] (L [2521,16009] [856938553,120036911]))) (K 3 (P (C (F [49219,6041380] [249910213845,279744155991] (L [2470,15217] [454987597,868735935]))) (N (K 3 (F [48973,5864127] [] (L [2445,14623] [451402449,829299307]))) (K 3 (P (K 4 (F [48492,5612207] [] (L [2397,13721] [22117237,243289607]))) (K 4 (P (F [47910,5452239] [] (L [2340,13012] [330639929,534943495])) (P (K 4 (F [47796,5300437] [] (L [2329,12590] [511745049,459035999]))) (K 4 (P (F [47238,5153543] [] (L [2275,11957] [979580905,435070875])) (P (K 2 (F [47129,5059628] [310250232673,271363622899] (L [2264,11685] [914722589,755661307]))) (M (C (F [46806,4945416] [] (L [2233,11265] [320756549,426226315]))) (N (K 2 (F [46594,4835273] [] (L [2213,10914] [97333993,36642015]))) (M (K 3 (F [46282,4687146] [] (L [2184,10439] [661361817,36756631]))) (K 3 (P (C (F [45875,4565138] [282557763665,266615717131] (L [2145,9989] [509681033,436331823]))) (N (F [45675,4505979] [] (L [2127,9774] [987123253,518036703])) (P (C (F [45576,4448086] [147754955415,185932093629] (L [2118,9607] [120358781,289914683]))) (N (K 5 (F [45381,4299507] [] (L [2099,9206] [318484741,401236427]))) (K 5 (P (K 3 (F [44809,4122936] [] (L [2047,8607] [512588197,468310627]))) (K 3 (P (C (F [44439,4022171] [297017759487,239549927733] (L [2013,8259] [544071397,814625827]))) (N (K 3 (F [44258,3925446] [] (L [1997,7994] [163601057,765579719]))) (K 3 (P (C (F [43902,3831797] [] (L [1965,7678] [580322233,179353115]))) (N (K 2 (F [43727,3756516] [] (L [1949,7468] [759557397,82876103]))) (M (K 5 (F [43468,3626732] [] (L [1926,7125] [304948141,252333827]))) (K 5 (P (F [42965,3529650] [] (L [1882,6774] [1030999713,1000677763])) (P (K 8 (F [42882,3399164] [174775170155,297028712329] (L [1875,6499] [676219293,200188867]))) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_18 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (E 4 (P (F [63315,17506016] [] (L [4202,77119] [579829437,915313727])) (P (C (F [63038,17055217] [] (L [4165,74476] [776232589,890624367]))) (N (K 2 (F [62495,16341610] [] (L [4094,70135] [803462645,97592967]))) (M (F [61705,15799150] [] (L [3991,66105] [426664773,323064439])) (P (K 4 (F [61449,15043812] [] (L [3958,62422] [869665893,825828695]))) (K 4 (P (K 2 (F [60212,14107232] [] (L [3800,56204] [128621293,322272207]))) (M (K 2 (F [59505,13463556] [] (L [3711,52387] [930780325,405525431]))) (M (K 2 (F [58822,12862951] [] (L [3627,48908] [1002176117,98317127]))) (M (F [58163,12483233] [] (L [3546,46406] [466593629,762281855])) (P (K 2 (F [57948,12122707] [222688166507,72154884761] (L [3520,44733] [23471909,258190999]))) (M (C (F [57317,11691294] [217627940081,267781657755] (L [3443,42206] [986818061,1021940527]))) (N (F [56907,11443422] [] (L [3394,40723] [416468405,210904391])) (P (K 4 (F [56706,10974749] [153714441119,139420789589] (L [3370,38780] [489111565,1009979151]))) (K 4 (P (K 6 (F [55730,10116788] [] (F [3255,34528] [50572513011597,85714794406127] S))) (K 6 (P (C (F [54444,9531251] [16759823789] (L [3107,31046] [63198397,695182367]))) (N (F [54093,9348543] [] (L [3067,30059] [9474645,104221095])) (P (C (F [53920,9171599] [104389448109,119090510127] (L [3047,29302] [996729173,38400743]))) (N (K 6 (F [53579,8672841] [] (L [3009,27359] [619585917,260072991]))) (K 6 (P (K 2 (F [52433,8158132] [72709044399,74338309765] (L [2882,24646] [8414125,92555375]))) (M (K 4 (F [51964,7781965] [58854921205,278118171847] (L [2830,23091] [388617253,997103735]))) (K 4 (P (F [51210,7514390] [] (L [2749,21655] [211107853,137062351])) (P (C (F [51063,7386667] [] (L [2733,21165] [324893341,296140703]))) (N (K 2 (F [50773,7180910] [] (L [2702,20342] [541013765,488341335]))) (M (K 3 (F [50347,6906979] [] (L [2657,19239] [1075495189,904826919]))) (K 3 (P (K 2 (F [49795,6647736] [187491262603,52089779193] (L [2599,18113] [156611397,630163351]))) (M (K 2 (F [49393,6437253] [22646081275] (L [2557,17258] [814222989,215956751]))) (M (C (F [49000,6269179] [] (L [2517,16541] [696672749,15466127]))) (N (K 2 (F [48744,6108017] [] (L [2490,15947] [413951621,183219767]))) (M (K 3 (F [48367,5892621] [] (L [2452,15148] [38647789,425125679]))) (K 3 (P (C (F [47877,5716283] [196522899673,422393166931] (L [2402,14398] [21668093,238349023]))) (N (K 3 (F [47637,5548569] [] (L [2378,13836] [979167013,937778999]))) (K 3 (P (K 4 (F [47169,5310205] [] (L [2332,12983] [797391509,30810471]))) (K 4 (P (F [46603,5158845] [] (L [2276,12312] [218534557,218756095])) (P (K 4 (F [46492,5015212] [63124028705,233303145003] (L [2265,11912] [129177037,328385391]))) (K 4 (P (F [45950,4876222] [] (L [2213,11313] [980411269,951465815])) (P (K 2 (F [45843,4787361] [247952937173,356622734183] (L [2203,11056] [249665125,561192343]))) (M (C (F [45529,4679295] [] (L [2173,10658] [908132245,156396551]))) (N (K 2 (F [45323,4575079] [] (L [2153,10327] [372935821,824607983]))) (M (K 3 (F [45019,4434923] [] (L [2124,9877] [716761349,236440727]))) (K 3 (P (C (F [44623,4319480] [171185007005,381854867071] (L [2087,9451] [592140373,1050734023]))) (N (F [44429,4263504] [] (L [2069,9248] [403559005,68900991])) (P (C (F [44333,4208727] [65515398315,213720606041] (L [2060,9090] [368037477,770726199]))) (N (K 5 (F [44143,4068143] [] (L [2042,8711] [820418493,284107295]))) (K 5 (P (K 3 (F [43586,3901074] [] (L [1991,8144] [1019999909,294378839]))) (K 3 (P (C (F [43227,3805732] [507316163059,248775155569] (L [1958,7814] [299133749,12785191]))) (N (K 3 (F [43051,3714211] [] (L [1942,7564] [508952685,135669455]))) (K 3 (P (C (F [42704,3625602] [] (L [1911,7265] [435183517,416770623]))) (N (K 2 (F [42534,3554372] [] (L [1896,7066] [7836629,86202919]))) (M (K 5 (F [42282,3431572] [] (L [1874,6741] [702798557,82850015]))) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1598,4239,78502] [7636225137] (W [263,283,352])))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_19 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 2 (E 4 (P (C (F [51993,9620511] [189008230561,235001933451] (L [3124,34731] [495550957,144330735]))) (N (F [51622,9416542] [] (L [3079,33510] [70858149,779439639])) (P (K 4 (F [51439,9030882] [28593097775,314524075525] (L [3057,31911] [1071435917,1172335503]))) (K 4 (P (K 6 (F [50554,8324885] [] (L [2953,28412] [31360285,344963135]))) (K 6 (P (C (F [49388,7843058] [19379083613] (L [2818,25547] [806776605,914447967]))) (N (F [49069,7692712] [] (L [2782,24735] [369488069,84321415])) (P (C (F [48912,7547109] [144312995933,337708089247] (L [2764,24112] [1198580645,1244245063]))) (N (K 6 (F [48602,7136692] [] (L [2729,22513] [1239274333,365193183]))) (K 6 (P (K 2 (F [47563,6713149] [231922165887,348850961077] (L [2614,20281] [311885101,777371215]))) (M (K 4 (F [47138,6403609] [312692791045,300690029527] (L [2567,19001] [636552789,368668439]))) (K 4 (P (F [46454,6183428] [] (L [2493,17819] [1132083581,512777359])) (P (C (F [46321,6078327] [] (L [2479,17416] [85637949,942017439]))) (N (K 2 (F [46057,5909014] [] (L [2451,16739] [1077572789,1239841095]))) (M (K 3 (F [45671,5683602] [] (L [2410,15831] [255784917,160269191]))) (K 3 (P (K 2 (F [45170,5470277] [263540983451,457855113641] (L [2357,14905] [233693557,1243946679]))) (M (K 2 (F [44806,5297076] [4966711179] (L [2319,14201] [981591005,184041471]))) (M (C (F [44450,5158771] [] (L [2283,13611] [1230426685,267869055]))) (N (K 2 (F [44217,5026154] [] (L [2259,13123] [114574533,1260319863]))) (M (K 3 (F [43875,4848910] [] (L [2224,12465] [599969229,1292931727]))) (K 3 (P (C (F [43430,4703805] [249507561801,104485108291] (L [2179,11848] [1266760477,667540767]))) (N (K 3 (F [43213,4565796] [] (L [2157,11386] [614810437,129502567]))) (K 3 (P (K 4 (F [42788,4369652] [] (L [2115,10683] [381143797,212534423]))) (K 4 (P (F [42275,4245101] [] (L [2065,10131] [44768925,492458175])) (P (K 4 (F [42174,4126908] [446166488017,428951423739] (L [2055,9802] [1006206381,454810607]))) (K 4 (P (F [41682,4012537] [] (L [2007,9309] [429229093,741472679])) (P (K 2 (F [41586,3939415] [167791042309,118360918103] (L [1998,9097] [1171874709,950479767]))) (M (C (F [41300,3850489] [] (L [1971,8771] [896451237,574186471]))) (N (K 2 (F [41114,3764732] [] (L [1953,8498] [467280621,1160039487]))) (M (K 3 (F [40838,3649401] [] (L [1927,8127] [217172821,1062218583]))) R)))))))))))))))))))))))))))))))))))))) (G [1403,3158,35500] [52781803771] S))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_20 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],315,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (N (K 6 (G [8618,43977,5739002] [] (G [1263,2470,18104] [415371128488,143898965501,101374566339,321589453115] S))) (K 6 (P (K 2 (E 4 (P (K 4 (F [42652,5242834] [340582903705,462404641091] (L [2323,15557] [880892917,1593157147]))) (K 4 (P (F [42033,5062565] [] (L [2256,14589] [1217459601,437391707])) (P (C (F [41913,4976516] [] (L [2243,14259] [1389900605,714909763]))) (N (K 2 (F [41674,4837894] [] (L [2218,13705] [816285485,882475395]))) (M (K 3 (F [41325,4653342] [] (L [2181,12961] [735188017,1609736235]))) (K 3 (P (K 2 (F [40872,4478686] [304897178463,374296265173] (L [2133,12203] [976390101,1024293183]))) (M (K 2 (F [40542,4336880] [33668253623] (L [2099,11627] [712297905,1357945003]))) (M (C (F [40220,4223646] [] (L [2065,11144] [104740001,1152140011]))) (N (K 2 (F [40009,4115069] [] (L [2044,10744] [334056209,435952323]))) (M (K 3 (F [39699,3969953] [] (L [2012,10205] [761642617,281403847]))) (K 3 (P (C (F [39297,3851152] [601701867549,173775250799] (L [1972,9700] [952730265,764034987]))) (N (K 3 (F [39101,3738159] [] (L [1952,9322] [358011721,699462955]))) R))))))))))))))) (G [1228,2344,15839] [25238657000] S))) (M (K 4 (E 4 (P (F [41657,4972430] [] (L [2236,14329] [1438240827,983266719])) (P (C (F [41538,4887913] [] (L [2223,14005] [568803561,1311045045]))) (N (K 2 (F [41302,4751759] [] (L [2198,13461] [46042257,506464827]))) (M (K 3 (F [40955,4570493] [] (L [2161,12731] [1502992149,46933219]))) (K 3 (P (K 2 (F [40506,4398947] [452053202117,119112587639] (L [2114,11986] [737622391,1519454133]))) (M (K 2 (F [40179,4259666] [34828543037] (L [2080,11420] [986477255,959661553]))) (M (C (F [39860,4148448] [] (L [2047,10945] [293691451,1582007919]))) (N (K 2 (F [39651,4041804] [] (L [2026,10553] [1514891953,177831063]))) (M (K 3 (F [39344,3899271] [] (L [1994,10023] [988194601,978552359]))) (K 3 (P (C (F [38946,3782585] [473696185555,617663896093] (L [1954,9527] [640888277,455378879]))) (N (K 3 (F [38751,3671605] [] (L [1935,9156] [624864969,279122491]))) R))))))))))))) (G [1213,2269,14754] [132409094512] S))) (K 4 (P (G [8362,40935,4747051] [] (E 4 (Z 3 2 [1190,2197,13680] [378669623075,42412373634]) S)) (P (C (G [8346,40586,4588375] [] (G [1185,2172,13147] [178685444114] S))) (N (K 2 (G [8314,40016,4363332] [] (G [1176,2129,12360] [108374256951,582608669294,122212153617,596446565960] S))) (M (K 3 (G [8268,39246,4129373] [] (G [1163,2071,11502] [68473903450,122838797281,602156121431,26146874593] S))) (K 3 (P (K 2 (E 4 (P (K 2 (F [38502,3911464] [42238911307] (L [1993,10486] [1440371245,1484697199]))) (M (C (F [38196,3809337] [] (L [1962,10051] [462657901,1499390287]))) (N (K 2 (F [37996,3711411] [] (L [1941,9690] [830557285,161513575]))) (M (K 3 (F [37702,3580530] [] (L [1911,9204] [1134758173,1712800031]))) R)))) (G [1146,2009,10657] [214186452810] S))) (M (K 2 (E 4 (P (C (F [37888,3748061] [] (L [1946,9889] [124371409]))) (N (K 2 (F [37689,3651710] [] (L [1925,9534] [152298827]))) (M (K 3 (F [37397,3522934] [] (L [1896,9056] [24384553]))) R))) (G [1134,1961,10048] [56500176436] S))) (M (C (G [8120,37390,3593899] [] (G [1122,1920,9482] [156780441267] S))) R))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_21 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],285,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],315,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_20,(by simp)⟩) (K 4 (P (K 6 (G [8847,47497,7254160] [] (G [1332,2774,24758] [68399325264,332229320117,390861339178,234528076244] S))) (K 6 (P (C (E 4 (P (F [46102,6790635] [] (L [2614,21834] [70366323])) (P (C (F [45955,6662106] [29234949563] (L [2597,21284] [31007679]))) (N (K 6 (F [45664,6299816] [] (L [2564,19873] [46114743]))) (K 6 (P (K 2 (F [44688,5925940] [11463002809] (L [2456,17903] [118389015]))) (M (K 4 (F [44288,5652698] [23993583171] (L [2412,16773] [89028707]))) (K 4 (P (F [43645,5458335] [] (L [2343,15730] [26158999])) (P (C (F [43520,5365559] [] (L [2329,15374] [75872599]))) (N (K 2 (F [43273,5216101] [] (L [2303,14776] [115836783]))) (M (K 3 (F [42910,5017121] [] (L [2264,13975] [114974807]))) (K 3 (P (K 2 (F [42439,4828811] [21139152381] (L [2215,13157] [95184599]))) (M (K 2 (F [42097,4675920] [] (L [2179,12535] [52771715]))) (M (C (F [41762,4553833] [] (L [2145,12015] [114885391]))) (N (K 2 (F [41543,4436768] [] (L [2122,11584] [49900231]))) (M (K 3 (F [41222,4280308] [] (L [2090,11003] [125524699]))) (K 3 (P (C (F [40804,4152219] [53635449519] (L [2047,10458] [20547999]))) (N (K 3 (F [40600,4030393] [] (L [2027,10050] [61950899]))) (K 3 (P (K 4 (F [40201,3857250] [] (L [1987,9430] [104678279]))) (K 4 (P (F [39719,3747304] [] (L [1940,8943] [40569779])) (P (K 4 (F [39624,3642971] [39935098887] (L [1931,8653] [60147463]))) R))))))))))))))))))))))))) (G [1291,2631,22119] [110303988503] S))) (N (G [8673,45658,6576420] [] (G [1280,2589,21146] [153939945987,273501413466,404522373781,50804510463] S)) (P (C (E 4 (P (K 6 (F [45224,6179053] [] (L [2540,19492] [929991443,1040678917]))) (K 6 (P (K 2 (F [44257,5812343] [248709042889,193446680619] (L [2432,17559] [774521849,862051209]))) (M (K 4 (F [43862,5544339] [458768998315,387520914773] (L [2389,16452] [984128661,104650489]))) (K 4 (P (F [43225,5353703] [] (L [2320,15428] [47744479,525189269])) (P (C (F [43101,5262705] [] (L [2307,15079] [1337125347,924538383]))) (N (K 2 (F [42856,5116112] [] (L [2281,14493] [1509459405,1288675195]))) (M (K 3 (F [42496,4920946] [] (L [2242,13707] [656978703,1100614429]))) (K 3 (P (K 2 (F [42031,4736246] [255393969821,554909988159] (L [2194,12905] [1334384897,894393433]))) (M (K 2 (F [41691,4586286] [26041101201] (L [2158,12295] [449421521,349023253]))) (M (C (F [41360,4466539] [] (L [2124,11785] [1528388783,1496898353]))) (N (K 2 (F [41143,4351718] [] (L [2102,11362] [511591363,1032891515]))) (M (K 3 (F [40825,4198257] [] (L [2069,10792] [569390415,137143261]))) (K 3 (P (C (F [40411,4072624] [3308643395,36395077345] (L [2028,10258] [749027471,581613051]))) (N (K 3 (F [40209,3953133] [] (L [2007,9858] [601750187,493100753]))) (K 3 (P (K 4 (F [39814,3783309] [] (L [1968,9250] [807684121,1226836201]))) (K 4 (P (F [39336,3675471] [] (L [1921,8772] [201636111,686459395])) R)))))))))))))))))))))) (W [1274,2556,19741]))) (U 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_22 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],279,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],285,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_21,(by simp)⟩) (N (G [8971,50516,8709498] [] (E 4 (P (L [3013,30994] [334618419190,202226599907,225504860115,93113040832]) (K 4 (P (L [2961,28571] [331112844044,163665273301,162404507487,381465382431]) (K 6 (P (L [2893,26917] [161158060213,226704879595,195285964025,260832783407]) (N (L [2874,26401] [18649743160,205147174760,335695376880,135684362793]) (P (L [2865,25902] [144485404418,43305665850,281686605402,180506866834]) (N (L [2847,24493] [126811740659,235403810188,350069103427,72152727269]) (K 6 (P (L [2786,23040] [4678178913,51459968043,84207220434,130989009564]) (M (L [2761,21977] [203010202742,300570001727,175607638173,273167437158]) (K 4 (P (L [2721,21221] [187135049893,125943320388,276363332578,215171603073]) (P (L [2713,20861] [312314685161,343393971275,210546093280,241625379394]) (N (L [2698,20280] [54753160685,215776321848,212540000956,373563162119]) (M (L [2675,19506] [251937102307,65749005568,283274938969,97086842230]) (K 3 (P (L [2646,18774] [354920407722,39040028072,204432208004,275060274041]) (M (L [2624,18179] [340921506886,271560564563,338960438643,269599496320]) (M (L [2604,17705] [262097926066,177518066917,79661320944,381589907482]) (N (L [2590,17250] [110004866886,50528198685,47545375513,374577152999]) (M (L [2570,16641] [248405025345,26896158986,219697553653,384697132981]) (K 3 (P (L [2544,16143] [13636175509,149997930599,245451159162,381812914252]) (N (L [2531,15670] [171573433341,341273984003,382762680329,165954785304]) (K 3 (P (L [2506,14996] [318473813286,24635934963,321410399530,27572521207]) (K 4 (P (L [2476,14569] [177117100261,15745874436,96040239202,321177459064]) (P (L [2470,14163] [110174481995,52393964884,50598447475,379326376051]) (K 4 (P (L [2441,13771] [85198946120,164171515946,374055693099,66519817238]) (P (L [2436,13520] [8039305886,88432364746,144707505948,225100564808]) (M (L [2419,13215] [885995178,9745946958,15947913204,24807864984]) (N (L [2408,12920] [303628403017,247844867691,54193014688,384917925049]) R))))))))))))))))))))))))))))))))))) S)) (P (K 4 (E 4 (P (K 6 (F [49470,7971886] [] (L [2890,27207] [889368325,86563683]))) (K 6 (P (C (F [48329,7510491] [10561963689] (L [2758,24464] [544168589,445004255]))) (N (F [48017,7366520] [] (L [2722,23686] [400906789,254337011])) (P (C (F [47864,7227090] [207551274473,108280306283] (L [2705,23089] [937490265,615905023]))) (N (K 6 (F [47561,6834076] [] (L [2671,21558] [29497809,324475899]))) (K 6 (P (K 2 (F [46544,6428493] [117855608643,376630557889] (L [2558,19421] [364429105,1238295043]))) (M (K 4 (F [46128,6132078] [461427423057,393683214347] (L [2512,18196] [279958741,309121039]))) (K 4 (P (F [45458,5921233] [] (L [2440,17064] [250112173,1366021347])) (P (C (F [45328,5820589] [] (L [2426,16677] [910114617,314772895]))) (N (K 2 (F [45070,5658456] [] (L [2398,16029] [1383543885,1366857175]))) (M (K 3 (F [44692,5442602] [] (L [2358,15160] [1278419301,210486751]))) (K 3 (P (K 2 (F [44202,5238322] [496932330127,368673425317] (L [2307,14273] [1335166941,834710791]))) (M (K 2 (F [43845,5072465] [17776817063] (L [2270,13599] [1219727521,950089727]))) (M (C (F [43497,4940024] [] (L [2234,13034] [804735889,540819443]))) (N (K 2 (F [43269,4813031] [] (L [2210,12566] [1212136693,866590619]))) (M (K 3 (F [42934,4643302] [] (L [2176,11936] [500556157,1350480059]))) (K 3 (P (C (F [42499,4504350] [286944485237,399816351167] (L [2133,11345] [565768061,682598447]))) (N (K 3 (F [42287,4372193] [] (L [2111,10903] [1233192385,1098203231]))) (K 3 (P (K 4 (F [41871,4184367] [] (L [2070,10230] [348436609,1062377587]))) (K 4 (P (F [41369,4065097] [] (L [2021,9701] [829338761,811451035])) (P (K 4 (F [41270,3951916] [453605757373,313185742047] (L [2011,9386] [406228969,312880991]))) (K 4 (P (F [40789,3842394] [] (L [1964,8915] [229233637,1136357451])) (P (K 2 (F [40694,3772373] [219439077425,9100854459] (L [1955,8712] [922671385,452897343]))) (M (C (F [40415,3687218] [] (L [1928,8399] [973775885,1015046843]))) R)))))))))))))))))))))))))))))))) (G [1363,2940,28169] [96958900641] S))) (U 0))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_23 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],195,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨211,1,true⟩],223,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨223,1,false⟩],225,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨271,1,false⟩],273,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],279,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_17,(List.forall_mem_cons.mpr ⟨node_18,(List.forall_mem_cons.mpr ⟨node_19,(List.forall_mem_cons.mpr ⟨node_22,(by simp)⟩)⟩)⟩)⟩) (N (G [10099,71947,24533063] [] (G [1735,5126,124533] [9000286593,99003152523,162005158674,61751031041] (W [298,365,632]))) (P (K 5 (G [10065,69519,21672706] [] (G [1724,4928,108908] [56811682579] (W [295,349,547])))) (K 5 (P (K 5 (E 4 (U 0) (G [1658,4521,90044] [41091232317] (G [278,311,426] [253470994305,2788180937355] S)))) (K 5 (P (U 1) (N (G [9633,62480,16754685] [] (G [1579,4146,73809] [148104761646,114480978228,141433376498,107809593080] (W [258,275,325]))) (P (C (G [9605,61671,15913445] [] (G [1569,4075,69491] [] (W [256,269,303])))) (N (K 2 (G [9549,60367,15121075] [] (G [1551,3954,64897] [253090818730,124634773960,34715542621,172195921058] (W [252,259,278])))) (M (G [9469,59356,14036695] [] (G [1525,3839,58730] [59501408607,94957907179,231688973679,267145472251] S)) (P (K 4 (G [9443,57920,13053580] [] (G [1517,3730,54164] [35601763884] S))) (K 4 (P (K 2 (G [9315,56088,11961645] [] (G [1476,3540,47655] [281220454323,8254229783,125694949382,161245801619] S))) (M (K 2 (G [9242,54793,11161238] [] (G [1453,3417,43428] [150087446419,33896964294,114270121438,321492628576] S))) (M (K 2 (G [9172,53557,10584643] [] (G [1431,3302,40245] [31843067972,11613665295,234515141099,214285738422] S))) (M (G [9103,52761,10049679] [] (G [1410,3216,37359] [198059487733,53104227989,22487217404,231790313839] S)) (P (U 2) (M (C (E 4 (P (F [51060,9212574] [] (L [3046,32784] [524534011,346084113])) (P (K 4 (F [50879,8835267] [165354833341,278546804479] (L [3024,31220] [1283827451,562626941]))) (K 4 (P (K 6 (F [50003,8144562] [] (L [2921,27797] [914619455,569181491]))) (K 6 (P (C (F [48850,7673173] [4185081183] (L [2788,24994] [190758751,742398759]))) (N (F [48535,7526083] [] (L [2752,24199] [373740119,43298803])) (P (C (F [48379,7383634] [65229441315,291756338837] (L [2734,23589] [745581251,65708749]))) (N (K 6 (F [48073,6982107] [] (L [2700,22025] [1183341875,813233107]))) (K 6 (P (K 2 (F [47046,6567738] [418038333325,96675959935] (L [2585,19842] [1299824353,738592863]))) (M (K 4 (F [46625,6264903] [245998777207,414435270897] (L [2539,18590] [601212039,1189542421]))) (K 4 (P (F [45948,6049491] [] (L [2466,17433] [551631539,644156921])) (P (C (F [45816,5946667] [] (L [2452,17039] [373686615,42710259]))) (N (K 2 (F [45556,5781021] [] (L [2424,16376] [397018339,299359223]))) (M (K 3 (F [45174,5560492] [] (L [2384,15488] [475948097,1167586561]))) (K 3 (P (K 2 (F [44679,5351787] [193539268641,132977232107] (L [2332,14582] [630805991,159128391]))) (M (K 2 (F [44318,5182337] [20937370785] (L [2294,13893] [889790113,296058729]))) (M (C (F [43966,5047028] [] (L [2258,13316] [1161479621,572748313]))) (N (K 2 (F [43735,4917285] [] (L [2234,12838] [362095925,1271160171]))) (M (K 3 (F [43397,4743879] [] (L [2200,12195] [1055496103,762877117]))) (K 3 (P (C (F [42957,4601918] [182179338547,384971406629] (L [2155,11591] [1169310879,658892151]))) (N (K 3 (F [42742,4466898] [] (L [2134,11139] [422839069,583387253]))) (K 3 (P (K 4 (F [42322,4275003] [] (L [2092,10452] [1136103679,293612951]))) (K 4 (P (F [41814,4153150] [] (L [2042,9912] [721825777,1160346037])) (P (K 4 (F [41715,4037517] [72084975383,220724883369] (L [2033,9590] [940989141,859248037]))) (K 4 (P (F [41228,3925623] [] (L [1985,9108] [1271611695,428253625])) (P (K 2 (F [41133,3854085] [396259941223,239490842377] (L [1976,8900] [154190989,340153377]))) (M (C (F [40851,3767085] [] (L [1949,8581] [484332417,1259814081]))) (N (K 2 (F [40666,3683186] [] (L [1932,8314] [475929505,1167382049]))) R)))))))))))))))))))))))))))))))))))) (G [1382,3067,33258] [108577458186] S))) (U 3))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_24 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩, ⟨211,1,false⟩],213,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 5 (E 4 (P (C (F [63598,17818109] [60648366003,173342019505] (L [4258,79901] [459786277,648809703]))) (N (F [63035,17351259] [] (L [4183,76437] [87644329,964087619])) (P (C (F [62759,16904446] [] (L [4147,73818] [295880681,1050267819]))) (N (K 2 (F [62218,16197147] [] (L [4076,69515] [539551241,424014471]))) (M (F [61432,15659482] [] (L [3973,65520] [74664673,821311403])) (P (K 4 (F [61176,14910821] [] (L [3940,61870] [711915613,115602891]))) (K 4 (P (K 2 (F [59945,13982521] [] (L [3783,55707] [541131429,441396539]))) (M (K 2 (F [59241,13344535] [] (L [3695,51924] [32014253,352156783]))) (M (K 2 (F [58562,12749240] [] (L [3611,48476] [471269277,775122703]))) (M (F [57905,12372879] [] (L [3530,45995] [262166145,679407923])) (P (K 2 (F [57691,12015539] [29342482243,22966229281] (L [3504,44337] [380776905,881916447]))) (M (C (F [57063,11587940] [212318351481,190601525435] (L [3428,41833] [519788237,206621427]))) (N (F [56655,11342259] [] (F [3379,40363] [7896030988565,86856340874215] S)) (P (K 4 (F [56455,10877730] [261283816215,56873637549] (L [3355,38437] [853159149,567071951]))) (K 4 (P (K 6 (F [55483,10027354] [] (L [3241,34223] [988385313,952349919]))) (K 6 (P (C (F [54203,9446992] [8396540709] (L [3093,30771] [1101758741,1097247791]))) (N (F [53853,9265900] [] (L [3053,29793] [699818829,1084748103])) (P (C (F [53681,9090520] [33694615469,24546881655] (L [3034,29043] [695730537,1039776891]))) (N (K 6 (F [53341,8596171] [] (L [2995,27117] [1068036793,726306363]))) (K 6 (P (K 2 (F [52201,8086013] [265057913767,354101392573] (L [2869,24429] [650931937,546992291]))) (M (K 4 (F [51734,7713171] [163834914053,311996356311] (L [2818,22887] [466533101,723024767]))) (K 4 (P (F [50983,7447961] [] (L [2736,21463] [264853193,708965451])) (P (C (F [50837,7321367] [] (L [2721,20978] [722225909,229016147]))) (N (K 2 (F [50548,7117429] [] (L [2690,20162] [622043957,229224511]))) (M (K 3 (F [50124,6845920] [] (L [2645,19069] [662718425,676643659]))) (K 3 (P (K 2 (F [49575,6588968] [363322080739,346023911297] (L [2587,17953] [230144393,327168651]))) (M (K 2 (F [49174,6380347] [33363861795] (L [2546,17105] [1066016621,704084471]))) (M (C (F [48783,6213758] [] (L [2505,16395] [489863233,979656219]))) (N (K 2 (F [48528,6054021] [] (L [2479,15806] [369297493,755642915]))) (M (K 3 (F [48152,5840529] [] (L [2441,15014] [391528301,1000181803]))) (K 3 (P (C (F [47665,5665750] [326555143177,82670457123] (L [2392,14271] [597672913,1063352863]))) (N (K 3 (F [47426,5499518] [] (L [2368,13714] [707763929,69934367]))) (K 3 (P (K 4 (F [46960,5263262] [] (L [2322,12868] [700107453,1087922967]))) (K 4 (P (F [46396,5113240] [] (L [2266,12203] [468162953,740953139])) (P (K 4 (F [46286,4970876] [] (L [2255,11807] [1100769753,1086368923]))) (K 4 (P (F [45746,4833115] [] (L [2203,11213] [37365681,411022491])) (P (K 2 (F [45640,4745040] [324279876117,218565155519] (L [2193,10958] [308539433,87304255]))) (M (C (F [45327,4637929] [] (L [2163,10564] [758688565,630105363]))) (N (K 2 (F [45122,4534634] [] (L [2143,10236] [488633465,966128771]))) (M (K 3 (F [44820,4395717] [] (L [2115,9790] [160893557,667619291]))) (K 3 (P (C (F [44426,4281295] [355645796341,378419025535] (L [2078,9368] [182494457,905229191]))) (N (F [44232,4225814] [] (L [2060,9166] [61159741,672757151])) (P (C (F [44137,4171521] [509440974979,489597085729] (L [2051,9009] [538486941,412307171]))) (N (K 5 (F [43947,4032180] [] (L [2033,8634] [895798769,1036107771]))) (K 5 (P (K 3 (F [43393,3866587] [] (L [1982,8072] [45980105,505781155]))) (K 3 (P (C (F [43035,3772088] [185891937579,431176113465] (L [1950,7745] [259492005,649992383]))) (N (K 3 (F [42860,3681377] [] (L [1934,7497] [463291177,687363603]))) (K 3 (P (C (F [42515,3593551] [] (L [1903,7201] [175031225,823133639]))) (N (K 2 (F [42345,3522950] [] (L [1888,7003] [346066013,500096635]))) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1622,4378,84446] [42838845136] (G [272,301,400] [15766048373333,26208773151487] S)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_25 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩, ⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (E 4 (P (F [61315,16417559] [] (L [4069,72324] [1068752577,110287627])) (P (C (F [61047,15994789] [] (L [4034,69846] [248531089,404643835]))) (N (K 2 (F [60521,15325551] [] (L [3964,65774] [768000921,295816627]))) (M (F [59756,14816819] [] (L [3865,61995] [63839049,702229539])) (P (K 4 (F [59508,14108445] [] (L [3833,58541] [1049247273,1060328355]))) (K 4 (P (K 2 (F [58310,13230099] [] (L [3680,52709] [468367761,493649083]))) (M (K 2 (F [57625,12626444] [] (L [3594,49130] [442116425,204884387]))) (M (K 2 (F [56964,12063182] [] (L [3512,45867] [513800921,993413843]))) (M (F [56325,11707074] [] (L [3434,43520] [977425089,270284331])) (P (K 2 (F [56117,11368963] [296694134887,95926007917] (L [3408,41951] [72027881,792306691]))) (M (C (F [55506,10964374] [164389943461,189496667991] (L [3335,39582] [189849937,923750235]))) (N (F [55110,10731914] [] (L [3287,38191] [899561209,578380723])) (P (K 4 (F [54915,10292381] [301677100331,10986739161] (L [3264,36368] [271764945,660216251]))) (K 4 (P (K 6 (F [53969,9487765] [] (L [3152,32381] [31813713,349950843]))) (K 6 (P (C (F [52724,8938634] [31416863761] (L [3009,29116] [622812737,1027944747]))) (N (F [52384,8767286] [] (L [2970,28190] [602102617,800133427])) (P (C (F [52217,8601344] [24297196689,267269163579] (L [2951,27480] [1115719929,626928499]))) (N (K 6 (F [51886,8133597] [] (L [2914,25658] [350207937,358490091]))) (K 6 (P (K 2 (F [50777,7650891] [25642866043,282071526473] (L [2790,23114] [17657649,194234139]))) (M (K 4 (F [50323,7298112] [334783057337,139903253683] (L [2741,21656] [1114373961,612122851]))) (K 4 (P (F [49592,7047174] [] (L [2662,20308] [711572593,839704091])) (P (C (F [49450,6927392] [] (L [2647,19849] [167461505,677477483]))) (N (K 2 (F [49169,6734429] [] (L [2617,19077] [611512073,903637443]))) (M (K 3 (F [48757,6477529] [] (L [2573,18043] [178394841,797744179]))) (K 3 (P (K 2 (F [48222,6234405] [377952584455,300326302541] (L [2517,16987] [217480169,63083715]))) (M (K 2 (F [47833,6037010] [17889866871] (L [2476,16185] [1143129745,928436475]))) (M (C (F [47453,5879385] [] (L [2437,15512] [844086545,1132758491]))) (N (K 2 (F [47204,5728244] [] (L [2412,14956] [187343529,896179747]))) (M (K 3 (F [46839,5526241] [] (L [2374,14206] [108033041,23764379]))) (K 3 (P (C (F [46364,5360867] [360685906605,259461527407] (L [2326,13503] [720784801,941038379]))) (N (K 3 (F [46133,5203580] [] (L [2303,12976] [998783529,505227171]))) (K 3 (P (K 4 (F [45679,4980037] [] (L [2258,12176] [1035463321,908704883]))) (K 4 (P (F [45131,4838088] [] (L [2204,11546] [203764961,1076815499])) (P (K 4 (F [45023,4703385] [82064576469,411249532775] (L [2194,11171] [70445649,774902139]))) (K 4 (P (F [44498,4573037] [] (L [2143,10610] [730962313,1052991011])) (P (K 2 (F [44395,4489702] [44276721817,487043939987] (L [2133,10368] [879551625,358275299]))) (M (C (F [44091,4388354] [] (L [2104,9996] [512882393,983310035]))) (N (K 2 (F [43891,4290618] [] (L [2085,9685] [294009585,904907291]))) (M (K 3 (F [43597,4159176] [] (L [2057,9263] [745912553,52844579]))) (K 3 (P (C (F [43214,4050912] [197865034945,42969884491] (J [2021,8864]))) (N (F [43026,3998416] [] (L [2003,8673] [731000929,1053415787])) (P (C (F [42933,3947044] [333432923559,425518342701] (L [1995,8524] [1147764073,979414083]))) (N (K 5 (F [42749,3815202] [] (L [1978,8169] [355288257,414373611]))) (K 5 (P (K 3 (F [42210,3658520] [] (L [1928,7637] [443114025,215857987]))) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1564,4106,73621] [13755590047] (W [257,274,330])))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_26 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩],309,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (N (G [8489,44216,6167523] [] (G [1253,2507,19831] [242295845725,142831495980,325448731858,225984382113] S)) (P (C (E 4 (P (K 6 (F [43796,5794863] [] (L [2459,18280] [870511293,1413032513]))) (K 6 (P (K 2 (F [42859,5450954] [489434755749,505817507343] (L [2355,16468] [605676765,132371047]))) (M (K 4 (F [42476,5199613] [258349502023,82888524273] (L [2313,15429] [640664763,517239025]))) (K 4 (P (F [41860,5020830] [] (L [2247,14469] [471021819,283684983])) (P (C (F [41740,4935490] [] (L [2234,14141] [1351480435,173619707]))) (N (K 2 (F [41502,4798011] [] (L [2208,13592] [721910975,1410947357]))) (M (K 3 (F [41154,4614981] [] (L [2172,12855] [610200515,182132297]))) (K 3 (P (K 2 (F [40703,4441764] [595815669665,546304867755] (L [2124,12102] [155543915,78464723]))) (M (K 2 (F [40374,4301128] [21483763729] (L [2090,11531] [916788517,289563635]))) (M (C (F [40053,4188827] [] (L [2057,11052] [1194773339,82359993]))) (N (K 2 (F [39844,4081145] [] (L [2035,10655] [58594411,644538521]))) (M (K 3 (F [39535,3937226] [] (L [2004,10121] [913144451,249478909]))) (K 3 (P (C (F [39135,3819403] [131378526431,145679190509] (L [1964,9620] [1239710529,576669083]))) R))))))))))))))))) (G [1247,2475,18513] [16567211170] S))) (N (K 6 (G [8436,42588,5382172] [] (G [1237,2392,16978] [245507486551,80052471456,226286948950,60831933855] S))) (K 6 (P (K 2 (E 4 (P (K 4 (F [41305,4916855] [400152868293,317723755487] (L [2250,14590] [859591477,824995267]))) (K 4 (P (F [40706,4747794] [] (L [2185,13682] [1334186929,867238651])) (P (C (F [40589,4667095] [] (L [2172,13372] [1118525929,221069847]))) (N (K 2 (F [40358,4537092] [] (L [2148,12852] [1070810781,1422305415]))) (M (K 3 (F [40019,4364015] [] (L [2112,12156] [1334609961,871892003]))) (K 3 (P (K 2 (F [39581,4200218] [272944608427,461568260185] (L [2066,11444] [781344485,1690380551]))) (M (K 2 (F [39261,4067230] [16944558763] (L [2032,10904] [230883169,813612663]))) (M (C (F [38949,3961036] [] (L [2000,10451] [453571821,1537085639]))) (N (K 2 (F [38745,3859210] [] (L [1979,10076] [1464789017,577759423]))) (M (K 3 (F [38445,3723117] [] (L [1949,9570] [1666819145,1073988635]))) R)))))))))))) (G [1202,2270,14854] [2275639001] S))) (M (K 4 (E 4 (P (F [40342,4663263] [] (L [2165,13438] [614771279,1490593627])) (P (C (F [40226,4584001] [] (L [2153,13134] [270889639,1222489215]))) (N (K 2 (F [39997,4456313] [] (L [2128,12624] [408137061,974914043]))) (M (K 3 (F [39662,4286318] [] (L [2093,11939] [1112356789,1692143795]))) (K 3 (P (K 2 (F [39227,4125437] [403842063305,562151331043] (L [2047,11240] [1440354597,28229241]))) (M (K 2 (F [38910,3994816] [1600157781] (L [2014,10709] [151578341,1667361751]))) (M (C (F [38601,3890513] [] (L [1982,10265] [1631724933,376006123]))) (N (K 2 (F [38399,3790500] [] (L [1962,9896] [928271937,1424507237]))) R))))))))) (G [1187,2197,13837] [17117468553] S))) (K 4 (P (G [8185,39642,4451897] [] (G [1164,2128,12829] [398588097071,617500581955,268476856597,487389341481] S)) (P (C (G [8169,39304,4303087] [] (G [1160,2103,12329] [178182112216] S))) (N (K 2 (G [8138,38752,4092037] [] (G [1151,2062,11592] [72137473817,143816703798,648779020517,70762742309] S))) (M (K 3 (G [8093,38006,3872625] [] (G [1138,2005,10787] [638204003946,300871335176,64738467037,399343069090] S))) (K 3 (P (K 2 (E 4 (P (K 2 (F [37286,3668264] [8065217255] (L [1930,9834] [211805185,416587131]))) R) (G [1122,1946,9995] [178614794510] S))) R))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_27 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩],279,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩],309,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_26,(by simp)⟩) (N (G [8781,48920,8167975] [] (G [1340,2918,29067] [376784152968,24700492358,190234448960,250143307379] S)) (P (K 4 (E 4 (P (K 6 (F [47908,7476225] [] (L [2798,25516] [655427845,1303525287]))) (K 6 (P (C (F [46803,7043517] [38819710061] (L [2671,22943] [1059986741,1324037387]))) (N (F [46501,6908498] [] (L [2636,22213] [123040429,1353444719])) (P (C (F [46352,6777737] [254851499349,21555238071] (L [2619,21654] [592504385,611367227]))) (N (K 6 (F [46059,6409159] [] (L [2586,20218] [575265569,421740251]))) (K 6 (P (K 2 (F [45074,6028794] [373453335375,186282499813] (L [2477,18213] [195937697,678769415]))) (M (K 4 (F [44671,5750809] [128138519413,411379123191] (L [2433,17064] [1133840661,659885255]))) (K 4 (P (F [44022,5553074] [] (L [2363,16003] [212240645,858101843])) (P (C (F [43896,5458687] [] (L [2349,15640] [380852873,1236291099]))) (N (K 2 (F [43647,5306634] [] (L [2323,15032] [931006581,1381800879]))) (M (K 3 (F [43280,5104202] [] (L [2284,14217] [577664693,448130615]))) (K 3 (P (K 2 (F [42806,4912623] [231458547547,372569412073] (L [2234,13385] [860004433,600777251]))) (M (K 2 (F [42460,4757078] [10471625875] (L [2198,12753] [159815233,281422311]))) (M (C (F [42123,4632872] [] (L [2163,12223] [1446794113,1149282723]))) (N (K 2 (F [41902,4513775] [] (L [2141,11785] [1197659145,1361888579]))) (M (K 3 (F [41578,4354599] [] (L [2108,11194] [1011119985,786503071]))) (K 3 (P (C (F [41157,4224287] [220573378633,75647123779] (L [2065,10640] [648581889,1228219771]))) (N (K 3 (F [40951,4100347] [] (L [2045,10225] [235224273,1110921751]))) (K 3 (P (K 4 (F [40549,3924199] [] (L [2005,9594] [1313133725,1155563707]))) (K 4 (P (F [40062,3812345] [] (L [1957,9098] [387046389,1304419775])) R))))))))))))))))))))))))))) (G [1334,2847,26417] [21668957280] S))) (K 4 (P (K 6 (G [8660,45997,6803124] [] (E 4 (Z 3 2 [1303,2687,23218] [348425968155,249755011873]) S))) (K 6 (P (C (E 4 (P (F [44646,6368420] [] (L [2531,20477] [15027175])) (P (C (F [44503,6247882] [13680394215] (L [2515,19961] [39056375]))) (N (K 6 (F [44222,5908118] [] (L [2483,18637] [93488375]))) (K 6 (P (K 2 (F [43276,5557487] [20384953549] (L [2378,16789] [112163339]))) (M (K 4 (F [42889,5301234] [1932717455] (L [2336,15730] [36837119]))) (K 4 (P (F [42267,5118957] [] (L [2269,14752] [68902507])) (P (C (F [42145,5031949] [] (L [2256,14418] [100906187]))) (N (K 2 (F [41906,4891784] [] (L [2230,13857] [34731195]))) (M (K 3 (F [41554,4705176] [] (L [2193,13106] [9023995]))) (K 3 (P (K 2 (F [41099,4528574] [31611630945] (J [2145,12339]))) (M (K 2 (F [40767,4385189] [] (L [2110,11756] [137623991]))) (M (C (F [40443,4270693] [] (L [2077,11268] [106579]))) (N (K 2 (F [40231,4160907] [] (L [2055,10863] [68197235]))) (M (K 3 (F [39920,4014175] [] (L [2024,10319] [42868079]))) (K 3 (P (C (F [39515,3894050] [38431829203] (L [1983,9808] [110739735]))) (N (K 3 (E 5 R (L [1963,9425] [61613791]))) R)))))))))))))))))))) (G [1263,2548,20744] [3246685452] S))) (U 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_28 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩],265,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩],279,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_27,(by simp)⟩) (M (G [8910,51094,9424828] [] (G [1380,3115,35036] [127854941651,273556208182,35692649760,181393916291] S)) (P (K 2 (E 4 (P (C (F [50351,9022344] [304661599733,206194617479] (L [3025,32571] [1074335089,504437851]))) (N (F [49991,8831058] [] (L [2982,31427] [331668089,820036947])) (P (K 4 (F [49814,8469376] [211803906747,321741431497] (L [2961,29927] [163772625,387342859]))) (K 4 (P (K 6 (F [48957,7807275] [] (L [2860,26645] [628430625,1256112811]))) (K 6 (P (C (F [47828,7355407] [5963823297] (L [2729,23958] [925971617,286595675]))) (N (F [47519,7214409] [] (L [2694,23197] [96104633,1057150963])) (P (C (F [47367,7077859] [373147712705,108219938539] (L [2677,22612] [80719913,887919043]))) (N (K 6 (F [47067,6692960] [] (L [2643,21113] [465907233,882511515]))) (K 6 (P (K 2 (F [46061,6295752] [449530986123,249842874233] (L [2531,19020] [1046216305,195131227]))) (M (K 4 (F [45649,6005458] [262101701705,15210318307] (L [2486,17820] [1088276697,657795539]))) (K 4 (P (F [44987,5798966] [] (L [2415,16711] [901704449,19656827])) (P (C (F [44858,5700400] [] (L [2401,16333] [687869361,495782891]))) (N (K 2 (F [44603,5541615] [] (L [2373,15698] [801256297,328883171]))) (M (K 3 (F [44228,5330218] [] (L [2334,14847] [152936393,268144307]))) (K 3 (P (K 2 (F [43744,5130156] [151056765271,100396176317] (L [2283,13978] [1290148057,50068467]))) (M (K 2 (F [43390,4967724] [31910222247] (L [2246,13318] [1065895489,411602251]))) (M (C (F [43046,4838018] [] (L [2211,12765] [1176811633,217523819]))) (N (K 2 (F [42820,4713647] [] (L [2188,12307] [890860377,1314528051]))) (M (K 3 (F [42489,4547423] [] (L [2154,11690] [575733601,676445547]))) (K 3 (P (C (F [42058,4411341] [344690956573,414595956095] (L [2110,11111] [960853937,670301195]))) (N (K 3 (F [41848,4281912] [] (L [2089,10678] [1115022217,951996259]))) (K 3 (P (K 4 (F [41437,4097964] [] (L [2048,10019] [1016896729,1286771907]))) (K 4 (P (F [40939,3981157] [] (L [2000,9501] [230907121,1125822315])) (P (K 4 (F [40842,3870313] [523237936645,384652754327] (L [1990,9193] [1128638081,1101770763]))) (K 4 (P (F [40365,3763053] [] (L [1944,8730] [506029001,1323850963])) R)))))))))))))))))))))))))))))))))) (G [1373,3058,33292] [45781097522] S))) (M (C (E 4 (P (F [49447,8639771] [] (L [2949,30746] [78643325,865076575])) (P (K 4 (F [49272,8285924] [7269481321,79964294531] (L [2928,29278] [1276962497,1038431761]))) (K 4 (P (K 6 (F [48424,7638165] [] (L [2828,26068] [1425052627,1222072557]))) (K 6 (P (C (F [47307,7196084] [29288491107] (L [2699,23440] [66024719,726271909]))) (N (F [47002,7058140] [] (L [2665,22694] [686420377,323870977])) (P (C (F [46851,6924548] [193609409883,314343112409] (L [2648,22123] [1260425393,856523617]))) (N (K 6 (F [46555,6547986] [] (L [2614,20656] [430364175,397954023]))) (K 6 (P (K 2 (F [45559,6159381] [264142702305,26431262427] (L [2504,18608] [125554999,1381104989]))) (M (K 4 (F [45152,5875375] [147903400223,161351859577] (L [2459,17434] [224438779,1023475935]))) (K 4 (P (F [44497,5673357] [] (L [2388,16349] [6546399,72010389])) (P (C (F [44369,5576926] [] (L [2375,15979] [1328019103,154703793]))) (N (K 2 (F [44117,5421580] [] (L [2348,15358] [1092731037,457236335]))) (M (K 3 (F [43747,5214762] [] (L [2308,14525] [980766937,670981869]))) (K 3 (P (K 2 (F [43267,5019033] [396551307765,106952118919] (L [2258,13675] [726075615,760078595]))) (M (K 2 (F [42918,4860119] [4754653361] (L [2222,13029] [1067470393,179369251]))) (M (C (F [42577,4733223] [] (L [2187,12488] [1112656319,676414437]))) (N (K 2 (F [42354,4611547] [] (L [2164,12040] [1003774887,924069319]))) (M (K 3 (F [42026,4448923] [] (L [2130,11436] [195046221,700157797]))) (K 3 (P (C (F [41600,4315788] [381089689863,165239722169] (L [2087,10871] [876187973,965963899]))) (N (K 3 (F [41392,4189163] [] (L [2067,10446] [75299479,828294269]))) (K 3 (P (K 4 (F [40986,4009199] [] (L [2026,9802] [537461637,130675471]))) (K 4 (P (F [40493,3894923] [] (L [1978,9295] [1247257107,711672471])) (P (K 4 (F [40397,3786480] [103245983083,525767846365] (L [1968,8994] [574821007,541628541]))) R))))))))))))))))))))))))))))))) (W [1353,2971,31190]))) (U 0)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_29 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,false⟩],195,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩, ⟨211,1,false⟩],213,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩, ⟨223,1,false⟩],225,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,true⟩],265,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_24,(List.forall_mem_cons.mpr ⟨node_25,(List.forall_mem_cons.mpr ⟨node_28,(by simp)⟩)⟩)⟩) (C (E 3 (P (G [9885,69675,23007691] [] (G [1698,4964,116790] [52681961065,173898750273,137069656286,55485034773] (W [291,353,592]))) (P (K 5 (G [9852,67323,20325180] [] (G [1687,4772,102136] [13214692349] (W [289,338,513])))) (K 5 (P (U 0) (K 5 (P (U 1) (N (G [9429,60507,15712943] [] (E 4 (P (L [4016,69220] [173917599907,29463781180,170527084645,26073265918]) (N (L [3981,66323] [160537856708,151376579962,198781681034,189620404288]) (M (L [3931,64122] [97960845048,1209399644,148755367038,52003921634]) (P (L [3914,61056] [6706863381,73775497191,120723540858,187792174668]) (K 4 (P (L [3835,57255] [108286460566,114791170342,65526472391,72031182167]) (M (L [3790,54642] [126699225998,48241616123,127866276196,49408666321]) (M (L [3747,52205] [89021452344,171966053871,256936272337,70790899893]) (M (L [3705,50664] [30016778625,61094590904,2122067308,33199879587]) (P (L [3691,49201] [154907196201,89439314385,97429791908,31961910092]) (M (L [3651,47450] [171952128606,7843596869,135148601227,240130043461]) (N (L [3625,46444] [244198425600,264372915861,90132077264,110306567525]) (P (L [3612,44541] [150240389111,38104436395,13427264288,170381285543]) (K 4 (P (L [3550,41059] [190114125744,207625565387,192974575740,210486015383]) (K 6 (P (L [3468,38683] [79768735708,70186170875,90387372889,80804808056]) (N (L [3446,37941] [101239039182,37269535118,207762861450,143793357386]) (P (L [3435,37223] [91135308217,195218468474,25895704080,129978864337]) (N (L [3413,35199] [104416028484,72216417440,264948668886,232749057842]) (K 6 (P (L [3340,33110] [221943737538,19571347179,227727640090,25355249731]) (M (L [3310,31583] [259513518610,163748965000,96713777473,949223863]) (K 4 (P (L [3262,30497] [13963786059,153601646649,251348149062,121896035681]) (P (L [3253,29979] [6944481366,76389295026,125000664588,194445478248]) (N (L [3234,29144] [112824731951,164712155577,147215357321,199102780947]) (M (L [3207,28032] [80207357788,75011013755,98282570329,93086226296]) (K 3 (P (L [3172,26980] [255163828809,115902377189,18419361055,148247883406]) (M (L [3146,26126] [240959425033,228743909624,31830067058,19614551649]) (M (L [3121,25443] [176084769857,53302650630,209536143745,86754024518]) (N (L [3105,24789] [82909741931,104737239328,146925484903,168752982300]) (M (L [3081,23915] [166715933054,219335419768,40897081291,93516568005]) (K 3 (P (L [3050,23200] [237237544385,187803222496,233926189365,184491867476]) (N (L [3034,22519] [3359760850,36957369350,60475695300,94073303800]) (K 3 (P (L [3005,21551] [157247721296,115185090430,139559243618,97496612752]) (K 4 (P (L [2968,20937] [181110231243,108582725876,30904474722,227466943326]) (P (L [2961,20354] [72230359358,256354004996,223786572560,138820244227]) (K 4 (P (L [2927,19790] [182935444558,128660072341,63758314392,9482942175]) (P (L [2920,19429] [139831543590,192697109635,95158018881,148023584926]) (M (L [2900,18991] [147114824565,3723226389,226257076431,82865478255]) (N (L [2887,18568] [11545200308,126997203388,207813605544,54175634653]) (M (L [2868,17999] [38359849811,152868373950,152297348656,266805872795]) (K 3 (P (L [2842,17530] [32977796003,93665782062,55420380112,116108366171]) (N (L [2830,17303] [200799924679,56079379701,116228982599,240598411592]) (P (L [2824,17081] [242359251354,244141999155,57026940836,58809688637]) (N (L [2812,16510] [135413186540,144095182085,15627591981,24309587526]) (K 5 (P (L [2776,15832] [70225597030,234301619388,187700850656,82686899043]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))) (W [253,266,304]))) (P (C (G [9401,59723,14924008] [] (G [1536,3946,65170] [59789592106] (W [251,260,284])))) (N (K 2 (G [9347,58460,14180904] [] (G [1519,3829,60862] [147972223943,210340999028,112263795153,174632570238] (W [246,250,261])))) (M (G [9268,57481,13163947] [] (G [1493,3718,55079] [66060766631,130216938575,294416557809,60346982570] S)) (P (K 4 (G [9243,56090,12241958] [] (G [1485,3613,50796] [7839841112] S))) (K 4 (P (K 2 (G [9118,54316,11217916] [] (G [1445,3428,44692] [247416144100,90706688628,178325387033,21615931561] S))) (M (K 2 (G [9047,53063,10467275] [] (G [1422,3309,40728] [153608870721,310749887447,7064292010,164205308736] S))) (M (K 2 (G [8977,51866,9926530] [] (G [1401,3198,37743] [41317045010,93498176511,21728172982,73909304483] S))) (U 2)))))))))))))))) (E 3 (Z 3 2 [996,1710,5015,119210] []) (D [267,296,361,617] [] S)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_30 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨197,1,false⟩],199,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (D [3695,9785,66636,19912486] [] (E 3 (P (K 5 (G [1681,4747,101078] [] (L [288,336,507] [38496883,1180107187,1257100953,423465713,692943894,1950044847,1077912724,244277484]))) (K 5 (P (K 5 (G [1649,4484,88610] [138079512931,189166423493] (L [277,308,419] [2051532304,908154485,829746707,1659493414,1385066191,124076705,993027301,1822774008]))) (K 5 (P (C (E 4 (P (L [4323,81645] [216720109787,42296671497]) (P (L [4305,79543] [165745271389,184060809967]) (N (L [4267,76215] [144810055721,187935891235]) (M (L [4214,73685] [208778043023,189096390709]) (P (L [4196,70162] [164293793873,168094557291]) (K 4 (P (L [4112,65794] [76584346051,139940445713]) (M (L [4063,62792] [33795176833,137584491547]) (M (L [4017,59991] [26791723463,60546504477]) (M (L [3972,58220] [109761408245,36563222615]) (P (L [3957,56538] [48466594335,64807630453]) (M (L [3914,54526] [30509740045,101444686879]) (N (L [3886,53370] [219238700937,70001174147]) (P (L [3872,51184] [206932731683,168797965969]) (K 4 (P (L [3805,47183] [107164226781,7994226511]) (K 6 (P (L [3718,44452] [173212464603,32037481705]) (N (L [3694,43600] [74609107943,118212826525]) (P (L [3682,42775] [77124863849,145886141491]) (N (L [3659,40448] [147065230069,212742809063]) (K 6 (P (L [3580,38048] [100520900531,169080091377]) (M (L [3548,36294] [198093913777,71570969003]) (K 4 (P (L [3497,35046] [58096024995,170731367713]) (P (L [3487,34450] [57763096485,167069154103]) (N (L [3467,33490] [104869737489,216917297915]) (M (L [3438,32213] [45717886951,34571849229]) (K 3 (P (L [3400,31004] [196575981951,54873718917]) (M (L [3373,30022] [117452355197,121163639087]) (M (L [3346,29238] [76051006483,134073710465]) (N (K 2 (J [3328,28486])) (M (L [3303,27482] [90348888701,57187961247]) (K 3 (P (L [3269,26659] [231267081813,202313363783]) (N (L [3253,25877] [107499354433,11680630683]) (K 3 (P (L [3221,24766] [89938520489,52673910915]) (K 4 (P (L [3182,24060] [147031205163,212368535097]) (P (K 4 (F [3175,23390] [46215153493149,14283911294879] S)) (K 4 (P (L [3138,22742] [51663069039,99968852197]) (P (L [3130,22327] [47098113457,49754340795]) (M (L [3109,21823] [29919013815,94946698349]) (N (L [3095,21337] [184523805811,156462234993]) (M (L [3074,20683] [165890890673,185662622091]) (K 3 (P (L [3047,20145] [74855728425,120925651827]) (N (L [3034,19884] [213383037269,5588873799]) (P (L [3027,19628] [177058765503,74346791605]) (N (L [3014,18973] [100329422667,166973834873]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [266,289,366] [1014537261,414776124,353114453,706228906,1535781154,1888895607,1227472799,1580587252]))) (N (G [1609,4266,78141] [] (L [263,283,344] [447456910,1566099185,370276812,740553624,1782015801,61556420,2075112515,354653134])) (P (C (G [1604,4211,74218] [] (L [262,278,324] [1401937718,725309627,1438448870,786161547,146044608,1584493478,1621004630,968717307]))) (N (K 2 (G [1595,4122,70522] [13631703392] (L [259,270,302] [1692190254,1741193503,944101625,1888203250,1189117870,42483302,1385130866,238496298]))) (M (G [1582,4053,65465] [] (L [254,262,273] [590248424,2065869484,1155630139,220524085,170790667,1326420806,1891802521,956696467])) (P (K 4 (W [1577,3955,60880])) (K 4 (P (K 2 (W [1556,3830,55787])) (M (K 2 (G [1544,3742,52054] [29873703945] S)) (M (K 2 (W [1532,3657,49365])) (M (W [1520,3603,46870]) (P (K 2 (G [1517,3550,44868] [203836565809,251821368163] S)) (M (C (G [1506,3487,42966] [274302899296,111208583986,287654894096,124560578786] S)) (N (G [1498,3449,40619] [50007816962] S) (P (K 4 (G [1495,3378,37179] [208343532713,213587084001] S)) (K 4 (P (K 6 (G [1478,3243,33832] [88589926448] S)) (K 6 (P (C (E 4 (P (L [3148,31670] [25325132115]) (P (L [3138,31071] [12819283077]) (N (L [3118,29381] [15427586133]) (K 6 (P (L [3051,27637] [4782477785]) (M (L [3024,26363] [788831885]) (K 4 (P (L [2980,25456] [11225805119]) (P (L [2972,25024] [27348205071]) (N (L [2955,24327] [14932177879]) (M (L [2930,23399] [16150206997]) (K 3 (P (L [2898,22520] [16595714929]) (M (L [2874,21807] [13739161549]) (M (L [2852,21238] [9196754835]) (N (L [2837,20692] [16972354237]) (M (L [2815,19962] [15130424761]) (K 3 (P (L [2786,19365] [8042486185]) R))))))))))))))))))) S)) (N (W [1449,3118,30671]) (P (C (G [1446,3088,28818] [100804051973,124107824800,173245024009,196548796836] S)) (N (K 6 (G [1439,3003,26765] [71554433978] S)) (K 6 (P (K 2 (G [1419,2912,24451] [124731528647,330860191003] S)) (M (K 4 (G [1410,2844,23190] [89679406673,279804640169,200891653646,37682470525] S)) (K 4 (P (W [1397,2795,22139]) (P (C (W [1394,2771,21399])) (N (K 2 (G [1389,2732,20350] [33843697507] S)) (M (K 3 (W [1381,2680,19258])) (K 3 (P (K 2 (E 4 R S)) R)))))))))))))))))))))))))))))))))))) (D [263,289,338,513] [] S))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_31 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩, ⟨223,1,true⟩],285,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 4 (P (K 6 (F [51616,8678382] [] (L [3015,29619] [815418923,61025561]))) (K 6 (P (C (F [50425,8176096] [9143128139] (L [2877,26632] [666357115,966654985]))) (N (F [50100,8019366] [] (L [2840,25785] [1040829379,1267885921])) (P (C (F [49940,7867580] [147096988043,19612620537] (L [2822,25136] [132481315,184639809]))) (N (K 6 (F [49624,7439736] [] (F [2787,23469] [125337400602331,95786427551721] S))) (K 6 (P (K 2 (F [48563,6998208] [149686550393,378988016947] (L [2669,21142] [225377419,1206496953]))) (M (K 4 (F [48129,6675524] [86009612931,85791194785] (L [2621,19808] [432713299,941882321]))) (K 4 (P (F [47430,6445993] [] (L [2546,18576] [1107332011,726760217])) (P (C (F [47294,6336430] [] (J [2531,18155]))) (N (K 2 (F [47025,6159928] [] (L [2502,17450] [1125057971,921745777]))) (M (K 3 (F [46631,5924944] [] (L [2461,16504] [693155107,1261432897]))) (K 3 (P (K 2 (F [46120,5702560] [274766543421,212410497183] (L [2407,15538] [176508243,668936017]))) (M (K 2 (E 5 (P (L [5522004] [1489493783]) (N (L [5464333] [3620504051]) (M (L [5380050] [40828250857]) (K 3 (P (L [5271636] [22566620289]) (N (L [5219051] [19104340413]) (K 3 (P (L [5116967] [25713148053]) (K 4 (P (L [4994844] [40073663503]) (P (L [4971115] [21691280969]) (K 4 (P (L [4855776] [19882867587]) (P (L [4833347] [34680795421]) (M (L [4767288] [38642246107]) (N (L [4724243] [10162780247]) (M (L [4661112] [18411189581]) (K 3 (P (L [4579517] [7579049125]) (N (L [4539782] [24314537281]) (P (L [4520172] [34676610403]) (N (L [4481455] [35120840863]) (K 5 (P (L [4369185] [23581507731]) (K 3 (P (L [4297412] [19284703979]) (N (L [4262402] [15690653287]) (K 3 (P (L [4194067] [23763638399]) (N (L [4160715] [20821883291]) (M (L [4111669] [19896356049]) R))))))))))))))))))))))))))))))) (L [2368,14804] [792059339,1076724793]))) (M (C (F [45384,5377826] [] (L [2331,14189] [937946475,136173977]))) (N (K 2 (F [45146,5239579] [] (L [2306,13680] [970312883,492204465]))) (M (K 3 (F [44796,5054808] [] (L [2271,12994] [68488555,753374105]))) (K 3 (P (C (F [44343,4903542] [505360637311,493801479541] (L [2225,12351] [375358523,310979785]))) (N (K 3 (F [44121,4759672] [] (L [2203,11869] [135965971,222971025]))) (K 3 (P (K 4 (F [43687,4555200] [] (L [2160,11137] [1144008483,1130201409]))) (K 4 (P (F [43163,4425360] [] (L [2108,10561] [744185691,550114665])) (P (K 4 (F [43060,4302148] [] (L [2098,10218] [515947947,584808793]))) (K 4 (P (F [42558,4182920] [] (L [2049,9705] [625303443,515064593])) (P (K 2 (F [42459,4106694] [450118307299,532644414657] (L [2040,9484] [1016020947,994993169]))) (M (C (F [42168,4013992] [] (L [2012,9143] [800010499,1164187553]))) (N (K 2 (F [41977,3924593] [] (L [1994,8859] [355076779,87880601]))) (M (K 3 (F [41696,3804365] [] (L [1967,8472] [531093427,751409073]))) R))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_32 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩, ⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩, ⟨223,1,true⟩],285,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_31,(by simp)⟩) (C (E 4 (P (F [58642,15017009] [] (L [3892,66154] [222043803,1169827177])) (P (C (F [58385,14630305] [] (L [3858,63887] [42115627,463271897]))) (N (K 2 (F [57882,14018158] [] (L [3791,60163] [1185178051,310412001]))) (M (F [57150,13552825] [] (L [3696,56706] [573406803,1216856209])) (P (K 4 (F [56913,12904881] [] (L [3666,53547] [941643411,176840273]))) (K 4 (P (K 2 (F [55768,12101464] [] (L [3520,48213] [112666859,1239335449]))) (M (K 2 (F [55113,11549306] [] (L [3437,44938] [316317107,934178865]))) (M (K 2 (F [54480,11034096] [] (L [3359,41954] [1243941155,956806145]))) (M (F [53869,10708366] [] (L [3284,39808] [162235131,511931785])) (P (K 2 (F [53670,10399099] [186584398173,321618047743] (L [3260,38373] [298723475,740648913]))) (M (C (F [53086,10029024] [173556171111,140127910381] (L [3189,36205] [580612363,23462713]))) (N (F [52707,9816395] [] (L [3144,34933] [67684131,744525441])) (P (K 4 (E 5 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (P (L [8333556] [6554925051,72104175561]) (M (L [8185184] [163023836345,347526510579]) (K 4 (P (L [7949299] [171866495211,83361835801]) (P (L [7903745] [224734205725,303472729151]) (N (L [7814184] [279525601833,183310241731]) (M (L [7683585] [305057256591,102724521765]) (K 3 (P (L [7516095] [271817000583,98515627981]) (M (L [7395193] [152134591045,227744812279]) (M (L [7278118] [221249991115,265146368441]) (N (L [7202107] [271786021623,98174859421]) (M (L [7091020] [197908745781,8392669767]) (K 3 (P (L [6948128] [61910789357,319584760623]) (N (L [6878820] [256882155897,295666258739]) (K 3 (P (L [6744271] [213858400625,183838873051]) (K 4 (P (L [6583310] [150096847587,205329634241]) (P (L [6552035] [36060098325,35227159271]) (K 4 (P (L [6400016] [258289384519,311145773581]) (P (L [6370455] [36730183001,42598090707]) (M (L [6283387] [190187500479,284892893749]) (N (L [6226652] [216210081419,209707361785]) (M (L [6143445] [303478096585,85353761699]) (K 3 (P (L [6035901] [36383013313,38779224139]) (N (L [5983529] [120741650093,243856384111]) (P (L [5957682] [49182319143,179571588269]) (N (L [5906653] [153244096947,239949377201]) (K 5 (P (L [5758678] [183360166551,209792220541]) (K 3 (P (L [5664080] [69023473167,36390360229]) (N (L [5617937] [197281808219,1496356585]) (K 3 (P (L [5527869] [70260855955,50001570897]) (N (L [5483910] [199760849023,28765805429]) (M (L [5419267] [139179028349,85233622623]) (K 5 (P (L [5294447] [134585907073,34709288587]) (P (L [5274200] [41466753339,94700364425]) (K 8 (P (L [5098719] [67478563421,19396353023]) (M (L [5042791] [152636769123,233268771137]) (K 4 (P (L [4952256] [13628705613,149915761743]) (M (L [4899479] [229830232403,359529022609]) (M (L [4847815] [316971184337,233777726971]) (P (L [4830835] [193695020811,323475617401]) (M (L [4780601] [245551428425,171028256547]) (K 4 (P (L [4699160] [79431094779,150874197961]) (M (L [4651613] [52418876857,215173723123]) (M (L [4605020] [284804487455,241377983573]) (P (L [4589695] [263409541809,6033581467]) (M (L [4544327] [64309621527,345971914493]) (M (L [4499848] [106132435029,83155018407]) (N (L [4470675] [29291365921,322205025131]) (P (L [4456231] [123204578779,270948599657]) (K 5 (P (L [4371485] [311602425343,174721378037]) (K 4 (P (L [4303287] [209193544201,132525452387]) (P (L [4289902] [151770195459,223736460833]) (N (L [4263380] [83237605999,192745821381]) (M (L [4224206] [287820392429,274552938287]) (M (L [4185746] [94336435955,314832950897]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [3122,33266] [1244980011,968233561]))) (U 0))))))))))))))) (G [1518,3926,67340] [] (W [250,262,301])))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_33 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩],285,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 4 (P (K 6 (G [8406,43991,6222763] [] (G [1265,2570,21238] [436517069873,396899329825] S))) (K 6 (P (C (E 4 (P (F [42699,5825142] [] (L [2421,18730] [104317893])) (P (C (F [42563,5714887] [36374739197] (L [2405,18258] [101474013]))) (N (K 6 (F [42293,5404108] [] (L [2375,17047] [111901045]))) (K 6 (P (K 2 (F [41389,5083389] [27902657567] (L [2274,15357] [80453181]))) (M (K 4 (F [41019,4848996] [15903833045] (L [2234,14388] [19341261]))) (K 4 (P (F [40424,4682269] [] (L [2170,13493] [11279941])) (P (C (F [40308,4602683] [] (L [2157,13188] [47111325]))) (N (K 2 (F [40079,4474475] [] (L [2133,12675] [115605309]))) (M (K 3 (F [39742,4303786] [] (L [2097,11988] [138494157]))) (K 3 (P (K 2 (F [39307,4142250] [8794487803] (L [2051,11286] [110222813]))) (M (K 2 (F [38989,4011097] [] (L [2018,10753] [24015989]))) (M (C (F [38679,3906369] [] (L [1986,10307] [117051013]))) R))))))))))))))) (W [1226,2437,18974]))) (N (G [8241,42288,5641384] [] (G [1216,2397,18139] [45683770389,502521474279] S)) (P (C (E 4 (P (K 6 (F [41886,5300514] [] (L [2352,16720] [317748785,1711247519]))) (K 6 (P (K 2 (F [40991,4985944] [409892981023,362832085669] (L [2253,15063] [14886561,163752171]))) (M (K 4 (F [40624,4756044] [79941958749,276373225031] (L [2212,14112] [623659241,1508284303]))) (K 4 (P (F [40034,4592513] [] (L [2149,13234] [1159080077,261957035])) (P (C (F [39919,4514453] [] (L [2136,12935] [1350888093,587856095]))) (N (K 2 (F [39693,4388702] [] (L [2112,12432] [495375357,97161579]))) (M (K 3 (F [39360,4221286] [] (L [2077,11758] [1735932461,1255365911]))) (K 3 (P (K 2 (F [38928,4062846] [17515349435,192668843785] (L [2032,11070] [271332013,1200663027]))) (M (K 2 (F [38614,3934207] [16977036003] (L [1999,10547] [618511737,1451661759]))) R)))))))))))) (W [1211,2367,16934]))) (N (K 6 (G [8188,40731,4923030] [] (G [1201,2287,15530] [230555843755,245176818673] S))) (K 6 (P (K 2 (E 4 (P (L [39504,4497407] [1877775023,1792965173]) (K 4 (P (F [38931,4342769] [] (L [2089,12515] [439672911,1063890005])) (P (C (F [38819,4268954] [] (L [2077,12231] [733581623,524373821]))) (N (K 2 (F [38598,4150042] [] (L [2054,11756] [1505043119,1465426245]))) (M (K 3 (F [38274,3991729] [] (L [2020,11119] [1192504463,1800013045]))) (K 3 (P (K 2 (F [37855,3841906] [618735579529,558811476323] (L [1976,10468] [1804140239,982982549]))) R)))))))) (W [1166,2171,13587]))) (M (K 4 (E 4 (P (F [38582,4265449] [] (L [2071,12292] [1080749073,366169971])) (P (C (F [38472,4192949] [] (L [2059,12014] [707303341,98956863]))) (N (K 2 (F [38253,4076154] [] (L [2036,11547] [369799421,227103687]))) (M (K 3 (F [37932,3920660] [] (L [2002,10921] [403478865,597577571]))) R)))) (W [1153,2101,12657]))) (K 4 (P (G [7945,37913,4072115] [] (G [1130,2035,11735] [365689626041,592185031661] S)) (P (C (G [7930,37590,3935999] [] (W [1126,2012,11277]))) (N (K 2 (G [7900,37062,3742953] [] (G [1117,1972,10603] [237843217309,486345786233] S))) R)))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_34 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩],273,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩],285,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_33,(by simp)⟩) (M (C (E 4 (P (F [47291,7902729] [] (L [2821,28123] [957703361,1058004979])) (P (K 4 (F [47123,7579068] [119302084379,415192299593] (L [2801,26781] [136925309,1506178399]))) (K 4 (P (K 6 (F [46312,6986568] [] (L [2705,23844] [131215601,1443371611]))) (K 6 (P (C (F [45244,6582200] [43300572641] (L [2582,21440] [610087365,393139687]))) (N (F [44952,6456024] [] (L [2549,20758] [139818129,1537999419])) (P (C (F [44808,6333828] [401141453241,444964191667] (L [2532,20235] [1221047889,795884123]))) (N (K 6 (F [44525,5989390] [] (L [2500,18893] [1393609845,1114610307]))) (K 6 (P (K 2 (F [43573,5633937] [522203403067,500445731497] (L [2395,17020] [957323897,1053830875]))) (M (K 4 (E 5 (P (L [5374159] [231053465291,406164509337]) (P (L [5343361] [450002299069,145322169815]) (N (L [5282813] [44133111297,485464224267]) (M (L [5194521] [413674395375,279571131397]) (K 3 (P (L [5081289] [436659231031,532404323613]) (M (L [4999552] [183460382325,416496498927]) (M (L [4920404] [246759762563,45077877113]) (N (L [4869016] [408660434655,224417563477]) (M (L [4793915] [19463109909,214094208999]) (K 3 (P (L [4697312] [418454288949,332149960711]) (N (L [4650456] [515459853569,331499367099]) (K 3 (P (L [4559494] [287397226433,492089979683]) (K 4 (P (L [4450675] [90694358427,463782040481]) (P (L [4429532] [224678531629,336040239055]) (K 4 (P (L [4326759] [432512475631,486790014213]) (P (L [4306774] [219684798425,281109173811]) (M (L [4247911] [159526857207,153227722629]) (N (L [4209555] [484666455563,526627891249]) R))))))))))))))))))))))) (L [2352,15947] [442994509,134573603]))) (K 4 (P (F [42556,5189374] [] (L [2284,14954] [990693525,1420896783])) (P (C (F [42434,5101169] [] (L [2271,14616] [38928889,428217779]))) (N (K 2 (F [42193,4959075] [] (L [2245,14048] [279414537,1494104575]))) (M (K 3 (F [41839,4769901] [] (L [2208,13286] [451001997,222655971]))) (K 3 (P (K 2 (F [41381,4590869] [523845655895,531146155261] (L [2160,12509] [816247953,1081450823]))) (M (K 2 (F [41046,4445512] [31031711527] (L [2125,11918] [969556565,1188390223]))) (M (C (F [40720,4329441] [] (L [2091,11423] [1053612013,533544819]))) (N (K 2 (F [40507,4218145] [] (L [2069,11013] [877186021,172314239]))) (M (K 3 (F [40193,4069394] [] (L [2037,10461] [238503625,1044084543]))) (K 3 (P (C (F [39786,3947616] [463365381133,68033415375] (L [1996,9943] [649965209,831795971]))) R))))))))))))))))))))))))) (W [1314,2841,28529]))) (N (G [8524,46787,7471181] [] (G [1301,2791,26587] [394140114917,283573602709] S)) (P (K 4 (E 4 (P (K 6 (F [45819,6838442] [] (L [2676,23339] [530113263,990613005]))) (K 6 (P (C (F [44762,6442648] [34209218319] (L [2554,20985] [845331551,1230925581]))) (N (F [44473,6319147] [] (L [2521,20318] [612493207,283248093])) (P (C (F [44331,6199542] [256284445119,285864351589] (L [2505,19806] [1525047967,640084677]))) (N (K 6 (F [44050,5862406] [] (L [2474,18493] [1537559711,777713861]))) (K 6 (P (K 2 (F [43108,5514489] [132187786469,382672238615] (L [2369,16660] [63000695,693007645]))) (M (K 4 (F [42723,5260219] [330325552439,361313244541] (L [2327,15608] [472670199,358739301]))) (K 4 (P (F [42103,5079352] [] (L [2260,14637] [1556910975,990577765])) (P (C (F [41982,4993017] [] (L [2247,14306] [1495216031,311933381]))) (N (K 2 (F [41744,4853936] [] (L [2221,13750] [232455311,943464125]))) (M (K 3 (F [41393,4668772] [] (L [2184,13004] [891984599,130564813]))) (K 3 (P (K 2 (F [40940,4493537] [384809648921,76416031635] (L [2137,12243] [1136459223,1206241381]))) (M (K 2 (F [40609,4351261] [24989586057] (L [2102,11665] [807946967,819695157]))) (M (C (F [40286,4237651] [] (L [2069,11181] [144197999,1586177989]))) (N (K 2 (F [40075,4128714] [] (L [2047,10779] [1062519943,392909301]))) (M (K 3 (F [39765,3983117] [] (L [2016,10239] [663634479,845802085]))) R)))))))))))))))))))) (W [1295,2723,24164]))) (U 0)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_35 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,false⟩],213,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩, ⟨223,1,false⟩],225,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,true⟩],273,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_32,(List.forall_mem_cons.mpr ⟨node_34,(by simp)⟩)⟩) (K 5 (E 3 (P (U 0) (N (G [9153,57868,14372502] [] (G [1500,3840,63314] [4262668359,46889351949] (W [245,254,278]))) (P (C (G [9126,57118,13650870] [] (G [1491,3774,59610] [] (L [243,249,260] [1539423,5570665])))) (N (K 2 (G [9073,55911,12971159] [] (G [1474,3662,55670] [16127047453,177397521983] S))) (M (G [8997,54975,12040956] [] (G [1449,3556,50380] [212984178683,61552724175] S)) (P (K 4 (G [8972,53645,11197621] [] (W [1441,3455,46463]))) (K 4 (P (K 2 (G [8851,51948,10260937] [] (G [1403,3278,40880] [95791131929,334959371255] S))) (M (K 2 (G [8782,50749,9574332] [] (G [1381,3165,37254] [80844944977,135848749431] S))) (M (K 2 (G [8714,49604,9079717] [] (G [1360,3058,34523] [300187349999,146195466773] S))) (M (G [8649,48866,8620814] [] (G [1339,2979,32047] [234990953755,108984947021] S)) (P (K 2 (E 4 (P (C (F [48155,8252666] [4243159351,46674752861] (L [2893,29793] [762896219,665026569]))) (N (F [47812,8077697] [] (L [2852,28746] [433064403,127609329])) (P (K 4 (F [47642,7746870] [170266431289,117394550131] (L [2832,27374] [1022118875,425743049]))) (K 4 (P (K 6 (F [46822,7141252] [] (L [2735,24372] [1139598427,172651753]))) (K 6 (P (C (F [45742,6727932] [9092192731] (L [2610,21915] [76368427,840052697]))) (N (F [45447,6598962] [] (L [2577,21218] [638105203,837691761])) (P (C (F [45302,6474060] [301048069083,400058522601] (L [2560,20683] [1213615827,986843153]))) (N (K 6 (F [45015,6121996] [] (L [2528,19312] [1057201163,811648217]))) (K 6 (P (K 2 (F [44053,5758673] [349246110249,250275773507] (L [2421,17397] [289444187,93153321]))) (M (K 4 (F [43659,5493144] [164425914515,241683562513] (L [2378,16300] [56858979,625448769]))) (K 4 (P (F [43025,5304268] [] (L [2309,15286] [443933211,247166217])) (P (C (F [42901,5214110] [] (L [2296,14940] [695657419,1470766137]))) (N (K 2 (F [42658,5068870] [] (L [2270,14359] [439734947,200985313]))) (M (K 3 (F [42300,4875507] [] (L [2232,13580] [844100275,12904817]))) (K 3 (P (K 2 (F [41836,4692512] [187955994285,361431466863] (L [2183,12786] [133168995,1464858945]))) (M (K 2 (F [41498,4543937] [50314479037] (L [2148,12182] [909049915,727350857]))) (M (C (F [41169,4425296] [] (L [2114,11676] [1043185691,657478025]))) (N (K 2 (F [40953,4311535] [] (L [2092,11257] [781006531,864240001]))) (M (K 3 (F [40636,4159491] [] (L [2060,10692] [169400603,318040265]))) (K 3 (P (C (F [40224,4035018] [128948823695,188325431717] (L [2018,10163] [752995275,556116185]))) R)))))))))))))))))))))))))) (W [1333,2925,30452]))) (U 1))))))))))))) (E 3 (Z 3 2 [953,1546,4037,71170] []) (D [250,259,277,337] [94032837097,22555304595] S)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_36 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨223,1,true⟩],279,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (N (G [8369,45511,7069144] [] (G [1277,2714,25157] [62246024761,209003569987] S)) (P (K 4 (E 4 (P (K 6 (F [44569,6470454] [] (L [2603,22083] [256940963,1121473601]))) (K 6 (P (C (F [43541,6095959] [26687988611] (L [2485,19856] [166930483,131358321]))) (N (F [43260,5979103] [] (L [2453,19225] [1679075835,1421064265])) (P (C (F [43121,5865934] [470334982723,355702430561] (L [2437,18741] [979766107,548165225]))) (N (K 6 (F [42849,5546941] [] (L [2406,17498] [15341331,168754641]))) (K 6 (P (K 2 (F [41933,5217745] [557928721633,477024324523] (L [2304,15763] [227941187,802476065]))) (M (K 4 (F [41558,4977158] [160689715451,38841600073] (L [2263,14769] [51869579,570565369]))) (K 4 (P (F [40954,4806023] [] (L [2198,13850] [1138107939,585048385])) (P (C (F [40837,4724334] [] (L [2185,13536] [1029220051,1092158609]))) (N (K 2 (F [40605,4592737] [] (L [2161,13010] [1481812139,956040601]))) (M (K 3 (F [40264,4417538] [] (L [2125,12305] [1408910235,154119657]))) (K 3 (P (K 2 (F [39823,4251732] [212729859141,457844251383] (L [2078,11585] [347373323,411352569]))) (M (K 2 (F [39501,4117112] [34590034197] (L [2045,11037] [797917699,252709729]))) (M (C (F [39187,4009616] [] (L [2012,10579] [1365129443,1377407937]))) R)))))))))))))))))) (W [1271,2649,22863]))) (K 4 (P (K 6 (G [8253,42791,5887905] [] (G [1242,2499,20095] [12761452673,140375979403] S))) (K 6 (P (C (E 4 (P (F [41535,5511681] [] (L [2355,17722] [116471361])) (P (C (F [41402,5407359] [13995440985] (L [2340,17275] [137617889]))) (N (K 6 (F [41140,5113304] [] (L [2310,16130] [7420745]))) (K 6 (P (K 2 (F [40260,4809843] [35830055379] (L [2212,14531] [94536921]))) (M (K 4 (F [39900,4588064] [10557738497] (L [2173,13614] [76218161]))) (K 4 (P (F [39321,4430308] [] (L [2110,12767] [60003257])) (P (C (F [39208,4355005] [] (L [2098,12478] [160088521]))) (N (K 2 (F [38985,4233696] [] (L [2075,11993] [123934481]))) (M (K 3 (F [38658,4072193] [] (L [2040,11343] [8947361]))) (K 3 (P (K 2 (F [38235,3919349] [32725759679] (L [1995,10679] [95583025]))) R))))))))))))) (W [1204,2370,17953]))) (N (G [8090,41134,5337811] [] (G [1194,2332,17163] [50502006921,555522076131] S)) (P (C (E 4 (P (K 6 (F [40743,5015285] [] (L [2288,15821] [570988169,625960963]))) (K 6 (P (K 2 (F [39872,4717642] [516525891475,49495545809] (L [2191,14252] [472799673,1430857139]))) (M (K 4 (F [39516,4500114] [279153171841,522205947787] (L [2152,13353] [1085643249,632257947]))) (K 4 (P (F [38942,4345382] [] (L [2090,12522] [1267574937,748536883])) (P (C (F [38831,4271523] [] (L [2078,12239] [1353665801,1695536387]))) (N (K 2 (F [38610,4152539] [] (L [2055,11763] [34909713,384006843]))) (M (K 3 (F [38286,3994131] [] (L [2020,11125] [82075745,902833195]))) R))))))))) (W [1189,2302,16023]))) (N (K 6 (G [8039,39620,4658113] [] (G [1179,2225,14694] [387512700625,26566662763] S))) (K 6 (P (K 2 (E 4 (P (K 4 (F [38426,4255395] [434841414219,67757895353] (L [2093,12627] [1863990683,573645353]))) (K 4 (P (F [37869,4109077] [] (L [2032,11841] [683175795,1535858097])) (P (C (F [37760,4039235] [] (L [2021,11573] [1300727843,356829761]))) (N (K 2 (F [37545,3926721] [] (L [1998,11123] [1198227003,1222345737]))) R))))) (W [1145,2112,12856]))) (M (K 4 (E 4 (P (F [37530,4035919] [] (L [2014,11630] [851176321,1246764555])) (P (C (F [37422,3967319] [] (L [2003,11367] [803450225,721777499]))) (N (K 2 (F [37210,3856809] [] (L [1980,10925] [410992185,462826547]))) R))) (W [1131,2044,11976]))) (K 4 (P (G [7800,36879,3852987] [] (G [1110,1979,11103] [417875821953,247144655787] S)) R)))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_37 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨223,1,true⟩],253,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨223,1,true⟩],279,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_36,(by simp)⟩) (M (K 2 (G [8621,49365,9059121] [] (G [1356,3079,35249] [256584564489,36102917267] S))) (M (K 2 (G [8555,48251,8591122] [] (E 4 (P (L [2975,32665] [182839750397,343987617951]) (P (L [2964,31722] [226093921479,402971090749]) (M (L [2932,30593] [1504841125,16553252375]) (N (L [2911,29944] [330780056273,304081346171]) (P (L [2900,28718] [117826930427,45659007385]) (K 4 (P (L [2850,26473] [325768157909,248950464167]) (K 6 (P (L [2785,24941] [335350793587,354359456625]) (N (L [2767,24463] [121961279135,91136843173]) (P (L [2758,24000] [117186966721,38619406619]) (N (L [2740,22694] [195915071101,71003736591]) (K 6 (P (L [2682,21348] [371479423771,334961979545]) (M (L [2658,20363] [267155812905,21027078227]) (K 4 (P (L [2619,19663] [37236925835,409606184185]) (P (L [2612,19329] [136150840173,247222014591]) (N (L [2597,18790] [335339242969,354232399827]) (M (L [2575,18074] [293742529487,313480960629]) (K 3 (P (L [2547,17395] [165816458615,156731408349]) (M (L [2526,16844] [226844363621,411225954311]) (M (L [2506,16405] [268343684443,34093665145]) (N (L [2493,15983] [237245780071,108829126157]) (M (L [2474,15419] [23573011781,259303129591]) R)))))))))))))))))))))))))) S))) (M (G [8491,47533,8156914] [] (G [1315,2898,30323] [365319925105,94426615403] S)) (P (K 2 (E 4 (P (C (F [46842,7808576] [341699411147,127257504953] (L [2814,28189] [473151839,306150421]))) (N (F [46507,7643023] [] (L [2774,27199] [56597399,622571389])) (P (K 4 (F [46343,7329998] [285873585253,362250186839] (L [2754,25901] [1275562623,968469365]))) (K 4 (P (K 6 (F [45545,6756969] [] (L [2660,23061] [286305535,1516520949]))) (K 6 (P (C (F [44494,6365890] [34424496415] (L [2539,20735] [1246549071,649320293]))) (N (F [44207,6243861] [] (L [2506,20076] [306305271,103678109])) (P (C (F [44066,6125680] [59079286239,137160408725] (L [2490,19570] [611307735,193025341]))) (N (K 6 (F [43787,5792562] [] (L [2459,18273] [135905199,1494957189]))) (K 6 (P (K 2 (F [42851,5448789] [448961630613,59652207975] (J [2355,16461]))) (M (K 4 (F [42468,5197548] [271278870903,224568088093] (L [2313,15422] [112115015,1233265165]))) (K 4 (P (F [41851,5018836] [] (L [2246,14463] [1385653247,546626293])) (P (C (F [41731,4933530] [] (L [2233,14136] [556889583,1227265605]))) (N (K 2 (F [41494,4796106] [] (L [2208,13586] [1399986279,704289645]))) (M (K 3 (F [41146,4613148] [] (L [2171,12849] [298679447,19794045]))) (K 3 (P (K 2 (F [40695,4440000] [424248927561,460542528035] (L [2124,12098] [604296391,115900557]))) (M (K 2 (F [40366,4299420] [37359882969] (L [2090,11526] [69993759,769931349]))) (M (C (F [40046,4187164] [] (L [2057,11047] [795497407,586271797]))) (N (K 2 (F [39836,4079524] [] (L [2035,10651] [522714279,851337261]))) R))))))))))))))))))))))) (W [1308,2845,28813]))) (M (C (E 4 (P (F [46001,7477470] [] (L [2744,26610] [851376597,1020850247])) (P (K 4 (F [45838,7171226] [155465394047,288251923189] (L [2724,25340] [814713869,617560239]))) (K 4 (P (K 6 (F [45049,6610609] [] (L [2631,22561] [1481371725,1275362799]))) (K 6 (P (C (F [44010,6228001] [22792661965] (L [2511,20286] [81865309,900518399]))) (N (F [43726,6108614] [] (L [2479,19641] [1019911029,1205870535])) (P (C (F [43586,5992994] [140329957645,495586418703] (L [2463,19146] [1466715413,1114143367]))) (N (K 6 (F [43310,5667091] [] (L [2432,17877] [547932989,1020687487]))) (K 6 (P (K 2 (F [42384,5330765] [443035809423,440905823269] (L [2329,16105] [219181965,742143151]))) (M (K 4 (F [42005,5084966] [217057347669,131334181031] (L [2288,15088] [1421567141,617512375]))) (K 4 (P (F [41396,4910125] [] (L [2222,14150] [233516749,899825775])) (P (C (F [41277,4826667] [] (L [2209,13829] [1066640541,51036703]))) (N (K 2 (F [41042,4692219] [] (L [2184,13292] [775941093,191059703]))) (M (K 3 (F [40698,4513224] [] (L [2147,12571] [151039765,1661437415]))) (K 3 (P (K 2 (F [40252,4343827] [487394680043,448222162457] (L [2101,11836] [914246757,43563543]))) (M (K 2 (F [39927,4206292] [2554267739] (L [2067,11276] [821832685,695867215]))) (M (C (F [39609,4096467] [] (L [2034,10808] [130279661,1433076271]))) (N (K 2 (F [39402,3991159] [] (L [2013,10420] [777998405,213690135]))) R)))))))))))))))))))))) (W [1289,2763,26994]))) (U 0)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_38 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],273,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (M (C (E 3 (P (G [7785,40834,5691044] [] (G [1188,2435,20252] [584050290641,520742872821,476427680347,413120262527] S)) (P (K 4 (E 4 (P (K 6 (F [39989,5209066] [] (L [2336,17778] [74138717,815525887]))) (K 6 (P (C (F [39067,4907577] [23350177577] (L [2229,15985] [1660391469,1337313167]))) (N (F [38815,4813502] [] (L [2201,15477] [609600125,357979003])) (P (C (F [38691,4722394] [477207946921,598596091579] (L [2186,15087] [138829877,1527128647]))) (N (K 6 (F [38446,4465587] [] (L [2159,14087] [1083174257,1335546207]))) (K 6 (P (K 2 (E 5 (P (L [4200567] [542344384499,346026556145]) (K 4 (P (L [4079514] [401201454201,198394741203]) (P (L [4056135] [60750456927,668255026197]) (N (L [4010173] [479952191507,362182642401]) R))))) (L [2068,12690] [526744481,1562441043]))) (M (K 4 (F [37287,4006881] [225281497905,332600115219] (L [2031,11889] [1246118449,1012058195]))) R))))))))) (G [1183,2377,18406] [95377446582] S))) (K 4 (P (K 6 (G [7677,38394,4740083] [] (G [1155,2243,16177] [314640744487,252109022742,529230734182,466699012437] S))) (K 6 (P (C (E 4 (P (F [37267,4437202] [] (L [2113,14267] [164486247])) (P (C (F [37147,4353217] [14123463331] (L [2099,13908] [163089319]))) (N (K 6 (F [36912,4116486] [] (L [2073,12985] [159757179]))) R))) (G [1120,2126,14453] [210148200426] S))) (N (G [7526,36908,4297227] [] (G [1110,2092,13817] [251526853280,598031859241,189956305362,536461311323] S)) (P (C (E 4 (P (K 6 (F [36557,4037576] [] (L [2053,12736] [1393047447,1287230193]))) R) (G [1106,2066,12899] [49825614103] S))) R)))))))) (E 3 (Z 3 2 [831,1194,2453,20545] []) S))) (N (E 3 (Z 3 2 [3381,7730,39704,5134916] []) (E 3 (P (Z 3 2 [1180,2368,18273] [3033576127,4246498109,3637918498]) (K 4 (P (K 6 (G [1166,2274,16628] [80036820733] S)) (K 6 (P (Z 3 2 [1148,2207,15565] [3086958634,2309664105,4225126075]) (N (W [1143,2186,15074]) (P (C (G [1141,2165,14164] [548859182062,35951730641,543799742830,30892291409] S)) R))))))) S)) (P (K 4 (E 3 (P (K 6 (G [7623,37985,4639586] [] (G [1147,2219,15834] [277721685487,432381063181] S))) (K 6 (P (C (E 4 (P (F [36870,4343127] [] (L [2090,13965] [168693677])) (P (C (F [36752,4260923] [56973511877] (L [2077,13613] [203811565]))) (N (K 6 (F [36519,4029211] [] (L [2051,12710] [159371645]))) R))) (W [1112,2104,14146]))) (N (G [7473,36514,4206120] [] (G [1102,2070,13524] [19248667519,211735342709] S)) (P (C (E 4 (P (K 6 (F [36167,3951974] [] (L [2031,12466] [2097138105,1559669247]))) R) (W [1098,2044,12626]))) R))))) (E 3 (Z 3 2 [822,1161,2258,16394] []) S))) (K 4 (P (K 6 (E 3 (Z 3 2 [3346,7418,36235,4194897] []) (E 3 (P (C (G [1116,2116,14317] [5111442527] S)) (N (W [1112,2096,13865]) (P (Z 3 2 [1109,2076,13027] [2055622130,2577498798,4143128802]) R))) S))) (K 6 (P (C (E 3 (P (G [7272,35058,3877303] [] (G [1073,1987,12467] [34955233923] S)) R) (E 3 (Z 3 2 [790,1078,2000,12629] []) S))) R))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_39 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],253,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],273,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_38,(by simp)⟩) (M (K 2 (E 3 (Z 3 2 [3457,8160,44946,7454554] []) (E 3 (P (K 2 (W [1283,2803,29006])) (M (W [1273,2761,27540]) (P (K 2 (G [1270,2721,26363] [235058426649,168930245899] S)) (M (C (G [1261,2672,25246] [456549738167,82002558567,313823988974,433281265501] S)) (N (G [1255,2644,23867] [8203613575] S) (P (K 4 (G [1252,2589,21846] [264323303617,384224225757] S)) (K 4 (P (K 6 (G [1238,2486,19879] [168488519917] S)) (K 6 (P (C (G [1219,2413,18608] [39514429315] S)) (N (W [1213,2390,18021]) (P (C (G [1211,2367,16933] [41089528778,451984816558,181635261803,34554293382] S)) (N (K 6 (G [1206,2302,15727] [51758496347] S)) R))))))))))))) S))) (M (K 2 (D [3437,8037,43770,6916319] [] (E 3 (P (W [1254,2698,26297]) (P (K 2 (G [1251,2659,25174] [73959933041,307429909539] S)) (M (C (G [1242,2611,24107] [417453436949,453636030335,272046256900,308228850286] S)) (N (G [1236,2584,22790] [51039769535] S) (P (K 4 (G [1233,2530,20860] [395820727103,126359277221] S)) (K 4 (P (K 6 (G [1219,2429,18982] [92858487478] S)) (K 6 (P (Z 3 2 [1200,2358,17769] [2614929403,3569943860,2713447864]) (N (W [1195,2335,17209]) (P (C (G [1192,2313,16169] [111690324719,60030210671,257580803085,205920689037] S)) (N (Z 3 2 [1187,2249,15017] [1910226310,2964252718,2404792575]) R)))))))))))) S))) (M (D [3418,7957,42649,6473280] [] (E 3 (P (Z 3 2 [1232,2600,24064] [3744132491,3372091296,2255967711]) (M (L [1223,2553,23043] [3831679757,3678506727,3555968303,3218987637,2790103153,2453122487,2177411033,1840430367]) (N (G [1217,2526,21785] [84349921711] S) (P (K 4 (G [1215,2474,19940] [374639807049,251446602353] S)) (K 4 (P (K 6 (G [1201,2375,18145] [86900822303] S)) (K 6 (P (C (G [1182,2305,16985] [15686489043] S)) (N (W [1177,2283,16449]) (P (C (G [1174,2261,15455] [265574247793,476544773191,501985543343,101763080608] S)) (N (K 6 (G [1169,2199,14355] [127994854361] S)) R))))))))))) S)) (P (K 2 (E 3 (P (C (E 4 (P (F [41729,6153047] [] (L [2489,21896] [409826645,455151111])) (P (K 4 (F [41581,5901045] [312189712911,556498033381] (L [2471,20851] [1955264173,1243195983]))) (K 4 (P (L [40865,5439726] [2011295233,1859537643]) (K 6 (P (C (F [39922,5124886] [21465171005] (L [2278,16693] [1450749437,1772946863]))) (N (F [39665,5026646] [] (L [2249,16162] [619328677,733202471])) (P (C (F [39538,4931504] [4841555101,53257106111] (L [2234,15755] [1381555701,1011815767]))) (N (K 6 (F [39288,4663326] [] (L [2206,14710] [1822829821,1812889103]))) (K 6 (P (K 2 (F [38448,4386570] [608882938015,642616994069] (L [2113,13252] [1386477597,1065956623]))) (M (K 4 (F [38104,4184308] [151701533029,298822472727] (L [2075,12416] [450152917,898740103]))) (K 4 (P (L [37551,4040435] [1797577839,1535117301]) (P (C (F [37443,3971759] [] (L [2004,11380] [469957821,1116594047]))) R))))))))))))))) (W [1208,2507,22213]))) (N (G [7842,41284,5817045] [] (G [1197,2462,20701] [346748381345,348398220283] S)) (P (K 4 (E 4 (P (K 6 (F [40430,5324396] [] (L [2361,18172] [353878675,1822457649]))) (K 6 (P (C (F [39497,5016232] [36178758163] (L [2254,16339] [602901827,421296769]))) (N (F [39242,4920074] [] (L [2225,15820] [149975467,1649730137])) (P (C (F [39117,4826949] [285860100115,544280134609] (L [2211,15421] [542902443,1831511321]))) (N (K 6 (F [38869,4564457] [] (L [2183,14398] [421542883,496556161]))) (K 6 (P (K 2 (F [38038,4293569] [23478523409,258263757499] (L [2090,12971] [871495827,1305622993]))) (M (K 4 (F [37698,4095595] [345017747147,296544077177] (L [2053,12153] [1011505435,775520905]))) (K 4 (P (F [37151,3954772] [] (L [1994,11397] [1947137939,716439569])) R))))))))))) (W [1191,2403,18814]))) (K 4 (P (K 6 (G [7733,38817,4845029] [] (G [1164,2267,16535] [58342588985,13832181483] S))) (K 6 (P (C (E 4 (P (F [37677,4535443] [] (L [2136,14583] [17469329])) (P (C (F [37556,4449598] [33245861513] (L [2122,14215] [67743345]))) (N (K 6 (F [37319,4207626] [] (L [2096,13273] [157136089]))) (K 6 (P (K 2 (F [36521,3957915] [63857941731] (L [2007,11957] [85013801]))) R))))) (W [1128,2150,14773]))) (N (G [7581,37314,4392369] [] (G [1119,2115,14123] [159161954729,336144381395] S)) (P (C (E 4 (P (K 6 (F [36959,4126969] [] (L [2075,13018] [274103065,726242019]))) (K 6 (P (L [36169,3882045] [1583010355,1390872033]) R))) (W [1114,2089,13185]))) R))))))))) (E 3 (Z 3 2 [840,1217,2534,22704] []) S))) (U 0))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_40 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],229,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],253,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_39,(by simp)⟩) (P (C (D [3558,8829,53668,11951592] [] (E 3 (Z 3 2 [914,1443,3546,52190] []) S))) (N (K 2 (E 3 (Z 3 2 [3543,8704,52315,10904042] []) (E 3 (P (W [1414,3427,46798]) (P (K 4 (W [1410,3344,43520])) (K 4 (P (K 2 (W [1391,3238,39880])) (M (K 2 (G [1380,3163,37211] [21083615737] S)) (M (K 2 (W [1370,3092,35289])) (M (W [1359,3046,33505]) (P (K 2 (G [1356,3002,32074] [75446926657,35029301883] S)) (M (C (G [1346,2948,30714] [67113382376,332036625633,395619721762,254332384516] S)) (N (G [1340,2916,29037] [90179152878] S) (P (K 4 (G [1337,2856,26578] [66093214385,312047642901] S)) (K 4 (P (K 6 (G [1321,2742,24185] [7621491203] S)) (K 6 (P (C (G [1301,2662,22640] [18108858793] S)) (N (W [1295,2636,21925]) (P (C (G [1292,2611,20601] [453915338699,404934830799,370648475269,321667967369] S)) (N (K 6 (E 4 (Z 3 2 [1287,2539,19133] []) S)) (K 6 (P (K 2 (G [1269,2462,17479] [36113854535,397252399885] S)) (M (K 4 (G [1261,2405,16578] [174374899383,436478106774,175456616016,437559823407] S)) R))))))))))))))))))))) S))) (M (D [3520,8607,50404,9885765] [] (E 3 (P (K 4 (W [1386,3260,41363])) (K 4 (P (K 2 (W [1368,3157,37903])) (M (K 2 (G [1357,3084,35366] [20957745131] S)) (M (Z 3 2 [1347,3014,33539] [3050384483,2990115093,2809306923]) (M (W [1337,2970,31844]) (P (K 2 (E 4 (P (L [2926,30484] [98125353645,243117001087]) (N (L [2905,29838] [373498500489,345305004843]) (P (L [2895,28616] [29557704795,325134752745]) (K 4 (P (L [2845,26379] [342503884805,4364232319]) (K 6 (P (L [2780,24852] [356848596179,162156057433]) (N (L [2762,24375] [56474955743,203093568669]) (P (L [2753,23914] [96190541761,221834070363]) (N (L [2735,22614] [381205219333,11947967623]) (K 6 (P (L [2677,21272] [308236139051,45549973529]) (M (L [2653,20291] [284137085633,198591330435]) (K 4 (P (L [2614,19593] [354272937323,133823810017]) (P (L [2607,19260] [59910483645,240884375591]) (N (L [2592,18723] [200187935377,111412566627]) (M (L [2570,18009] [16312102479,179433127269]) (K 3 (P (L [2542,17333] [148117804775,374903019013]) (M (L [2522,16784] [340788253877,403623236615]) R))))))))))))))))))))) S)) (M (C (G [1324,2874,29191] [139039613439,247372484166,365940935797,46919385303] S)) (N (G [1317,2843,27597] [30776429766] S) (P (K 4 (G [1314,2784,25260] [182480758951,260976756709] S)) (K 4 (P (K 6 (G [1299,2673,22986] [42569437234] S)) (K 6 (P (C (G [1279,2595,21517] [34393406945] S)) (N (W [1273,2570,20838]) (P (C (G [1271,2545,19579] [364881699191,152136438917,292831925639,80086665365] S)) (N (K 6 (G [1265,2475,18185] [139941572910] S)) (K 6 (P (K 2 (G [1247,2400,16613] [194807052487,101414730661] S)) (M (K 4 (E 4 R S)) R)))))))))))))))))))) S)) (P (K 4 (D [3513,8467,48607,8983642] [] (E 3 (Z 3 2 [891,1360,3131,37276] []) S))) (K 4 (P (K 2 (D [3478,8288,46530,8048542] [] (E 3 (P (K 2 (G [1313,2936,32065] [90846218702] S)) (M (K 2 (W [1303,2870,30409])) (M (W [1294,2828,28872]) (P (K 2 (G [1290,2786,27639] [289810361017,421431172835] S)) (M (C (G [1281,2736,26467] [432632536293,46444308893,247363908746,332427040379] S)) (N (G [1275,2707,25022] [57822758516] S) (P (K 4 (G [1272,2651,22902] [75205875837,345842382533] S)) (K 4 (P (K 6 (G [1257,2545,20840] [112800374696] S)) (K 6 (P (C (G [1238,2471,19509] [8267841157] S)) (N (W [1233,2447,18893]) (P (C (G [1230,2424,17752] [502129036887,200652256967,521895225902,220418445982] S)) (N (K 6 (G [1225,2357,16487] [103575806760] S)) R)))))))))))))) S))) (U 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_41 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],183,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨193,1,false⟩],195,4⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨197,1,false⟩],199,4⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨211,1,false⟩],213,4⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨223,1,true⟩],253,4⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],229,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_29,(List.forall_mem_cons.mpr ⟨node_30,(List.forall_mem_cons.mpr ⟨node_35,(List.forall_mem_cons.mpr ⟨node_37,(List.forall_mem_cons.mpr ⟨node_40,(by simp)⟩)⟩)⟩)⟩)⟩) (K 4 (P (D [3723,9988,71119,25416873] [] (E 3 (P (C (G [1734,5146,133072] [69272874627,190001507940,102911517372,32973446366] (L [300,370,689] [1163513620,141025416,502416529,1004833058,1286883890,1789300419,1128203328,1630619857]))) (N (G [1722,5067,121720] [] (L [296,361,617] [1899777200,752311819,620593965,1241187930,780175441,1400769406,121586171,742180136])) (P (K 5 (G [1716,4896,107528] [] (L [294,347,540] [263552327,1905251208,466719735,933439470,812669632,1279389367,1482556775,1949276510]))) (K 5 (P (K 5 (G [1683,4625,94265] [49724992953,130260063559] (Z 3 2 [282,318,446] [2768198,9688693,30450178]))) (K 5 (P (C (G [1652,4459,86855] [78252580281,200324644419] (L [272,298,389] [1223545098,351135589,832589658,1665179316,401814367,1234404025,843448585,1676038243]))) (N (G [1643,4401,83128] [] (L [269,292,366] [75823177,1248199183,1399845537,834054947,1364817186,799026596,157412829,1557258366])) (P (C (G [1638,4343,78954] [] (L [267,287,344] [1620820451,758781261,69149909,138299818,1655862340,1725012249,173341707,242491616]))) (N (K 2 (G [1628,4252,75023] [6264538334] (L [264,278,321] [1026961465,645910937,734197740,1468395480,794581227,1528778967,1236015242,4576855]))) (M (G [1615,4180,69642] [] (L [260,270,291] [375800844,1315302954,101268515,202537030,867506811,968775326,694242997,795511512])) (P (K 4 (G [1610,4079,64765] [] (L [258,262,268] [754452128,674946321,218214450,436428900,1786321542,38899865,1468298314,1686512764]))) (K 4 (P (K 2 (W [1588,3950,59347])) (M (K 2 (G [1576,3859,55376] [45183455361] S)) (M (K 2 (W [1564,3772,52515])) (M (W [1552,3716,49861]) (P (K 2 (G [1548,3662,47732] [191759763073,238071800899] S)) (M (C (G [1537,3596,45708] [128622845867,48734196272,129423852382,49535202787] S)) (N (G [1530,3558,43212] [64569241558] S) (P (K 4 (G [1526,3484,39552] [75761719931,275138259173] S)) (K 4 (P (K 6 (G [1509,3345,35991] [95535132676] S)) (K 6 (P (C (G [1485,3247,33691] [15268487329] S)) (N (W [1479,3216,32628]) (P (C (G [1476,3185,30657] [50294529100,244634948161,288091779922,173827327044] S)) (N (K 6 (G [1469,3097,28473] [85052998560] S)) (K 6 (P (K 2 (G [1448,3004,26012] [57066982017,301441205105] S)) (M (K 4 (G [1440,2934,24670] [92604785328,22075122219,5923608589,267586450943] S)) (K 4 (P (W [1426,2883,23552]) (P (C (W [1423,2858,22765])) (N (K 2 (G [1418,2818,21648] [70727138455] S)) (M (K 3 (W [1410,2764,20487])) (K 3 (P (K 2 (G [1399,2712,19406] [349967312473,232869963523] S)) (M (K 2 (G [1392,2668,18595] [9742210847] S)) R))))))))))))))))))))))))))))))))))))))) (D [269,301,372,696] [] S))) (P (U 0) (N (U 1) (P (K 5 (D [3685,9563,62631,17280880] [] (E 3 (Z 3 2 [981,1638,4439,86838] []) (D [261,280,314,436] [] S)))) (K 5 (P (U 2) (K 5 (P (C (E 3 (P (G [8986,56290,13599094] [] (G [1473,3736,59907] [168017570625,294684148795] (W [241,247,263]))) (P (C (G [8959,55560,12916294] [] (G [1464,3671,56403] [] (L [239,242,246] [2393485,2315983])))) (N (K 2 (G [8908,54385,12273159] [] (G [1447,3562,52674] [63694695625,46028917827] S))) (M (G [8833,53475,11393012] [] (G [1423,3459,47669] [273353211961,252140285427] S)) (P (K 4 (G [8808,52181,10595058] [] (W [1415,3361,43962]))) (K 4 (P (K 2 (G [8689,50531,9708779] [] (G [1377,3189,38680] [299770681137,259770890395] S))) (U 3)))))))) (E 3 (Z 3 2 [927,1481,3769,60982] []) (D [239,244,252,273] [] S)))) (N (D [3566,8906,55069,12688694] [] (E 3 (P (C (G [1460,3655,55897] [] (L [238,241,244] [44976487,1544479426,1634432400,494741357,809576766,2444009166,1259341636,119650593]))) (N (K 2 (G [1451,3577,53114] [34800827631] S)) (M (W [1439,3517,49305]) (P (K 4 (W [1435,3432,45851])) (K 4 (P (K 2 (W [1416,3324,42016])) (M (K 2 (G [1405,3247,39204] [107779971177] S)) (M (K 2 (W [1394,3174,37179])) (M (W [1383,3127,35300]) (P (K 2 (G [1380,3081,33792] [91906595201,256410970715] S)) (M (C (G [1370,3026,32359] [177465972701,24109906826,109562240002,341809332704] S)) (N (G [1363,2993,30592] [7285171228] S) (P (K 4 (G [1360,2931,28001] [245379735171,335623913445] S)) (K 4 (P (K 6 (G [1344,2815,25480] [81935475392] S)) (K 6 (P (C (G [1324,2732,23852] [2660330149] S)) (N (W [1318,2706,23100]) (P (C (G [1315,2680,21704] [228649979587,337462872702,195863207607,304676100722] S)) (N (K 6 (G [1310,2606,20158] [27416904609] S)) (K 6 (P (K 2 (G [1291,2527,18415] [404923284149,309615701797] S)) (M (K 4 (G [1283,2468,17466] [79759908212,408532128465,29197762215,357969982468] S)) (K 4 (P (W [1271,2426,16674]) R))))))))))))))))))))))))) (D [236,239,242,246] [] S))) (U 4))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem box_1 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,false⟩],181,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩, ⟨193,1,true⟩],265,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨181,1,true⟩],195,4⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩],183,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_14,(List.forall_mem_cons.mpr ⟨node_23,(List.forall_mem_cons.mpr ⟨node_41,(by simp)⟩)⟩)⟩) (E 2 (P (K 4 (E 3 (P (G [10204,74196,27944518] [] (G [1771,5368,146306] [28981716520,139925994163,163925122246,95996512332] (W [307,388,766]))) (P (C (E 4 (P (F [73057,26821120] [] V) (P (K 5 (F [72689,25041520] [] (F [5152,125836] [] (L [365,632] [413743497,766231483])))) (K 5 (P (K 5 (F [70592,22346469] [140537400697,141696076603] (L [4859,105907] [814043665,438349601]))) (K 5 (P (C (F [68666,20771387] [76285509509,203269511287] (L [4598,93145] [516059265,945468185]))) (N (F [68058,20227158] [] (L [4517,89106] [449333217,211481657])) (P (C (F [67761,19706287] [] (L [4477,86053] [787563541,147068237]))) (N (K 2 (F [67176,18881757] [] (L [4400,81037] [838839549,711104325]))) (M (F [66328,18254976] [] (L [4290,76380] [230661663,644804801])) (P (K 4 (F [66052,17382228] [] (L [4254,72125] [552780379,403163693]))) (K 4 (P (K 2 (F [64723,16300066] [] (L [4085,64940] [498632373,753772373]))) (M (K 2 (F [63963,15556337] [] (L [3989,60530] [629156495,297064223]))) (M (K 2 (F [63229,14862374] [] (L [3898,56510] [398175355,594981921]))) (U 0)))))))))))))))) (G [1759,5258,138969] [8081530283] (W [304,378,720])))) (U 1))) (E 3 (Z 3 2 [1029,1803,5514,154389] []) (D [280,318,409,852] [54885281707,124347249203] S)))) (U 2)) (E 2 (B [1272,2072,4588,22370,2540410]) (E 2 (B [787,1137,2063,6745,230946]) (E 2 (B [487,624,927,2033,20995]) (E 2 (P (K 4 (E 3 (P (L [417,613,1908] [60255444687,19622204688,12618526251,43450584793]) (P (L [415,603,1831] [40376136845,15345714049,12117477800,58552353545]) (N (L [412,594,1675] [48625517130,34623598643,17675725848,3673807361]) (P (L [411,574,1480] [62142580491,40380698532,46586970723,24825088764]) (K 5 (P (L [403,542,1297] [35238236580,30294109675,62565870112,57621743207]) (K 5 (P (L [396,523,1195] [31419175458,59749735874,65288068457,22153330332]) (Z 3 2 [343,393,516,1144] [2876870116,31645571276]))))))))) S)) (K 4 (P (D [338,408,587,1736] [] S) (P (C (D [337,404,575,1571] [41394973342,74458225527,59513853933,16399809871] S)) (N (D [335,399,550,1360] [] S) (P (K 5 (D [335,390,517,1180] [] S)) (K 5 (P (K 5 (D [330,376,484,1025] [55405232479,26740507627] S)) (K 5 (P (C (D [325,367,465,928] [52106834473,45431436131] S)) (N (D [324,364,455,866] [] S) (P (C (D [323,360,443,816] [] S)) (N (K 2 (E 3 (Z 3 2 [322,355,432,744] []) S)) (M (D [320,351,416,675] [] S) (P (K 4 (D [319,346,401,613] [] S)) (K 4 (P (K 2 (D [316,338,384,549] [] S)) (M (K 2 (D [314,333,371,509] [17634437852] S)) (M (K 2 (D [312,328,361,472] [] S)) (M (D [310,325,352,442] [] S) (P (K 2 (D [310,322,344,420] [82034106721,47932923243] S)) (M (C (D [308,318,337,388] [91620423787,25373139956,11748425331,54662421689] S)) (N (D [307,315,328,350] [36700663275] S) (P (K 4 (D [306,311,313,316] [38983728057,94269171501] S)) S)))))))))))))))))))))))) S))))) _ (by decide) (by decide) (by decide)

end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  have hb_0 : RankTwelveExport.closed ([(3,2,true), (5,2,true), (11,2,false), (163,1,false)],165,4) :=
    (RankTwelveExport.closed_iff ([(3,2,true), (5,2,true), (11,2,false), (163,1,false)],165,4)).mpr RankTwelveCertificate.box_0
  have hb_1 : RankTwelveExport.closed ([(3,2,true), (5,2,true), (11,2,false)],181,5) :=
    (RankTwelveExport.closed_iff ([(3,2,true), (5,2,true), (11,2,false)],181,5)).mpr RankTwelveCertificate.box_1
  exact ⟨hb_0, hb_1⟩
