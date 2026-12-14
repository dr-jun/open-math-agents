import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3

/-!
Proof of hypothesis `H2` of reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R3`:
no unitary perfect number with `3` as its only repeated odd prime has
`padicValNat 2 n % (16 * k) = 8 * k` for `k ∈ {599, 439, 509, 593}`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private lemma lucas_check {p g q : ℕ} (e r : ℕ)
    (hq : Nat.Prime q) (he : (p - 1) / q = e)
    (hmod : (g : ZMod p) ^ e = ((r : ℕ) : ZMod p)) (hr : r % p ≠ 1 % p) :
    Nat.Prime q ∧ (g : ZMod p) ^ ((p - 1) / q) ≠ 1 :=
  ⟨hq, by rw [he, hmod]; exact zmod_ne_one hr⟩

private lemma prime_of_lucas (p g : ℕ) (facs : List (ℕ × ℕ))
    (hpm : p - 1 = (facs.map fun pe => pe.1 ^ pe.2).prod)
    (hpow : (g : ZMod p) ^ (p - 1) = 1)
    (hfacs : ∀ pe ∈ facs, Nat.Prime pe.1 ∧ (g : ZMod p) ^ ((p - 1) / pe.1) ≠ 1) :
    Nat.Prime p := by
  refine lucas_primality p (g : ZMod p) hpow (fun q hq hd => ?_)
  rw [hpm] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hp1, hne⟩ := hfacs pe hpe
  have h1 := (Nat.prime_dvd_prime_iff_eq hq hp1).mp (hq.dvd_of_dvd_pow hqx)
  subst h1
  exact hne

private theorem prime_35065601 : Nat.Prime 35065601 := by
  refine prime_of_lucas 35065601 3 [(2, 8), (5, 2), (5479, 1)]
    (by norm_num) (by rw [show 35065601 - 1 = 35065600 from by norm_num]; reduce_mod_char) ?_
  intro pe hpe
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
  rcases hpe with rfl | rfl | rfl
  · exact lucas_check 17532800 35065600 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 7013120 1865333 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 6400 22976072 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

private theorem prime_1192230433 : Nat.Prime 1192230433 := by
  refine prime_of_lucas 1192230433 5 [(2, 5), (3, 2), (599, 1), (6911, 1)]
    (by norm_num) (by rw [show 1192230433 - 1 = 1192230432 from by norm_num]; reduce_mod_char) ?_
  intro pe hpe
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact lucas_check 596115216 1192230432 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 397410144 273977657 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 1990368 94242796 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 172512 186233551 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

private theorem prime_53085579809 : Nat.Prime 53085579809 := by
  refine prime_of_lucas 53085579809 3 [(2, 5), (137, 1), (439, 1), (27583, 1)]
    (by norm_num) (by rw [show 53085579809 - 1 = 53085579808 from by norm_num]; reduce_mod_char) ?_
  intro pe hpe
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl
  · exact lucas_check 26542789904 53085579808 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 387485984 30596766051 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 120923872 65536 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 1924576 10780206789 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

private theorem prime_20763535201 : Nat.Prime 20763535201 := by
  refine prime_of_lucas 20763535201 11 [(2, 5), (3, 1), (5, 2), (23, 1), (509, 1), (739, 1)]
    (by norm_num) (by rw [show 20763535201 - 1 = 20763535200 from by norm_num]; reduce_mod_char) ?_
  intro pe hpe
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lucas_check 10381767600 20763535200 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 6921178400 8605644507 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 4152707040 14527628695 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 902762400 17388440994 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 40792800 9460148972 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 28096800 18813041408 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

private theorem prime_41930280449 : Nat.Prime 41930280449 := by
  refine prime_of_lucas 41930280449 3 [(2, 9), (7, 1), (109, 1), (181, 1), (593, 1)]
    (by norm_num) (by rw [show 41930280449 - 1 = 41930280448 from by norm_num]; reduce_mod_char) ?_
  intro pe hpe
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · exact lucas_check 20965140224 41930280448 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 5990040064 18989271039 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 384681472 2571192773 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 231659008 41719611393 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
  · exact lucas_check 70708736 33025626786 (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

private theorem hK_three (e : ℕ) :
    ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
  prime_dvd_prime_pow (by norm_num)

private theorem not_mem_three {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) :=
  fun h => hc (Finset.mem_singleton.mp h)

private theorem k_d4792 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4792 + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP (hK_three e) E
  have hd257 : 257 ∣ 2 ^ 4792 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 4792 + 1) 257).mp (by push_cast; reduce_mod_char)
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (hd257.trans hd)
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 257 g257 (by norm_num)
  have hd_p : 1192230433 ∣ 2 ^ 4792 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 4792 + 1) 1192230433).mp (by push_cast; reduce_mod_char)
  have gp : 1192230433 ∈ P :=
    S2 1192230433 prime_1192230433 (by norm_num) (not_mem_three (by norm_num)) (hd_p.trans hd)
  have g35065601 : 35065601 ∈ P :=
    S1 35065601 prime_35065601 (by norm_num) (not_mem_three (by norm_num)) 1192230433 gp (by norm_num)
  exact absurd
    (S3 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 43 g43 35065601 g35065601
      (by norm_num) (by norm_num))
    (by norm_num)

private theorem k_d3512 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3512 + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP (hK_three e) E
  have hd_p : 53085579809 ∣ 2 ^ 3512 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 3512 + 1) 53085579809).mp (by push_cast; reduce_mod_char)
  have gp : 53085579809 ∈ P :=
    S2 53085579809 prime_53085579809 (by norm_num) (not_mem_three (by norm_num)) (hd_p.trans hd)
  have g59 : 59 ∈ P :=
    S1 59 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 53085579809 gp (by norm_num)
  exact absurd
    (S3 5 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 53085579809 gp 59 g59
      (by norm_num) (by norm_num))
    (by norm_num)

private theorem k_d4072 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4072 + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, _, _, _, S6, _, _⟩ := facts hP (hK_three e) E
  have hd_p : 20763535201 ∣ 2 ^ 4072 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 4072 + 1) 20763535201).mp (by push_cast; reduce_mod_char)
  have gp : 20763535201 ∈ P :=
    S2 20763535201 prime_20763535201 (by norm_num) (not_mem_three (by norm_num)) (hd_p.trans hd)
  have g32987 : 32987 ∈ P :=
    S1 32987 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 20763535201 gp (by norm_num)
  have g2749 : 2749 ∈ P :=
    S1 2749 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 32987 g32987 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 2749 g2749 (by norm_num)

private theorem k_d4744 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4744 + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨_, S2, _, _, _, S6, _, _⟩ := facts hP (hK_three e) E
  have hd_p : 41930280449 ∣ 2 ^ 4744 + 1 :=
    (ZMod.natCast_eq_zero_iff (2 ^ 4744 + 1) 41930280449).mp (by push_cast; reduce_mod_char)
  have gp : 41930280449 ∈ P :=
    S2 41930280449 prime_41930280449 (by norm_num) (not_mem_three (by norm_num)) (hd_p.trans hd)
  exact S6 5 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 41930280449 gp (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  obtain ⟨k, hk, hmod⟩ := hcls
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have hD : n.factorization 2 % (2 * 4792) = 4792 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d4792 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4792) hD)
  · have hD : n.factorization 2 % (2 * 3512) = 3512 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d3512 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3512) hD)
  · have hD : n.factorization 2 % (2 * 4072) = 4072 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d4072 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4072) hD)
  · have hD : n.factorization 2 % (2 * 4744) = 4744 := by rw [ha]; exact hmod
    exact OMA.Helpers.k_d4744 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4744) hD)
