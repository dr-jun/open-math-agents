import OMAStatements.S_mo_381004_c2

namespace OMA.P_mo_381004_c2

open Finset OMA.S_mo_381004_c2
open scoped Nat

private def cycSet (n k a : ℕ) : Finset ℕ :=
  (range k).image fun i => (a + i) % n + 1

private lemma cycSet_subset_Icc {n k a : ℕ} (hn : 0 < n) :
    cycSet n k a ⊆ Icc 1 n := by
  intro x hx
  rcases mem_image.mp hx with ⟨i, -, rfl⟩
  exact mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (a + i) hn; omega⟩

private lemma card_cycSet {n k a : ℕ} (hkn : k ≤ n) :
    (cycSet n k a).card = k := by
  unfold cycSet
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [mem_coe, mem_range] at hi hj
  dsimp only at hij
  have hmod : (a + i) % n = (a + j) % n := by omega
  have hij_mod : i % n = j % n := Nat.ModEq.add_left_cancel' a hmod
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hkn),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hj hkn)] at hij_mod

private lemma cycSet_mod (n k a : ℕ) :
    cycSet n k (a % n) = cycSet n k a := by
  unfold cycSet
  congr 1
  funext i
  simp [Nat.add_mod]

private def cycFamily (n k : ℕ) : Finset (Finset ℕ) :=
  (range n).image (cycSet n k)

private lemma mem_cycFamily_iff {n k : ℕ} (hn : 0 < n) {I : Finset ℕ} :
    I ∈ cycFamily n k ↔ IsCyclicInterval n k I := by
  constructor
  · intro hI
    rcases mem_image.mp hI with ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    refine mem_image.mpr ⟨a % n, mem_range.mpr (Nat.mod_lt a hn), ?_⟩
    exact cycSet_mod n k a

private lemma cycSet_end_iff {n k c y : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (y ∈ cycSet n k c ∧ y % n + 1 ∉ cycSet n k c) ↔ y = (c + (k - 1)) % n + 1 := by
  have hn : 0 < n := by omega
  constructor
  · rintro ⟨hy, hny⟩
    rcases mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi_lt : i < k := mem_range.mp hi
    by_cases hlast : i = k - 1
    · rw [hlast]
    · exfalso
      apply hny
      refine mem_image.mpr ⟨i + 1, mem_range.mpr (by omega), ?_⟩
      have hsucc : ((c + i) % n + 1) % n = (c + (i + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hsucc]
  · rintro rfl
    refine ⟨mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩, ?_⟩
    intro hmem
    rcases mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hj_lt : j < k := mem_range.mp hj
    have hsucc : ((c + (k - 1)) % n + 1) % n = (c + k) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have : k - 1 + 1 = k := by omega
      rw [this]
    rw [hsucc] at hjeq
    have hmod : (c + j) % n = (c + k) % n := by omega
    have hjk_mod : j % n = k % n := Nat.ModEq.add_left_cancel' c hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hkn] at hjk_mod
    omega

private lemma card_cycFamily {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (cycFamily n k).card = n := by
  unfold cycFamily
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [mem_coe, mem_range] at ha hb
  have ha_end : (a + (k - 1)) % n + 1 ∈ cycSet n k a ∧
      ((a + (k - 1)) % n + 1) % n + 1 ∉ cycSet n k a :=
    (cycSet_end_iff hk hkn).mpr rfl
  rw [hab] at ha_end
  have heq : (a + (k - 1)) % n + 1 = (b + (k - 1)) % n + 1 :=
    (cycSet_end_iff hk hkn).mp ha_end
  have hmod : (a + (k - 1)) % n = (b + (k - 1)) % n := by omega
  have hab_mod : a % n = b % n := Nat.ModEq.add_right_cancel' (k - 1) hmod
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab_mod

private lemma cycFamily_subset_powersetCard {n k : ℕ} (hkn : k < n) :
    cycFamily n k ⊆ (Icc 1 n).powersetCard k := by
  intro I hI
  rcases mem_image.mp hI with ⟨a, -, rfl⟩
  exact mem_powersetCard.mpr ⟨cycSet_subset_Icc (by omega), card_cycSet (le_of_lt hkn)⟩

private lemma mem_cycSet_no_wrap {n k c x : ℕ} (hwrap : c + k ≤ n) :
    x ∈ cycSet n k c ↔ c + 1 ≤ x ∧ x ≤ c + k := by
  constructor
  · intro hx
    rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi_lt : i < k := mem_range.mp hi
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨h1, h2⟩
    refine mem_image.mpr ⟨x - c - 1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma mem_cycSet_wrap {n k c x : ℕ} (hc : c < n) (hkn : k < n)
    (hwrap : n < c + k) (hx : x ∈ Icc 1 n) :
    x ∈ cycSet n k c ↔ x ≤ c + k - n ∨ c + 1 ≤ x := by
  have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
  have hxn : x ≤ n := (mem_Icc.mp hx).2
  constructor
  · intro hmem
    rcases mem_image.mp hmem with ⟨i, hi, rfl⟩
    have hi_lt : i < k := mem_range.mp hi
    by_cases hlt : c + i < n
    · rw [Nat.mod_eq_of_lt hlt]
      right; omega
    · have hsub : (c + i) % n = c + i - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      left; omega
  · rintro (hlo | hhi)
    · refine mem_image.mpr ⟨x + n - c - 1, mem_range.mpr (by omega), ?_⟩
      have hadd : c + (x + n - c - 1) = (x - 1) + n := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · refine mem_image.mpr ⟨x - c - 1, mem_range.mpr (by omega), ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

private lemma weaklySeparated_of_cyc {n k : ℕ} (hkn : k < n)
    {I J : Finset ℕ} (hI : I ∈ cycFamily n k) (hJ : J ⊆ Icc 1 n) :
    WeaklySeparated I J := by
  rcases mem_image.mp hI with ⟨c, hc_mem, rfl⟩
  have hc : c < n := mem_range.mp hc_mem
  have hI_sub : cycSet n k c ⊆ Icc 1 n := cycSet_subset_Icc (by omega)
  by_cases hwrap : c + k ≤ n
  · left
    refine ⟨(J \ cycSet n k c).filter (· < c + 1),
      (J \ cycSet n k c).filter (c + k < ·), ?_, ?_, ?_, ?_⟩
    · rw [disjoint_filter]
      intro x _ h1 h2; omega
    · ext x
      simp only [mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hnot : ¬ (c + 1 ≤ x ∧ x ≤ c + k) := by
          intro hc'
          exact hx.2 ((mem_cycSet_no_wrap hwrap).mpr hc')
        by_cases hlt : x < c + 1
        · left; exact ⟨hx, hlt⟩
        · right; exact ⟨hx, by omega⟩
    · intro a ha b hb
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_cycSet_no_wrap hwrap).mp (mem_sdiff.mp hb).1
      omega
    · intro a ha b hb
      have ha' := (mem_cycSet_no_wrap hwrap).mp (mem_sdiff.mp ha).1
      have hb' := (mem_filter.mp hb).2
      omega
  · right
    push Not at hwrap
    refine ⟨(cycSet n k c \ J).filter (· ≤ c + k - n),
      (cycSet n k c \ J).filter (c + 1 ≤ ·), ?_, ?_, ?_, ?_⟩
    · rw [disjoint_filter]
      intro x _ h1 h2; omega
    · ext x
      simp only [mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hx_mem : x ≤ c + k - n ∨ c + 1 ≤ x :=
          (mem_cycSet_wrap hc hkn hwrap (hI_sub hx.1)).mp hx.1
        rcases hx_mem with h1 | h2
        · left; exact ⟨hx, h1⟩
        · right; exact ⟨hx, h2⟩
    · intro a ha b hb
      have ha' := (mem_filter.mp ha).2
      have hb_sd := mem_sdiff.mp hb
      have hnot := mt (mem_cycSet_wrap hc hkn hwrap (hJ hb_sd.1)).mpr hb_sd.2
      omega
    · intro a ha b hb
      have ha_sd := mem_sdiff.mp ha
      have hnot := mt (mem_cycSet_wrap hc hkn hwrap (hJ ha_sd.1)).mpr ha_sd.2
      have hb' := (mem_filter.mp hb).2
      omega

private lemma weaklySeparated_comm {I J : Finset ℕ} :
    WeaklySeparated I J ↔ WeaklySeparated J I := by
  unfold WeaklySeparated
  exact or_comm

private lemma card_sdiff_eq_of_card_eq {I J : Finset ℕ} (h : I.card = J.card) :
    (I \ J).card = (J \ I).card := by
  have h1 := card_sdiff_add_card_inter I J
  have h2 := card_sdiff_add_card_inter J I
  rw [inter_comm] at h2
  omega

private noncomputable def allPairs (n k : ℕ) : Finset (Sym2 (Finset ℕ)) := by
  classical
  exact (((Icc 1 n).powersetCard k ×ˢ (Icc 1 n).powersetCard k).filter
    fun p => p.1 ≠ p.2 ∧ WeaklySeparated p.1 p.2).image
    fun p => s(p.1, p.2)

private lemma mem_allPairs_iff {n k : ℕ} {p : Sym2 (Finset ℕ)} :
    p ∈ allPairs n k ↔ ∃ I J : Finset ℕ, p = s(I, J) ∧ I ≠ J ∧
      I ∈ (Icc 1 n).powersetCard k ∧ J ∈ (Icc 1 n).powersetCard k ∧ WeaklySeparated I J := by
  unfold allPairs
  constructor
  · intro hp
    rcases mem_image.mp hp with ⟨⟨I, J⟩, hIJ, rfl⟩
    simp only [mem_filter, mem_product] at hIJ
    exact ⟨I, J, rfl, hIJ.2.1, hIJ.1.1, hIJ.1.2, hIJ.2.2⟩
  · rintro ⟨I, J, rfl, hne, hI, hJ, hws⟩
    refine mem_image.mpr ⟨(I, J), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨hI, hJ⟩, hne, hws⟩

private noncomputable def admPairs (n k : ℕ) : Finset (Sym2 (Finset ℕ)) := by
  classical
  exact (allPairs n k).filter fun p => ∀ I ∈ p, I ∉ cycFamily n k

private lemma pairCount_eq_card_admPairs {n k : ℕ} (hn : 0 < n) :
    pairCount n k = (admPairs n k).card := by
  classical
  unfold pairCount
  rw [← Set.ncard_coe_finset (admPairs n k)]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, mem_coe, admPairs, mem_filter, mem_allPairs_iff]
  constructor
  · rintro ⟨I, J, rfl, hne, hI, hJ, hws⟩
    refine ⟨⟨I, J, rfl, hne, mem_powersetCard.mpr ⟨hI.1, hI.2.1⟩,
      mem_powersetCard.mpr ⟨hJ.1, hJ.2.1⟩, hws⟩, ?_⟩
    intro K hK
    rcases Sym2.mem_iff.mp hK with rfl | rfl
    · exact mt (mem_cycFamily_iff hn).mp hI.2.2
    · exact mt (mem_cycFamily_iff hn).mp hJ.2.2
  · rintro ⟨⟨I, J, rfl, hne, hI, hJ, hws⟩, hnot⟩
    have hI' := mem_powersetCard.mp hI
    have hJ' := mem_powersetCard.mp hJ
    refine ⟨I, J, rfl, hne, ⟨hI'.1, hI'.2, ?_⟩, ⟨hJ'.1, hJ'.2, ?_⟩, hws⟩
    · exact mt (mem_cycFamily_iff hn).mpr (hnot I (Sym2.mem_mk_left I J))
    · exact mt (mem_cycFamily_iff hn).mpr (hnot J (Sym2.mem_mk_right I J))

private lemma card_allPairs_decomp {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (allPairs n k).card = (admPairs n k).card + n.choose 2 + n * (n.choose k - n) := by
  classical
  let K := (Icc 1 n).powersetCard k
  let C := cycFamily n k
  have hCK : C ⊆ K := cycFamily_subset_powersetCard hkn
  have hCcard : C.card = n := card_cycFamily hk hkn
  have hKcard : K.card = n.choose k := by simp [K, card_powersetCard]
  let bothCyc : Finset (Sym2 (Finset ℕ)) :=
    (allPairs n k).filter fun p => ∀ I ∈ p, I ∈ C
  let oneCyc : Finset (Sym2 (Finset ℕ)) :=
    (allPairs n k).filter fun p => (∃ I ∈ p, I ∈ C) ∧ (∃ J ∈ p, J ∉ C)
  have hsplit : (allPairs n k).card = (admPairs n k).card + bothCyc.card + oneCyc.card := by
    have hdisj1 : Disjoint (admPairs n k) bothCyc := by
      rw [disjoint_left]
      intro p hp1 hp2
      induction p using Sym2.ind with
      | _ I J =>
        exact (mem_filter.mp hp1).2 I (Sym2.mem_mk_left I J)
          ((mem_filter.mp hp2).2 I (Sym2.mem_mk_left I J))
    have hdisj2 : Disjoint (admPairs n k ∪ bothCyc) oneCyc := by
      rw [disjoint_left]
      intro p hp1 hp2
      rcases (mem_filter.mp hp2).2 with ⟨⟨I, hI, hIC⟩, ⟨J, hJ, hJC⟩⟩
      rcases mem_union.mp hp1 with hadm | hboth
      · exact (mem_filter.mp hadm).2 I hI hIC
      · exact hJC ((mem_filter.mp hboth).2 J hJ)
    have hunion : admPairs n k ∪ bothCyc ∪ oneCyc = allPairs n k := by
      ext p
      induction p using Sym2.ind with
      | _ I J =>
        simp only [mem_union, admPairs, bothCyc, oneCyc, mem_filter]
        constructor
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
        · intro hp
          by_cases hI : I ∈ C <;> by_cases hJ : J ∈ C
          · left; right; refine ⟨hp, ?_⟩
            intro X hX; rcases Sym2.mem_iff.mp hX with rfl | rfl <;> assumption
          · right; exact ⟨hp, ⟨I, Sym2.mem_mk_left I J, hI⟩, ⟨J, Sym2.mem_mk_right I J, hJ⟩⟩
          · right; exact ⟨hp, ⟨J, Sym2.mem_mk_right I J, hJ⟩, ⟨I, Sym2.mem_mk_left I J, hI⟩⟩
          · left; left; refine ⟨hp, ?_⟩
            intro X hX; rcases Sym2.mem_iff.mp hX with rfl | rfl <;> assumption
    rw [← hunion, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1]
  have hboth : bothCyc.card = n.choose 2 := by
    have hcard_eq : bothCyc.card = (C.powersetCard 2).card := by
      refine card_bij (fun p _ => p.toFinset) ?_ ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpall, hpin⟩
        rcases mem_allPairs_iff.mp hpall with ⟨I, J, rfl, hne, -, -, -⟩
        refine mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro X hX
          exact hpin X (by simpa using hX)
        · rw [Sym2.toFinset_mk_eq, card_pair hne]
      · intro p1 hp1 p2 hp2 heq
        rcases mem_allPairs_iff.mp (mem_filter.mp hp1).1 with ⟨I1, J1, rfl, hne1, -, -, -⟩
        rcases mem_allPairs_iff.mp (mem_filter.mp hp2).1 with ⟨I2, J2, rfl, hne2, -, -, -⟩
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
        have hI1 : I1 ∈ ({I2, J2} : Finset (Finset ℕ)) := heq ▸ by simp
        have hJ1 : J1 ∈ ({I2, J2} : Finset (Finset ℕ)) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hI1 hJ1
        rw [Sym2.eq_iff]
        rcases hI1 with rfl | rfl <;> rcases hJ1 with rfl | rfl
        · exact absurd rfl hne1
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact absurd rfl hne1
      · intro S hS
        rcases mem_powersetCard.mp hS with ⟨hSC, hScard⟩
        rcases card_eq_two.mp hScard with ⟨I, J, hne, rfl⟩
        have hIC : I ∈ C := hSC (by simp)
        have hJC : J ∈ C := hSC (by simp)
        have hIK : I ∈ K := hCK hIC
        have hJK : J ∈ K := hCK hJC
        refine ⟨s(I, J), mem_filter.mpr ⟨mem_allPairs_iff.mpr
          ⟨I, J, rfl, hne, hIK, hJK,
            weaklySeparated_of_cyc hkn hIC (mem_powersetCard.mp hJK).1⟩, ?_⟩, ?_⟩
        · intro X hX; rcases Sym2.mem_iff.mp hX with rfl | rfl <;> assumption
        · exact Sym2.toFinset_mk_eq
    rw [hcard_eq, card_powersetCard, hCcard]
  have hone : oneCyc.card = n * (n.choose k - n) := by
    have hcard_eq : (C ×ˢ (K \ C)).card = oneCyc.card := by
      refine card_bij (fun ij _ => s(ij.1, ij.2)) ?_ ?_ ?_
      · intro ⟨I, J⟩ hij
        rcases mem_product.mp hij with ⟨hIC, hJ⟩
        rcases mem_sdiff.mp hJ with ⟨hJK, hJnC⟩
        have hne : I ≠ J := fun heq => hJnC (heq ▸ hIC)
        refine mem_filter.mpr ⟨mem_allPairs_iff.mpr
          ⟨I, J, rfl, hne, hCK hIC, hJK,
            weaklySeparated_of_cyc hkn hIC (mem_powersetCard.mp hJK).1⟩,
          ⟨I, Sym2.mem_mk_left I J, hIC⟩, ⟨J, Sym2.mem_mk_right I J, hJnC⟩⟩
      · intro ⟨I1, J1⟩ h1 ⟨I2, J2⟩ h2 heq
        have hI1 : I1 ∈ C := (mem_product.mp h1).1
        have hJ1 : J1 ∉ C := (mem_sdiff.mp (mem_product.mp h1).2).2
        have hI2 : I2 ∈ C := (mem_product.mp h2).1
        have hJ2 : J2 ∉ C := (mem_sdiff.mp (mem_product.mp h2).2).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hI1 hJ2
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpall, ⟨I0, hI0, hI0C⟩, ⟨J0, hJ0, hJ0C⟩⟩
        rcases mem_allPairs_iff.mp hpall with ⟨I, J, rfl, -, hIK, hJK, -⟩
        rcases Sym2.mem_iff.mp hI0 with rfl | rfl
        · rcases Sym2.mem_iff.mp hJ0 with rfl | rfl
          · exact absurd hI0C hJ0C
          · exact ⟨(I0, J0), mem_product.mpr ⟨hI0C, mem_sdiff.mpr ⟨hJK, hJ0C⟩⟩, rfl⟩
        · rcases Sym2.mem_iff.mp hJ0 with rfl | rfl
          · exact ⟨(I0, J0), mem_product.mpr ⟨hI0C, mem_sdiff.mpr ⟨hIK, hJ0C⟩⟩, Sym2.eq_swap⟩
          · exact absurd hI0C hJ0C
    rw [← hcard_eq, card_product, card_sdiff_of_subset hCK, hCcard, hKcard]
  omega

private def diffCard (p : Sym2 (Finset ℕ)) : ℕ :=
  p.lift ⟨fun I J => max (I \ J).card (J \ I).card, fun _ _ => Nat.max_comm _ _⟩

private lemma diffCard_mk (I J : Finset ℕ) :
    diffCard s(I, J) = max (I \ J).card (J \ I).card := rfl

private def toDM (p : Sym2 (Finset ℕ)) : Finset ℕ × Finset ℕ :=
  p.lift ⟨fun I J => (I \ J ∪ J \ I, I ∩ J), fun _ _ => by simp [union_comm, inter_comm]⟩

private lemma toDM_mk (I J : Finset ℕ) :
    toDM s(I, J) = (I \ J ∪ J \ I, I ∩ J) := rfl

private lemma downward_eq_filter_lt {m r : ℕ} {S : Finset (Fin m)}
    (hdown : ∀ a b : Fin m, a < b → b ∈ S → a ∈ S) (hcard : S.card = r) :
    S = univ.filter fun j : Fin m => j.val < r := by
  have hr : r ≤ m := by
    rw [← hcard]
    exact le_trans (card_le_univ S) (by simp)
  have hsub : S ⊆ univ.filter fun j : Fin m => j.val < r := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and]
    by_contra hge
    push Not at hge
    have hle_sub : (univ.filter fun j : Fin m => j.val ≤ b.val) ⊆ S := by
      intro a ha
      have ha_le : a.val ≤ b.val := (mem_filter.mp ha).2
      rcases lt_or_eq_of_le ha_le with hlt | heq
      · exact hdown a b hlt hb
      · convert hb; exact Fin.ext heq
    have hcard_le : (univ.filter fun j : Fin m => j.val ≤ b.val).card = b.val + 1 := by
      have : (univ.filter fun j : Fin m => j.val ≤ b.val) =
          (range (b.val + 1)).attach.image fun i => ⟨i.1, by have := mem_range.mp i.2; omega⟩ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and, Subtype.exists]
        constructor
        · intro hj; exact ⟨j.val, mem_range.mpr (by omega), Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩; dsimp only; have := mem_range.mp hi; omega
      rw [this, card_image_of_injective]
      · simp
      · intro x y hxy
        exact Subtype.ext (congrArg Fin.val hxy)
    have hcontr := card_le_card hle_sub
    omega
  refine eq_of_subset_of_card_le hsub ?_
  have hfilter_card : (univ.filter fun j : Fin m => j.val < r).card = r := by
    have : (univ.filter fun j : Fin m => j.val < r) =
        (range r).attach.image fun i => ⟨i.1, by have := mem_range.mp i.2; omega⟩ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · intro hj; exact ⟨j.val, mem_range.mpr hj, Fin.ext rfl⟩
      · rintro ⟨i, hi, rfl⟩; dsimp only; exact mem_range.mp hi
    rw [this, card_image_of_injective]
    · simp
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  omega

private lemma card_filter_range_fin {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (univ.filter fun j : Fin m => a ≤ j.val ∧ j.val < b).card = b - a := by
  have heq : (univ.filter fun j : Fin m => a ≤ j.val ∧ j.val < b) =
      (range (b - a)).attach.image fun i => ⟨a + i.1, by have := mem_range.mp i.2; omega⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨j.val - a, mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨i, hi, rfl⟩; dsimp only; have := mem_range.mp hi; omega
  rw [heq, card_image_of_injective]
  · simp
  · intro x y hxy
    have : a + x.1 = a + y.1 := congrArg Fin.val hxy
    exact Subtype.ext (by omega)

private lemma idx_image_eq {m : ℕ} {D A : Finset ℕ} (e : Fin m ≃o D) (hAD : A ⊆ D) :
    (univ.filter fun j : Fin m => (e j : ℕ) ∈ A).image (fun j => (e j : ℕ)) = A := by
  ext x
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hx
    refine ⟨e.symm ⟨x, hAD hx⟩, ?_, ?_⟩ <;> simp [hx]

private lemma card_idx_eq {m : ℕ} {D A : Finset ℕ} (e : Fin m ≃o D) (hAD : A ⊆ D) :
    (univ.filter fun j : Fin m => (e j : ℕ) ∈ A).card = A.card := by
  rw [← card_image_of_injective (univ.filter fun j : Fin m => (e j : ℕ) ∈ A)
    (show Function.Injective (fun j => (e j : ℕ)) from
      fun _ _ h => e.injective (Subtype.ext h)), idx_image_eq e hAD]

private lemma card_fiber_eq {n k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) (hsnk : s ≤ n - k)
    {D M : Finset ℕ} (hDsub : D ⊆ Icc 1 n) (hDcard : D.card = 2 * s)
    (hMsub : M ⊆ Icc 1 n \ D) (hMcard : M.card = k - s) :
    ((allPairs n k).filter fun p => diffCard p = s ∧ toDM p = (D, M)).card = s := by
  classical
  have hMD : Disjoint M D := by
    rw [disjoint_left]
    intro x hx
    exact (mem_sdiff.mp (hMsub hx)).2
  let e : Fin (2 * s) ≃o D := D.orderIsoOfFin hDcard
  let emb : Fin (2 * s) → ℕ := fun j => (e j : ℕ)
  have hemb_inj : Function.Injective emb := fun _ _ h => e.injective (Subtype.ext h)
  have hemb_mem : ∀ j, emb j ∈ D := fun j => (e j).2
  have hemb_lt : ∀ {j1 j2 : Fin (2 * s)}, j1 < j2 → emb j1 < emb j2 :=
    fun h => e.strictMono h
  let idxBlock (t : Fin s) : Finset (Fin (2 * s)) :=
    univ.filter fun j => t.val ≤ j.val ∧ j.val < t.val + s
  let idxComp (t : Fin s) : Finset (Fin (2 * s)) :=
    univ.filter fun j => j.val < t.val ∨ t.val + s ≤ j.val
  let block (t : Fin s) : Finset ℕ := (idxBlock t).image emb
  let comp (t : Fin s) : Finset ℕ := (idxComp t).image emb
  let pairOf (t : Fin s) : Sym2 (Finset ℕ) := s(M ∪ block t, M ∪ comp t)
  have hblock_sub : ∀ t, block t ⊆ D := by
    intro t x hx
    rcases mem_image.mp hx with ⟨j, -, rfl⟩
    exact hemb_mem j
  have hcomp_sub : ∀ t, comp t ⊆ D := by
    intro t x hx
    rcases mem_image.mp hx with ⟨j, -, rfl⟩
    exact hemb_mem j
  have hdisj_bc : ∀ t, Disjoint (block t) (comp t) := by
    intro t
    rw [disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨j1, hj1, rfl⟩
    rcases mem_image.mp hx2 with ⟨j2, hj2, heq⟩
    have := hemb_inj heq
    subst this
    have h1 := (mem_filter.mp hj1).2
    have h2 := (mem_filter.mp hj2).2
    omega
  have hunion_bc : ∀ t, block t ∪ comp t = D := by
    intro t
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h | h
      · exact hblock_sub t h
      · exact hcomp_sub t h
    · intro hx
      let j := e.symm ⟨x, hx⟩
      have hj : emb j = x := by simp [emb, j]
      rw [← hj]
      by_cases h : t.val ≤ j.val ∧ j.val < t.val + s
      · exact mem_union_left _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
  have hblock_card : ∀ t, (block t).card = s := by
    intro t
    rw [card_image_of_injective _ hemb_inj,
      card_filter_range_fin (by omega) (by omega)]
    omega
  have hcomp_card : ∀ t, (comp t).card = s := by
    intro t
    have h1 := card_union_of_disjoint (hdisj_bc t)
    rw [hunion_bc t, hDcard, hblock_card t] at h1
    omega
  have hsurr : ∀ t, Surrounds (comp t) (block t) := by
    intro t
    refine ⟨(univ.filter fun j : Fin (2 * s) => j.val < t.val).image emb,
      (univ.filter fun j : Fin (2 * s) => t.val + s ≤ j.val).image emb, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      intro x hx1 hx2
      rcases mem_image.mp hx1 with ⟨j1, hj1, rfl⟩
      rcases mem_image.mp hx2 with ⟨j2, hj2, heq⟩
      have := hemb_inj heq
      subst this
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      omega
    · ext x
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, comp, idxComp]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨j, Or.inl hj, rfl⟩
        · exact ⟨j, Or.inr hj, rfl⟩
      · rintro ⟨j, hj | hj, rfl⟩
        · left; exact ⟨j, hj, rfl⟩
        · right; exact ⟨j, hj, rfl⟩
    · intro a ha b hb
      rcases mem_image.mp ha with ⟨j1, hj1, rfl⟩
      rcases mem_image.mp hb with ⟨j2, hj2, rfl⟩
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      exact hemb_lt (by change j1.val < j2.val; omega)
    · intro a ha b hb
      rcases mem_image.mp ha with ⟨j1, hj1, rfl⟩
      rcases mem_image.mp hb with ⟨j2, hj2, rfl⟩
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      exact hemb_lt (by change j1.val < j2.val; omega)
  have hsdiff1 : ∀ t, (M ∪ block t) \ (M ∪ comp t) = block t := by
    intro t; ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hM | hb, hn⟩
      · exact absurd (Or.inl hM) hn
      · exact hb
    · intro hb
      refine ⟨Or.inr hb, ?_⟩
      rintro (hM | hc)
      · exact disjoint_left.mp hMD hM (hblock_sub t hb)
      · exact disjoint_left.mp (hdisj_bc t) hb hc
  have hsdiff2 : ∀ t, (M ∪ comp t) \ (M ∪ block t) = comp t := by
    intro t; ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hM | hc, hn⟩
      · exact absurd (Or.inl hM) hn
      · exact hc
    · intro hc
      refine ⟨Or.inr hc, ?_⟩
      rintro (hM | hb)
      · exact disjoint_left.mp hMD hM (hcomp_sub t hc)
      · exact disjoint_left.mp (hdisj_bc t) hb hc
  have hinter : ∀ t, (M ∪ block t) ∩ (M ∪ comp t) = M := by
    intro t; ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hM | hb, hM' | hc⟩
      · exact hM
      · exact hM
      · exact hM'
      · exact absurd hc (disjoint_left.mp (hdisj_bc t) hb)
    · intro hM; exact ⟨Or.inl hM, Or.inl hM⟩
  have hexists_of_surr : ∀ X Y : Finset ℕ, Disjoint X Y → X ∪ Y = D →
      X.card = s → Y.card = s → Surrounds Y X →
      ∃ t : Fin s, s(M ∪ X, M ∪ Y) = pairOf t := by
    intro X Y hXY hunion hXcard hYcard ⟨Y', Y'', hYYdisj, hYYunion, hprec1, hprec2⟩
    have hXsub : X ⊆ D := hunion ▸ subset_union_left
    have hYsub : Y ⊆ D := hunion ▸ subset_union_right
    have hY'sub : Y' ⊆ D := le_trans (hYYunion ▸ subset_union_left) hYsub
    have hY''sub : Y'' ⊆ D := le_trans (hYYunion ▸ subset_union_right) hYsub
    have hXne : X.Nonempty := card_pos.mp (by omega)
    let r := Y'.card
    have hidxY' : (univ.filter fun j : Fin (2 * s) => emb j ∈ Y') =
        univ.filter fun j : Fin (2 * s) => j.val < r := by
      refine downward_eq_filter_lt ?_ (card_idx_eq e hY'sub)
      intro j1 j2 hlt hj2
      simp only [mem_filter, mem_univ, true_and] at hj2 ⊢
      have hmemD : emb j1 ∈ X ∪ Y := hunion.symm ▸ hemb_mem j1
      have hlt' : emb j1 < emb j2 := hemb_lt hlt
      rcases mem_union.mp hmemD with hx | hy
      · exact absurd (hprec1 _ hj2 _ hx) (not_lt_of_gt hlt')
      · rw [← hYYunion] at hy
        rcases mem_union.mp hy with hy' | hy''
        · exact hy'
        · rcases hXne with ⟨x, hx⟩
          have h1 := hprec1 _ hj2 _ hx
          have h2 := hprec2 _ hx _ hy''
          omega
    have hdisjY'X : Disjoint Y' X := by
      rw [disjoint_left]
      intro x hx1 hx2
      exact lt_irrefl x (hprec1 x hx1 x hx2)
    have hY'Xsub : Y' ∪ X ⊆ D := union_subset hY'sub hXsub
    have hidxY'X : (univ.filter fun j : Fin (2 * s) => emb j ∈ Y' ∪ X) =
        univ.filter fun j : Fin (2 * s) => j.val < r + s := by
      refine downward_eq_filter_lt ?_ ?_
      · intro j1 j2 hlt hj2
        simp only [mem_filter, mem_univ, true_and] at hj2 ⊢
        have hmemD : emb j1 ∈ X ∪ Y := hunion.symm ▸ hemb_mem j1
        have hlt' : emb j1 < emb j2 := hemb_lt hlt
        rcases mem_union.mp hmemD with hx | hy
        · exact mem_union_right _ hx
        · rw [← hYYunion] at hy
          rcases mem_union.mp hy with hy' | hy''
          · exact mem_union_left _ hy'
          · rcases mem_union.mp hj2 with hj2' | hj2x
            · rcases hXne with ⟨x, hx⟩
              have h1 := hprec1 _ hj2' _ hx
              have h2 := hprec2 _ hx _ hy''
              omega
            · have h2 := hprec2 _ hj2x _ hy''
              omega
      · rw [card_idx_eq e hY'Xsub, card_union_of_disjoint hdisjY'X, hXcard]
    have hidxX : (univ.filter fun j : Fin (2 * s) => emb j ∈ X) =
        univ.filter fun j : Fin (2 * s) => r ≤ j.val ∧ j.val < r + s := by
      ext j
      have h1 := Finset.ext_iff.mp hidxY' j
      have h2 := Finset.ext_iff.mp hidxY'X j
      simp only [mem_filter, mem_univ, true_and, mem_union] at h1 h2 ⊢
      constructor
      · intro hjX
        have hjlt : j.val < r + s := h2.mp (Or.inr hjX)
        have hnot : ¬ j.val < r := fun hlt =>
          disjoint_left.mp hdisjY'X (h1.mpr hlt) hjX
        omega
      · rintro ⟨hge, hlt⟩
        rcases h2.mpr hlt with hjY' | hjX
        · exact absurd (h1.mp hjY') (not_lt_of_ge hge)
        · exact hjX
    have hrs : r + s ≤ 2 * s := by
      have := card_le_card hY'Xsub
      rw [card_union_of_disjoint hdisjY'X, hXcard, hDcard] at this
      omega
    by_cases hrlt : r < s
    · let t : Fin s := ⟨r, hrlt⟩
      refine ⟨t, ?_⟩
      have hXeq : X = block t := by
        rw [← idx_image_eq e hXsub, hidxX]
      have hYeq : Y = comp t := by
        have h1 : Y = D \ X := by
          ext x; constructor
          · intro hx; exact mem_sdiff.mpr ⟨hYsub hx, disjoint_right.mp hXY hx⟩
          · intro hx; rcases mem_union.mp (hunion.symm ▸ (mem_sdiff.mp hx).1) with h | h
            · exact absurd h (mem_sdiff.mp hx).2
            · exact h
        have h2 : comp t = D \ block t := by
          ext x; constructor
          · intro hx; exact mem_sdiff.mpr ⟨hcomp_sub t hx, disjoint_right.mp (hdisj_bc t) hx⟩
          · intro hx; rcases mem_union.mp ((hunion_bc t).symm ▸ (mem_sdiff.mp hx).1) with h | h
            · exact absurd h (mem_sdiff.mp hx).2
            · exact h
        rw [h1, h2, hXeq]
      simp [pairOf, hXeq, hYeq]
    · have hreq : r = s := by omega
      let t : Fin s := ⟨0, hs1⟩
      refine ⟨t, ?_⟩
      have hXeq : X = comp t := by
        rw [← idx_image_eq e hXsub, hidxX]
        congr 1; ext j
        simp only [mem_filter, mem_univ, true_and, idxComp, t]
        omega
      have hYeq : Y = block t := by
        have h1 : Y = D \ X := by
          ext x; constructor
          · intro hx; exact mem_sdiff.mpr ⟨hYsub hx, disjoint_right.mp hXY hx⟩
          · intro hx; rcases mem_union.mp (hunion.symm ▸ (mem_sdiff.mp hx).1) with h | h
            · exact absurd h (mem_sdiff.mp hx).2
            · exact h
        have h2 : block t = D \ comp t := by
          ext x; constructor
          · intro hx; exact mem_sdiff.mpr ⟨hblock_sub t hx, disjoint_left.mp (hdisj_bc t) hx⟩
          · intro hx; rcases mem_union.mp ((hunion_bc t).symm ▸ (mem_sdiff.mp hx).1) with h | h
            · exact h
            · exact absurd h (mem_sdiff.mp hx).2
        rw [h1, h2, hXeq]
      rw [hXeq, hYeq, Sym2.eq_swap]
  have hbij : (univ : Finset (Fin s)).card =
      ((allPairs n k).filter fun p => diffCard p = s ∧ toDM p = (D, M)).card := by
    refine card_bij (fun t _ => pairOf t) ?_ ?_ ?_
    · intro t _
      have h1sub : M ∪ block t ⊆ Icc 1 n :=
        union_subset (le_trans hMsub sdiff_subset) (le_trans (hblock_sub t) hDsub)
      have h2sub : M ∪ comp t ⊆ Icc 1 n :=
        union_subset (le_trans hMsub sdiff_subset) (le_trans (hcomp_sub t) hDsub)
      have h1card : (M ∪ block t).card = k := by
        rw [card_union_of_disjoint (hMD.mono_right (hblock_sub t)), hMcard, hblock_card t]
        omega
      have h2card : (M ∪ comp t).card = k := by
        rw [card_union_of_disjoint (hMD.mono_right (hcomp_sub t)), hMcard, hcomp_card t]
        omega
      have hne : M ∪ block t ≠ M ∪ comp t := by
        intro heq
        have hbne : (block t).Nonempty := card_pos.mp (by rw [hblock_card t]; omega)
        rcases hbne with ⟨x, hx⟩
        have hmem : x ∈ (M ∪ block t) \ (M ∪ comp t) := by
          rw [hsdiff1 t]; exact hx
        rw [heq, sdiff_self] at hmem
        exact notMem_empty x hmem
      refine mem_filter.mpr ⟨mem_allPairs_iff.mpr
        ⟨M ∪ block t, M ∪ comp t, rfl, hne,
          mem_powersetCard.mpr ⟨h1sub, h1card⟩,
          mem_powersetCard.mpr ⟨h2sub, h2card⟩,
          Or.inl (by rw [hsdiff1 t, hsdiff2 t]; exact hsurr t)⟩, ?_, ?_⟩
      · simp only [pairOf, diffCard_mk, hsdiff1 t, hsdiff2 t, hblock_card t, hcomp_card t, max_self]
      · simp only [pairOf, toDM_mk, hsdiff1 t, hsdiff2 t, hunion_bc t, hinter t]
    · intro t1 _ t2 _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hbeq : block t1 = block t2 := by
          have := congrArg (· \ M) h1
          have hcl : ∀ t, (M ∪ block t) \ M = block t := fun t => by
            ext x; simp only [mem_sdiff, mem_union]
            exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn,
              fun hx => ⟨Or.inr hx, fun hM => disjoint_left.mp hMD hM (hblock_sub t hx)⟩⟩
          simpa [hcl] using this
        have hidx : idxBlock t1 = idxBlock t2 := by
          ext j
          have := Finset.ext_iff.mp hbeq (emb j)
          simp only [block, mem_image] at this
          constructor
          · intro hj
            rcases this.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq'⟩
            exact (hemb_inj heq') ▸ hj'
          · intro hj
            rcases this.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq'⟩
            exact (hemb_inj heq') ▸ hj'
        have ht1 : (⟨t1.val, by omega⟩ : Fin (2 * s)) ∈ idxBlock t2 :=
          hidx ▸ mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
        have ht2 : (⟨t2.val, by omega⟩ : Fin (2 * s)) ∈ idxBlock t1 :=
          hidx.symm ▸ mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
        have h1' : t2.val ≤ t1.val ∧ t1.val < t2.val + s := (mem_filter.mp ht1).2
        have h2' : t1.val ≤ t2.val ∧ t2.val < t1.val + s := (mem_filter.mp ht2).2
        exact Fin.ext (by omega)
      · exfalso
        have hbeq : block t1 = comp t2 := by
          have := congrArg (· \ M) h1
          have hcl1 : (M ∪ block t1) \ M = block t1 := by
            ext x; simp only [mem_sdiff, mem_union]
            exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn,
              fun hx => ⟨Or.inr hx, fun hM => disjoint_left.mp hMD hM (hblock_sub t1 hx)⟩⟩
          have hcl2 : (M ∪ comp t2) \ M = comp t2 := by
            ext x; simp only [mem_sdiff, mem_union]
            exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn,
              fun hx => ⟨Or.inr hx, fun hM => disjoint_left.mp hMD hM (hcomp_sub t2 hx)⟩⟩
          simpa [hcl1, hcl2] using this
        have hidx : idxBlock t1 = idxComp t2 := by
          ext j
          have := Finset.ext_iff.mp hbeq (emb j)
          simp only [block, comp, mem_image] at this
          constructor
          · intro hj
            rcases this.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq'⟩
            exact (hemb_inj heq') ▸ hj'
          · intro hj
            rcases this.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq'⟩
            exact (hemb_inj heq') ▸ hj'
        have ht1 : (⟨t1.val, by omega⟩ : Fin (2 * s)) ∈ idxComp t2 :=
          hidx ▸ mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
        have h1' : t1.val < t2.val ∨ t2.val + s ≤ t1.val := (mem_filter.mp ht1).2
        have hlt : t1.val < t2.val := by omega
        have ht2 : (⟨t2.val, by omega⟩ : Fin (2 * s)) ∈ idxComp t2 :=
          hidx ▸ mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
        have h2' : t2.val < t2.val ∨ t2.val + s ≤ t2.val := (mem_filter.mp ht2).2
        omega
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpall, hdiff, hdm⟩
      rcases mem_allPairs_iff.mp hpall with ⟨I, J, rfl, -, hIK, hJK, hws⟩
      simp only [toDM_mk, Prod.mk.injEq] at hdm
      rcases hdm with ⟨hD_eq, hM_eq⟩
      have hIcard : I.card = k := (mem_powersetCard.mp hIK).2
      have hJcard : J.card = k := (mem_powersetCard.mp hJK).2
      have hsd_eq : (I \ J).card = (J \ I).card := card_sdiff_eq_of_card_eq (by omega)
      have hXcard : (I \ J).card = s := by
        rw [diffCard_mk, ← hsd_eq, max_self] at hdiff; exact hdiff
      have hYcard : (J \ I).card = s := by omega
      have hIeq : M ∪ (I \ J) = I := by
        rw [← hM_eq]; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hJeq : M ∪ (J \ I) = J := by
        rw [← hM_eq]; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hXYdisj : Disjoint (I \ J) (J \ I) := by
        rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx1).2 (mem_sdiff.mp hx2).1
      have hpair_eq : s(I, J) = s(M ∪ (I \ J), M ∪ (J \ I)) :=
        congrArg₂ (fun A B => s(A, B)) hIeq.symm hJeq.symm
      rcases hws with hsurr1 | hsurr2
      · rcases hexists_of_surr (I \ J) (J \ I) hXYdisj hD_eq hXcard hYcard hsurr1 with ⟨t, ht⟩
        exact ⟨t, mem_univ t, (hpair_eq.trans ht).symm⟩
      · rcases hexists_of_surr (J \ I) (I \ J) hXYdisj.symm (by rw [union_comm]; exact hD_eq)
          hYcard hXcard hsurr2 with ⟨t, ht⟩
        exact ⟨t, mem_univ t, (hpair_eq.trans (Sym2.eq_swap.trans ht)).symm⟩
  rw [← hbij, card_fin]

private lemma choose_mul_choose_eq_div {n k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) (hsnk : s ≤ n - k) :
    n.choose (2 * s) * (n - 2 * s).choose (k - s) =
      n ! / ((k - s)! * (2 * s)! * (n - k - s)!) := by
  have h1 : n.choose (2 * s) * (2 * s)! * (n - 2 * s)! = n ! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - 2 * s).choose (k - s) * (k - s)! * (n - k - s)! = (n - 2 * s)! := by
    have hsub : n - 2 * s - (k - s) = n - k - s := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (n := n - 2 * s) (k := k - s) (by omega)
  have hpos : 0 < (k - s)! * (2 * s)! * (n - k - s)! := by
    positivity
  symm
  refine Nat.div_eq_of_eq_mul_right hpos ?_
  calc
    n ! = n.choose (2 * s) * (2 * s)! * (n - 2 * s)! := h1.symm
    _ = n.choose (2 * s) * (2 * s)! * ((n - 2 * s).choose (k - s) * (k - s)! * (n - k - s)!) := by
      rw [h2]
    _ = (k - s)! * (2 * s)! * (n - k - s)! * (n.choose (2 * s) * (n - 2 * s).choose (k - s)) := by
      ring

private lemma card_allPairs_s {n k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) (hsnk : s ≤ n - k) :
    ((allPairs n k).filter fun p => diffCard p = s).card =
      s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!)) := by
  classical
  let dmSet : Finset (Finset ℕ × Finset ℕ) :=
    ((Icc 1 n).powersetCard (2 * s)).biUnion fun D =>
      ((Icc 1 n \ D).powersetCard (k - s)).image fun M => (D, M)
  have hmaps : ∀ p ∈ (allPairs n k).filter (fun p => diffCard p = s), toDM p ∈ dmSet := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpall, hdiff⟩
    rcases mem_allPairs_iff.mp hpall with ⟨I, J, rfl, -, hIK, hJK, -⟩
    rcases mem_powersetCard.mp hIK with ⟨hIsub, hIcard⟩
    rcases mem_powersetCard.mp hJK with ⟨hJsub, hJcard⟩
    have hsd_eq : (I \ J).card = (J \ I).card := card_sdiff_eq_of_card_eq (by omega)
    have hXcard : (I \ J).card = s := by
      rw [diffCard_mk, ← hsd_eq, max_self] at hdiff; exact hdiff
    have hDsub : I \ J ∪ J \ I ⊆ Icc 1 n :=
      union_subset (le_trans sdiff_subset hIsub) (le_trans sdiff_subset hJsub)
    have hDdisj : Disjoint (I \ J) (J \ I) := by
      rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx1).2 (mem_sdiff.mp hx2).1
    have hDcard : (I \ J ∪ J \ I).card = 2 * s := by
      rw [card_union_of_disjoint hDdisj, hXcard, ← hsd_eq, hXcard]; omega
    have hMsub : I ∩ J ⊆ Icc 1 n \ (I \ J ∪ J \ I) := by
      intro x hx
      refine mem_sdiff.mpr ⟨hIsub (mem_inter.mp hx).1, ?_⟩
      simp only [mem_union, mem_sdiff, mem_inter] at hx ⊢
      tauto
    have hMcard : (I ∩ J).card = k - s := by
      have := card_sdiff_add_card_inter I J
      omega
    refine mem_biUnion.mpr ⟨I \ J ∪ J \ I, mem_powersetCard.mpr ⟨hDsub, hDcard⟩, ?_⟩
    exact mem_image.mpr ⟨I ∩ J, mem_powersetCard.mpr ⟨hMsub, hMcard⟩, rfl⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hsum_const : ∑ dm ∈ dmSet,
      (((allPairs n k).filter fun p => diffCard p = s).filter fun p => toDM p = dm).card =
      ∑ _dm ∈ dmSet, s := by
    refine sum_congr rfl ?_
    intro ⟨D, M⟩ hdm
    rcases mem_biUnion.mp hdm with ⟨D', hD', hM'⟩
    rcases mem_image.mp hM' with ⟨M', hM'mem, hpair⟩
    cases hpair
    rcases mem_powersetCard.mp hD' with ⟨hDsub, hDcard⟩
    rcases mem_powersetCard.mp hM'mem with ⟨hMsub, hMcard⟩
    have hfilt : ((allPairs n k).filter fun p => diffCard p = s).filter (fun p => toDM p = (D, M)) =
        (allPairs n k).filter fun p => diffCard p = s ∧ toDM p = (D, M) := by
      rw [filter_filter]
    rw [hfilt]
    exact card_fiber_eq hs1 hsk hsnk hDsub hDcard hMsub hMcard
  rw [hsum_const, sum_const, smul_eq_mul]
  have hdmCard : dmSet.card = n.choose (2 * s) * (n - 2 * s).choose (k - s) := by
    unfold dmSet
    rw [card_biUnion]
    · have hinner : ∀ D ∈ (Icc 1 n).powersetCard (2 * s),
          (((Icc 1 n \ D).powersetCard (k - s)).image fun M => (D, M)).card =
          (n - 2 * s).choose (k - s) := by
        intro D hD
        rcases mem_powersetCard.mp hD with ⟨hDsub, hDcard⟩
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_powersetCard, card_sdiff_of_subset hDsub, Nat.card_Icc, hDcard]
        congr 1
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul, card_powersetCard, Nat.card_Icc]
      congr 2
    · intro D1 _ D2 _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro ⟨A, B⟩ h1 h2
      rcases mem_image.mp h1 with ⟨M1, -, heq1⟩
      rcases mem_image.mp h2 with ⟨M2, -, heq2⟩
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  rw [hdmCard, mul_comm, choose_mul_choose_eq_div hs1 hsk hsnk]

private lemma card_allPairs_eq_sum {n k : ℕ} :
    (allPairs n k).card =
      ∑ s ∈ Icc 1 (min k (n - k)), s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!)) := by
  classical
  have hmaps : ∀ p ∈ allPairs n k, diffCard p ∈ Icc 1 (min k (n - k)) := by
    intro p hp
    rcases mem_allPairs_iff.mp hp with ⟨I, J, rfl, hne, hIK, hJK, -⟩
    rcases mem_powersetCard.mp hIK with ⟨hIsub, hIcard⟩
    rcases mem_powersetCard.mp hJK with ⟨hJsub, hJcard⟩
    have hsd_eq : (I \ J).card = (J \ I).card := card_sdiff_eq_of_card_eq (by omega)
    have hpos : 1 ≤ (I \ J).card := by
      by_contra h0
      have hemp : I \ J = ∅ := card_eq_zero.mp (by omega)
      have hsub : I ⊆ J := sdiff_eq_empty_iff_subset.mp hemp
      exact hne (eq_of_subset_of_card_le hsub (by omega))
    have hlek : (I \ J).card ≤ k := by
      rw [← hIcard]
      exact card_le_card sdiff_subset
    have hlenk : (I \ J).card ≤ n - k := by
      have hsub : (I \ J) ∪ J ⊆ Icc 1 n := union_subset (le_trans sdiff_subset hIsub) hJsub
      have hdisj : Disjoint (I \ J) J := sdiff_disjoint
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj, Nat.card_Icc, hJcard] at hle
      omega
    simp only [diffCard_mk, hsd_eq, max_self, mem_Icc]
    exact ⟨by omega, by omega⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl ?_
  intro s hs
  have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
  have hsmin : s ≤ min k (n - k) := (mem_Icc.mp hs).2
  exact card_allPairs_s hs1 (le_trans hsmin (min_le_left _ _)) (le_trans hsmin (min_le_right _ _))

theorem main_proof : ∀ n k : ℕ, 1 ≤ k → k < n →
    (pairCount n k : ℤ) =
      ((∑ s ∈ Icc 1 (min k (n - k)), s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!)) : ℕ) : ℤ)
        - (n.choose 2 : ℤ) - (n : ℤ) * (n.choose k : ℤ) + (n : ℤ) ^ 2 := by
  intro n k hk hkn
  have hpc : pairCount n k = (admPairs n k).card := pairCount_eq_card_admPairs (by omega)
  have hdec : (allPairs n k).card = (admPairs n k).card + n.choose 2 + n * (n.choose k - n) :=
    card_allPairs_decomp hk hkn
  have hsum : (allPairs n k).card =
      ∑ s ∈ Icc 1 (min k (n - k)), s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!)) :=
    card_allPairs_eq_sum
  have hle : n ≤ n.choose k := by
    have hsub := cycFamily_subset_powersetCard hkn
    have hc := card_le_card hsub
    rw [card_cycFamily hk hkn, card_powersetCard, Nat.card_Icc] at hc
    simpa [Nat.add_sub_cancel] using hc
  have hdecZ : ((allPairs n k).card : ℤ) =
      ((admPairs n k).card : ℤ) + (n.choose 2 : ℤ) + (n : ℤ) * ((n.choose k : ℤ) - (n : ℤ)) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hdec
    push_cast [Nat.cast_sub hle] at this
    exact this
  rw [hpc, ← hsum]
  linarith

end OMA.P_mo_381004_c2

theorem OMA.solution : type_of% @OMA.S_mo_381004_c2.main :=
  OMA.P_mo_381004_c2.main_proof
