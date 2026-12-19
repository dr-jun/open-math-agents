import FormalConjectures.Other.EquationalTheories_677_255

/-
Disproof of `EquationalTheories_677_255.Finite.Equation677_implies_Equation255`
(Equational Theories Project, Problem 8.1: finite `E677 → E255`).

Credits:
- The order-197 countermagma (`d0485e24491000377179b7f66405af09`) was discovered by
  David Renshaw / GPT-6.2 Astra (`https://eq677.icarm.cloud/magma/d0485e24491000377179b7f66405af09`).
- Here we encode it in its equivariant decomposition over `Z/168Z` plus the order-29
  submagma `magma#9f34fd7d` (`i ◇ j = i - 2(j-i)` if `j-i` is a square mod 29, else `i + 3(j-i)`),
  with uniform coset pentagons `(A(r mod 21), M(r), M(r+42), M(r+84), M(r+126))`.
- Translation equivariance reduces `Equation677` on all 38,809 pairs to 165 `MM`, 20 `MA`,
  20 `AM`, 8 `MB`, 8 `BM`, 25 coset-pentagon, and 29 `Z/29Z` kernel checks, with no `native_decide`.
-/

namespace OMA.E677Disproof

open EquationalTheories_677_255

private inductive Elem : Type
  | m (i : Fin 168)
  | a (i : Fin 21)
  | b (i : Fin 8)
  deriving DecidableEq

private def encE : Elem → Fin 197
  | .m i => ⟨i.val, by omega⟩
  | .a i => ⟨168 + i.val, by omega⟩
  | .b i => ⟨189 + i.val, by omega⟩

private def decE (n : Nat) : Elem :=
  if h1 : n < 168 then .m ⟨n, h1⟩
  else if h2 : n < 189 then .a ⟨n - 168, by omega⟩
  else if h3 : n < 197 then .b ⟨n - 189, by omega⟩
  else .m ⟨0, by omega⟩

private lemma decE_encE (x : Elem) : decE (encE x).val = x := by
  cases x with
  | m i => simp [encE, decE, i.isLt]
  | a i =>
    have h1 : ¬ (168 + i.val < 168) := by omega
    have h2 : 168 + i.val < 189 := by omega
    simp [encE, decE, h1, h2]
  | b i =>
    have h1 : ¬ (189 + i.val < 168) := by omega
    have h2 : ¬ (189 + i.val < 189) := by omega
    have h3 : 189 + i.val < 197 := by omega
    simp [encE, decE, h1, h2, h3]

private instance : Finite Elem :=
  Finite.of_injective encE fun x y h => by
    have := congrArg (fun k : Fin 197 => decE k.val) h
    simpa [decE_encE] using this

private def mmCode : Nat → Nat
  | 0 => 21 | 1 => 35 | 2 => 33 | 3 => 178 | 4 => 55 | 5 => 65 | 6 => 62 | 7 => 107 | 8 => 121 | 9 => 69 | 10 => 28 | 11 => 31 | 12 => 40 | 13 => 194
  | 14 => 196 | 15 => 159 | 16 => 106 | 17 => 118 | 18 => 182 | 19 => 139 | 20 => 189 | 21 => 102 | 22 => 183 | 23 => 154 | 24 => 172 | 25 => 111 | 26 => 181 | 27 => 186
  | 28 => 10 | 29 => 130 | 30 => 66 | 31 => 11 | 32 => 176 | 33 => 2 | 34 => 73 | 35 => 1 | 36 => 113 | 37 => 89 | 38 => 143 | 39 => 133 | 40 => 12 | 41 => 129
  | 42 => 0 | 43 => 164 | 44 => 125 | 45 => 144 | 46 => 151 | 47 => 91 | 48 => 105 | 49 => 30 | 50 => 46 | 51 => 87 | 52 => 145 | 53 => 88 | 54 => 127 | 55 => 4
  | 56 => 72 | 57 => 149 | 58 => 85 | 59 => 142 | 60 => 184 | 61 => 165 | 62 => 6 | 63 => 92 | 64 => 71 | 65 => 50 | 66 => 17 | 67 => 86 | 68 => 175 | 69 => 9
  | 70 => 119 | 71 => 64 | 72 => 56 | 73 => 34 | 74 => 115 | 75 => 190 | 76 => 101 | 77 => 81 | 78 => 173 | 79 => 93 | 80 => 134 | 81 => 77 | 82 => 120 | 83 => 180
  | 84 => 0 | 85 => 58 | 86 => 67 | 87 => 51 | 88 => 53 | 89 => 37 | 90 => 96 | 91 => 47 | 92 => 63 | 93 => 79 | 94 => 95 | 95 => 94 | 96 => 90 | 97 => 100
  | 98 => 147 | 99 => 187 | 100 => 97 | 101 => 76 | 102 => 103 | 103 => 98 | 104 => 177 | 105 => 48 | 106 => 16 | 107 => 7 | 108 => 123 | 109 => 141 | 110 => 136 | 111 => 25
  | 112 => 174 | 113 => 36 | 114 => 167 | 115 => 74 | 116 => 195 | 117 => 160 | 118 => 138 | 119 => 0 | 120 => 82 | 121 => 8 | 122 => 163 | 123 => 108 | 124 => 132 | 125 => 44
  | 126 => 0 | 127 => 54 | 128 => 150 | 129 => 41 | 130 => 29 | 131 => 191 | 132 => 124 | 133 => 39 | 134 => 80 | 135 => 148 | 136 => 110 | 137 => 193 | 138 => 122 | 139 => 19
  | 140 => 185 | 141 => 109 | 142 => 59 | 143 => 38 | 144 => 45 | 145 => 52 | 146 => 158 | 147 => 49 | 148 => 135 | 149 => 57 | 150 => 128 | 151 => 5 | 152 => 179 | 153 => 169
  | 154 => 23 | 155 => 157 | 156 => 171 | 157 => 155 | 158 => 146 | 159 => 15 | 160 => 117 | 161 => 170 | 162 => 188 | 163 => 70 | 164 => 43 | 165 => 61 | 166 => 192 | 167 => 114
  | _ => 0

private def maCode : Nat → Nat
  | 0 => 0 | 1 => 153 | 2 => 161 | 3 => 156 | 4 => 24 | 5 => 78 | 6 => 112 | 7 => 68 | 8 => 32 | 9 => 104 | 10 => 3 | 11 => 152 | 12 => 83 | 13 => 26
  | 14 => 18 | 15 => 22 | 16 => 60 | 17 => 140 | 18 => 27 | 19 => 99 | 20 => 162
  | _ => 0

private def amCode : Nat → Nat
  | 0 => 0 | 1 => 45 | 2 => 97 | 3 => 10 | 4 => 9 | 5 => 62 | 6 => 106 | 7 => 61 | 8 => 59 | 9 => 107 | 10 => 71 | 11 => 96 | 12 => 109 | 13 => 58
  | 14 => 158 | 15 => 40 | 16 => 159 | 17 => 128 | 18 => 110 | 19 => 123 | 20 => 72
  | _ => 0

private def mbCode : Nat → Nat
  | 0 => 20 | 1 => 75 | 2 => 131 | 3 => 166 | 4 => 137 | 5 => 13 | 6 => 116 | 7 => 14
  | _ => 0

private def bmCode : Nat → Nat
  | 0 => 157 | 1 => 23 | 2 => 145 | 3 => 11 | 4 => 135 | 5 => 33 | 6 => 79 | 7 => 89
  | _ => 0

private def s21To29 : Nat → Nat
  | 0 => 10 | 1 => 19 | 2 => 28 | 3 => 8 | 4 => 17 | 5 => 26 | 6 => 24 | 7 => 4 | 8 => 13 | 9 => 22 | 10 => 2
  | 11 => 0 | 12 => 9 | 13 => 18 | 14 => 27 | 15 => 7 | 16 => 5 | 17 => 14 | 18 => 23 | 19 => 3 | 20 => 12
  | _ => 0

private def s8To29 : Nat → Nat
  | 0 => 1 | 1 => 25 | 2 => 20 | 3 => 15 | 4 => 21 | 5 => 16 | 6 => 11 | 7 => 6
  | _ => 0

private def from29Code : Nat → Nat
  | 0 => 179 | 1 => 189 | 2 => 178 | 3 => 187 | 4 => 175 | 5 => 184 | 6 => 196 | 7 => 183 | 8 => 171 | 9 => 180
  | 10 => 168 | 11 => 195 | 12 => 188 | 13 => 176 | 14 => 185 | 15 => 192 | 16 => 194 | 17 => 172 | 18 => 181 | 19 => 169
  | 20 => 191 | 21 => 193 | 22 => 177 | 23 => 186 | 24 => 174 | 25 => 190 | 26 => 173 | 27 => 182 | 28 => 170
  | _ => 0

private def isQR29 (d : Nat) : Bool :=
  d == 0 || d == 1 || d == 4 || d == 5 || d == 6 || d == 7 || d == 9 || d == 13 || d == 16 || d == 20 || d == 22 || d == 23 || d == 24 || d == 25 || d == 28

private def op29 (i j : Nat) : Nat :=
  let d := (j % 29 + 29 - i % 29) % 29
  if isQR29 d then (i % 29 + 58 - 2 * d) % 29 else (i % 29 + 3 * d) % 29

private def to29 : Elem → Nat
  | .a i => s21To29 i.val
  | .b i => s8To29 i.val
  | .m _ => 0

private def from29 (k : Nat) : Elem := decE (from29Code k)

private def shiftBy (s : Nat) : Elem → Elem
  | .m k => .m ⟨(k.val + s) % 168, Nat.mod_lt _ (by omega)⟩
  | .a k => .a ⟨(k.val + s) % 21, Nat.mod_lt _ (by omega)⟩
  | .b k => .b ⟨(k.val + s) % 8, Nat.mod_lt _ (by omega)⟩

private lemma shiftBy_add (s t : Nat) (v : Elem) :
    shiftBy s (shiftBy t v) = shiftBy (t + s) v := by
  cases v with
  | m k => apply congrArg Elem.m; apply Fin.ext; dsimp only [shiftBy]; omega
  | a k => apply congrArg Elem.a; apply Fin.ext; dsimp only [shiftBy]; omega
  | b k => apply congrArg Elem.b; apply Fin.ext; dsimp only [shiftBy]; omega

private lemma shiftBy_mod168 (s : Nat) (v : Elem) : shiftBy (s % 168) v = shiftBy s v := by
  cases v with
  | m k => apply congrArg Elem.m; apply Fin.ext; dsimp only [shiftBy]; omega
  | a k => apply congrArg Elem.a; apply Fin.ext; dsimp only [shiftBy]; omega
  | b k => apply congrArg Elem.b; apply Fin.ext; dsimp only [shiftBy]; omega

private def isCoset (x y : Elem) : Bool :=
  match x, y with
  | .m i, .m j =>
    let d := (j.val + 168 - i.val) % 168
    d == 42 || d == 84 || d == 126
  | .m i, .a j => (j.val + 21 - i.val % 21) % 21 == 0
  | .a i, .m j => (i.val + 21 - j.val % 21) % 21 == 0
  | _, _ => false

private def cosetVal (r pos : Nat) : Elem :=
  if pos % 5 = 0 then .a ⟨r % 21, Nat.mod_lt _ (by omega)⟩
  else .m ⟨r % 42 + 42 * (pos % 5 - 1), by omega⟩

private def opNC (x y : Elem) : Elem :=
  match x, y with
  | .m i, .m j => shiftBy i.val (decE (mmCode ((j.val + 168 - i.val) % 168)))
  | .m i, .a j => shiftBy i.val (decE (maCode ((j.val + 21 - i.val % 21) % 21)))
  | .a i, .m j => shiftBy j.val (decE (amCode ((i.val + 21 - j.val % 21) % 21)))
  | .m i, .b j => shiftBy i.val (decE (mbCode ((j.val + 8 - i.val % 8) % 8)))
  | .b i, .m j => shiftBy j.val (decE (bmCode ((i.val + 8 - j.val % 8) % 8)))
  | x, y => from29 (op29 (to29 x) (to29 y))

private def opE (x y : Elem) : Elem :=
  match x, y with
  | .m i, .m j =>
    let d := (j.val + 168 - i.val) % 168
    if d = 42 ∨ d = 84 ∨ d = 126 then
      cosetVal (i.val % 42) ((2 * (i.val / 42 + 1) + 5 - (j.val / 42 + 1)) % 5)
    else shiftBy i.val (decE (mmCode d))
  | .m i, .a j =>
    let r := (j.val + 21 - i.val % 21) % 21
    if r = 0 then cosetVal (i.val % 42) ((2 * (i.val / 42 + 1)) % 5)
    else shiftBy i.val (decE (maCode r))
  | .a i, .m j =>
    let r := (i.val + 21 - j.val % 21) % 21
    if r = 0 then cosetVal (j.val % 42) ((5 - (j.val / 42 + 1)) % 5)
    else shiftBy j.val (decE (amCode r))
  | .m i, .b j => shiftBy i.val (decE (mbCode ((j.val + 8 - i.val % 8) % 8)))
  | .b i, .m j => shiftBy j.val (decE (bmCode ((i.val + 8 - j.val % 8) % 8)))
  | x, y => from29 (op29 (to29 x) (to29 y))

private lemma opE_eq_opNC (x y : Elem) (h : isCoset x y = false) : opE x y = opNC x y := by
  cases x with
  | m i =>
    cases y with
    | m j =>
      change (((j.val + 168 - i.val) % 168 == 42 ||
        (j.val + 168 - i.val) % 168 == 84 ||
        (j.val + 168 - i.val) % 168 == 126) = false) at h
      have hne : ¬ ((j.val + 168 - i.val) % 168 = 42 ∨
          (j.val + 168 - i.val) % 168 = 84 ∨ (j.val + 168 - i.val) % 168 = 126) := by
        intro hd
        rcases hd with hd | hd | hd <;> simp [hd] at h
      dsimp only [opE, opNC]
      exact if_neg hne
    | a j =>
      change (((j.val + 21 - i.val % 21) % 21 == 0) = false) at h
      have hne : (j.val + 21 - i.val % 21) % 21 ≠ 0 := by
        intro hr; simp [hr] at h
      dsimp only [opE, opNC]
      exact if_neg hne
    | b j => rfl
  | a i =>
    cases y with
    | m j =>
      change (((i.val + 21 - j.val % 21) % 21 == 0) = false) at h
      have hne : (i.val + 21 - j.val % 21) % 21 ≠ 0 := by
        intro hr; simp [hr] at h
      dsimp only [opE, opNC]
      exact if_neg hne
    | a j => rfl
    | b j => rfl
  | b i =>
    cases y with
    | m j => rfl
    | a j => rfl
    | b j => rfl

private lemma isCoset_shiftBy (s : Nat) (x y : Elem) :
    isCoset (shiftBy s x) (shiftBy s y) = isCoset x y := by
  cases x with
  | m i =>
    cases y with
    | m j =>
      simp only [shiftBy, isCoset]
      have hmod : ((j.val + s) % 168 + 168 - (i.val + s) % 168) % 168 =
          (j.val + 168 - i.val) % 168 := by omega
      rw [hmod]
    | a j =>
      simp only [shiftBy, isCoset]
      have hmod : ((j.val + s) % 21 + 21 - (i.val + s) % 168 % 21) % 21 =
          (j.val + 21 - i.val % 21) % 21 := by omega
      rw [hmod]
    | b j => rfl
  | a i =>
    cases y with
    | m j =>
      simp only [shiftBy, isCoset]
      have hmod : ((i.val + s) % 21 + 21 - (j.val + s) % 168 % 21) % 21 =
          (i.val + 21 - j.val % 21) % 21 := by omega
      rw [hmod]
    | a j => rfl
    | b j => rfl
  | b i =>
    cases y <;> rfl

private def hasM (x y : Elem) : Bool :=
  match x, y with
  | .m _, _ => true
  | _, .m _ => true
  | _, _ => false

private lemma shiftBy_step (i s : Nat) (v : Elem) :
    shiftBy ((i + s) % 168) v = shiftBy s (shiftBy i v) := by
  rw [shiftBy_mod168, shiftBy_add]

private lemma opNC_shiftBy (s : Nat) (x y : Elem) (h : hasM x y = true) :
    opNC (shiftBy s x) (shiftBy s y) = shiftBy s (opNC x y) := by
  cases x with
  | m i =>
    cases y with
    | m j =>
      have hd : ((j.val + s) % 168 + 168 - (i.val + s) % 168) % 168 =
          (j.val + 168 - i.val) % 168 := by omega
      change shiftBy ((i.val + s) % 168)
          (decE (mmCode (((j.val + s) % 168 + 168 - (i.val + s) % 168) % 168))) =
        shiftBy s (shiftBy i.val (decE (mmCode ((j.val + 168 - i.val) % 168))))
      rw [hd]; exact shiftBy_step _ _ _
    | a j =>
      have hr : ((j.val + s) % 21 + 21 - (i.val + s) % 168 % 21) % 21 =
          (j.val + 21 - i.val % 21) % 21 := by omega
      change shiftBy ((i.val + s) % 168)
          (decE (maCode (((j.val + s) % 21 + 21 - (i.val + s) % 168 % 21) % 21))) =
        shiftBy s (shiftBy i.val (decE (maCode ((j.val + 21 - i.val % 21) % 21))))
      rw [hr]; exact shiftBy_step _ _ _
    | b j =>
      have hr : ((j.val + s) % 8 + 8 - (i.val + s) % 168 % 8) % 8 =
          (j.val + 8 - i.val % 8) % 8 := by omega
      change shiftBy ((i.val + s) % 168)
          (decE (mbCode (((j.val + s) % 8 + 8 - (i.val + s) % 168 % 8) % 8))) =
        shiftBy s (shiftBy i.val (decE (mbCode ((j.val + 8 - i.val % 8) % 8))))
      rw [hr]; exact shiftBy_step _ _ _
  | a i =>
    cases y with
    | m j =>
      have hr : ((i.val + s) % 21 + 21 - (j.val + s) % 168 % 21) % 21 =
          (i.val + 21 - j.val % 21) % 21 := by omega
      change shiftBy ((j.val + s) % 168)
          (decE (amCode (((i.val + s) % 21 + 21 - (j.val + s) % 168 % 21) % 21))) =
        shiftBy s (shiftBy j.val (decE (amCode ((i.val + 21 - j.val % 21) % 21))))
      rw [hr]; exact shiftBy_step _ _ _
    | a j => exact Bool.noConfusion h
    | b j => exact Bool.noConfusion h
  | b i =>
    cases y with
    | m j =>
      have hr : ((i.val + s) % 8 + 8 - (j.val + s) % 168 % 8) % 8 =
          (i.val + 8 - j.val % 8) % 8 := by omega
      change shiftBy ((j.val + s) % 168)
          (decE (bmCode (((i.val + s) % 8 + 8 - (j.val + s) % 168 % 8) % 8))) =
        shiftBy s (shiftBy j.val (decE (bmCode ((i.val + 8 - j.val % 8) % 8))))
      rw [hr]; exact shiftBy_step _ _ _
    | a j => exact Bool.noConfusion h
    | b j => exact Bool.noConfusion h

private def opNCOk (x y : Elem) : Bool :=
  let t1 := opNC y x
  let t2 := opNC t1 y
  let t3 := opNC x t2
  hasM y x && hasM t1 y && hasM x t2 && hasM y t3 &&
  !isCoset y x && !isCoset t1 y && !isCoset x t2 && !isCoset y t3 &&
  (opNC y t3 == x)

private lemma opE_eq677_of_opNCOk {x y : Elem} (h : opNCOk x y = true) :
    x = opE y (opE x (opE (opE y x) y)) := by
  simp only [opNCOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, heq⟩
  rw [opE_eq_opNC y x hc1, opE_eq_opNC _ y hc2, opE_eq_opNC x _ hc3, opE_eq_opNC y _ hc4]
  exact heq.symm

private lemma opNCOk_shiftBy (s : Nat) {x y : Elem} (h : opNCOk x y = true) :
    opNCOk (shiftBy s x) (shiftBy s y) = true := by
  simp only [opNCOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, heq⟩
  have hM : ∀ u v, hasM (shiftBy s u) (shiftBy s v) = hasM u v := by
    intro u v; cases u <;> cases v <;> rfl
  have hs1 := opNC_shiftBy s y x hm1
  have hs2 := opNC_shiftBy s (opNC y x) y hm2
  have hs3 := opNC_shiftBy s x (opNC (opNC y x) y) hm3
  have hs4 := opNC_shiftBy s y (opNC x (opNC (opNC y x) y)) hm4
  rw [hs1, hs2, hs3, hs4]
  simp [hM, isCoset_shiftBy, hm1, hm2, hm3, hm4, hc1, hc2, hc3, hc4, heq]

private def allNat (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => f a && allNat f (a + 1) n

private lemma allNat_spec (f : Nat → Bool) (a n : Nat) (h : allNat f a n = true)
    (k : Nat) (hlo : a ≤ k) (hhi : k < a + n) : f k = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true] at h
    by_cases hk : k = a
    · subst hk; exact h.1
    · exact ih (a + 1) h.2 (by omega) (by omega)

private def checkMM (d : Nat) : Bool :=
  if h : d < 168 then
    d == 42 || d == 84 || d == 126 || opNCOk (.m ⟨0, by omega⟩) (.m ⟨d, h⟩)
  else true

private lemma checkMM_0 : allNat checkMM 0 21 = true := by rfl
private lemma checkMM_1 : allNat checkMM 21 21 = true := by rfl
private lemma checkMM_2 : allNat checkMM 42 21 = true := by rfl
private lemma checkMM_3 : allNat checkMM 63 21 = true := by rfl
private lemma checkMM_4 : allNat checkMM 84 21 = true := by rfl
private lemma checkMM_5 : allNat checkMM 105 21 = true := by rfl
private lemma checkMM_6 : allNat checkMM 126 21 = true := by rfl
private lemma checkMM_7 : allNat checkMM 147 21 = true := by rfl

private lemma opNC_mm (d : Fin 168) :
    d.val = 42 ∨ d.val = 84 ∨ d.val = 126 ∨
      opNCOk (.m ⟨0, by omega⟩) (.m d) = true := by
  have hc : checkMM d.val = true := by
    by_cases h0 : d.val < 21
    · exact allNat_spec checkMM 0 21 checkMM_0 d.val (by omega) (by omega)
    by_cases h1 : d.val < 42
    · exact allNat_spec checkMM 21 21 checkMM_1 d.val (by omega) (by omega)
    by_cases h2 : d.val < 63
    · exact allNat_spec checkMM 42 21 checkMM_2 d.val (by omega) (by omega)
    by_cases h3 : d.val < 84
    · exact allNat_spec checkMM 63 21 checkMM_3 d.val (by omega) (by omega)
    by_cases h4 : d.val < 105
    · exact allNat_spec checkMM 84 21 checkMM_4 d.val (by omega) (by omega)
    by_cases h5 : d.val < 126
    · exact allNat_spec checkMM 105 21 checkMM_5 d.val (by omega) (by omega)
    by_cases h6 : d.val < 147
    · exact allNat_spec checkMM 126 21 checkMM_6 d.val (by omega) (by omega)
    · exact allNat_spec checkMM 147 21 checkMM_7 d.val (by omega) (by omega)
  simp only [checkMM, d.isLt, ↓reduceDIte, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hc))

private lemma opNC_ma :
    ∀ r : Fin 21, r.val = 0 ∨ opNCOk (.m ⟨0, by omega⟩) (.a r) = true := by decide

private lemma opNC_am :
    ∀ r : Fin 21, r.val = 0 ∨ opNCOk (.a r) (.m ⟨0, by omega⟩) = true := by decide

private lemma opNC_mb :
    ∀ r : Fin 8, opNCOk (.m ⟨0, by omega⟩) (.b r) = true := by decide

private lemma opNC_bm :
    ∀ r : Fin 8, opNCOk (.b r) (.m ⟨0, by omega⟩) = true := by decide

private lemma cosetVal_congr {r1 r2 p1 p2 : Nat} (hr : r1 % 42 = r2 % 42) (hp : p1 % 5 = p2 % 5) :
    cosetVal r1 p1 = cosetVal r2 p2 := by
  simp only [cosetVal, hp]
  split_ifs
  · apply congrArg Elem.a; apply Fin.ext; dsimp only; omega
  · apply congrArg Elem.m; apply Fin.ext; dsimp only; omega

private lemma opE_cosetVal (r p q : Nat) (hp : p < 5) (hq : q < 5) (hpq : p ≠ q) :
    opE (cosetVal r p) (cosetVal r q) = cosetVal r ((2 * p + 5 - q) % 5) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hq0 : q ≠ 0 := Ne.symm hpq
    have hcp : cosetVal r 0 = .a ⟨r % 21, Nat.mod_lt _ (by omega)⟩ := by
      simp [cosetVal]
    have hcq : cosetVal r q = .m ⟨r % 42 + 42 * (q - 1), by omega⟩ := by
      simp [cosetVal, Nat.mod_eq_of_lt hq, hq0]
    rw [hcp, hcq]
    dsimp only [opE]
    have hr : (r % 21 + 21 - (r % 42 + 42 * (q - 1)) % 21) % 21 = 0 := by omega
    rw [if_pos hr]
    apply cosetVal_congr <;> omega
  · by_cases hq0 : q = 0
    · subst hq0
      have hcp : cosetVal r p = .m ⟨r % 42 + 42 * (p - 1), by omega⟩ := by
        simp [cosetVal, Nat.mod_eq_of_lt hp, hp0]
      have hcq : cosetVal r 0 = .a ⟨r % 21, Nat.mod_lt _ (by omega)⟩ := by
        simp [cosetVal]
      rw [hcp, hcq]
      dsimp only [opE]
      have hr : (r % 21 + 21 - (r % 42 + 42 * (p - 1)) % 21) % 21 = 0 := by omega
      rw [if_pos hr]
      apply cosetVal_congr <;> omega
    · have hcp : cosetVal r p = .m ⟨r % 42 + 42 * (p - 1), by omega⟩ := by
        simp [cosetVal, Nat.mod_eq_of_lt hp, hp0]
      have hcq : cosetVal r q = .m ⟨r % 42 + 42 * (q - 1), by omega⟩ := by
        simp [cosetVal, Nat.mod_eq_of_lt hq, hq0]
      rw [hcp, hcq]
      dsimp only [opE]
      have hd : ((r % 42 + 42 * (q - 1)) + 168 - (r % 42 + 42 * (p - 1))) % 168 = 42 ∨
          ((r % 42 + 42 * (q - 1)) + 168 - (r % 42 + 42 * (p - 1))) % 168 = 84 ∨
          ((r % 42 + 42 * (q - 1)) + 168 - (r % 42 + 42 * (p - 1))) % 168 = 126 := by omega
      rw [if_pos hd]
      apply cosetVal_congr <;> omega

private lemma coset_eq677 (r p q : Nat) (hp : p < 5) (hq : q < 5) (hpq : p ≠ q) :
    cosetVal r p =
      opE (cosetVal r q)
        (opE (cosetVal r p) (opE (opE (cosetVal r q) (cosetVal r p)) (cosetVal r q))) := by
  have h1 : (2 * q + 5 - p) % 5 ≠ q := by omega
  have h2 : (2 * ((2 * q + 5 - p) % 5) + 5 - q) % 5 ≠ p := by omega
  have h3 : (2 * p + 5 - (2 * ((2 * q + 5 - p) % 5) + 5 - q) % 5) % 5 ≠ q := by omega
  have h4 : (2 * q + 5 - (2 * p + 5 - (2 * ((2 * q + 5 - p) % 5) + 5 - q) % 5) % 5) % 5 = p := by omega
  rw [opE_cosetVal r q p hq hp hpq.symm,
      opE_cosetVal r _ q (Nat.mod_lt _ (by omega)) hq h1,
      opE_cosetVal r p _ hp (Nat.mod_lt _ (by omega)) h2.symm,
      opE_cosetVal r q _ hq (Nat.mod_lt _ (by omega)) h3.symm,
      h4]

private lemma op29_shift (i j s : Nat) :
    op29 ((i + s) % 29) ((j + s) % 29) = (op29 i j + s) % 29 := by
  simp only [op29]
  have hd : (((j + s) % 29) % 29 + 29 - ((i + s) % 29) % 29) % 29 =
      (j % 29 + 29 - i % 29) % 29 := by omega
  rw [hd]
  split_ifs <;> omega

private lemma op29_e677_zero :
    ∀ d : Fin 29, op29 d.val (op29 0 (op29 (op29 d.val 0) d.val)) = 0 := by decide

private lemma op29_e677 (i j : Nat) :
    op29 j (op29 i (op29 (op29 j i) j)) = i % 29 := by
  let d := (j % 29 + 29 - i % 29) % 29
  have h0 : op29 j i = op29 ((d + i) % 29) ((0 + i) % 29) := by
    simp only [op29]
    have h1 : (0 + i) % 29 % 29 = i % 29 := by omega
    have h2 : (d + i) % 29 % 29 = j % 29 := by omega
    rw [h1, h2]
  have h1 : op29 j i = (op29 d 0 + i) % 29 := by rw [h0, op29_shift]
  have h2 : op29 (op29 j i) j = (op29 (op29 d 0) d + i) % 29 := by
    rw [h1, ← op29_shift (op29 d 0) d i]
    have hd : (d + i) % 29 = j % 29 := by omega
    simp only [op29, Nat.mod_mod, hd]
  have h3 : op29 i (op29 (op29 j i) j) = (op29 0 (op29 (op29 d 0) d) + i) % 29 := by
    rw [h2, ← op29_shift 0 (op29 (op29 d 0) d) i]
    simp only [op29, Nat.zero_add, Nat.mod_mod]
  have h4 : op29 j (op29 i (op29 (op29 j i) j)) =
      (op29 d (op29 0 (op29 (op29 d 0) d)) + i) % 29 := by
    rw [h3, ← op29_shift d (op29 0 (op29 (op29 d 0) d)) i]
    have hd : (d + i) % 29 = j % 29 := by omega
    simp only [op29, Nat.mod_mod, hd]
  rw [h4, op29_e677_zero ⟨d, Nat.mod_lt _ (by omega)⟩]; omega

private lemma to29_from29 : ∀ k : Fin 29, to29 (from29 k.val) = k.val := by decide

private lemma from29_to29_a : ∀ i : Fin 21, from29 (to29 (.a i)) = .a i := by decide

private lemma from29_to29_b : ∀ i : Fin 8, from29 (to29 (.b i)) = .b i := by decide

private lemma opE_ss (x y : Elem) (hx : ∀ i, x ≠ .m i) (hy : ∀ i, y ≠ .m i) :
    opE x y = from29 (op29 (to29 x) (to29 y)) := by
  cases x with
  | m i => exact (hx i rfl).elim
  | a _ => cases y with | m j => exact (hy j rfl).elim | a _ => rfl | b _ => rfl
  | b _ => cases y with | m j => exact (hy j rfl).elim | a _ => rfl | b _ => rfl

private def isM : Elem → Bool
  | .m _ => true
  | _ => false

private lemma from29_ne_m (k : Nat) (i : Fin 168) (hk : k < 29) : from29 k ≠ .m i := by
  have hcheck : ∀ k : Fin 29, isM (from29 k.val) = false := by decide
  have h := hcheck ⟨k, hk⟩
  intro heq; rw [heq] at h; exact Bool.noConfusion h

private lemma op29_lt (u v : Nat) : op29 u v < 29 := by
  simp only [op29]; split_ifs <;> omega

private lemma m_eq_cosetVal (i : Fin 168) :
    Elem.m i = cosetVal (i.val % 42) (i.val / 42 + 1) := by
  simp only [cosetVal]
  have h1 : (i.val / 42 + 1) % 5 ≠ 0 := by omega
  have h2 : i.val % 42 + 42 * ((i.val / 42 + 1) % 5 - 1) = i.val := by omega
  simp [h1, h2]

private lemma opE_e677_all (x y : Elem) : x = opE y (opE x (opE (opE y x) y)) := by
  cases x with
  | m i =>
    cases y with
    | m j =>
      let d : Fin 168 := ⟨(j.val + 168 - i.val) % 168, Nat.mod_lt _ (by omega)⟩
      rcases opNC_mm d with hd | hd | hd | hok
      · have hd' : (j.val + 168 - i.val) % 168 = 42 := hd
        have hy : Elem.m j = cosetVal (i.val % 42) (j.val / 42 + 1) := by
          simp only [cosetVal]; have h1 : (j.val / 42 + 1) % 5 ≠ 0 := by omega
          have h2 : i.val % 42 + 42 * ((j.val / 42 + 1) % 5 - 1) = j.val := by omega
          simp [h1, h2]
        rw [m_eq_cosetVal i, hy]; exact coset_eq677 _ _ _ (by omega) (by omega) (by omega)
      · have hd' : (j.val + 168 - i.val) % 168 = 84 := hd
        have hy : Elem.m j = cosetVal (i.val % 42) (j.val / 42 + 1) := by
          simp only [cosetVal]; have h1 : (j.val / 42 + 1) % 5 ≠ 0 := by omega
          have h2 : i.val % 42 + 42 * ((j.val / 42 + 1) % 5 - 1) = j.val := by omega
          simp [h1, h2]
        rw [m_eq_cosetVal i, hy]; exact coset_eq677 _ _ _ (by omega) (by omega) (by omega)
      · have hd' : (j.val + 168 - i.val) % 168 = 126 := hd
        have hy : Elem.m j = cosetVal (i.val % 42) (j.val / 42 + 1) := by
          simp only [cosetVal]; have h1 : (j.val / 42 + 1) % 5 ≠ 0 := by omega
          have h2 : i.val % 42 + 42 * ((j.val / 42 + 1) % 5 - 1) = j.val := by omega
          simp [h1, h2]
        rw [m_eq_cosetVal i, hy]; exact coset_eq677 _ _ _ (by omega) (by omega) (by omega)
      · have hsh := opNCOk_shiftBy i.val hok
        have hxs : shiftBy i.val (.m ⟨0, by omega⟩) = .m i := by
          apply congrArg Elem.m; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
        have hys : shiftBy i.val (.m d) = .m j := by
          apply congrArg Elem.m; apply Fin.ext; simp only [d]; omega
        rw [hxs, hys] at hsh
        exact opE_eq677_of_opNCOk hsh
    | a j =>
      let r : Fin 21 := ⟨(j.val + 21 - i.val % 21) % 21, Nat.mod_lt _ (by omega)⟩
      rcases opNC_ma r with hr | hok
      · have hr' : (j.val + 21 - i.val % 21) % 21 = 0 := hr
        have hy : Elem.a j = cosetVal (i.val % 42) 0 := by
          simp only [cosetVal, Nat.mod_eq_of_lt (by omega : 0 < 5), ↓reduceIte]
          apply congrArg Elem.a; apply Fin.ext; dsimp only; omega
        rw [m_eq_cosetVal i, hy]; exact coset_eq677 _ _ _ (by omega) (by omega) (by omega)
      · have hsh := opNCOk_shiftBy i.val hok
        have hxs : shiftBy i.val (.m ⟨0, by omega⟩) = .m i := by
          apply congrArg Elem.m; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
        have hys : shiftBy i.val (.a r) = .a j := by
          apply congrArg Elem.a; apply Fin.ext; simp only [r]; omega
        rw [hxs, hys] at hsh
        exact opE_eq677_of_opNCOk hsh
    | b j =>
      let r : Fin 8 := ⟨(j.val + 8 - i.val % 8) % 8, Nat.mod_lt _ (by omega)⟩
      have hsh := opNCOk_shiftBy i.val (opNC_mb r)
      have hxs : shiftBy i.val (.m ⟨0, by omega⟩) = .m i := by
        apply congrArg Elem.m; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      have hys : shiftBy i.val (.b r) = .b j := by
        apply congrArg Elem.b; apply Fin.ext; simp only [r]; omega
      rw [hxs, hys] at hsh
      exact opE_eq677_of_opNCOk hsh
  | a i =>
    cases y with
    | m j =>
      let r : Fin 21 := ⟨(i.val + 21 - j.val % 21) % 21, Nat.mod_lt _ (by omega)⟩
      rcases opNC_am r with hr | hok
      · have hr' : (i.val + 21 - j.val % 21) % 21 = 0 := hr
        have hx : Elem.a i = cosetVal (j.val % 42) 0 := by
          simp only [cosetVal, Nat.mod_eq_of_lt (by omega : 0 < 5), ↓reduceIte]
          apply congrArg Elem.a; apply Fin.ext; dsimp only; omega
        rw [hx, m_eq_cosetVal j]; exact coset_eq677 _ _ _ (by omega) (by omega) (by omega)
      · have hsh := opNCOk_shiftBy j.val hok
        have hxs : shiftBy j.val (.a r) = .a i := by
          apply congrArg Elem.a; apply Fin.ext; simp only [r]; omega
        have hys : shiftBy j.val (.m ⟨0, by omega⟩) = .m j := by
          apply congrArg Elem.m; apply Fin.ext; simp [Nat.mod_eq_of_lt j.isLt]
        rw [hxs, hys] at hsh
        exact opE_eq677_of_opNCOk hsh
    | a j =>
      rw [opE_ss (.a j) (.a i) (by simp) (by simp),
          opE_ss _ (.a j) (from29_ne_m _ · (op29_lt _ _)) (by simp),
          opE_ss (.a i) _ (by simp) (from29_ne_m _ · (op29_lt _ _)),
          opE_ss (.a j) _ (by simp) (from29_ne_m _ · (op29_lt _ _))]
      simp only [to29_from29 ⟨_, op29_lt _ _⟩]
      rw [op29_e677]
      have hto : ∀ i : Fin 21, to29 (.a i) < 29 := by decide
      rw [Nat.mod_eq_of_lt (hto i), from29_to29_a]
    | b j =>
      rw [opE_ss (.b j) (.a i) (by simp) (by simp),
          opE_ss _ (.b j) (from29_ne_m _ · (op29_lt _ _)) (by simp),
          opE_ss (.a i) _ (by simp) (from29_ne_m _ · (op29_lt _ _)),
          opE_ss (.b j) _ (by simp) (from29_ne_m _ · (op29_lt _ _))]
      simp only [to29_from29 ⟨_, op29_lt _ _⟩]
      rw [op29_e677]
      have hto : ∀ i : Fin 21, to29 (.a i) < 29 := by decide
      rw [Nat.mod_eq_of_lt (hto i), from29_to29_a]
  | b i =>
    cases y with
    | m j =>
      let r : Fin 8 := ⟨(i.val + 8 - j.val % 8) % 8, Nat.mod_lt _ (by omega)⟩
      have hsh := opNCOk_shiftBy j.val (opNC_bm r)
      have hxs : shiftBy j.val (.b r) = .b i := by
        apply congrArg Elem.b; apply Fin.ext; simp only [r]; omega
      have hys : shiftBy j.val (.m ⟨0, by omega⟩) = .m j := by
        apply congrArg Elem.m; apply Fin.ext; simp [Nat.mod_eq_of_lt j.isLt]
      rw [hxs, hys] at hsh
      exact opE_eq677_of_opNCOk hsh
    | a j =>
      rw [opE_ss (.a j) (.b i) (by simp) (by simp),
          opE_ss _ (.a j) (from29_ne_m _ · (op29_lt _ _)) (by simp),
          opE_ss (.b i) _ (by simp) (from29_ne_m _ · (op29_lt _ _)),
          opE_ss (.a j) _ (by simp) (from29_ne_m _ · (op29_lt _ _))]
      simp only [to29_from29 ⟨_, op29_lt _ _⟩]
      rw [op29_e677]
      have hto : ∀ i : Fin 8, to29 (.b i) < 29 := by decide
      rw [Nat.mod_eq_of_lt (hto i), from29_to29_b]
    | b j =>
      rw [opE_ss (.b j) (.b i) (by simp) (by simp),
          opE_ss _ (.b j) (from29_ne_m _ · (op29_lt _ _)) (by simp),
          opE_ss (.b i) _ (by simp) (from29_ne_m _ · (op29_lt _ _)),
          opE_ss (.b j) _ (by simp) (from29_ne_m _ · (op29_lt _ _))]
      simp only [to29_from29 ⟨_, op29_lt _ _⟩]
      rw [op29_e677]
      have hto : ∀ i : Fin 8, to29 (.b i) < 29 := by decide
      rw [Nat.mod_eq_of_lt (hto i), from29_to29_b]

private instance instMagmaElem : Magma Elem := ⟨opE⟩

private lemma not_e255 : ¬ Equation255 Elem := by
  intro h
  have h0 : Elem.m ⟨0, by omega⟩ =
      opE (opE (opE (.m ⟨0, by omega⟩) (.m ⟨0, by omega⟩)) (.m ⟨0, by omega⟩)) (.m ⟨0, by omega⟩) :=
    h (.m ⟨0, by omega⟩)
  have hcalc :
      opE (opE (opE (.m ⟨0, by omega⟩) (.m ⟨0, by omega⟩)) (.m ⟨0, by omega⟩)) (.m ⟨0, by omega⟩) =
        .m ⟨49, by omega⟩ := by decide
  rw [hcalc] at h0
  injection h0 with hi
  have hv : (0 : Nat) = 49 := congrArg Fin.val hi
  omega

end OMA.E677Disproof

theorem OMA.disproof :
    ¬ (type_of% @EquationalTheories_677_255.Finite.Equation677_implies_Equation255) := by
  intro h
  exact OMA.E677Disproof.not_e255
    (h OMA.E677Disproof.Elem OMA.E677Disproof.instMagmaElem inferInstance
      OMA.E677Disproof.opE_e677_all)
