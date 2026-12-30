import OMAStatements.S_mo_191476_c2
import Mathlib

namespace OMA.Proof_mo_191476_c2

open CategoryTheory OMA.S_mo_191476_c2

universe u v w

variable {C : Type u} [Groupoid.{v} C] {A : Type w} [CommGroup A]
variable {G H : C ⥤ GrpCat.{w}} {i : ∀ x, A →* G.obj x} {p : G ⟶ H}

private lemma cg1 (a b c d e f : A) :
    a * b * c⁻¹ * (c * d * e⁻¹) = b * d * f⁻¹ * (a * f * e⁻¹) := by
  calc a * b * c⁻¹ * (c * d * e⁻¹)
      = a * b * (c⁻¹ * c) * d * e⁻¹ := by ac_rfl
    _ = a * b * d * e⁻¹ := by rw [inv_mul_cancel, mul_one]
    _ = b * d * (f⁻¹ * f) * a * e⁻¹ := by rw [inv_mul_cancel, mul_one]; ac_rfl
    _ = b * d * f⁻¹ * (a * f * e⁻¹) := by ac_rfl

private lemma cg2 (a b c d e f : A) :
    a * b * c⁻¹ * (c * d⁻¹) = (a * e⁻¹) * (b * f⁻¹) * (e * f * d⁻¹) := by
  calc a * b * c⁻¹ * (c * d⁻¹)
      = a * b * (c⁻¹ * c) * d⁻¹ := by ac_rfl
    _ = a * b * d⁻¹ := by rw [inv_mul_cancel, mul_one]
    _ = a * b * (e⁻¹ * e) * (f⁻¹ * f) * d⁻¹ := by simp only [inv_mul_cancel, mul_one]
    _ = (a * e⁻¹) * (b * f⁻¹) * (e * f * d⁻¹) := by ac_rfl

private structure ActProps (r : Act H A) : Prop where
  one : ∀ x h, r x h 1 = 1
  mul : ∀ x h a b, r x h (a * b) = r x h a * r x h b
  inv : ∀ x h a, r x h a⁻¹ = (r x h a)⁻¹
  act_mul : ∀ x h k a, r x (h * k) a = r x h (r x k a)
  nat : ∀ x y (e : x ⟶ y) h a, r y ((H.map e).hom h) a = r x h a

private lemma delta_closed {r : Act H A} (hr : ActProps r) (b : One H A) :
    closed r (delta r b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h k l
    simp only [delta, hr.mul, hr.inv, hr.act_mul, mul_assoc]
    rw [← mul_assoc]
    simpa [mul_assoc] using cg1 (b x h) (r x h (b x k)) (b x (h * k))
      (r x h (r x k (b x l))) (b x (h * (k * l))) (r x h (b x (k * l)))
  · intro x y e h k
    simp only [delta, hr.mul, hr.inv, map_mul, hr.nat]
    exact cg2 (b x h) (r x h (b x k)) (b x (h * k))
      (b y ((H.map e).hom h * (H.map e).hom k))
      (b y ((H.map e).hom h)) (r x h (b y ((H.map e).hom k)))
  · intro x y t e f h
    simp only [delta, CategoryTheory.Functor.map_comp, GrpCat.comp_apply]
    calc b x h * (b t ((H.map f).hom ((H.map e).hom h)))⁻¹
        = (b x h * (b y ((H.map e).hom h))⁻¹) *
            (b y ((H.map e).hom h) * (b t ((H.map f).hom ((H.map e).hom h)))⁻¹) := by group

private lemma delta_one {r : Act H A} (hr : ActProps r) : delta r 1 = 1 := by
  apply Prod.ext <;> funext <;> simp [delta, hr.one]

private lemma delta_mul {r : Act H A} (hr : ActProps r) (b c : One H A) :
    delta r (b * c) = delta r b * delta r c := by
  apply Prod.ext
  · funext x h k
    show (b x h * c x h) * r x h (b x k * c x k) * (b x (h * k) * c x (h * k))⁻¹ =
      (b x h * r x h (b x k) * (b x (h * k))⁻¹) *
      (c x h * r x h (c x k) * (c x (h * k))⁻¹)
    rw [hr.mul, mul_inv]; ac_rfl
  · funext x y e h
    show (b x h * c x h) * (b y ((H.map e).hom h) * c y ((H.map e).hom h))⁻¹ =
      (b x h * (b y ((H.map e).hom h))⁻¹) *
      (c x h * (c y ((H.map e).hom h))⁻¹)
    rw [mul_inv]; ac_rfl

private lemma delta_inv {r : Act H A} (hr : ActProps r) (b : One H A) :
    delta r b⁻¹ = (delta r b)⁻¹ := by
  have h := delta_mul hr b b⁻¹
  rw [mul_inv_cancel, delta_one hr] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private def closedSubgroup {r : Act H A} (hr : ActProps r) : Subgroup (Two H A) where
  carrier := {z | closed r z}
  one_mem' := by refine ⟨?_, ?_, ?_⟩ <;> intro <;> simp [hr.one]
  mul_mem' := by
    intro z w hz hw
    rcases hz with ⟨hz1, hz2, hz3⟩
    rcases hw with ⟨hw1, hw2, hw3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x h k l
      show (z.1 x h k * w.1 x h k) * (z.1 x (h * k) l * w.1 x (h * k) l) =
        r x h (z.1 x k l * w.1 x k l) * (z.1 x h (k * l) * w.1 x h (k * l))
      rw [hr.mul]
      calc (z.1 x h k * w.1 x h k) * (z.1 x (h * k) l * w.1 x (h * k) l)
          = (z.1 x h k * z.1 x (h * k) l) * (w.1 x h k * w.1 x (h * k) l) := by ac_rfl
        _ = (r x h (z.1 x k l) * z.1 x h (k * l)) * (r x h (w.1 x k l) * w.1 x h (k * l)) := by
            rw [hz1, hw1]
        _ = (r x h (z.1 x k l) * r x h (w.1 x k l)) * (z.1 x h (k * l) * w.1 x h (k * l)) := by
            ac_rfl
    · intro x y e h k
      show (z.1 x h k * w.1 x h k) * (z.2 x y e (h * k) * w.2 x y e (h * k)) =
        (z.2 x y e h * w.2 x y e h) * r x h (z.2 x y e k * w.2 x y e k) *
          (z.1 y ((H.map e).hom h) ((H.map e).hom k) * w.1 y ((H.map e).hom h) ((H.map e).hom k))
      rw [hr.mul]
      calc (z.1 x h k * w.1 x h k) * (z.2 x y e (h * k) * w.2 x y e (h * k))
          = (z.1 x h k * z.2 x y e (h * k)) * (w.1 x h k * w.2 x y e (h * k)) := by ac_rfl
        _ = (z.2 x y e h * r x h (z.2 x y e k) * z.1 y ((H.map e).hom h) ((H.map e).hom k)) *
            (w.2 x y e h * r x h (w.2 x y e k) * w.1 y ((H.map e).hom h) ((H.map e).hom k)) := by
            rw [hz2, hw2]
        _ = (z.2 x y e h * w.2 x y e h) * (r x h (z.2 x y e k) * r x h (w.2 x y e k)) *
            (z.1 y ((H.map e).hom h) ((H.map e).hom k) * w.1 y ((H.map e).hom h) ((H.map e).hom k)) := by
            ac_rfl
    · intro x y t e f h
      show z.2 x t (e ≫ f) h * w.2 x t (e ≫ f) h =
        (z.2 x y e h * w.2 x y e h) *
          (z.2 y t f ((H.map e).hom h) * w.2 y t f ((H.map e).hom h))
      rw [hz3, hw3]; ac_rfl
  inv_mem' := by
    intro z hz
    rcases hz with ⟨hz1, hz2, hz3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x h k l
      show (z.1 x h k)⁻¹ * (z.1 x (h * k) l)⁻¹ = r x h (z.1 x k l)⁻¹ * (z.1 x h (k * l))⁻¹
      rw [hr.inv, ← mul_inv, ← mul_inv, hz1]
    · intro x y e h k
      show (z.1 x h k)⁻¹ * (z.2 x y e (h * k))⁻¹ =
        (z.2 x y e h)⁻¹ * r x h (z.2 x y e k)⁻¹ *
          (z.1 y ((H.map e).hom h) ((H.map e).hom k))⁻¹
      rw [hr.inv, ← mul_inv, ← mul_inv, ← mul_inv, hz2]
    · intro x y t e f h
      show (z.2 x t (e ≫ f) h)⁻¹ = (z.2 x y e h)⁻¹ * (z.2 y t f ((H.map e).hom h))⁻¹
      rw [← mul_inv, hz3]

private def deltaHom {r : Act H A} (hr : ActProps r) : One H A →* closedSubgroup hr where
  toFun b := ⟨delta r b, delta_closed hr b⟩
  map_one' := Subtype.ext (delta_one hr)
  map_mul' b c := Subtype.ext (delta_mul hr b c)

theorem prove_main (C : Type u) [Groupoid.{v} C] (A : Type w) [CommGroup A]
    (G H : C ⥤ GrpCat.{w}) (i : ∀ x, A →* G.obj x) (p : G ⟶ H)
    (hi : ∀ x, Function.Injective (i x))
    (hp : ∀ x, Function.Surjective (p.app x).hom)
    (hexact : ∀ x g, (p.app x).hom g = 1 ↔ ∃ a, i x a = g)
    (hmap_i : ∀ x y (e : x ⟶ y) a, (G.map e).hom (i x a) = i y a) :
    ∃ r : Act H A, actionOf i p r ∧
      (∃ Z : Subgroup (Two H A), (∀ z, (z ∈ Z ↔ closed r z)) ∧
        ∃ d : One H A →* Z, ∀ b, (d b).val = delta r b) ∧
      (∀ b, closed r (delta r b)) ∧
      (∀ s, sectionOf p s → ∃! z, defects i s z) ∧
      ∀ s z, sectionOf p s → defects i s z →
        closed r z ∧
        (∀ t v, sectionOf p t → defects i t v → cls r z = cls r v) ∧
        (cls r z = cls r 1 ↔ ∃ j : H ⟶ G, j ≫ p = 𝟙 H) := by
  have hker_conj : ∀ x (g : G.obj x) (a : A), ∃ a' : A, i x a' = g * i x a * g⁻¹ := by
    intro x g a
    have h1 : (p.app x).hom (i x a) = 1 := (hexact x (i x a)).mpr ⟨a, rfl⟩
    exact (hexact x _).mp (by simp [map_mul, map_inv, h1])
  let r : Act H A := fun x h a =>
    Classical.choose (hker_conj x (Classical.choose (hp x h)) a)
  have hr_spec : ∀ x h a,
      i x (r x h a) = Classical.choose (hp x h) * i x a * (Classical.choose (hp x h))⁻¹ :=
    fun x h a => Classical.choose_spec (hker_conj x (Classical.choose (hp x h)) a)
  have hr_act : actionOf i p r := by
    intro x g a
    rw [hr_spec]
    have hdiff : (p.app x).hom (Classical.choose (hp x ((p.app x).hom g)) * g⁻¹) = 1 := by
      simp [map_mul, map_inv, Classical.choose_spec (hp x ((p.app x).hom g))]
    obtain ⟨c, hc⟩ := (hexact x _).mp hdiff
    have hcg : Classical.choose (hp x ((p.app x).hom g)) = i x c * g := by
      calc Classical.choose (hp x ((p.app x).hom g))
          = (Classical.choose (hp x ((p.app x).hom g)) * g⁻¹) * g := by group
        _ = i x c * g := by rw [hc]
    rw [hcg]
    have hcomm : i x c * (g * i x a * g⁻¹) = (g * i x a * g⁻¹) * i x c := by
      obtain ⟨a', ha'⟩ := hker_conj x g a
      rw [← ha', ← map_mul, ← map_mul, mul_comm]
    calc (i x c * g) * i x a * (i x c * g)⁻¹
        = i x c * (g * i x a * g⁻¹) * (i x c)⁻¹ := by group
      _ = (g * i x a * g⁻¹) * i x c * (i x c)⁻¹ := by rw [hcomm]
      _ = g * i x a * g⁻¹ := by group
  have hr : ActProps r :=
    { one := fun x h => by
        apply hi x; obtain ⟨g, rfl⟩ := hp x h; rw [hr_act, map_one]; group
      mul := fun x h a b => by
        apply hi x; obtain ⟨g, rfl⟩ := hp x h
        rw [map_mul, hr_act, hr_act, hr_act, map_mul]; group
      inv := fun x h a => by
        apply hi x; obtain ⟨g, rfl⟩ := hp x h
        rw [map_inv, hr_act, hr_act, map_inv]; group
      act_mul := fun x h k a => by
        apply hi x; obtain ⟨g, rfl⟩ := hp x h; obtain ⟨g', rfl⟩ := hp x k
        rw [← map_mul, hr_act, hr_act, hr_act]; group
      nat := fun x y e h a => by
        apply hi y; obtain ⟨g, rfl⟩ := hp x h
        have hn := congr_fun (congr_arg DFunLike.coe (congr_arg GrpCat.Hom.hom (p.naturality e))) g
        have hcomm : (H.map e).hom ((p.app x).hom g) = (p.app y).hom ((G.map e).hom g) := hn.symm
        rw [hcomm, hr_act, ← hmap_i x y e a, ← map_inv, ← map_mul, ← map_mul,
            ← hr_act x g a, hmap_i x y e] }
  have hdef_ex : ∀ s, sectionOf p s → ∃! z, defects i s z := by
    intro s hs
    have h1 : ∀ x h k, ∃ a : A, i x a = s x h * s x k * (s x (h * k))⁻¹ := by
      intro x h k; apply (hexact x _).mp
      rw [map_mul, map_inv, map_mul, hs x h, hs x k, hs x (h * k), mul_inv_cancel]
    have h2 : ∀ x y (e : x ⟶ y) h,
        ∃ a : A, i y a = (G.map e).hom (s x h) * (s y ((H.map e).hom h))⁻¹ := by
      intro x y e h
      have hn := congr_fun (congr_arg DFunLike.coe (congr_arg GrpCat.Hom.hom (p.naturality e))) (s x h)
      have hpg : (p.app y).hom ((G.map e).hom (s x h)) = (H.map e).hom h := by
        change (G.map e ≫ p.app y).hom (s x h) = (H.map e).hom h
        rw [hn]
        change (H.map e).hom ((p.app x).hom (s x h)) = (H.map e).hom h
        rw [hs x h]
      apply (hexact y _).mp
      rw [map_mul, map_inv, hpg, hs y ((H.map e).hom h), mul_inv_cancel]
    let z : Two H A :=
      (fun x h k => Classical.choose (h1 x h k),
       fun x y e h => Classical.choose (h2 x y e h))
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · intro x h k
      change s x h * s x k = i x (Classical.choose (h1 x h k)) * s x (h * k)
      rw [Classical.choose_spec (h1 x h k)]; group
    · intro x y e h
      change (G.map e).hom (s x h) =
        i y (Classical.choose (h2 x y e h)) * s y ((H.map e).hom h)
      rw [Classical.choose_spec (h2 x y e h)]; group
    · rintro w ⟨hw1, hw2⟩
      apply Prod.ext
      · funext x h k; apply hi x
        exact mul_right_cancel (b := s x (h * k)) (by
          rw [← hw1 x h k, Classical.choose_spec (h1 x h k)]; group)
      · funext x y e h; apply hi y
        exact mul_right_cancel (b := s y ((H.map e).hom h)) (by
          rw [← hw2 x y e h, Classical.choose_spec (h2 x y e h)]; group)
  have hdef_closed : ∀ s z, sectionOf p s → defects i s z → closed r z := by
    rintro s z hs ⟨hz1, hz2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x h k l; apply hi x; apply mul_right_cancel (b := s x (h * k * l))
      have hL : (s x h * s x k) * s x l =
          i x (z.1 x h k * z.1 x (h * k) l) * s x (h * k * l) := by
        rw [hz1 x h k, mul_assoc, hz1 x (h * k) l, ← mul_assoc, ← map_mul]
      have hR : s x h * (s x k * s x l) =
          i x (r x h (z.1 x k l) * z.1 x h (k * l)) * s x (h * k * l) := by
        rw [hz1 x k l, ← mul_assoc]
        have hswap : s x h * i x (z.1 x k l) = i x (r x h (z.1 x k l)) * s x h := by
          have ha := hr_act x (s x h) (z.1 x k l); rw [hs x h] at ha; rw [ha]; group
        rw [hswap, mul_assoc, hz1 x h (k * l), ← mul_assoc, ← map_mul, mul_assoc]
      rw [← hL, ← hR, mul_assoc]
    · intro x y e h k; apply hi y; apply mul_right_cancel (b := s y ((H.map e).hom (h * k)))
      have hL : (G.map e).hom (s x h * s x k) =
          i y (z.1 x h k * z.2 x y e (h * k)) * s y ((H.map e).hom (h * k)) := by
        rw [hz1 x h k, map_mul, hmap_i x y e, hz2 x y e (h * k), ← mul_assoc, ← map_mul]
      have hR : (G.map e).hom (s x h) * (G.map e).hom (s x k) =
          i y (z.2 x y e h * r x h (z.2 x y e k) *
            z.1 y ((H.map e).hom h) ((H.map e).hom k)) *
            s y ((H.map e).hom (h * k)) := by
        rw [hz2 x y e h, hz2 x y e k]
        have hswap : s y ((H.map e).hom h) * i y (z.2 x y e k) =
            i y (r x h (z.2 x y e k)) * s y ((H.map e).hom h) := by
          have ha := hr_act y (s y ((H.map e).hom h)) (z.2 x y e k)
          rw [hs y ((H.map e).hom h), hr.nat x y e h] at ha; rw [ha]; group
        calc (i y (z.2 x y e h) * s y ((H.map e).hom h)) *
                (i y (z.2 x y e k) * s y ((H.map e).hom k))
            = i y (z.2 x y e h) * (s y ((H.map e).hom h) * i y (z.2 x y e k)) *
                s y ((H.map e).hom k) := by group
          _ = i y (z.2 x y e h) * (i y (r x h (z.2 x y e k)) * s y ((H.map e).hom h)) *
                s y ((H.map e).hom k) := by rw [hswap]
          _ = i y (z.2 x y e h) * i y (r x h (z.2 x y e k)) *
                (s y ((H.map e).hom h) * s y ((H.map e).hom k)) := by group
          _ = i y (z.2 x y e h) * i y (r x h (z.2 x y e k)) *
                (i y (z.1 y ((H.map e).hom h) ((H.map e).hom k)) *
                  s y ((H.map e).hom h * (H.map e).hom k)) := by
                rw [hz1 y ((H.map e).hom h) ((H.map e).hom k)]
          _ = i y (z.2 x y e h * r x h (z.2 x y e k) *
                z.1 y ((H.map e).hom h) ((H.map e).hom k)) *
                s y ((H.map e).hom (h * k)) := by
                rw [map_mul, map_mul, ← map_mul (H.map e).hom h k]; group
      rw [← hL, ← hR, map_mul]
    · intro x y t e f h; apply hi t; apply mul_right_cancel (b := s t ((H.map (e ≫ f)).hom h))
      have hL : (G.map (e ≫ f)).hom (s x h) =
          i t (z.2 x t (e ≫ f) h) * s t ((H.map (e ≫ f)).hom h) := hz2 x t (e ≫ f) h
      have hR : (G.map f).hom ((G.map e).hom (s x h)) =
          i t (z.2 x y e h * z.2 y t f ((H.map e).hom h)) *
            s t ((H.map (e ≫ f)).hom h) := by
        rw [hz2 x y e h, map_mul, hmap_i y t f, hz2 y t f ((H.map e).hom h),
            ← mul_assoc, ← map_mul]
        simp [CategoryTheory.Functor.map_comp]
      rw [← hL, ← hR]; simp [CategoryTheory.Functor.map_comp]
  have hdef_shift : ∀ s z (b : One H A), sectionOf p s → defects i s z →
      defects i (fun x h => i x (b x h) * s x h) (z * delta r b) := by
    rintro s z b hs ⟨hz1, hz2⟩
    refine ⟨?_, ?_⟩
    · intro x h k
      have hswap : s x h * i x (b x k) = i x (r x h (b x k)) * s x h := by
        have ha := hr_act x (s x h) (b x k); rw [hs x h] at ha; rw [ha]; group
      show (i x (b x h) * s x h) * (i x (b x k) * s x k) =
        i x (z.1 x h k * (b x h * r x h (b x k) * (b x (h * k))⁻¹)) *
          (i x (b x (h * k)) * s x (h * k))
      calc (i x (b x h) * s x h) * (i x (b x k) * s x k)
          = i x (b x h) * (s x h * i x (b x k)) * s x k := by group
        _ = i x (b x h) * (i x (r x h (b x k)) * s x h) * s x k := by rw [hswap]
        _ = i x (b x h) * i x (r x h (b x k)) * (s x h * s x k) := by group
        _ = i x (b x h) * i x (r x h (b x k)) * (i x (z.1 x h k) * s x (h * k)) := by rw [hz1]
        _ = i x (b x h * r x h (b x k) * z.1 x h k) * s x (h * k) := by
            simp only [map_mul]; group
        _ = i x (z.1 x h k * (b x h * r x h (b x k) * (b x (h * k))⁻¹) * b x (h * k)) *
              s x (h * k) := by
            congr 2
            calc b x h * r x h (b x k) * z.1 x h k
                = z.1 x h k * b x h * r x h (b x k) * ((b x (h * k))⁻¹ * b x (h * k)) := by
                  rw [inv_mul_cancel, mul_one]; ac_rfl
              _ = z.1 x h k * (b x h * r x h (b x k) * (b x (h * k))⁻¹) * b x (h * k) := by
                  ac_rfl
        _ = i x (z.1 x h k * (b x h * r x h (b x k) * (b x (h * k))⁻¹)) *
              (i x (b x (h * k)) * s x (h * k)) := by rw [map_mul, mul_assoc]
    · intro x y e h
      show (G.map e).hom (i x (b x h) * s x h) =
        i y (z.2 x y e h * (b x h * (b y ((H.map e).hom h))⁻¹)) *
          (i y (b y ((H.map e).hom h)) * s y ((H.map e).hom h))
      rw [map_mul, hmap_i x y e, hz2 x y e h, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      calc b x h * z.2 x y e h
          = z.2 x y e h * b x h * ((b y ((H.map e).hom h))⁻¹ * b y ((H.map e).hom h)) := by
            rw [inv_mul_cancel, mul_one]; ac_rfl
        _ = z.2 x y e h * (b x h * (b y ((H.map e).hom h))⁻¹) * b y ((H.map e).hom h) := by
            ac_rfl
  have hcls_eq : ∀ s z t v, sectionOf p s → defects i s z → sectionOf p t → defects i t v →
      cls r z = cls r v := by
    intro s z t v hs hz ht hv
    have hb_ex : ∀ x h, ∃ a : A, i x a = t x h * (s x h)⁻¹ := by
      intro x h; apply (hexact x _).mp
      rw [map_mul, map_inv, ht x h, hs x h, mul_inv_cancel]
    let b : One H A := fun x h => Classical.choose (hb_ex x h)
    have ht_eq : t = fun x h => i x (b x h) * s x h := by
      funext x h; rw [Classical.choose_spec (hb_ex x h)]; group
    have hv_eq : v = z * delta r b := by
      obtain ⟨u, _, huniq⟩ := hdef_ex t ht
      exact (huniq v hv).trans (huniq _ (ht_eq ▸ hdef_shift s z b hs hz)).symm
    ext w
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨b⁻¹ * c, ?_⟩
      rw [hv_eq, delta_mul hr, delta_inv hr, mul_assoc, ← mul_assoc (delta r b), mul_inv_cancel, one_mul]
    · rintro ⟨c, rfl⟩
      refine ⟨b * c, ?_⟩
      rw [hv_eq, delta_mul hr, mul_assoc]
  exact ⟨r, hr_act, ⟨closedSubgroup hr, fun _ => Iff.rfl, deltaHom hr, fun _ => rfl⟩,
    delta_closed hr, hdef_ex, fun s z hs hz =>
      ⟨hdef_closed s z hs hz, fun t v ht hv => hcls_eq s z t v hs hz ht hv, by
        constructor
        · intro hcls1
          have hmem : z ∈ cls r 1 := by
            rw [← hcls1]; exact ⟨1, by rw [delta_one hr, mul_one]⟩
          obtain ⟨b, hb⟩ := hmem
          rw [one_mul] at hb
          let t : Lift G H := fun x h => i x (b x h)⁻¹ * s x h
          have ht_sec : sectionOf p t := by
            intro x h
            have hi1 : (p.app x).hom (i x (b x h)⁻¹) = 1 := (hexact x _).mpr ⟨_, rfl⟩
            change (p.app x).hom (i x (b x h)⁻¹ * s x h) = h
            rw [map_mul, hi1, one_mul, hs x h]
          have ht_def : defects i t 1 := by
            have hd := hdef_shift s z b⁻¹ hs hz
            rwa [hb, delta_inv hr, mul_inv_cancel] at hd
          have ht_mul : ∀ x h k, t x (h * k) = t x h * t x k := fun x h k => by
            simpa using (ht_def.1 x h k).symm
          have ht_one : ∀ x, t x 1 = 1 := fun x => by
            have h := ht_mul x 1 1; rw [mul_one] at h
            exact mul_left_cancel (a := t x 1) (by rw [← h, mul_one])
          have ht_nat : ∀ x y (e : x ⟶ y) h, (G.map e).hom (t x h) = t y ((H.map e).hom h) :=
            fun x y e h => by simpa using ht_def.2 x y e h
          let j : H ⟶ G :=
            { app := fun x => GrpCat.ofHom
                { toFun := t x, map_one' := ht_one x, map_mul' := ht_mul x }
              naturality := fun x y e => by ext h; exact (ht_nat x y e h).symm }
          refine ⟨j, ?_⟩; ext x h; exact ht_sec x h
        · rintro ⟨j, hj⟩
          let t : Lift G H := fun x h => (j.app x).hom h
          have ht_sec : sectionOf p t := fun x h =>
            congr_fun (congr_arg DFunLike.coe (congr_arg GrpCat.Hom.hom (NatTrans.congr_app hj x))) h
          have ht_def : defects i t 1 :=
            ⟨fun x h k => by simp [t, map_mul],
             fun x y e h => by
               have hn := congr_fun (congr_arg DFunLike.coe (congr_arg GrpCat.Hom.hom (j.naturality e))) h
               simp [t] at hn ⊢⟩
          exact hcls_eq s z t 1 hs hz ht_sec ht_def⟩⟩

end OMA.Proof_mo_191476_c2

universe u v w

theorem OMA.solution : type_of% @OMA.S_mo_191476_c2.main.{u, v, w} :=
  OMA.Proof_mo_191476_c2.prove_main.{u, v, w}
