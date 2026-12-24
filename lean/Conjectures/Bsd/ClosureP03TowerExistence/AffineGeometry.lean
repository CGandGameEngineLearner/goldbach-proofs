import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Shapes

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/AG/PointClosed.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A} {R S : LR A}

namespace Space.Subspace

def PointClosed (Z : X.Subspace) : Prop :=
  ∀ ⦃R⦄ (x : X R), ∃ s : Set R, ∀ {S : LR A} (f : R →ₐ[A] S),
    Z (X.mapOne f x) ↔ ∀ r ∈ s, f r = 0

namespace PointClosed

variable {Z : X.Subspace}

theorem pull (h : Z.PointClosed) (p : Y ⟶ X) : (Z.pull p).PointClosed := by
  intro R y
  obtain ⟨s, hs⟩ := h (p y)
  exact ⟨s, fun f => by rw [pull_apply, p.natural_one, hs]⟩

theorem base (h : Z.PointClosed) (φ : A →+* B) : (Z.base φ).PointClosed := by
  intro R x
  obtain ⟨s, hs⟩ := h (R := R.restrict φ) x
  refine ⟨s, fun {S} f => ?_⟩
  exact hs (S := S.restrict φ) ⟨f.toRingHom, fun a => f.commutes (φ a)⟩

theorem top : (⊤ : X.Subspace).PointClosed :=
  fun _ _ => ⟨∅, fun _ => by simp⟩

theorem detect (h : Z.PointClosed) (x : X R)
    (hd : ∀ r : R, (∀ (S : LR A) (f : R →ₐ[A] S), Z (X.mapOne f x) → f r = 0) → r = 0) :
    Z x := by
  obtain ⟨s, hs⟩ := h x
  rw [← mapOne_id x, hs]
  intro r hr
  exact hd r (fun S f hf => (hs f).mp hf r hr)

theorem of_mapOne (h : Z.PointClosed) {x : X R} {f : R →ₐ[A] S}
    (hf : Function.Injective f) (hx : Z (X.mapOne f x)) : Z x :=
  h.detect x fun _ hr => hf ((hr S f hx).trans (map_zero f).symm)

end PointClosed

end Space.Subspace

namespace Line

variable {L : Line X} {s : X.Fn}

theorem pointClosed_V (hs : s ∈ L.sects) : (L.V hs).PointClosed := by
  intro R x
  refine ⟨{s x}, ?_⟩
  intro S f
  let t : X.Test S := ⟨.one f, fun _ => x⟩
  change t.tgt s = 0 ↔ _
  rw [hs t, (L.act t).isUnit.mul_right_eq_zero]
  simp only [Set.mem_singleton_iff, forall_eq]
  rfl

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Dense.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A} {R S : LR A}

def Dense (X : Space A) (T : Set (pt A ⟶ X)) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] (φ : A →+* B) (Z : (X.base φ).Subspace),
    Z.PointClosed → (∀ p ∈ T, Z (value (X := X.base φ) (p.base φ))) →
    ∀ x : X.base φ (LR.self B), Z x

theorem Subspace.of_value [IsLocalRing A] {Z : X.Subspace} {p : pt A ⟶ X} (hp : Z (value p)) :
    Z (p (R := R) ()) := by
  erw [← ofValue_value p, ofValue_apply]
  exact Z.map_mem _ (fun _ => hp)

namespace Dense

variable {T T' : Set (pt A ⟶ X)} {U : Set (pt A ⟶ Y)}

theorem mono (h : X.Dense T) (hs : T ⊆ T') : X.Dense T' :=
  fun _ _ _ φ Z hZ hh => h φ Z hZ fun p hp => hh p (hs hp)

theorem base (h : X.Dense T) (φ : A →+* B) :
    (X.base φ).Dense ((fun p => p.base φ) '' T) :=
  fun _ _ _ ψ Z hZ hh => h (ψ.comp φ) Z hZ fun p hp => hh _ ⟨p, hp, rfl⟩

theorem test (h : X.Dense T) {Z : X.Subspace} (hZ : Z.PointClosed)
    (ht : ∀ p ∈ T, ∀ S, Z (p (R := S) ())) (x : X R) : Z x := by
  induction R using LR.induction_self with
  | step B φ => exact h φ (Z.base φ) (hZ.base φ) (fun p hp => ht p hp _) x

theorem test_value [IsLocalRing A] (h : X.Dense T) {Z : X.Subspace} (hZ : Z.PointClosed)
    (ht : ∀ p ∈ T, Z (value p)) (x : X R) : Z x :=
  h.test hZ (fun p hp _ => Subspace.of_value (ht p hp)) x

theorem eq_zero (h : X.Dense T) {L : Line X} {s : X.Fn} (hs : s ∈ L.sects)
    (ht : ∀ p ∈ T, p.comap s = 0) : s = 0 :=
  Fn.ext _ _ fun x => h.test (Line.pointClosed_V hs) (fun p hp S =>
    congrArg (fun f : (pt A).Fn => f (R := S) ()) (ht p hp)) x

theorem eq_zero_value [IsLocalRing A] (h : X.Dense T) {L : Line X} {s : X.Fn} (hs : s ∈ L.sects)
    (ht : ∀ p ∈ T, s (value p) = 0) : s = 0 :=
  Fn.ext _ _ (fun x => h.test_value (Line.pointClosed_V hs) ht x)

theorem nonempty (h : X.Dense T) (x : X R) : T.Nonempty := by
  by_contra hn
  have h1 : (1 : X.Fn) ∈ (0 : Line X).sects := Line.one_mem
  have := congrArg (fun f : X.Fn => f x) (h.eq_zero h1 fun p hp => (hn ⟨p, hp⟩).elim)
  exact one_ne_zero this

theorem image_of_split (h : X.Dense T) (p : X ⟶ Y) (i : Y ⟶ X) (hi : i ≫ p = 𝟙 Y) :
    Y.Dense ((fun x => x ≫ p) '' T) := by
  intro C _ _ φ Z hZ hh y
  have hx := h φ _ (hZ.pull (p.base φ)) (fun x hx => hh _ ⟨x,hx,rfl⟩) (i.base φ y)
  change Z ((i ≫ p).base φ y) at hx
  rw [hi] at hx
  exact hx

theorem prod (h : X.Dense T) (h' : Y.Dense U) :
    (X.prod Y).Dense (Set.image2 (fun x y => x.pair y) T U) := by
  intro C _ _ φ Z hZ hh z
  rcases z with ⟨x,y⟩
  let p := Hom.pair (𝟙 (X.base φ)) ((X.base φ).toPt ≫ ofValue (X := Y.base φ) y)
  suffices hp : Z (p x) by
    change Z (x, value (ofValue (X := Y.base φ) y)) at hp
    erw [value_ofValue (X := Y.base φ) y] at hp; exact hp
  refine h φ _ (hZ.pull p) (fun t ht => ?_) x
  exact h' φ _ (hZ.pull (Hom.pair ((Y.base φ).toPt ≫ t.base φ) (𝟙 _)))
    (fun u hu => hh _ ⟨t,ht,u,hu,rfl⟩) (value (ofValue (X := Y.base φ) y))

variable {ι : Type} {F : ι → Space A} {T : ∀ i, Set (pt A ⟶ F i)}

private theorem pi_aux [IsLocalRing A] (h : ∀ i, (F i).Dense (T i))
    {Z : (pi F).Subspace} (hZ : Z.PointClosed)
    (ht : ∀ p : ∀ i, pt A ⟶ F i, (∀ i, p i ∈ T i) → Z (value (Hom.pi p)))
    (x : pi F (LR.self A)) : Z x := by
  classical
  have step (t : Finset ι) (z : pi F (LR.self A))
      (hz : ∀ i, i ∉ t → z i ∈ value '' (T i)) : Z z := by
    induction t using Finset.induction_on generalizing z with
    | empty =>
      simp only [Finset.notMem_empty, not_false_eq_true, forall_true_left] at hz
      choose p hp e using hz
      have eq : value (Hom.pi p) = z := funext e
      rw [← eq]
      exact ht p hp
    | @insert j t _ ih =>
      rw [← vary_eq z z j (fun _ _ => rfl)]
      refine (h j).test_value (hZ.pull (vary (ofValue z) j)) (fun p hp => ih _ ?_) _
      intro i hi
      by_cases e : i = j
      · subst i
        rw [vary_same]
        exact ⟨p,hp,rfl⟩
      rw [vary_ne _ e]
      change value (ofValue z) i ∈ _
      rw [value_ofValue]
      exact hz i (by simp [e, hi])
  choose p hp using fun i => (h i).nonempty (x i)
  let z : Finset ι → pi F (LR.self A) :=
    fun t i => if i ∈ t then x i else value (p i)
  obtain ⟨S,g,hg,e⟩ := grid_pi_limit x z fun _ _ h => ite_eq_left h
  refine hZ.of_mapOne (S := S) (f := Algebra.ofId A S) ?_ ?_
  · have eq (a : A) : g (fun _ => a) = Algebra.ofId A S a := g.commutes a
    intro a b hab
    exact hg ((eq a).trans (hab.trans (eq b).symm))
  · change Z (ofValue x (R := S) ())
    have hh := (ofValue x).natural g (fun _ => ())
    change ofValue x (R := S) () = (pi F).map g (fun _ => value (ofValue x)) at hh
    rw [hh, value_ofValue, ← e]
    exact Z.map_mem g fun t => step t _ fun i hi => ⟨_, hp i, (ite_eq_right hi).symm⟩

theorem pi (h : ∀ i, (F i).Dense (T i)) :
    (pi F).Dense (Hom.pi '' {p | ∀ i, p i ∈ T i}) := by
  intro B _ _ φ Z hZ ht x
  refine pi_aux (fun i => (h i).base φ) hZ ?_ x
  intro p hp
  choose q hq e using hp
  rw [← (funext e : (fun i => (q i).base φ) = p)]
  exact ht _ ⟨q,hq,rfl⟩

end Dense

end Conjectures.Bsd.SeedEcTower.AG.Space

end

end

end


/- Adapted from EC/AG/DenseBundle.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A : Type} [CommRing A] {X : Space A}
  {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {V : Bundle X m} {W : Bundle X n} {f g : Matrix n m X.Fn}

namespace Bundle

theorem hom_eq_test (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    {S} (t : X.Test S) :
    f.map t.tgt = g.map t.tgt ↔ f.map t.src = g.map t.src := by
  constructor
  · intro h
    have e := congrArg (· * V.act t) h
    rw [hf t, hg t] at e
    replace e := congrArg ((↑(W.unit t).unit⁻¹ : Matrix n n S) * ·) e
    simpa only [← Matrix.mul_assoc, (W.unit t).val_inv_mul, Matrix.one_mul] using e
  · intro h
    have e := congrArg (W.act t * ·) h
    rw [← hf t, ← hg t] at e
    replace e := congrArg (· * (↑(V.unit t).unit⁻¹ : Matrix m m S)) e
    simpa only [Matrix.mul_assoc, (V.unit t).mul_val_inv, Matrix.mul_one] using e

def homEq (hf : f ∈ V.hom W) (hg : g ∈ V.hom W) : X.Subspace where
  mem x := f.map (Fn.eval x) = g.map (Fn.eval x)
  map_mem {_ _ _} k {x} h := (hom_eq_test hf hg ⟨k,x⟩).mpr (congrArg k.mat (funext h))

theorem pointClosed_homEq (hf : f ∈ V.hom W) (hg : g ∈ V.hom W) :
    (homEq hf hg).PointClosed := by
  intro R x
  refine ⟨Set.range fun p : n × m => f p.1 p.2 x - g p.1 p.2 x, fun k => ?_⟩
  refine (hom_eq_test hf hg ⟨.one k, fun _ => x⟩).trans ?_
  simp only [← Matrix.ext_iff, Set.forall_mem_range, Prod.forall, map_sub, sub_eq_zero]
  rfl

end Bundle

namespace Space.Dense

variable {T : Set (pt A ⟶ X)}

theorem eq_hom (h : X.Dense T) (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    (ht : ∀ p ∈ T, f.map p.comap = g.map p.comap) :
    f = g :=
  Mat.fn_ext (fun x => h.test (Bundle.pointClosed_homEq hf hg)
    (fun p hp S => congrArg (fun a : Matrix n m (pt A).Fn =>
      a.map (Fn.eval (X := pt A) (R := S) ())) (ht p hp)) x)

theorem eq_hom_value [IsLocalRing A] (h : X.Dense T) (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    (ht : ∀ p ∈ T, f.map (Fn.eval (value p)) = g.map (Fn.eval (value p))) :
    f = g :=
  Mat.fn_ext (fun x => h.test_value (Bundle.pointClosed_homEq hf hg) ht x)

end Space.Dense

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Affine.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {D : Type} [Monoid D]

namespace Spec

variable [Algebra A B]

abbrev stalk (A : Type) [CommRing A] [Algebra A B]
    (p : Ideal B) [p.IsPrime] : LR A :=
  LR.of A (Localization.AtPrime p)

def germ (A : Type) [CommRing A] [Algebra A B] (p : Ideal B) [p.IsPrime] :
    Spec A B (stalk A p) :=
  IsScalarTower.toAlgHom A B (Localization.AtPrime p)

lemma exists_mul_eq_zero (s : D →* B) (z : B)
    (h : ∀ {R} (x : Spec A B R), (∀ d, IsUnit (x (s d))) → x z = 0) :
    ∃ d, s d * z = 0 := by
  by_contra! hn
  let I : Ideal B := LinearMap.ker (LinearMap.mulRight B z)
  obtain ⟨p,hp,hle,hdis⟩ := I.exists_le_prime_disjoint (MonoidHom.mrange s)
    (Set.disjoint_left.mpr (by rintro _ hx ⟨d,rfl⟩; exact hn d hx))
  have eval := h (germ A p) fun d =>
    IsLocalization.map_units (Localization.AtPrime p)
      (⟨s d, fun hd => Set.disjoint_left.mp hdis hd ⟨d,rfl⟩⟩ : p.primeCompl)
  obtain ⟨w,hw⟩ :=
    (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) z).mp eval
  exact w.property (hle hw)

lemma coord_injective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    Function.Injective (coord A B) := by
  rw [injective_iff_map_eq_zero]
  intro b h
  obtain ⟨_,e⟩ := exists_mul_eq_zero (A := A) (1 : Unit →* B) b (fun x _ =>
    congrArg (Fn.eval x) h |>.trans (map_zero _))
  simpa using e

end Spec

namespace Space

lemma Fn.exists_mul_eq_zero (s : D →* X.Fn) (f : X.Fn)
    (h : ∀ {S} (t : X.Test S), (∀ d, IsUnit (t.src (s d))) → t.src f = 0) :
    ∃ d, s d * f = 0 := by
  by_contra! hn
  have : ∀ d, ∃ R, ∃ x : X R, s d x * f x ≠ 0 := by
    intro d
    by_contra! k
    exact hn d (Fn.ext _ _ fun _ => k _ _)
  choose R x hx using this
  let ev := AlgHom.pi fun d => Fn.eval (x d)
  obtain ⟨d,hd⟩ := Spec.exists_mul_eq_zero (A := A) (ev.toMonoidHom.comp s) (ev f)
    (fun g => h ⟨g,x⟩)
  exact hx d (congrFun hd d)

end Space

namespace Spec

variable [Algebra A B]

variable {f : (Spec A B).Fn}

lemma exists_germ (p : Ideal B) [p.IsPrime] {S} (x : Spec A B S)
    (h : ∀ d : p.primeCompl, IsUnit (x d)) :
    ∃ g : stalk A p →ₐ[A] S, (Spec A B).mapOne g (germ A p) = x := by
  let g : Localization.AtPrime p →ₐ[A] S := IsLocalization.liftAlgHom h
  refine ⟨g, AlgHom.ext fun b => ?_⟩
  change g (algebraMap B (Localization.AtPrime p) b) = x b
  exact IsLocalization.lift_eq (g := x.toRingHom) h b

lemma exists_mul_eq_zero_of_germ (hf : f ∈ (Spec A B).Reg)
    (p : Ideal B) [p.IsPrime] (h : f (germ A p) = 0) :
    ∃ d : p.primeCompl, coord A B d * f = 0 := by
  refine Fn.exists_mul_eq_zero ((coord A B).toMonoidHom.comp p.primeCompl.subtype) f ?_
  rintro S ⟨g,x⟩ u
  rw [← hf]
  obtain ⟨k,e⟩ := exists_germ p ((Spec A B).map g x) u
  change f ((Spec A B).map g x) = 0
  rw [← e]
  exact (hf ⟨.one k,fun _ => germ A p⟩).trans
    (show k (f (germ A p)) = 0 from (congrArg k h).trans (map_zero k))

end Spec

lemma clear_to_one {R : Type*} [CommRing R] (P : R → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P b → P (a*b))
    (loc : ∀ (p : Ideal R) [p.IsMaximal], ∃ d : p.primeCompl, P d) : P 1 := by
  let I : Ideal R := {
    carrier := {r | P r}
    zero_mem' := zero, add_mem' := add _ _
    smul_mem' := mul
  }
  by_contra h
  have hI : I ≠ ⊤ := fun e => h (show 1 ∈ I by rw [e]; trivial)
  obtain ⟨p,hp,hle⟩ := I.exists_le_maximal hI
  obtain ⟨d,hd⟩ := loc p
  exact d.property (hle hd)

namespace Spec

variable [Algebra A B] {f : (Spec A B).Fn}

lemma exists_coord (hf : f ∈ (Spec A B).Reg) : ∃ b, coord A B b = f := by
  let P := fun d => ∃ b, coord A B b = coord A B d * f
  suffices P 1 by simpa [P]
  apply clear_to_one
  · exact ⟨0, by rw [map_zero, zero_mul]⟩
  · rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by rw [map_add, hx, hy, map_add, add_mul]⟩
  · rintro a b ⟨x,hx⟩
    exact ⟨a*x, by rw [map_mul, hx, map_mul, mul_assoc]⟩
  · intro p hp
    obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj p.primeCompl
      (S := Localization.AtPrime p) (f (germ A p))
    obtain ⟨e,he⟩ := exists_mul_eq_zero_of_germ
      ((Spec A B).Reg.sub_mem ((Spec A B).Reg.mul_mem (coord_mem A (d : B)) hf)
        (coord_mem A b))
      p (sub_eq_zero.mpr ((mul_comm _ _).trans hd))
    exact ⟨e*d, e*b, by
      rw [mul_sub, sub_eq_zero] at he
      rw [map_mul, Submonoid.coe_mul, map_mul, mul_assoc, he]⟩

lemma reg_bijective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    Function.Bijective (reg A B) := by
  refine ⟨fun _ _ h => coord_injective A B (congrArg Subtype.val h), fun f => ?_⟩
  obtain ⟨b,h⟩ := exists_coord f.property
  exact ⟨b, Subtype.ext h⟩

def regEquiv (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B ≃ₐ[A] (Spec A B).Reg :=
  AlgEquiv.ofBijective _ (reg_bijective A B)

@[simp] lemma regEquiv_apply (b : B) : regEquiv A B b = reg A B b := rfl

end Spec

namespace Space

def regIso (e : X ≅ Y) : Y.Reg ≃ₐ[A] X.Reg where
  __ := e.hom.reg
  invFun := e.inv.reg
  left_inv _ := Subtype.ext (Fn.ext _ _ fun y =>
    congrArg _ (hom_inv_apply e y))
  right_inv _ := Subtype.ext (Fn.ext _ _ fun x =>
    congrArg _ (inv_hom_apply e x))

def coordinates [Algebra A B] (e : X ≅ Spec A B) : B ≃ₐ[A] X.Reg :=
  (Spec.regEquiv A B).trans (regIso e)

@[simp] lemma coordinates_apply [Algebra A B] (e : X ≅ Spec A B) (b : B)
    {R} (x : X R) : (coordinates e b).val x = e.hom x b := rfl

lemma IsAffine.small (h : X.IsAffine) : Small.{0} X.Reg := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  exact small_of_surjective (coordinates e).surjective

open Function

lemma IsAffine.bijective (h : X.IsAffine) (R : LR A) :
    Bijective (evalReg (X := X) (R := R)) := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  rw [← ((coordinates e).symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.of_comp_iff']
  exact bijective_hom e R

def isoOfEval [Algebra A B] (e : B ≃ₐ[A] X.Reg)
    (h : ∀ R, Bijective (evalReg (X := X) (R := R))) :
    X ≅ Spec A B :=
  (Spec.lift e.toAlgHom).isoOfBijective fun R =>
    (e.symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.comp (h R)

lemma isAffine_iff :
    X.IsAffine ↔ Small.{0} X.Reg ∧ ∀ R, Bijective (evalReg (X := X) (R := R)) := by
  refine ⟨fun h => ⟨h.small,h.bijective⟩, ?_⟩
  rintro ⟨_,h⟩
  exact ⟨_, _, _, ⟨isoOfEval (Shrink.algEquiv A X.Reg) h⟩⟩

lemma pt_reg_bijective (A : Type) [CommRing A] :
    Bijective (algebraMap A (pt A).Reg) :=
  (coordinates (Spec.ptIso A)).bijective

lemma IsAffine.reg_injective (h : X.IsAffine) :
    Injective (fun f : Y ⟶ X => f.reg) := by
  intro f g e
  apply Hom.ext
  intro R y
  apply (h.bijective R).1
  exact congrArg (fun u => (evalReg y).comp u) e

lemma IsAffine.exists_hom (h : X.IsAffine) (u : X.Reg →ₐ[A] Y.Reg) :
    ∃ f : Y ⟶ X, f.reg = u := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  let g := Spec.lift (u.comp (coordinates e).toAlgHom)
  refine ⟨g ≫ e.inv, AlgHom.ext ?_⟩
  intro s
  obtain ⟨b,rfl⟩ := (coordinates e).surjective s
  refine Subtype.ext (Fn.ext _ _ fun y => ?_)
  exact congrArg (fun x => x b) (hom_inv_apply e (g y))

def IsAffine.isoOfReg (h : X.IsAffine) (k : Y.IsAffine)
    (f : Y ⟶ X) (hf : Bijective f.reg) : Y ≅ X :=
  f.isoOfBijective (by
    intro R
    rw [← (h.bijective R).of_comp_iff']
    exact ((AlgEquiv.ofBijective f.reg hf).symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.comp
      (k.bijective R))

end Space

namespace Space

def Bounded (X : Space A) : Prop :=
  ∃ (ι : Type) (R : ι → LR A) (x : ∀ i, X (R i)),
    ∀ ⦃S⦄ (y : X S), ∃ g : Grid R S, X.map g x = y

lemma Bounded.of_surjective (h : X.Bounded) (u : X ⟶ Y)
    (hu : ∀ S, Function.Surjective (u (R := S))) : Y.Bounded := by
  obtain ⟨ι,R,x,hx⟩ := h
  refine ⟨ι,R,fun i => u (x i), ?_⟩
  intro S y
  obtain ⟨z,rfl⟩ := hu S y
  obtain ⟨g,rfl⟩ := hx z
  exact ⟨g, (u.natural g x).symm⟩

lemma Bounded.spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (Spec A B).Bounded := by
  let I := {p : Ideal B // p.IsPrime}
  let R := fun p : I => @Spec.stalk B _ A _ _ p.val p.property
  let x := fun p : I => @Spec.germ B _ A _ _ p.val p.property
  refine ⟨I,R,x,?_⟩
  intro S y
  let p := (IsLocalRing.maximalIdeal S).comap y
  let i : I := ⟨p,inferInstance⟩
  obtain ⟨g,hg⟩ := Spec.exists_germ p y
    (fun d => IsLocalRing.notMem_maximalIdeal.mp d.property)
  exact ⟨g.comp (Grid.proj R i),hg⟩

lemma IsAffine.bounded (h : X.IsAffine) : X.Bounded := by
  obtain ⟨B,_,_,⟨e⟩⟩ := h
  exact (Bounded.spec A B).of_surjective e.inv fun S => (bijective_hom e.symm S).2

lemma Bounded.exists_affine (h : X.Bounded) :
    ∃ (Y : Space A) (u : Y ⟶ X), Y.IsAffine ∧ ∀ S, Function.Surjective (u (R := S)) := by
  obtain ⟨ι,R,x,hx⟩ := h
  exact ⟨_, Spec.chart x, IsAffine.spec .., @hx⟩

lemma Bounded.of_cover {J : Type} (U : J → X.Subspace)
    (cov : ∀ ⦃S⦄ (x : X S), ∃ j, U j x)
    (h : ∀ j, (U j).space.Bounded) : X.Bounded := by
  choose ι R x hx using h
  let T : (Σ j, ι j) → LR A := fun p => R p.1 p.2
  let y : ∀ p, X (T p) := fun p => (x p.1 p.2).1
  refine ⟨_, T,y,?_⟩
  intro S z
  obtain ⟨j,hj⟩ := cov z
  obtain ⟨g,hg⟩ := hx j ⟨z,hj⟩
  refine ⟨Grid.thenMap (fun i => Grid.proj T ⟨j,i⟩) g, ?_⟩
  simp only [map_thenMap,map_proj]
  exact congrArg Subtype.val hg

lemma Bounded.small (h : X.Bounded) : Small.{0} X.Reg := by
  obtain ⟨Y,u,hY,h⟩ := h.exists_affine
  have := hY.small
  apply small_of_injective (f := u.reg)
  intro s t e
  refine Subtype.ext (Fn.ext _ _ ?_)
  intro R x
  obtain ⟨y,rfl⟩ := h R x
  exact congrArg (evalReg y) e

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/AffineOps.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

namespace Space

open Function

open scoped TensorProduct

lemma affine_of_rep {R : Type*} [CommRing R] [Algebra A R] [Small.{0} R]
    (u : R →ₐ[A] X.Reg)
    (h : ∀ S, Bijective (fun x : X S => (evalReg x).comp u)) :
    X.IsAffine ∧ Bijective u := by
  let e := Shrink.algEquiv.{0} A R
  let iso := (Spec.lift (u.comp e.toAlgHom)).isoOfBijective (fun S =>
    (e.symm.arrowCongr (AlgEquiv.refl (A₁ := S))).bijective.comp (h S))
  exact ⟨⟨_, _, _, ⟨iso⟩⟩, (e.bijective.of_comp_iff u).mp (coordinates iso).bijective⟩

def prodReg (X Y : Space A) : X.Reg ⊗[A] Y.Reg →ₐ[A] (X.prod Y).Reg :=
  Algebra.TensorProduct.lift (fst X Y).reg (snd X Y).reg (fun _ _ => Commute.all ..)

lemma prodReg_tmul (x : X.Reg) (y : Y.Reg) :
    prodReg X Y (x ⊗ₜ y) = (fst X Y).reg x * (snd X Y).reg y := by
  apply Algebra.TensorProduct.lift_tmul

open Algebra.TensorProduct in

private lemma affineProdAux (hX : X.IsAffine) (hY : Y.IsAffine) :
    (X.prod Y).IsAffine ∧ Bijective (prodReg X Y) := by
  have := hX.small
  have := hY.small
  apply affine_of_rep
  intro S
  let f := fun x : X.prod Y S => (evalReg x).comp (prodReg X Y)
  have left (x) : (f x).comp includeLeft = evalReg x.1 := by
    apply AlgHom.ext
    intro a
    simp only [f, AlgHom.comp_apply, includeLeft_apply, prodReg_tmul, map_one, mul_one]
    rfl
  have right (x) : (f x).comp includeRight = evalReg x.2 := by
    apply AlgHom.ext
    intro a
    simp only [f, AlgHom.comp_apply, includeRight_apply, prodReg_tmul, map_one, one_mul]
    rfl
  change Bijective f
  constructor
  · intro x y e
    exact Prod.ext ((hX.bijective S).1 (by rw [← left, ← left, e]))
      ((hY.bijective S).1 (by rw [← right, ← right, e]))
  · intro g
    obtain ⟨x,hx⟩ := (hX.bijective S).2 (g.comp includeLeft)
    obtain ⟨y,hy⟩ := (hY.bijective S).2 (g.comp includeRight)
    exact ⟨(x,y), Algebra.TensorProduct.ext ((left _).trans hx) ((right _).trans hy)⟩

lemma IsAffine.prod (hX : X.IsAffine) (hY : Y.IsAffine) : (X.prod Y).IsAffine :=
  (affineProdAux hX hY).1

lemma IsAffine.prodReg_bijective (hX : X.IsAffine) (hY : Y.IsAffine) :
    Bijective (prodReg X Y) :=
  (affineProdAux hX hY).2

section

def baseReg (X : Space A) (B : Type) [CommRing B] [Algebra A B] :
    B ⊗[A] X.Reg →ₐ[B] (X.base (algebraMap A B)).Reg :=
  let φ := algebraMap A B
  let : Algebra A (X.base φ).Reg := ((algebraMap B _).comp φ).toAlgebra
  have : IsScalarTower A B (X.base φ).Reg := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  AlgHom.liftEquiv A B X.Reg (X.base φ).Reg ⟨X.extendReg φ, fun _ => rfl⟩

variable [Algebra A B]

lemma baseReg_tmul (b : B) (x : X.Reg) :
    X.baseReg B (b ⊗ₜ x) = b • X.extendReg (algebraMap A B) x := rfl

private lemma base_aux (h : X.IsAffine) :
    (X.base (algebraMap A B)).IsAffine ∧ Bijective (X.baseReg B) := by
  have := h.small
  apply affine_of_rep
  intro S
  let : Algebra A S := (S.restrict (algebraMap A B)).alg
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← (AlgHom.liftEquiv A B X.Reg S).symm.bijective.of_comp_iff']
  refine (congrArg Bijective (funext ?_)).mp (h.bijective (S.restrict (algebraMap A B)))
  intro x
  apply AlgHom.ext
  intro a
  exact congrArg (evalReg x) (show X.extendReg (algebraMap A B) a = X.baseReg B (1 ⊗ₜ a) by
    rw [baseReg_tmul, one_smul])

lemma IsAffine.baseReg_bijective (h : X.IsAffine)
    (B : Type) [CommRing B] [Algebra A B] : Bijective (X.baseReg B) :=
  (base_aux h).2

end

lemma IsAffine.base (h : X.IsAffine) (φ : A →+* B) : (X.base φ).IsAffine :=
  let := φ.toAlgebra
  (base_aux (B := B) h).1

lemma Bounded.prod (hX : X.Bounded) (hY : Y.Bounded) : (X.prod Y).Bounded := by
  obtain ⟨_,u,H,h⟩ := hX.exists_affine
  obtain ⟨_,v,K,k⟩ := hY.exists_affine
  refine (H.prod K).bounded.of_surjective (u.prod v) ?_
  rintro S ⟨x,y⟩
  obtain ⟨x,rfl⟩ := h S x
  obtain ⟨y,rfl⟩ := k S y
  exact ⟨(x,y),rfl⟩

lemma Bounded.base (h : X.Bounded) (φ : A →+* B) : (X.base φ).Bounded := by
  obtain ⟨_,u,H,k⟩ := h.exists_affine
  exact (H.base φ).bounded.of_surjective (u.base φ) (fun S => k (S.restrict φ))

section pi

variable {I J : Type}

def piEmptyIso (F : I → Space A) [IsEmpty I] : pi F ≅ pt A :=
  (toPt _).isoOfBijective (fun _ =>
    ⟨fun _ _ _ => funext isEmptyElim, fun _ => ⟨fun i => isEmptyElim i, rfl⟩⟩)

def piOptionIso (F : Option I → Space A) :
    pi F ≅ (F none).prod (pi fun i => F (some i)) :=
  ((proj F none).pair (Hom.pi (fun i => proj F (some i)))).isoOfBijective
    (fun S => (Equiv.piOptionEquivProd (β := fun i => F i S)).bijective)

def piIndexIso (e : I ≃ J) (F : J → Space A) :
    pi F ≅ pi (fun i => F (e i)) :=
  (Hom.pi (fun i => proj F (e i))).isoOfBijective
    (fun S => (Equiv.piCongrLeft (fun j => F j S) e).symm.bijective)

lemma IsAffine.pi [Finite I] (F : I → Space A) (h : ∀ i, (F i).IsAffine) :
    (pi F).IsAffine := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    exact (ih _ (fun i => h (e i))).of_iso (piIndexIso e F).symm
  | h_empty =>
    exact (IsAffine.pt A).of_iso (piEmptyIso F).symm
  | h_option ih =>
    exact ((h none).prod (ih _ (fun i => h (some i)))).of_iso (piOptionIso F).symm

end pi

section closed

def closed (s : Set X.Reg) : X.Subspace where
  mem x := ∀ f ∈ s, evalReg x f = 0
  map_mem g x h f hf := by
    exact (f.property ⟨g,x⟩).trans (show g (fun i => evalReg (x i) f) = 0 by
      rw [show (fun i => evalReg (x i) f) = 0 from funext fun i => h i f hf, map_zero])

lemma closed_apply (s : Set X.Reg) {S} (x : X S) :
    closed s x ↔ ∀ f ∈ s, evalReg x f = 0 := Iff.rfl

lemma closed_span_le (s : Set X.Reg) :
    Ideal.span s ≤ RingHom.ker (closed s).ι.reg :=
  Ideal.span_le.mpr (fun _ hf =>
    show (closed s).ι.reg _ = 0 from Subtype.ext (Fn.ext _ _ fun x => x.2 _ hf))

private lemma closed_aux (h : X.IsAffine) (s : Set X.Reg) :
    (closed s).space.IsAffine ∧ Surjective (closed s).ι.reg ∧
      RingHom.ker (closed s).ι.reg = Ideal.span s := by
  have := h.small
  have : Small.{0} (X.Reg ⧸ Ideal.span s) :=
    small_of_surjective (Ideal.Quotient.mkₐ_surjective A _)
  let π := Ideal.Quotient.mkₐ A (Ideal.span s)
  let u := Ideal.Quotient.liftₐ _ (closed s).ι.reg (fun _ hf => closed_span_le s hf)
  have hz (f) : π f = 0 ↔ f ∈ Ideal.span s := Ideal.Quotient.eq_zero_iff_mem
  have hh : (closed s).space.IsAffine ∧ Bijective u := by
    apply affine_of_rep
    intro S
    constructor
    · intro x y e
      exact Subtype.ext ((h.bijective S).1 (congrArg (AlgHom.comp · π) e))
    · intro g
      obtain ⟨x,e⟩ := (h.bijective S).2 (g.comp π)
      have hx : closed s x := by
        intro f hf
        rw [e, AlgHom.comp_apply, (hz f).mpr (Ideal.subset_span hf), map_zero]
      exact ⟨⟨x,hx⟩, Ideal.Quotient.algHom_ext A e⟩
  refine ⟨hh.1, hh.2.2.comp (Ideal.Quotient.mkₐ_surjective A _),
    le_antisymm ?_ (closed_span_le s)⟩
  intro f hf
  apply (hz f).mp
  exact hh.2.1 (hf.trans (map_zero u).symm)

lemma IsAffine.closed (h : X.IsAffine) (s : Set X.Reg) :
    (closed s).space.IsAffine :=
  (closed_aux h s).1

lemma IsAffine.closed_surjective (h : X.IsAffine) (s : Set X.Reg) :
    Surjective (Space.closed s).ι.reg :=
  (closed_aux h s).2.1

lemma IsAffine.closed_ker (h : X.IsAffine) (s : Set X.Reg) :
    RingHom.ker (Space.closed s).ι.reg = Ideal.span s :=
  (closed_aux h s).2.2

end closed

section invert

def invert (M : Submonoid X.Reg) : X.Subspace where
  mem x := ∀ f ∈ M, IsUnit (evalReg x f)
  map_mem g x h f hf := by
    have e : evalReg (X.map g x) f = g (fun i => evalReg (x i) f) :=
      f.property ⟨g,x⟩
    rw [e]
    apply IsUnit.map
    exact ⟨⟨_,fun i => ↑((h i f hf).unit⁻¹), funext (fun i => Units.mul_inv (h i f hf).unit),
      funext (fun i => Units.inv_mul (h i f hf).unit)⟩,rfl⟩

lemma invert_apply (M : Submonoid X.Reg) {S} (x : X S) :
    invert M x ↔ ∀ f ∈ M, IsUnit (evalReg x f) := Iff.rfl

lemma reg_unit_iff (f : X.Reg) :
    IsUnit f ↔ ∀ ⦃S⦄ (x : X S), IsUnit (evalReg x f) := by
  refine ⟨fun h _ x => h.map (evalReg x), fun h => ?_⟩
  have u : IsUnit f.val := (Fn.isUnit_iff _).mpr (@h)
  let g := (u.unit⁻¹).val
  have e : f.val * g = 1 := Units.mul_inv u.unit
  have hg : g ∈ X.Reg := by
    intro S t
    apply (u.map t.tgt).mul_left_cancel
    rw [← map_mul, e, map_one, f.property t, ← map_mul, e, map_one]
  have eg : f * (⟨g,hg⟩ : X.Reg) = 1 := Subtype.ext e
  exact ⟨⟨f, _, eg, (mul_comm _ _).trans eg⟩,rfl⟩

private lemma invert_aux (h : X.IsAffine) (M : Submonoid X.Reg) :
    (invert M).space.IsAffine ∧
      (let := (invert M).ι.reg.toRingHom.toAlgebra; IsLocalization M (invert M).space.Reg) := by
  have := h.small
  have : Small.{0} (Localization M) := small_of_surjective Localization.mkHom_surjective
  let π := Algebra.algHom A X.Reg (Localization M)
  have um (f : M) : IsUnit ((invert M).ι.reg f) :=
    (reg_unit_iff _).mpr (fun _ x => x.2 _ f.property)
  let u : Localization M →ₐ[A] (invert M).space.Reg := IsLocalization.liftAlgHom um
  have eu (f : X.Reg) : u (π f) = (invert M).ι.reg f :=
    IsLocalization.lift_eq (g := (invert M).ι.reg.toRingHom) um f
  have hh : (invert M).space.IsAffine ∧ Bijective u := by
    apply affine_of_rep
    intro S
    have e (x : (invert M).space S) :
        ((evalReg x).comp u).comp π = evalReg x.1 :=
      AlgHom.ext fun f => congrArg (evalReg x) (eu f)
    constructor
    · intro x y k
      exact Subtype.ext ((h.bijective S).1
        ((e x).symm.trans ((congrArg (AlgHom.comp · π) k).trans (e y))))
    · intro g
      obtain ⟨x,hx⟩ := (h.bijective S).2 (g.comp π)
      have k : invert M x := by
        intro f hf
        rw [hx, AlgHom.comp_apply]
        exact (IsLocalization.map_units (Localization M) (⟨f,hf⟩ : M)).map g
      exact ⟨⟨x,k⟩, IsLocalization.algHom_ext M ((e _).trans hx)⟩
  let := (invert M).ι.reg.toRingHom.toAlgebra
  let g : Localization M →ₐ[X.Reg] (invert M).space.Reg := ⟨u.toRingHom, eu⟩
  exact ⟨hh.1, IsLocalization.isLocalization_of_algEquiv M (AlgEquiv.ofBijective g hh.2)⟩

lemma IsAffine.invert (h : X.IsAffine) (M : Submonoid X.Reg) :
    (invert M).space.IsAffine := (invert_aux h M).1

lemma IsAffine.isLocalization (h : X.IsAffine) (M : Submonoid X.Reg) :
    letI := (Space.invert M).ι.reg.toRingHom.toAlgebra
    IsLocalization M (Space.invert M).space.Reg := (invert_aux h M).2

end invert

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/DenseSpec.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.AG.Spec

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem of_scalar {Z : (Spec A B).Subspace} (h : Z.PointClosed)
    (hs : ∀ b : B, (∀ R (x : Spec A B R), Z x → x b = 0) → b = 0)
    {S} (x : Spec A B S) : Z x := by
  let p := (IsLocalRing.maximalIdeal S).comap x
  obtain ⟨g,e⟩ := exists_germ p x (fun d => IsLocalRing.notMem_maximalIdeal.mp d.property)
  suffices hz : Z (germ A p) by
    rw [← e]
    exact Z.map_mem _ fun _ => hz
  refine h.detect _ ?_
  intro r hr
  obtain ⟨⟨b,d⟩,e⟩ := IsLocalization.surj p.primeCompl (S := Localization.AtPrime p) r
  change r * germ A p d = germ A p b at e
  suffices hz : germ A p b = 0 from
    (show IsUnit (germ A p d) from IsLocalization.map_units (Localization.AtPrime p) d)
      |>.mul_left_eq_zero.mp (e.trans hz)
  apply (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) b).mpr
  by_contra! hn
  have : ∀ d : p.primeCompl, ∃ R, ∃ y : Spec A B R, Z y ∧ y d * y b ≠ 0 := by
    intro d
    by_contra! hy
    exact hn d (hs _ fun R x hx => by rw [map_mul]; exact hy R x hx)
  choose R y hy hn using this
  obtain ⟨w,hw⟩ := exists_mul_eq_zero (A := A)
    ((AlgHom.pi y).toMonoidHom.comp p.primeCompl.subtype) (AlgHom.pi y b)
    (by
      intro S k hu
      obtain ⟨l,hl⟩ := exists_germ p ((Spec A B).map k y) hu
      change ((Spec A B).map k y) b = 0
      rw [← hl]
      change l (germ A p b) = 0
      rw [← e, map_mul, hr S l (by rw [hl]; exact Z.map_mem _ hy), zero_mul])
  exact hn w (congrFun hw w)

end Conjectures.Bsd.SeedEcTower.AG.Spec

end

end


/- Adapted from EC/AG/Localization.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {D : Type} [CommMonoid D]

structure Denoms (X : Space A) (D : Type) [CommMonoid D] where
  L : D → Line X
  s : D →* X.Fn
  mul (d e : D) : L (d*e) = L d + L e
  mem (d : D) : s d ∈ (L d).sects

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

namespace Denoms

variable (w : Denoms X D)

def Defines (U : X.Subspace) : Prop :=
  ∀ ⦃S⦄ (x : X S), U x ↔ ∀ d, IsUnit (w.s d x)

def pull (u : Y ⟶ X) : Denoms Y D where
  L d := (w.L d).pull u
  s := u.comap.toMonoidHom.comp w.s
  mul _ _ := by rw [w.mul, Line.pull_add]
  mem d := Line.comap_mem _ u (w.mem d)

lemma Defines.pull {w : Denoms X D} {U : X.Subspace} (h : w.Defines U) (u : Y ⟶ X) :
    (w.pull u).Defines (U.pull u) :=
  fun _ y => h (u y)

lemma annihilate {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}
    (hf : f ∈ V.hom W)
    (z : ∀ {S} (x : X S), (∀ d, IsUnit (w.s d x)) → f.map (Fn.eval x) = 0) :
    ∃ d, w.s d • f = 0 := by
  have step {S} (t : X.Test S) (h : ∀ d, IsUnit (t.src (w.s d))) : f.map t.src = 0 := by
    have k : f.map t.tgt = 0 := z _ fun d => by
      change IsUnit (t.tgt (w.s d))
      rw [w.mem d t]
      exact (Units.isUnit _).mul (h d)
    apply Mat.cancel_left (W.unit t)
    rw [← hf t, k, Matrix.zero_mul, Matrix.mul_zero]
  choose d hd using fun ij : n × m =>
    Fn.exists_mul_eq_zero w.s (f ij.1 ij.2) (fun t h =>
      Matrix.ext_iff.mpr (step t h) ij.1 ij.2)
  refine ⟨∏ ij, d ij, Matrix.ext fun i j => ?_⟩
  obtain ⟨a,e⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j))
  change w.s _ * f i j = 0
  rw [e, mul_comm _ a, map_mul, mul_assoc, hd (i,j), mul_zero]

open Bundle

omit [DecidableEq m] [DecidableEq n] in

private lemma clear_reg_matrix (a : X.IsAffine) (r : D →* X.Reg) {U : X.Subspace}
    (h : U = invert (MonoidHom.mrange r)) (f : Matrix n m U.space.Fn)
    (hf : ∀ i j, f i j ∈ U.space.Reg) :
    ∃ d, ∃ g : Matrix n m X.Fn, (∀ i j, g i j ∈ X.Reg) ∧
      g.map U.ι.comap = U.ι.comap (r d).val • f := by
  let := U.ι.reg.toRingHom.toAlgebra
  have : IsLocalization (MonoidHom.mrange r) U.space.Reg := by
    subst U; exact a.isLocalization _
  let f' (ij : n × m) : U.space.Reg := ⟨_,hf ij.1 ij.2⟩
  obtain ⟨⟨_,d,rfl⟩,hd⟩ := IsLocalization.exist_integer_multiples (MonoidHom.mrange r)
    Finset.univ f'
  choose g eg using fun ij => hd ij (Finset.mem_univ _)
  exact ⟨d, Matrix.of fun i j => (g (i,j)).val, fun i j => (g (i,j)).property,
    Matrix.ext fun i j => congrArg Subtype.val (eg (i,j))⟩

private lemma clear_ff (a : X.IsAffine) (b : X.FF) (r : D →* X.Reg)
    (hr : ∀ d, ∃ e, (w.L d).Frame e ∧ w.s d = e * (r d).val)
    {U : X.Subspace} (h : w.Defines U)
    (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m U.space.Fn} (hf : f ∈ (V.pull U.ι).hom (W.pull U.ι)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (w.L d)), g.map U.ι.comap = U.ι.comap (w.s d) • f := by
  have hu : U = invert (MonoidHom.mrange r) := by
    refine Subspace.ext fun {S} x => ?_
    have k (d) : IsUnit (w.s d x) ↔ IsUnit (evalReg x (r d)) := by
      obtain ⟨e,he,t⟩ := hr d
      rw [t, Fn.mul_apply, mul_comm]
      exact Units.isUnit_mul_units _ (he.unit.map (Fn.eval x)).unit
    simp_rw [h x, k, invert_apply]
    exact ⟨fun p _ ⟨d,hd⟩ => hd ▸ p d, fun p d => p _ ⟨_,rfl⟩⟩
  obtain ⟨i,hi⟩ := b V
  obtain ⟨j,hj⟩ := b W
  obtain ⟨d,g,hg,k⟩ := clear_reg_matrix a r hu _
    (((hi.pull U.ι).mem_iff (hj.pull U.ι) f).mp hf)
  obtain ⟨e,he,t⟩ := hr d
  refine ⟨d, e • (j*g*i⁻¹), Bundle.smul_mem he.mem (Bundle.mul_mem
    (Bundle.mul_mem hj.mem (mem_free_free.mpr hg)) hi.inv_mem), ?_⟩
  rw [Mat.map_smul, Matrix.map_mul, Matrix.map_mul, k, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc (j.map _), ← Matrix.mul_assoc (j.map _), (hj.pull U.ι).mul_inv,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.map_mul, hi.mul_inv, Mat.map_one,
    Matrix.mul_one, smul_smul, t, map_mul]

section pi

variable {ι : Type} (R : ι → LR A) (v : Denoms (Spec A (∀ i, R i)) D)

private lemma clear_pi {U : (Spec A (∀ i, R i)).Subspace} (h : v.Defines U)
    (V : Bundle (Spec A (∀ i, R i)) m) (W : Bundle (Spec A (∀ i, R i)) n)
    {f : Matrix n m U.space.Fn} (hf : f ∈ (V.pull U.ι).hom (W.pull U.ι)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (v.L d)), g.map U.ι.comap = U.ι.comap (v.s d) • f := by
  let r := ((Spec.reg A _).comp (AlgHom.pi fun i => (Fn.eval (X := Spec A (∀ i, R i))
    (Grid.proj R i)))).toMonoidHom.comp v.s
  refine v.clear_ff (IsAffine.spec ..) (FF.spec_pi R) r ?_ h V W hf
  intro d
  refine ⟨_, Line.Frame.bundle_iff.mp ((v.L d).bundle.frame_piFrame R), ?_⟩
  exact Fn.ext _ _ fun g => v.mem d ⟨g, Grid.proj R⟩

end pi

end Denoms

lemma Bundle.desc_surjective (V : Bundle X m) (W : Bundle X n) (u : Y ⟶ X)
    (h : ∀ S, Function.Surjective (u (R := S)))
    {g : Matrix n m Y.Fn} (hg : g ∈ (V.pull u).hom (W.pull u))
    (k : ∀ {S} (x y : Y S), u x = u y → g.map (Fn.eval x) = g.map (Fn.eval y)) :
    ∃ f ∈ V.hom W, f.map u.comap = g := by
  choose y hy using fun S => h S
  let f : Matrix n m X.Fn := Mat.fn fun {S} x => g.map (Fn.eval (y S x))
  have e : f.map u.comap = g := Mat.fn_ext fun x => k _ _ (hy _ _)
  exact ⟨f, mem_hom_of_surjective u h (e.symm ▸ hg), e⟩

namespace Denoms

open Bundle

variable (w : Denoms X D)

lemma clear_desc (V : Bundle X m) (W : Bundle X n) (u : Y ⟶ X)
    (h : ∀ S, Function.Surjective (u (R := S)))
    {g : Matrix n m Y.Fn} (hg : g ∈ (V.pull u).hom (W.pull u))
    (k : ∀ {S} (x y : Y S), u x = u y → (∀ d, IsUnit (w.s d (u x))) →
      g.map (Fn.eval x) = g.map (Fn.eval y)) :
    ∃ d, ∃ f ∈ V.hom (W.twist (w.L d)), f.map u.comap = u.comap (w.s d) • g := by
  let E := Subspace.equalizer (fst Y Y ≫ u) (snd Y Y ≫ u)
  let a := E.ι ≫ fst Y Y
  let b := E.ι ≫ snd Y Y
  have eq : a ≫ u = b ≫ u := Hom.ext _ _ fun x => x.2
  have ha : g.map a.comap ∈ (V.pull (a ≫ u)).hom (W.pull (a ≫ u)) := (comap_mem a hg : _)
  have hb : g.map b.comap ∈ (V.pull (a ≫ u)).hom (W.pull (a ≫ u)) := by
    rw [eq]; exact (comap_mem b hg : _)
  obtain ⟨d,e⟩ := (w.pull (a ≫ u)).annihilate (Submodule.sub_mem _ ha hb)
    (fun z hz => by
      ext i j
      exact sub_eq_zero.mpr (Matrix.ext_iff.mpr (k (a z) (b z) z.2 hz) i j))
  rw [smul_sub, sub_eq_zero] at e
  refine ⟨d, desc_surjective _ _ u h ?_ ?_⟩
  · rw [pull_twist]
    exact Bundle.smul_mem (Line.comap_mem _ u (w.mem d)) hg
  · intro S x y p
    rw [Mat.map_smul, Mat.map_smul]
    change w.s d (u x) • _ = w.s d (u y) • _
    rw [← p]
    let z : E.space S := ⟨(x,y),p⟩
    exact Matrix.ext (fun i j => congrArg (Fn.eval z) (Matrix.ext_iff.mpr e i j))

private lemma clear_of_surjective {U : X.Subspace} (h : w.Defines U)
    (V : Bundle X m) (W : Bundle X n)
    (f : Matrix n m U.space.Fn) (u : Y ⟶ X)
    (hu : ∀ S, Function.Surjective (u (R := S)))
    (d : D) {g : Matrix n m Y.Fn} (hg : g ∈ (V.pull u).hom ((W.twist (w.L d)).pull u))
    (eg : ∀ {S} (x : Y S) (hx : U (u x)), g.map (Fn.eval x) =
      w.s d (u x) • f.map (Fn.eval (X := U.space) ⟨u x,hx⟩)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (w.L d)), g.map U.ι.comap = U.ι.comap (w.s d) • f := by
  obtain ⟨e,k,hk,eq⟩ := w.clear_desc _ _ u hu hg (fun x y p h' => by
    have hx := (h _).mpr h'
    rw [eg x hx, eg y (p ▸ hx)]
    congr 1
    · rw [p]
    · rw [show (⟨u x,hx⟩ : U.space _) = ⟨u y,p ▸ hx⟩ from Subtype.ext p])
  rw [twist_twist, ← w.mul] at hk
  refine ⟨d*e,k,hk,Mat.fn_ext ?_⟩
  rintro S ⟨z,hz⟩
  obtain ⟨x,rfl⟩ := hu S z
  rw [Mat.map_smul]
  change (k.map u.comap).map (Fn.eval x) = w.s (d*e) (u x) • _
  rw [eq, Mat.map_smul, eg x hz, smul_smul, mul_comm d, map_mul, Fn.mul_apply]
  rfl

lemma clear (b : X.Bounded) {U : X.Subspace} (h : w.Defines U)
    (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m U.space.Fn} (hf : f ∈ (V.pull U.ι).hom (W.pull U.ι)) :
    ∃ d, ∃ g ∈ V.hom (W.twist (w.L d)), g.map U.ι.comap = U.ι.comap (w.s d) • f := by
  obtain ⟨ι,R,x,hx⟩ := b
  let u := Spec.chart x
  let v := U.lift ((U.pull u).ι ≫ u) (fun y => y.2)
  obtain ⟨d,g,hg,eq⟩ := clear_pi R (w.pull u) (h.pull u) (V.pull u) (W.pull u)
    (f := f.map v.comap) (comap_mem v hf : _)
  refine w.clear_of_surjective h V W f u (@hx) d hg ?_
  intro S y hy
  let z : (U.pull u).space S := ⟨y,hy⟩
  change (g.map (U.pull u).ι.comap).map (Fn.eval z) = _
  rw [eq, Mat.map_smul]
  rfl

variable {L : Line X} {s : X.Fn}

def powers (hs : s ∈ L.sects) : Denoms X (Multiplicative ℕ) where
  L d := d.toAdd • L
  s := powersHom _ s
  mul _ _ := add_smul ..
  mem d := Line.pow_mem hs d.toAdd

lemma powers_defines (hs : s ∈ L.sects) : (powers hs).Defines (L.D hs) := by
  intro S x
  change IsUnit (s x) ↔ ∀ d : Multiplicative ℕ, IsUnit ((s ^ d.toAdd) x)
  simp_rw [Fn.pow_apply]
  exact ⟨fun h d => h.pow _, fun h => by simpa using h (.ofAdd 1)⟩

end Denoms

variable {L : Line X} {s : X.Fn}

namespace Bundle

lemma exists_pow_smul_eq_zero (hs : s ∈ L.sects)
    {V : Bundle X m} {W : Bundle X n}
    {f : Matrix n m X.Fn} (hf : f ∈ V.hom W) (z : f.map (L.D hs).ι.comap = 0) :
    ∃ n : ℕ, s^n • f = 0 :=
  (Denoms.powers hs).annihilate hf (fun x h =>
    Matrix.ext fun i j => congrArg (Fn.eval (X := (L.D hs).space)
      ⟨x,(Denoms.powers_defines hs x).mpr h⟩) (Matrix.ext_iff.mpr z i j))

lemma exists_extend (b : X.Bounded) (hs : s ∈ L.sects)
    (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m (L.D hs).space.Fn}
    (hf : f ∈ (V.pull (L.D hs).ι).hom (W.pull (L.D hs).ι)) :
    ∃ n : ℕ, ∃ g ∈ V.hom (W.twist (n • L)),
      g.map (L.D hs).ι.comap = (L.D hs).ι.comap (s ^ n) • f :=
  (Denoms.powers hs).clear b (Denoms.powers_defines hs) V W hf

lemma exists_extend_sect (b : X.Bounded) (hs : s ∈ L.sects)
    (W : Bundle X n) {f : Matrix n Unit (L.D hs).space.Fn}
    (hf : f ∈ (W.pull (L.D hs).ι).sects) :
    ∃ n : ℕ, ∃ g ∈ (W.twist (n • L)).sects,
      g.map (L.D hs).ι.comap = (L.D hs).ι.comap (s ^ n) • f :=
  exists_extend b hs (free X Unit) W hf

end Bundle

namespace Line

lemma exists_pow_mul_eq_zero (hs : s ∈ L.sects) {M : Line X}
    {f : X.Fn} (hf : f ∈ M.sects) (z : (L.D hs).ι.comap f = 0) :
    ∃ n : ℕ, s^n * f = 0 := by
  obtain ⟨n,e⟩ := Bundle.exists_pow_smul_eq_zero hs (f := Matrix.of fun _ _ => f)
    (M.mem_bundle_sects.mpr hf) (Matrix.ext fun _ _ => z)
  exact ⟨n,Matrix.ext_iff.mpr e () ()⟩

lemma exists_extend (b : X.Bounded) (hs : s ∈ L.sects)
    (M : Line X) {f : (L.D hs).space.Fn}
    (hf : f ∈ (M.pull (L.D hs).ι).sects) :
    ∃ n : ℕ, ∃ g ∈ (n • L + M).sects,
      (L.D hs).ι.comap g = (L.D hs).ι.comap (s ^ n) * f := by
  obtain ⟨n,g,hg,e⟩ := Bundle.exists_extend_sect b hs M.bundle
    (f := Matrix.of fun _ _ => f) ((M.pull _).mem_bundle_sects.mpr hf)
  rw [Line.twist_bundle, Line.mem_bundle_sects] at hg
  exact ⟨n,_,hg, Matrix.ext_iff.mpr e () ()⟩

end Line

namespace Bundle

lemma small_hom (b : X.Bounded) (V : Bundle X m) (W : Bundle X n) :
    Small.{0} (V.hom W) := by
  obtain ⟨ι,R,x,hx⟩ := b
  apply small_of_injective (f := fun f : V.hom W => fun i => f.val.map (Fn.eval (x i)))
  intro f g e
  apply Subtype.ext
  apply Mat.fn_ext
  intro S y
  obtain ⟨u,rfl⟩ := hx y
  apply Mat.cancel_right (V.unit ⟨u,x⟩)
  dsimp only at e
  rw [mem_hom_grid.mp f.property, mem_hom_grid.mp g.property, e]

lemma small_sects (b : X.Bounded) (V : Bundle X m) : Small.{0} V.sects := small_hom b _ _

end Bundle

lemma Line.small_sects (b : X.Bounded) (M : Line X) : Small.{0} M.sects :=
  let _ := M.bundle.small_sects b
  small_of_injective M.sectsEquiv.injective

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Relative/Defs.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

variable {X Y T : Space A}

variable {m : Type} [Fintype m] [DecidableEq m]

structure FiberPt (Y : Space A) (R : Type) [CommRing R] where
  φ : A →+* R
  y : Space.pt R ⟶ Y.base φ

namespace FiberPt

variable (q : FiberPt Y R)

def map (f : R →+* S) : FiberPt Y S where
  φ := f.comp q.φ
  y := q.y.base f

def post (g : Y ⟶ X) : FiberPt X R where
  φ := q.φ
  y := q.y ≫ g.base q.φ

def slice (T : Space A) : T.base q.φ ⟶ (T.prod Y).base q.φ :=
  Hom.pair (𝟙 _) (toPt _ ≫ q.y)

def ev : Y.Fn →+* (Space.pt R).Fn :=
  q.y.comap.toRingHom.comp (Y.extend q.φ)

def spec (T : Space A) : (T.prod Y).Fn →+* (T.base q.φ).Fn :=
  (q.slice T).comap.toRingHom.comp ((T.prod Y).extend q.φ)

def vb (V : Bundle Y m) : Bundle (pt R) m :=
  (V.base q.φ).pull q.y

def fiber (L : Line (T.prod Y)) : Line (T.base q.φ) :=
  (L.base q.φ).pull (q.slice T)

variable {L : Line (T.prod Y)} {V : Bundle Y m} {e : Matrix Unit m (T.prod Y).Fn}

lemma spec_eval_mem (he : e ∈ (V.pull (snd T Y)).hom L.bundle) :
    e.map (q.spec T) ∈ ((q.vb V).pull (toPt _)).hom (q.fiber L).bundle := by
  have h := Bundle.comap_mem (q.slice T) (Bundle.extend_mem q.φ he)
  exact h

def pushEval (he : e ∈ (V.pull (snd T Y)).hom L.bundle) :
    (q.vb V).sects →ₗ[R] (q.fiber L).sects :=
  (q.fiber L).sectsEquiv.symm.toLinearMap ∘ₗ
    Bundle.Γmap (q.spec_eval_mem he) ∘ₗ
    (q.vb V).Γpull (toPt (T.base q.φ))

lemma pushEval_val (he : e ∈ (V.pull (snd T Y)).hom L.bundle) (s : (q.vb V).sects) :
    (q.pushEval he s).val =
      (e.map (q.spec T) * s.val.map (toPt (T.base q.φ)).comap) () () := rfl

end FiberPt

structure RelRow (L : Line (T.prod Y)) (V : Bundle Y m)
    (e : Matrix Unit m (T.prod Y).Fn) : Prop where
  mem : e ∈ (V.pull (snd T Y)).hom L.bundle
  bijective {R : Type} [CommRing R] (q : FiberPt Y R) :
    Function.Bijective (q.pushEval mem)

namespace RelRow

variable (L : Line (T.prod Y)) (r : ℕ)

structure Choice where
  V : Bundle Y (Fin r)
  e : Matrix Unit (Fin r) (T.prod Y).Fn
  spec : (∃ (W : Bundle Y (Fin r)), ∃ f, RelRow L W f) → RelRow L V e

def choice : Choice L r :=
  Classical.choice (by
    by_cases h : ∃ (W : Bundle Y (Fin r)), ∃ f, RelRow L W f
    · obtain ⟨W, f, hw⟩ := h
      exact ⟨⟨W, f, fun _ => hw⟩⟩
    · exact ⟨⟨.free Y _, 0, fun w => (h w).elim⟩⟩)

end RelRow

def relVB (L : Line (T.prod Y)) (r : ℕ) : Bundle Y (Fin r) :=
  (RelRow.choice L r).V

def relRow (L : Line (T.prod Y)) (r : ℕ) : Matrix Unit (Fin r) (T.prod Y).Fn :=
  (RelRow.choice L r).e

abbrev HasRel (L : Line (T.prod Y)) (r : ℕ) : Prop :=
  RelRow L (relVB L r) (relRow L r)

lemma RelRow.hasRel {L : Line (T.prod Y)} {r : ℕ} {V : Bundle Y (Fin r)} {e}
    (h : RelRow L V e) : HasRel L r :=
  (RelRow.choice L r).spec ⟨V, e, h⟩

namespace RelRow

variable {L : Line (T.prod Y)} {V : Bundle Y m} {e : Matrix Unit m (T.prod Y).Fn}

lemma base (h : RelRow L V e) (φ : A →+* R) :
    RelRow (T := T.base φ) (Y := Y.base φ) (L.base φ) (V.base φ)
      (e.map ((T.prod Y).extend φ)) where
  mem := by
    have h' := Bundle.extend_mem φ h.mem
    exact h'
  bijective q := by
    have h' := h.bijective ⟨q.φ.comp φ, q.y⟩
    exact h'

lemma pull (h : RelRow L V e) (f : X ⟶ Y) :
    RelRow (L.pull (Hom.prod (𝟙 T) f)) (V.pull f)
      (e.map (Hom.prod (𝟙 T) f).comap) where
  mem := by
    have h' := Bundle.comap_mem (Hom.prod (𝟙 T) f) h.mem
    exact h'
  bijective q := by
    have h' := h.bijective (q.post f)
    exact h'

end RelRow

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Relative/Point.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

variable {X Y T : Space A}

variable {m : Type} [Fintype m] [DecidableEq m]

variable {ι κ : Type}

theorem LR.induction_familySelf {motive : (ι → LR A) → Prop}
    (step : ∀ (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]
      (φ : ∀ i, A →+* R i), motive (fun i => (LR.self (R i)).restrict (φ i)))
    (R : ι → LR A) : motive R := by
  have h := step (fun i => R i) (fun i => algebraMap A (R i))
  simp_rw [LR.self_restrict_eq] at h
  exact h

namespace Grid

def up (R : ι → LR A) (S : LR (∀ i, R i)) :
    Grid R (S.restrict (algebraMap A (∀ i, R i))) :=
  ⟨algebraMap _ S, fun _ => rfl⟩

abbrev ofRingHom (R : ι → LR A) [IsLocalRing S] (f : (∀ i, R i) →+* S) :=
  up R ((LR.self S).restrict f)

theorem induction_ringHom {R : ι → LR A} {motive : ∀ S, Grid R S → Prop}
    (step : ∀ (S : Type) [CommRing S] [IsLocalRing S] (f : (∀ i, R i) →+* S),
      motive _ (ofRingHom R f))
    (S : LR A) (f : Grid R S) : motive S f := by
  induction S using LR.induction_self with
  | step S φ =>
    suffices aux : ∀ (g : (∀ i, R i) →+* S) (h : ∀ a, g (algebraMap A _ a) = φ a),
        motive _ (show Grid R ((LR.self S).restrict φ) from ⟨g, h⟩) from
      aux f.toRingHom f.commutes
    clear f
    intro g h
    have e : φ = g.comp (algebraMap A _) := RingHom.ext fun a => (h a).symm
    subst φ
    exact step S g

lemma thenMap_up (R : ι → LR A) {S : κ → LR (∀ i, R i)} {T : LR (∀ i, R i)}
    (g : Grid S T) :
    thenMap (fun j => up R (S j)) (g.restrict (algebraMap A _)) = up R T :=
  AlgHom.ext fun a => g.commutes a

end Grid

namespace FiberPt

def test (q : FiberPt Y R) (S : LR R) : Y (S.restrict q.φ) :=
  q.y.app (R := S) ()

lemma map_test (q : FiberPt Y R) {S : ι → LR R} {T} (g : Grid S T) :
    Y.map (g.restrict q.φ) (fun i => q.test (S i)) = q.test T :=
  (q.y.natural g (fun _ => ())).symm

def of {R} (x : Y R) : FiberPt Y R :=
  ⟨algebraMap A R, around x⟩

lemma of_post (g : Y ⟶ X) {R} (x : Y R) :
    (of x).post g = of (g x) :=
  congrArg (FiberPt.mk (algebraMap A R)) (around_map g x).symm

lemma of_value [IsLocalRing R] (q : FiberPt Y R) :
    of (q.test (LR.self R)) = q :=
  congrArg (FiberPt.mk q.φ) (ofValue_value q.y)

lemma of_test (q : FiberPt Y R) (S : LR R) :
    q.map (algebraMap R S) = of (q.test S) := by
  induction S using LR.induction_self with
  | step S f =>
    exact (of_value (q.map f)).symm

def grid {R : ι → LR A} (x : ∀ i, Y (R i)) : FiberPt Y (∀ i, R i) where
  φ := algebraMap A _
  y := {
    app {S} _ := Y.map (.up R S) x
    natural := by
      intro κ S T g _
      change Y.map (.up R T) x = _
      rw [← Grid.thenMap_up R g, map_thenMap]
      rfl
  }

lemma grid_test (q : FiberPt Y R) (S : ι → LR R) :
    q.map (algebraMap R (∀ i, S i)) = grid (fun i => q.test (S i)) := by
  refine congrArg (FiberPt.mk _) (Hom.ext _ _ ?_)
  intro P _
  exact (q.map_test (.up S P)).symm

section

variable {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]

def pi (q : ∀ i, FiberPt Y (R i)) : FiberPt Y (∀ i, R i) :=
  grid fun i => (q i).test (LR.self _)

lemma pi_proj (q : FiberPt Y (∀ i, R i)) :
    pi (fun i => q.map (Pi.evalRingHom R i)) = q :=
  (q.grid_test (fun i => (LR.self (R i)).restrict (Pi.evalRingHom R i))).symm

lemma pi_ext {q p : FiberPt Y (∀ i, R i)}
    (h : ∀ i, q.map (Pi.evalRingHom R i) = p.map (Pi.evalRingHom R i)) :
    q = p := by
  rw [← q.pi_proj, ← p.pi_proj]
  exact congrArg pi (funext h)

end

section

variable {R : ι → LR A} (x : ∀ i, Y (R i))

lemma grid_post (g : Y ⟶ X) :
    (grid x).post g = grid (fun i => g (x i)) :=
  congrArg (FiberPt.mk _) (Hom.ext _ _ fun {S} _ => g.natural (.up R S) x)

lemma grid_map {S} (f : Grid R S) :
    (grid x).map f.toRingHom = of (Y.map f x) := by
  induction S, f using Grid.induction_ringHom with
  | step S f =>
    exact (of_value ((grid x).map f)).symm

lemma grid_proj (i : ι) :
    (grid x).map (Grid.proj R i).toRingHom = of (x i) := by
  rw [grid_map, map_proj]

lemma grid_map_pi {S : κ → LR A} (f : ∀ j, Grid R (S j)) :
    (grid x).map (AlgHom.pi f).toRingHom = grid (fun j => Y.map (f j) x) :=
  pi_ext fun j =>
    (grid_map x (f j)).trans (grid_proj (fun j => Y.map (f j) x) j).symm

end

end FiberPt

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
