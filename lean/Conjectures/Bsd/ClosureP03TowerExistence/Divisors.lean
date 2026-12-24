import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Formulas
import Conjectures.Bsd.ClosureP03TowerExistence.Boundaries

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Ell/Cartier.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

variable (E : Curve) (A : Type) [CommRing A]

theorem cartier_sz : (E.X A).Cartier (E.sz A) := by
  intro R P
  obtain ⟨S,_,g,Q,hg,_,h,hz⟩ := reg_lift P
  exact ⟨S,Q,g,hg,h,isRegular_iff_mem_nonZeroDivisors.mpr hz⟩

theorem divisor_origin : Divisor (E.sz A) (E.origin A) where
  cartier := E.cartier_sz A
  injective _ _ _ _ := rfl
  image P := P.z_eq_zero.trans
    ⟨fun h => ⟨(),h.symm⟩, fun ⟨_,e⟩ => e.symm⟩

theorem cartier_sz_fst (Y : Space A) :
    ((E.X A).prod Y).Cartier ((fst _ _).comap (E.sz A)) := by
  rintro R ⟨P,y⟩
  obtain ⟨S,i,g,Q,hg,he,h,hz⟩ := reg_lift P
  exact ⟨S,(Q,Y.mapOne i y),g,hg, Prod.ext h (show Y.mapOne g (Y.mapOne i y) = y by
    rw [← mapOne_comp, he, mapOne_id]), isRegular_iff_mem_nonZeroDivisors.mpr hz⟩

variable {E A} [E.Smooth A]

theorem divisor_graph {Y : Space A} (p : Y ⟶ E.X A) :
    Divisor ((fst _ _ - snd _ _ ≫ p).comap (E.sz A)) (p.pair (𝟙 Y)) where
  cartier := by
    let Z := (E.X A).prod Y
    let e : Z ≅ Z :=
      { hom := (fst _ _ - snd _ _ ≫ p).pair (snd _ _)
        inv := (fst _ _ + snd _ _ ≫ p).pair (snd _ _)
        hom_inv_id := Hom.ext _ _ fun z => Prod.ext (sub_add_cancel z.1 (p z.2)) rfl
        inv_hom_id := Hom.ext _ _ fun z => Prod.ext (add_sub_cancel_right z.1 (p z.2)) rfl }
    exact (E.cartier_sz_fst A Y).iso e
  injective _ _ _ h := congrArg Prod.snd h
  image z := by
    rcases z with ⟨x,y⟩
    have iff : (x - p y).z = 0 ↔ x - p y = 0 := Proj.z_eq_zero _
    refine iff.trans (sub_eq_zero.trans ?_)
    constructor
    · rintro rfl
      exact ⟨_,rfl⟩
    · rintro ⟨y',h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl

theorem divisor_point (p : pt A ⟶ E.X A) :
    Divisor ((𝟙 _ - (E.X A).toPt ≫ p).comap (E.sz A)) p where
  cartier := by
    let e : E.X A ≅ E.X A :=
      { hom := 𝟙 _ - (E.X A).toPt ≫ p
        inv := 𝟙 _ + (E.X A).toPt ≫ p
        hom_inv_id := Hom.ext _ _ fun {R} z => by change z - p (R := R) () + p (R := R) () = z; exact sub_add_cancel ..
        inv_hom_id := Hom.ext _ _ fun {R} z => by change z + p (R := R) () - p (R := R) () = z; exact add_sub_cancel_right .. }
    exact (E.cartier_sz A).iso e
  injective _ _ _ _ := rfl
  image x := by
    have iff : (x - p ()).z = 0 ↔ x - p () = 0 := Proj.z_eq_zero _
    exact iff.trans (sub_eq_zero.trans
      ⟨fun h => ⟨_,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩)

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Ell/Const.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG.Space

instance (E : Curve) (A : Type) [CommRing A] : (E.X A).ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    obtain ⟨a,h⟩ := E.reg_scalar B hs
    change s = _ at h
    subst s
    rfl

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Ell/Dense.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG CategoryTheory AG.Space IsLocalRing

variable {A B : Type} [CommRing A] [CommRing B]

private theorem lift_rank [IsLocalRing A] {ι : Type} [Fintype ι] {J : Type*}
    (x : J → ι → A)
    (hx : ∀ c : ι → ResidueField A,
      (∀ j, ∑ i, c i * residue A (x j i) = 0) → ∀ i, c i = 0)
    (φ : A →+* B) (b : ι → B) (hb : ∀ j, ∑ i, b i * φ (x j i) = 0)
    (i : ι) : b i = 0 := by
  classical
  let := φ.toAlgebra
  let f : (ι → A) →ₗ[A] B :=
    { toFun := fun v => ∑ i, b i * φ (v i)
      map_add' := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        change _ = φ a * _
        rw [Finset.mul_sum]; simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm .. }
  rcases IsCoatomic.eq_top_or_exists_le_coatom f.ker with h | ⟨M,hM,hle⟩
  · have e := DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) (Pi.single i 1)
    simpa [f, Pi.single_apply, apply_ite φ] using e
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hM)
  obtain rfl := eq_maximalIdeal hI
  let g : (ι → A) →ₗ[A] ResidueField A := e.toLinearMap.comp M.mkQ
  let c := fun i => g (Pi.single i 1)
  have hg (v : ι → A) : g v = ∑ i, c i * residue A (v i) := by
    conv => lhs; rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (v i) = v i • (Pi.single i (1 : A) : ι → A) by
        ext; simp [Pi.single_apply],
      map_smul, Algebra.smul_def, mul_comm]
    rfl
  have hc : ∀ i, c i = 0 := by
    refine hx _ fun j => ?_
    rw [← hg]
    have : M.mkQ (x j) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hle (hb j))
    change e (M.mkQ (x j)) = 0
    rw [this, map_zero]
  obtain ⟨v,hv⟩ := (show Function.Surjective g from
    e.surjective.comp M.mkQ_surjective) 1
  rw [hg] at hv
  simp [hc] at hv

variable {E : Curve} {J : Type*} {F : Type} [Field F]

namespace Coord

open Polynomial in

private theorem detect {x y : J → F} (h : ∀ i, E.On (x i) (y i))
    (hx : (Set.range x).Infinite) (a : E.Coord F)
    (ha : ∀ i, lift F (x i) (y i) (h i) a = 0) :
    a = 0 := by
  have hn : QuadraticAlgebra.norm a = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hx.mono ?_)
    rintro _ ⟨i,rfl⟩
    let f := lift F (x i) (y i) (h i)
    have eq : evalRingHom (x i) = f.toRingHom.comp (Double.incl _) :=
      Polynomial.ringHom_ext (fun r => by simp [Double.incl_C])
        ((eval_X (x := x i)).trans (lift_X _ _ (h i)).symm)
    change evalRingHom (x i) _ = 0
    rw [eq]
    change lift F (x i) (y i) (h i) (algebraMap F[X] (E.Coord F) _) = 0
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, ha, zero_mul]
  have : IsDomain (E.Coord F) := by
    apply Double.domain_poly
    rw [show (E.cubicPoly F).natDegree = 3 by unfold cubicPoly; compute_degree!]
    decide
  have he := QuadraticAlgebra.algebraMap_norm_eq_mul_star a
  rw [hn, map_zero, eq_comm, mul_eq_zero, star_eq_zero, or_self] at he
  exact he

private theorem lin_indep {n : ℕ} (c : Pole n → F)
    (h : ∑ p : Pole n, c p • monomial E F p = 0) (p : Pole n) : c p = 0 := by
  have he := congrArg (coeff p) h
  have hm (q : Pole n) : coeff p (monomial E F q) = if p = q then 1 else 0 := by
    simp only [coeff_monomial p.ne_one q.ne_one, show p = q ↔ p.val = q.val from ⟨fun e => congrArg Pole.val e, Pole.ext⟩]
  simpa [hm] using he

private theorem detect_base [IsLocalRing A] {x y : J → A} (h : ∀ i, E.On (x i) (y i))
    (hx : (Set.range fun i => residue A (x i)).Infinite) (φ : A →+* B) (a : E.Coord B)
    (ha : ∀ i, lift B (φ (x i)) (φ (y i)) (Proj.on_map φ _ _ (h i)) a = 0) :
    a = 0 := by
  obtain ⟨n,_,hn⟩ := exists_bound a 0
  let row := fun i (p : Pole n) => x i ^ xp p * y i ^ yp p
  have hz : ∀ p : Pole n, coeff p a = 0 := by
    refine lift_rank row ?_ φ _ ?_
    · intro c hc
      refine lin_indep c (detect (fun i => Proj.on_map _ _ _ (h i)) hx _ ?_)
      intro i
      simpa [monomial_eq, row] using hc i
    · intro i
      have he := ha i
      rw [expansion hn] at he
      simpa [monomial_eq, row] using he
  simpa [hz] using expansion hn

end Coord

variable [IsLocalRing A]

private theorem finite_fiber (x : F) : Set.Finite
    {P : E.Proj F | ∃ y h, P = Proj.affine x y h} := by
  by_cases hex : ∃ y, E.On x y
  · obtain ⟨y,hy⟩ := hex
    have hn : E.On x (-y) := by simpa [On] using hy
    refine ((Set.finite_singleton (Proj.affine x y hy)).insert
      (Proj.affine x (-y) hn)).subset ?_
    rintro _ ⟨y',hy',rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show y'^2 = y^2 from
      Eq.trans hy' (Eq.symm hy)) with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (hex ⟨_,hy⟩).elim

private theorem value_map [IsLocalRing B] (φ : A →+* B) (p : pt A ⟶ E.X A) :
    value (X := E.X B) (p.base φ) = Proj.map φ (value p) :=
  p.natural_one (R := LR.self A) (S := (LR.self B).restrict φ)
    (Algebra.ofId A _) ()

theorem dense_of_residue {T : Set (pt A ⟶ E.X A)}
    (h : ((fun p => Proj.map (residue A) (value p)) '' T).Infinite) :
    (E.X A).Dense T := by
  let P : (pt A ⟶ E.X A) → E.Proj A := value
  let J := {p // p ∈ T ∧ IsUnit (P p).z}
  let x : J → A := fun p => (P p.val).x
  let y : J → A := fun p => (P p.val).y
  have hon (i) : E.On (x i) (y i) := (P i.val).on i.property.2
  have he (i) : Proj.affine (x i) (y i) (hon i) = P i.val :=
    (P i.val).affine_xy i.property.2
  have hx : (Set.range fun i => residue A (x i)).Infinite := by
    intro hf
    apply h
    refine ((hf.biUnion (t := fun x => {Q : E.Proj (ResidueField A) |
      ∃ y h, Q = Proj.affine x y h}) fun x _ => finite_fiber x).insert 0).subset ?_
    rintro _ ⟨p,hp,rfl⟩
    by_cases hu : IsUnit (P p).z
    · let i : J := ⟨p, hp, hu⟩
      right
      apply Set.mem_biUnion (Set.mem_range_self i)
      have hi : Proj.map (residue A) (value p) =
          Proj.map (residue A) (Proj.affine (x i) (y i) (hon i)) :=
        congrArg _ (he i).symm
      rw [Proj.map_affine] at hi
      exact ⟨_,_,hi⟩
    · left
      have hz : residue A (P p).z = 0 := (residue_eq_zero_iff _).mpr hu
      rw [Proj.map_z] at hz
      simpa using hz
  intro B _ _ φ Z hZ ht Q
  change (E.X B).Subspace at Z
  refine of_chart hZ (fun f => Spec.of_scalar (hZ.pull (E.chart B)) ?_ f) Q
  intro a ha
  refine Coord.detect_base hon hx φ a fun i => ha (LR.self B) _ ?_
  erw [Subspace.pull_apply, chart_lift]
  have ht' : Z (value (X := E.X B) (i.val.base φ)) := ht i.val i.property.1
  rw [value_map] at ht'
  change Z (R := LR.self B) (Proj.map φ (P i.val)) at ht'
  rw [← he i, Proj.map_affine] at ht'
  exact ht'

theorem dense_of_infinite {T : Set (pt F ⟶ E.X F)} (h : T.Infinite) :
    (E.X F).Dense T :=
  dense_of_residue (h.image (fun _ _ _ _ e =>
    value_injective (Proj.map_injective (residue F).injective e)))

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/Det.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve.Col

open CategoryTheory AG AG.Space

variable {R S F : Type} [CommRing R] [CommRing S] [Field F] {E : Curve}

def det (P Q T : Raw R) : R :=
  P.x * P.z * (Q.y * T.z ^ 3 - Q.z ^ 3 * T.y) +
  Q.x * Q.z * (T.y * P.z ^ 3 - T.z ^ 3 * P.y) +
  T.x * T.z * (P.y * Q.z ^ 3 - P.z ^ 3 * Q.y)

theorem det_scale (P Q T : Raw R) (a b c : R) :
    det (P.scale a) (Q.scale b) (T.scale c) = det P Q T * (a*b*c)^3 := by
  simp [det]
  ring

theorem det_map (f : R →+* S) (P Q T : Raw R) :
    f (det P Q T) = det (P.map f) (Q.map f) (T.map f) := by
  simp [det]

def coeff (P Q T : E.Proj R) : R := det P.toRaw Q.toRaw T.toRaw

theorem map_zero_iff [IsLocalRing S] (f : R →+* S) (P Q T : E.Proj R) :
    f (coeff P Q T) = 0 ↔ coeff (P.map f) (Q.map f) (T.map f) = 0 := by
  rw [coeff, coeff, det_map, P.map_spec, Q.map_spec, T.map_spec, det_scale]
  exact ((((P.factor f).isUnit.mul (Q.factor f).isUnit).mul (T.factor f).isUnit).pow 3)
    |>.mul_left_eq_zero

theorem cycle (P Q T : E.Proj R) : coeff P Q T = coeff Q T P := by
  unfold coeff det
  abel

theorem diag (P Q : E.Proj R) : coeff P P Q = 0 := by
  unfold coeff det
  ring

private theorem neg_aff [E.Smooth F] {x y : F} (h : E.On x y) :
    -Proj.affine x y h = Proj.affine x (-y) (by simpa [On] using h) := by
  simpa [Point.toProj_neg] using congrArg Point.toProj (neg_affine_eq x y h)

private theorem vertical [E.Smooth F] (P : E.Proj F) : coeff 0 P (-P) = 0 := by
  induction P using Proj.cases with
  | zero => apply diag
  | affine =>
    rw [neg_aff]
    simp [coeff, det]

private theorem chord_field [E.Smooth F] (P Q : E.Proj F) :
    coeff P Q (-(P+Q)) = 0 := by
  induction P using Proj.cases with
  | zero => rw [zero_add, vertical]
  | affine x y hx =>
    induction Q using Proj.cases with
    | zero =>
      rw [cycle, add_zero]
      simpa using vertical (-Proj.affine x y hx)
    | affine u v hu =>
      by_cases he : x = u ∧ y = -v
      · rcases he with ⟨rfl,rfl⟩
        rw [← neg_aff hu, neg_add_cancel, neg_zero, cycle, cycle]
        simpa using vertical (-Proj.affine x v hu)
      obtain ⟨m,n,r,w,hr,hadd,_,rfl,rfl,rfl,_⟩ := chord_exists hx hu he
      have hh := congrArg Point.toProj hadd
      rw [Point.toProj_add, Point.toProj_affine, Point.toProj_affine, Point.toProj_affine] at hh
      rw [hh, neg_aff]
      simp [coeff, det]
      ring

theorem sum_zero [IsLocalRing R] [E.Smooth R] (P Q T : E.Proj R)
    (h : P + Q + T = 0) : coeff P Q T = 0 := by
  obtain rfl : T = -(P+Q) := eq_neg_of_add_eq_zero_right h
  obtain ⟨S,_,_,g,p,q,t,_,_,_,rfl,rfl,_⟩ := Proj.triple_lift P Q 0
  rw [← Proj.map_add, ← Proj.map_neg, ← map_zero_iff]
  obtain ⟨F,_,i,_,hi⟩ := smooth_embeds E S
  have hz : coeff p q (-(p+q)) = 0 := by
    apply hi
    rw [map_zero, map_zero_iff, Proj.map_neg, Proj.map_add, chord_field]
  rw [hz, map_zero]

variable {A : Type} [CommRing A] {Y : Space A} (p q r : Y ⟶ E.X A)

def sectionFn : Y.Fn := fun _ x => coeff (p x) (q x) (r x)

def line : Line Y :=
  3 • ((E.theta A).pull p + (E.theta A).pull q + (E.theta A).pull r)

theorem member : sectionFn p q r ∈ (line p q r).sects := by
  apply Line.mem_sects_grid.mpr
  intro ι R S g x
  change coeff (p _) (q _) (r _) = _ * _
  rw [p.natural, q.natural, r.natural, line, Line.nsmul_act, Line.add_act, Line.add_act]
  let P := fun i => p (x i)
  let Q := fun i => q (x i)
  let T := fun i => r (x i)
  change det _ _ _ =
    (↑(((Proj.gridFactor g P)⁻¹ * (Proj.gridFactor g Q)⁻¹ *
      (Proj.gridFactor g T)⁻¹) ^ 3) : S) *
      g.toRingHom (det (Proj.rawPi P) (Proj.rawPi Q) (Proj.rawPi T))
  rw [det_map, show (Proj.rawPi P).map g.toRingHom = _ from Proj.grid_spec g P,
    show (Proj.rawPi Q).map g.toRingHom = _ from Proj.grid_spec g Q,
    show (Proj.rawPi T).map g.toRingHom = _ from Proj.grid_spec g T,
    det_scale, ← mul_inv, ← mul_inv, inv_pow, mul_left_comm, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]

theorem affine_test [IsLocalRing A] (y z : A) (h : E.On 0 y) (k : E.On 1 z) :
    coeff 0 (Proj.affine 0 y h) (Proj.affine 1 z k) = 1 := by
  simp [coeff, det]

end Conjectures.Bsd.SeedEcTower.Curve.Col

end

end

end


/- Adapted from EC/Ell/Second.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

open scoped Polynomial

variable (E : Curve) (A : Type) [CommRing A]

def secondSub : (E.X A).Subspace := Line.D _ (E.sx_mem A)

namespace Second

def poly : A[X] := Polynomial.X *
  (1 + (E.a : A[X]) * Polynomial.X^2 + (E.b : A[X]) * Polynomial.X^3)

abbrev Ring := Double (poly E A)

abbrev Sp := Spec A (Ring E A)

variable {E A} {R : LR A}

def triple (f : Sp E A R) : Kum R :=
  ⟨1, f (Double.incl _ Polynomial.X), f (Double.gen _)⟩

theorem prim (f : Sp E A R) : (triple f).Prim :=
  (Kum.prim_iff _).mpr (.inl isUnit_one)

theorem exists_rep (f : Sp E A R) :
    ∃ P : E.Proj R, (triple f).Rep P.kum := by
  apply Kum.exists_rep (prim f)
  simp only [Kum.Eqn, Kum.cubic, triple, ← map_pow, Double.gen_sq]
  unfold Sp Ring poly at *; simp

def point (f : Sp E A R) := (exists_rep f).choose

theorem rep (f : Sp E A R) : (triple f).Rep (point f).kum :=
  (exists_rep f).choose_spec

theorem mem (f : Sp E A R) : IsUnit (point f).x := by
  obtain ⟨a,h⟩ := rep f
  exact IsUnit.of_mul_eq_one a (congrArg Kum.x h.symm)

def hom : Sp E A ⟶ (E.secondSub A).space where
  app f := ⟨point f, mem f⟩
  natural g f := by
    apply Subtype.ext
    refine Proj.unique_of_rep (prim _) (rep _) ?_
    have e : (triple ((Sp E A).map g f)) = (Kum.pi fun i => triple (f i)).map g :=
      Kum.ext (map_one g).symm rfl rfl
    rw [e]
    exact ((Kum.pi_rep fun i => rep (f i)).map g.toRingHom).trans
      ⟨_,Proj.grid_kum g _⟩

theorem inj {f g : Sp E A R} (h : point f = point g) : f = g := by
  obtain ⟨a,ha⟩ := rep f
  rw [h] at ha
  obtain ⟨b,hb⟩ := rep g
  have xa : (point g).x * a = 1 := congrArg Kum.x ha.symm
  have xb : (point g).x * b = 1 := congrArg Kum.x hb.symm
  obtain rfl := (mem g).mul_left_cancel (xa.trans xb.symm)
  exact Double.algHom_ext_poly (congrArg Kum.u (ha.trans hb.symm))
    (congrArg Kum.v (ha.trans hb.symm))

theorem surj (P : E.Proj R) (h : IsUnit P.x) : ∃ f : Sp E A R, point f = P := by
  let K := P.kum.scale (h.unit⁻¹ : Rˣ)
  have hx : K.x = 1 := h.mul_val_inv
  let e : A[X] →ₐ[A] R := Polynomial.aeval K.u
  have hv : K.v ^ 2 = e (poly E A) := by
    rw [show K.v ^ 2 = K.u * K.cubic E from P.kum_eqn.scale _]
    simp [Kum.cubic, hx, e, poly]
  refine ⟨Double.liftAlg e _ hv, Proj.unique_of_rep (prim _) (rep _) ⟨(h.unit⁻¹ : Rˣ),?_⟩⟩
  change _ = K
  apply Kum.ext hx.symm
  · exact (Double.liftAlg_incl ..).trans (Polynomial.aeval_X _)
  · exact Double.liftAlg_gen ..

def iso : Sp E A ≅ (E.secondSub A).space :=
  hom.isoOfBijective (fun _ =>
    ⟨fun _ _ e => inj (congrArg Subtype.val e), fun P => by
      obtain ⟨f,h⟩ := surj P.val P.property
      exact ⟨f,Subtype.ext h⟩⟩)

end Second

theorem secondSub_isAffine : (E.secondSub A).space.IsAffine :=
  ⟨_,_,_,⟨Second.iso.symm⟩⟩

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Ell/Square.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve}

namespace Proj

variable {R : Type} [CommRing R]

private theorem outer {x y : Bool → R} {M : Bool → Bool → R}
    (hx : ∃ i, IsUnit (x i))
    (hcol : ∀ j, ∃ c, ∀ i, M i j = x i * c)
    (hrow : ∀ i, ∃ d, ∀ j, M i j = y j * d)
    (hprim : ∃ j i, IsUnit (M i j)) :
    ∃ u : Rˣ, ∀ i j, M i j = ↑u * (x i * y j) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨d,hd⟩ := hrow k
  let a := ↑hk.unit⁻¹ * d
  have he (i j) : M i j = a * (x i * y j) := by
    obtain ⟨c,hc⟩ := hcol j
    have e : c = a * y j := by
      apply hk.mul_left_cancel
      rw [← hc, hd, ← mul_assoc]
      unfold a
      rw [← mul_assoc, hk.mul_val_inv, one_mul, mul_comm]
    rw [hc, e, mul_left_comm]
  obtain ⟨j,i,hij⟩ := hprim
  rw [he] at hij
  exact ⟨(isUnit_of_mul_isUnit_left hij).unit, he⟩

variable [IsLocalRing R] [E.Smooth R] (P Q : E.Proj R)

theorem sqFactor_exists :
    ∃ u : Rˣ, ∀ i j, (P.col Q j).pair i =
      ↑u * ((P+Q).kum.pair i * (P-Q).kum.pair j) := by
  apply outer (M := fun i j => (P.col Q j).pair i) (P+Q).kum_prim
    (y := (P-Q).kum.pair) _ _ (exists_col_prim P Q)
  · intro j
    obtain ⟨c,hc⟩ := addRel P Q j
    exact ⟨c, fun i => by rw [hc, Kum.scale_pair]⟩
  · intro i
    obtain ⟨d,hd⟩ := addRel P (-Q) i
    refine ⟨d, fun j => ?_⟩
    rw [← col_neg_pair, hd, Kum.scale_pair, sub_eq_add_neg]

def sqFactor : Rˣ := (sqFactor_exists P Q).choose

theorem col_pair (i j) :
    (P.col Q j).pair i =
      (P.sqFactor Q : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j) :=
  (sqFactor_exists P Q).choose_spec i j

theorem sqFactor_eq {u : Rˣ}
    (h : ∀ i j, (P.col Q j).pair i =
      (u : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j)) :
    P.sqFactor Q = u := by
  obtain ⟨i,hi⟩ := (P+Q).kum_prim
  obtain ⟨j,hj⟩ := (P-Q).kum_prim
  apply Units.ext
  apply (hi.mul hj).mul_right_cancel
  rw [← col_pair, h]

@[simp] theorem sqFactor_zero : P.sqFactor 0 = 1 :=
  sqFactor_eq _ _ fun i j => by simp [col_zero]

theorem sqFactor_comm : P.sqFactor Q = Q.sqFactor P :=
  sqFactor_eq _ _ fun i j => by
    rw [col_comm, col_pair, add_comm P, ← neg_sub Q P, pair_neg]

@[simp] theorem zero_sqFactor : (0 : E.Proj R).sqFactor P = 1 := by
  rw [sqFactor_comm, sqFactor_zero]

@[simp] theorem sqFactor_neg : P.sqFactor (-Q) = P.sqFactor Q :=
  sqFactor_eq _ _ fun i j => by
    rw [col_neg_pair, col_pair, sub_neg_eq_add, ← sub_eq_add_neg,
      mul_comm ((P+Q).kum.pair j)]

theorem square_xx :
    (P.sqFactor Q : R) * ((P+Q).x * (P-Q).x) =
      Kum.g (E.a : R) E.b P.kum Q.kum :=
  (P.col_pair Q false false).symm

theorem square_xu :
    (P.sqFactor Q : R) * ((P+Q).x * (P-Q).z ^ 2) =
      Kum.h (E.a : R) E.b P.kum Q.kum - 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair Q false true).symm

theorem square_ux :
    (P.sqFactor Q : R) * ((P+Q).z ^ 2 * (P-Q).x) =
      Kum.h (E.a : R) E.b P.kum Q.kum + 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair Q true false).symm

theorem square_uu :
    (P.sqFactor Q : R) * ((P+Q).z ^ 2 * (P-Q).z ^ 2) =
      (P.x * Q.z ^ 2 - Q.x * P.z ^ 2)^2 :=
  (P.col_pair Q true true).symm

theorem dup_x :
    (P.sqFactor P : R) * (P+P).x =
      P.x^4 - 2 * E.a * P.x^2 * P.z^4 -
        8 * E.b * P.x * P.z^6 + (E.a : R)^2 * P.z^8 := by
  have h := P.square_xx P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.g, kum_x, kum_u]
  ring

theorem dup_u :
    (P.sqFactor P : R) * (P+P).z ^ 2 = 4 * (P.y * P.z)^2 := by
  have h := P.square_ux P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.h, kum_x, kum_u]
  linear_combination -2 * P.z^2 * P.eqn

end Proj

open CategoryTheory AG AG.Space

variable {A : Type} [CommRing A] {Y : Space A}

def sk (E : Curve) (A : Type) [CommRing A] (i : Bool) : (E.X A).Fn :=
  fun _ P => P.kum.pair i

@[simp] theorem sk_apply (i) {R : LR A} (P : E.X A R) :
    E.sk A i P = P.kum.pair i := rfl

theorem sk_mem (E : Curve) (A : Type) [CommRing A] (i) :
    E.sk A i ∈ (2 • E.theta A).sects := by
  cases i
  · exact E.sx_mem A
  · exact Line.pow_mem (E.sz_mem A) 2

def kumMatrix (p q : Y ⟶ E.X A) (i j : Bool) : Y.Fn :=
  fun _ y => ((p y).col (q y) j).pair i

@[simp] theorem kumMatrix_apply (p q : Y ⟶ E.X A) (i j) {R : LR A} (y : Y R) :
    kumMatrix p q i j y = ((p y).col (q y) j).pair i := rfl

theorem kumMatrix_mem (p q : Y ⟶ E.X A) (i j) :
    kumMatrix p q i j ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q).sects := by
  rw [Line.mem_sects_grid]
  intro ι R S g y
  let P := fun k => p (y k)
  let Q := fun k => q (y k)
  rw [kumMatrix_apply, p.natural, q.natural, Line.add_act, Line.nsmul_act, Line.nsmul_act]
  have e := congrArg (fun K => K.pair i) (Proj.grid_col g P Q j)
  rw [Kum.map_pair, Kum.scale_pair] at e
  have he : (Kum.pi fun k => (P k).col (Q k) j).pair i =
      fun k => kumMatrix p q i j (y k) :=
    funext fun _ => Kum.pi_pair ..
  rw [← he, e]
  change ((Proj.grid g P).col (Proj.grid g Q) j).pair i =
    (((Proj.gridFactor g P)⁻¹ ^ 4 * (Proj.gridFactor g Q)⁻¹ ^ 4 : Sˣ) : S) * _
  rw [mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, inv_pow, ← mul_inv, Units.inv_mul, mul_one]

private theorem factor_mem {L M : Line Y} {v : Y.Fn}
    (h : ∀ {R} (y : Y R), ∃ s ∈ L.sects, IsUnit (s y) ∧ v * s ∈ M.sects) :
    v ∈ (M-L).sects := by
  have e : M = (M-L)+L := (sub_add_cancel ..).symm
  intro R t
  obtain ⟨s,hs,hu,hv⟩ := h (Y.map t.grid t.x)
  rw [e] at hv
  change IsUnit (t.tgt s) at hu
  apply hu.mul_right_cancel
  rw [← map_mul, hv t, Line.add_act, map_mul, hs t, Units.val_mul, mul_mul_mul_comm]

variable [E.Smooth A]

def sqFactor (p q : Y ⟶ E.X A) : Y.Fn :=
  fun _ y => (p y).sqFactor (q y)

@[simp] theorem sqFactor_apply (p q : Y ⟶ E.X A) {R : LR A} (y : Y R) :
    sqFactor p q y = (p y).sqFactor (q y) := rfl

theorem sqFactor_isUnit (p q : Y ⟶ E.X A) : IsUnit (sqFactor p q) := by
  rw [Fn.isUnit_iff]
  exact fun y => Units.isUnit _

theorem sqFactor_mem (p q : Y ⟶ E.X A) :
    sqFactor p q ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q -
       (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q))).sects := by
  apply factor_mem
  intro R y
  obtain ⟨i,hi⟩ := ((p+q) y).kum_prim
  obtain ⟨j,hj⟩ := ((p-q) y).kum_prim
  rw [← Line.pull_nsmul, ← Line.pull_nsmul]
  refine ⟨_, Line.mul_mem
    (Line.comap_mem _ (p+q) (E.sk_mem A i))
    (Line.comap_mem _ (p-q) (E.sk_mem A j)), hi.mul hj, ?_⟩
  have e :
      sqFactor p q * ((p+q).comap (E.sk A i) * (p-q).comap (E.sk A j)) =
        kumMatrix p q i j :=
    Fn.ext _ _ fun x => ((p x).col_pair (q x) i j).symm
  rw [e]
  exact kumMatrix_mem ..

theorem dupFactor_mem (p : Y ⟶ E.X A) :
    sqFactor p p ∈
      (8 • (E.theta A).pull p - 2 • (E.theta A).pull (p+p)).sects := by
  rw [show (8:ℕ) = 4+4 from rfl, add_nsmul]
  simpa using sqFactor_mem p p

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/Walls.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
  {Y : Space A} [Space.Group (X := Y)]

namespace Walls

def Split (p q : Y ⟶ E.X A) : Prop :=
  ∃ i : E.X A ⟶ Y, i ≫ p = 𝟙 _ ∧ i ≫ q = 0

variable {p q : Y ⟶ E.X A}

theorem lift (hp : p.Additive) (hq : q.Additive) (h : Split p q)
    {R} (x : Y R) (hx : q x = 0) :
    ∃ S, ∃ y : Y S, ∃ g : S →ₐ[A] R, IsLocalHom g ∧ Y.mapOne g y = x ∧
      IsRegular (p y).z ∧ q y = 0 := by
  obtain ⟨i,hip,hiq⟩ := h
  obtain ⟨S,f,g,P,hg,he,hP,hz⟩ := reg_lift (p x)
  let x' := x - i (p x)
  refine ⟨_, Y.mapOne f x' + i P, g, hg, ?_, ?_, ?_⟩
  · rw [mapOne_add, ← mapOne_comp, he, mapOne_id, ← i.natural_one, hP]
    exact sub_add_cancel ..
  · unfold x'
    rw [hp.map_add, p.natural_one, hp.map_sub, ← comp_apply i p, ← comp_apply i p,
      hip, Space.id_apply, Space.id_apply, sub_self, mapOne_zero, zero_add]
    exact isRegular_iff_mem_nonZeroDivisors.mpr hz
  · unfold x'
    rw [hq.map_add, q.natural_one, hq.map_sub, ← comp_apply i q, ← comp_apply i q, hiq, hx]
    simp

theorem cartier (hp : p.Additive) (h : Split p 0) : Y.Cartier (p.comap (E.sz A)) := by
  intro R x
  obtain ⟨S,y,g,hg,he,hz,_⟩ := lift hp Hom.Additive.zero h x rfl
  exact ⟨S,y,g,hg,he,hz⟩

theorem divide [Y.Admissible] (w : List (Y ⟶ E.X A))
    (h : ∀ p ∈ w, p.Additive ∧ Split p 0) (hp : w.Pairwise Split)
    {L : Line Y} {s : Y.Fn} (hs : s ∈ L.sects)
    (hz : ∀ p ∈ w, ∀ R (x : Y R), p x = 0 → s x = 0) :
    ∃ t ∈ (L - (w.map ((E.theta A).pull)).sum).sects,
      (w.map (fun p => p.comap (E.sz A))).prod * t = s := by
  induction w generalizing L s with
  | nil => exact ⟨s, by simpa, by simp⟩
  | cons p w ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons] at h hz hp
    obtain ⟨u,hu,he⟩ := (cartier h.1.1 h.1.2).divide_line
      (Line.comap_mem _ p (E.sz_mem A)) hs (fun x hx => hz.1 _ x ((Proj.z_eq_zero _).mp hx))
    obtain ⟨t,ht,e⟩ := ih h.2 hp.2 hu (by
      intro q hq R x hx
      obtain ⟨S,y,g,_,rfl,hr,hy⟩ := lift h.1.1 (h.2 q hq).1 (hp.1 q hq) x hx
      have hz' := hz.2 q hq S y hy
      rw [← he, Fn.mul_apply] at hz'
      have huy : u y = 0 := hr.1 (hz'.trans (mul_zero _).symm)
      rw [Line.map_sect_one _ hu, huy, map_zero, mul_zero])
    exact ⟨t, by simpa [sub_add_eq_sub_sub] using ht, by simp [mul_assoc, e, he]⟩

end Walls

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/Ample.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space

variable (E : Curve) (A : Type) [CommRing A]

theorem ampleCover : (E.theta A).AmpleCover := by
  refine .mk (fun b : Bool => if b then E.finiteSub A else E.secondSub A) ?_ ?_ ?_
  · intro R P
    rcases P.x_or_z with h|h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro (_|_)
    · exact E.secondSub_isAffine A
    · exact E.finiteSub_isAffine A
  · rintro (_|_)
    · exact ⟨2, by decide, _, E.sx_mem A, rfl⟩
    · exact Line.opens_D _ (E.sz_mem A)

instance : (E.X A).Admissible := (E.ampleCover A).admissible

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Ell/Positive.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG

class ThetaPositive : Prop where
  positive (E : Curve) (A : Type) [CommRing A] (n : ℕ) (hn : 0 < n) :
    (n • E.theta A).Acyclic ∧ (n • E.theta A).GoodBaseChange

variable [ThetaPositive] (E : Curve) (A : Type) [CommRing A]

theorem theta_polar : (E.theta A).Polar :=
  ⟨E.ampleCover A, 1, fun n hn => ThetaPositive.positive E A n hn⟩

theorem theta_acyclic : (E.theta A).Acyclic := by
  simpa only [one_smul] using (ThetaPositive.positive E A 1 (by decide)).1

instance : (E.X A).Projective := (E.theta_polar A).projective

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Ell/Four.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

private theorem quad_aux {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G → H)
    (h : ∀ x y, 4 • f x + 4 • f y - (2 • f (x+y) + 2 • f (x-y)) = 0)
    (a b c : G) :
    4 • (3 • (f a + f b + f c) -
      (f (a+b+c) + (f (a-b) + (f (a-c) + f (b-c))))) = 0 := by
  have h₁ := h (a+c) b
  rw [show a+c+b = a+b+c by abel] at h₁
  have h₂ := h a (b-c)
  rw [show a+(b-c) = a+b-c by abel, show a-(b-c) = a+c-b by abel] at h₂
  linear_combination (norm := abel)
    h (a+b) c + h₁ - h₂ + h a b + h a b + h a c + h a c

variable {A : Type} [CommRing A] {Y : Space A}

private theorem unit_everywhere [Y.ProperConnected] {L : Line Y} {s : Y.Fn}
    (hs : s ∈ L.sects) (hpic : 4 • L.pic = 0)
    (test : ∀ R : LR A, ∃ (S : LR A) (f : R →ₐ[A] S) (y : Y S),
      IsLocalHom f ∧ IsUnit (s y)) :
    L.pic = 0 := by
  obtain ⟨t,ht,hu⟩ := Line.pic_eq_zero.mp (show (-(4 • L)).pic = 0 by
    rw [map_neg, map_nsmul, hpic, neg_zero])
  have hreg : t * s^4 ∈ Y.Reg :=
    Line.mem_zero.mp (by simpa using Line.mul_mem ht (Line.pow_mem hs 4))
  refine Line.pic_eq_zero.mpr ⟨s, hs, (Fn.isUnit_iff _).mpr ?_⟩
  intro R x
  obtain ⟨S,f,y,hf,hy⟩ := test R
  have h : IsUnit ((t * s^4) (Y.mapOne f x)) := by
    rw [reg_const hreg _ y]
    exact (((Fn.isUnit_iff _).mp hu) y).mul (hy.pow 4)
  rw [Fn.mul_apply, Fn.pow_apply, L.map_sect_one hs] at h
  have hh := (isUnit_pow_iff (by decide : 4 ≠ 0)).mp (isUnit_of_mul_isUnit_right h)
  exact (isUnit_map_iff f _).mp (isUnit_of_mul_isUnit_right hh)

variable {E : Curve} [E.Smooth A]

private def walls (p q r : Y ⟶ E.X A) := [p+q+r, p-q, p-r, q-r]

private theorem wall_zero (p q r : Y ⟶ E.X A) :
    ∀ w ∈ walls p q r, ∀ R (x : Y R), w x = 0 → Col.sectionFn p q r x = 0 := by
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Hom.add_apply, Hom.sub_apply, sub_eq_zero]
  refine ⟨fun R x h => Col.sum_zero (p x) (q x) (r x) h, ?_, ?_, ?_⟩ <;> intro R x h <;>
    change Col.coeff (p x) (q x) (r x) = 0
  · rw [h, Col.diag]
  · rw [h, Col.cycle, Col.cycle, Col.diag]
  · rw [h, Col.cycle, Col.diag]

namespace Triple






private def ins (a b c : (E.X A) ⟶ (E.X A)) : (E.X A) ⟶ (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) := (a.pair b).pair c

private theorem ready :
    ∀ w ∈ walls ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))), w.Additive ∧ Walls.Split w 0 := by
  have hp : Hom.Additive ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) := .comp .fst .fst
  have hq : Hom.Additive ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) := .comp .fst .snd
  have hr : Hom.Additive ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) := .snd
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨(hp.add hq).add hr, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hp.sub hq, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hp.sub hr, ins (𝟙 _) 0 0, ?_, rfl⟩,
    ⟨hq.sub hr, ins 0 (𝟙 _) 0, ?_, rfl⟩⟩ <;>
    apply Hom.ext <;> intro R x <;> simp [ins]
  · change x + 0 + 0 = x; simp
  · change x - 0 = x; simp
  · change x - 0 = x; simp
  · change x - 0 = x; simp

private theorem pairs : (walls ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A)))).Pairwise Walls.Split := by
  simp only [walls, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  refine ⟨⟨⟨ins 0 0 (𝟙 _), ?_, ?_⟩, ⟨ins 0 (𝟙 _) 0, ?_, ?_⟩, ⟨ins (𝟙 _) 0 0, ?_, ?_⟩⟩,
    ⟨⟨ins 0 (-𝟙 _) 0, ?_, ?_⟩, ⟨ins (𝟙 _) 0 0, ?_, ?_⟩⟩, ins (𝟙 _) 0 0, ?_, ?_⟩ <;>
    apply Hom.ext <;> intro R x <;> simp [ins]
  · change 0 + 0 + x = x; simp
  · change 0 - 0 = (0 : E.X A R); simp
  · change 0 + x + 0 = x; simp
  · change 0 - 0 = (0 : E.X A R); simp
  · change x + 0 + 0 = x; simp
  · change 0 - 0 = (0 : E.X A R); simp
  · change 0 - -x = x; simp
  · change 0 - 0 = (0 : E.X A R); simp
  · change x - 0 = x; simp
  · change 0 - 0 = (0 : E.X A R); simp
  · change x - 0 = x; simp
  · change 0 - 0 = (0 : E.X A R); simp

omit [E.Smooth A] in

open IsLocalRing in

private theorem test (R : LR A) :
    ∃ (S : LR A) (f : R →ₐ[A] S) (y : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) S), IsLocalHom f ∧ Col.sectionFn ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) y = 1 := by
  let F := AlgebraicClosure (ResidueField R)
  let φ := (algebraMap (ResidueField R) F).comp (residue R)
  let S : LR A := { carrier := F, alg := (φ.comp (algebraMap A R)).toAlgebra }
  have hex (x : F) : ∃ y, E.On x y :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide)
  obtain ⟨y,hy⟩ := hex 0
  obtain ⟨z,hz⟩ := hex 1
  let : Algebra A F := S.alg
  refine ⟨S, ⟨φ, fun _ => rfl⟩, ((0, Proj.affine 0 y hy), Proj.affine 1 z hz),
    ?_, Col.affine_test y z hy hz⟩
  constructor
  intro a ha
  apply (isUnit_map_iff (residue R) a).mp
  exact (isUnit_map_iff (algebraMap (ResidueField R) F) _).mp ha

private def dline : Line (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) :=
  Col.line ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) - ((walls ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A)))).map (E.theta A).pull).sum

private theorem torsion : 4 • (dline (E := E) (A := A)).pic = 0 := by
  let f := fun x : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A) => ((E.theta A).pull x).pic
  have h (x y) : 4 • f x + 4 • f y - (2 • f (x+y) + 2 • f (x-y)) = 0 := by
    have h := Line.pic_eq_zero.mpr ⟨_, sqFactor_mem x y, sqFactor_isUnit x y⟩
    simpa only [map_sub, map_add, map_nsmul] using h
  simpa only [dline, Col.line, walls, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_sub, map_add, map_nsmul] using quad_aux f h ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A)))

private theorem trivial : (dline (E := E) (A := A)).pic = 0 := by
  obtain ⟨t,ht,e⟩ := Walls.divide _ ready pairs (Col.member ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A)))) (wall_zero ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))))
  refine unit_everywhere ht torsion ?_
  intro R
  obtain ⟨S,f,y,hf,hy⟩ := test (E := E) R
  rw [← e, Fn.mul_apply] at hy
  exact ⟨S,f,y,hf,IsUnit.of_mul_eq_one_right _ hy⟩

theorem four_walls (x y z : Y ⟶ (E.X A)) :
    let f := fun a : Y ⟶ (E.X A) => a.pic (E.theta A).pic
    3 • (f x + f y + f z) = f (x+y+z) + (f (x-y) + (f (x-z) + f (y-z))) := by
  let g : Y ⟶ (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) := (x.pair y).pair z
  have h := congrArg g.pic (trivial (E := E) (A := A))
  simp only [dline, Col.line, walls, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_sub, map_add, map_nsmul, map_zero, sub_eq_zero,
    Line.pic_pull, ← comp_pic, Hom.comp_add, Hom.comp_sub] at h
  rw [show g ≫ ((fst _ _ ≫ fst _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) = x from rfl, show g ≫ ((fst _ _ ≫ snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) = y from rfl, show g ≫ ((snd _ _ : (Space.prod (Space.prod (E.X A) (E.X A)) (E.X A)) ⟶ (E.X A))) = z from rfl] at h
  exact h

end Triple

end Conjectures.Bsd.SeedEcTower.Curve

end

end
