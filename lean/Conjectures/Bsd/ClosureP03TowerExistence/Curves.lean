import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.BaseMaps

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Ell/Double.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

variable {R S : Type} [CommRing R] [CommRing S]

namespace Double

variable (m : R)

variable {m}

theorem incl_injective : Function.Injective (incl m) :=
  fun _ _ h => congrArg QuadraticAlgebra.re h

theorem decomp (z : Double m) :
    incl m z.re + incl m z.im * gen m = z := by
  ext <;> simp

theorem ringHom_ext {f g : Double m →+* S}
    (hincl : ∀ x, f (incl m x) = g (incl m x))
    (hgen : f (gen m) = g (gen m)) : f = g :=
  RingHom.ext fun z => by rw [← decomp z]; simp only [map_add, map_mul, hincl, hgen]

section Algebra

variable {A : Type} [CommRing A] [Algebra A R] [Algebra A S]

theorem incl_algebraMap (x : A) :
    incl m (algebraMap A R x) = algebraMap A (Double m) x := rfl

@[simp] theorem liftAlg_gen (f : R →ₐ[A] S) (y : S) (h : y^2 = f m) :
    liftAlg f y h (gen m) = y :=
  lift_gen f.toRingHom y h

@[simp] theorem liftAlg_incl (f : R →ₐ[A] S) (y : S) (h : y^2 = f m) (x : R) :
    liftAlg f y h (incl m x) = f x :=
  lift_incl f.toRingHom y h x

theorem algHom_ext {f g : Double m →ₐ[A] S}
    (hincl : ∀ x, f (incl m x) = g (incl m x))
    (hgen : f (gen m) = g (gen m)) : f = g :=
  AlgHom.coe_ringHom_injective (ringHom_ext hincl hgen)

end Algebra

section Poly

open Polynomial

variable {p : R[X]}

theorem incl_C (p : R[X]) (r : R) :
    incl p (C r) = algebraMap R (Double p) r := by
  rw [← Polynomial.algebraMap_eq]
  rfl

theorem ringHom_ext_poly {f g : Double p →+* S}
    (hc : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hx : f (incl p X) = g (incl p X))
    (hy : f (gen p) = g (gen p)) : f = g := by
  refine Double.ringHom_ext ?_ hy
  have h : f.comp (incl p) = g.comp (incl p) :=
    Polynomial.ringHom_ext (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, incl_C]
      exact hc r) hx
  exact DFunLike.congr_fun h

theorem algHom_ext_poly [Algebra R S] {f g : Double p →ₐ[R] S}
    (hx : f (incl p X) = g (incl p X))
    (hy : f (gen p) = g (gen p)) : f = g :=
  AlgHom.coe_ringHom_injective
    (ringHom_ext_poly (fun r => (f.commutes r).trans (g.commutes r).symm) hx hy)

end Poly

end Double

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Ell/Kummer.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {R S : Type} {ι : Type} {A : ι → Type} {E : Curve}

namespace Kum

@[simp] theorem pi_pair (K : ∀ i, Kum (A i)) (j i) :
    (pi K).pair j i = (K i).pair j := by cases j <;> rfl

end Kum

variable [CommRing R] [CommRing S] [∀ i, CommRing (A i)]

namespace Kum

variable {K L M : Kum R}

end Kum

namespace Proj

variable [IsLocalRing S]

@[simp] theorem pair_neg (P : E.Proj R) (i) : (-P).kum.pair i = P.kum.pair i := by
  rw [kum_neg]; cases i <;> rfl

end Proj

namespace Kum

variable {K : Kum R}

end Kum

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end




/- Adapted from EC/Ell/Lift.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve} {D R : Type} [CommRing D] [CommRing R]

open scoped nonZeroDivisors

private def Raw.Eqn (p : Raw D) (E : Curve) : Prop :=
  p.y ^ 2 = p.x ^ 3 + E.a * p.x * p.z ^ 4 + E.b * p.z ^ 6

private theorem Raw.Eqn.map {p : Raw D} (h : p.Eqn E) (f : D →+* R) :
    (p.map f).Eqn E := by
  simpa [Eqn] using congrArg f (show p.y ^ 2 = _ from h)

open Polynomial in

private theorem raw_lift (f : D →+* R) (P : E.Proj R) :
    ∃ (B : Type) (_ : CommRing B) (i : D →+* B) (g : B →+* R) (p : Raw B),
      g.comp i = f ∧ p.map g = P.toRaw ∧ p.Eqn E ∧ p.z ∈ B⁰ ∧
      (IsDomain D → IsDomain B) := by
  let z : D[X][X] := C Polynomial.X
  let m : D[X][X] := Polynomial.X ^ 3 + (E.a : D[X][X]) * Polynomial.X * z ^ 4 + (E.b : D[X][X]) * z ^ 6
  let e := eval₂RingHom (eval₂RingHom f P.z) P.x
  have ez : e z = P.z := by simp [e, z]
  have ex : e Polynomial.X = P.x := by simp [e]
  have ey : P.y ^ 2 = e m := by simpa [m, ex, ez] using P.eqn
  let p : Raw (Double m) := ⟨Double.incl m Polynomial.X, Double.gen m, Double.incl m z⟩
  refine ⟨Double m, inferInstance, (Double.incl m).comp (C.comp C),
    Double.lift e P.y ey, p, ?_, ?_, ?_, ?_, ?_⟩
  · ext d
    simp [e]
  · apply Raw.ext <;> simp [p, ex, ez]
  · simpa [p, m, Raw.Eqn] using Double.gen_sq m
  · apply Double.incl_regular
    apply mem_nonzeroDivisors_of_coeff_mem 0
    simpa [z] using (X_mem_nonzeroDivisors (R := D))
  · intro h
    apply Double.domain_poly
    have deg : m.natDegree = 3 := by
      unfold m z
      compute_degree!
    rw [deg]
    decide

variable [IsLocalRing R]

open IsLocalRing in

private theorem localize_lift (f : D →+* R) :
    ∃ (S : Type) (_ : CommRing S) (i : D →+* S) (g : S →+* R),
      IsLocalRing S ∧ IsLocalHom g ∧ g.comp i = f ∧
      (∀ x : D, x ∈ D⁰ → i x ∈ S⁰) ∧ (IsDomain D → IsDomain S) := by
  let p := Ideal.comap f (maximalIdeal R)
  let S := Localization.AtPrime p
  have hunit (x : D) : x ∈ p.primeCompl ↔ IsUnit (f x) :=
    not_not
  have hu (x : p.primeCompl) : IsUnit (f x) := (hunit x).mp x.property
  let g : S →+* R := IsLocalization.lift hu
  have he (x) : g (algebraMap D S x) = f x := IsLocalization.lift_eq hu x
  refine ⟨S, inferInstance, algebraMap D S, g, inferInstance, ?_, RingHom.ext he,
    fun _ hx => IsLocalization.nonZeroDivisors_le_comap p.primeCompl S hx,
    fun _ => IsLocalization.isDomain_of_atPrime S p⟩
  constructor
  intro x hx
  obtain ⟨⟨y,d⟩,hd⟩ := IsLocalization.surj p.primeCompl x
  change x * algebraMap D S d = algebraMap D S y at hd
  have hh : IsUnit (f y) := by
    rw [← he, ← hd, map_mul, he]
    exact hx.mul (hu d)
  have hy := (IsLocalization.AtPrime.isUnit_to_map_iff S p y).mpr ((hunit y).mpr hh)
  rw [← hd] at hy
  exact isUnit_of_mul_isUnit_left hy

private theorem normalize_lift [IsLocalRing D] (g : D →+* R) [IsLocalHom g]
    {p : Raw D} (h : p.Eqn E) {P : E.Proj R} (he : p.map g = P.toRaw)
    (hz : p.z ∈ D⁰) :
    ∃ Q : E.Proj D, Q.map g = P ∧ Q.z ∈ D⁰ := by
  have hp : p.Good E := by
    refine ⟨h, ?_⟩
    have ex : g p.x = P.x := congrArg Raw.x he
    have ez : g p.z = P.z := congrArg Raw.z he
    rcases P.x_or_z with hx|hz
    · exact coprime_left ((isUnit_map_iff g _).mp (ex.symm ▸ hx))
    · exact (coprime_left ((isUnit_map_iff g _).mp (ez.symm ▸ hz))).symm
  obtain ⟨⟨Q,a⟩,ha⟩ := hp.exists_scale
  change p = Q.scale a at ha
  rw [ha, Raw.scale_z, mul_mem_nonZeroDivisors] at hz
  rw [ha, Raw.map_scale, ← Q.toRaw_map_of_local g] at he
  exact ⟨Q, (Proj.scale_unique (a.isUnit.map g) isUnit_one
    (he.trans (Raw.scale_one _).symm)).1, hz.1⟩

private theorem lift_step (f : D →+* R) (P : E.Proj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (i : D →+* S) (g : S →+* R) (Q : E.Proj S),
      IsLocalHom g ∧ g.comp i = f ∧ Q.map g = P ∧ Q.z ∈ S⁰ ∧
      (IsDomain D → IsDomain S) := by
  obtain ⟨B,_,j,f',p,rfl,hp,he,hz,hd⟩ := raw_lift f P
  obtain ⟨S,_,i,g,_,hg,rfl,hz',hd'⟩ := localize_lift f'
  obtain ⟨Q,hq,hzq⟩ := normalize_lift g (he.map i) hp (hz' p.z hz)
  exact ⟨S, _, inferInstance, i.comp j, g, Q, hg, rfl, hq, hzq, fun h => hd' (hd h)⟩

namespace Proj

theorem regular_lift (P : E.Proj R) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (i : R →+* S) (g : S →+* R) (Q : E.Proj S),
      IsLocalHom g ∧ g.comp i = RingHom.id R ∧ Q.map g = P ∧ Q.z ∈ S⁰ := by
  obtain ⟨S,_,_,i,g,Q,hg,he,hq,hz,_⟩ := lift_step (RingHom.id R) P
  exact ⟨S, _, inferInstance, i, g, Q, hg, he, hq, hz⟩

end Proj

end Conjectures.Bsd.SeedEcTower.Curve

end

end
/- Adapted from EC/Ell/Space.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

section Grid

namespace Proj

variable {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}

end Proj

end Grid

variable (E A)

variable {A}

theorem base_X (φ : A →+* B) : (E.X A).base φ = E.X B := rfl

theorem base_theta (φ : A →+* B) : (E.theta A).base φ = E.theta B := rfl

theorem extend_sx (φ : A →+* B) : (E.X A).extend φ (E.sx A) = E.sx B := rfl

theorem extend_sy (φ : A →+* B) : (E.X A).extend φ (E.sy A) = E.sy B := rfl

theorem extend_sz (φ : A →+* B) : (E.X A).extend φ (E.sz A) = E.sz B := rfl

variable {R S : LR A}

@[simp] theorem sx_apply (P : E.X A R) : E.sx A P = P.x := rfl

@[simp] theorem sy_apply (P : E.X A R) : E.sy A P = P.y := rfl

@[simp] theorem sz_apply (P : E.X A R) : E.sz A P = P.z := rfl

theorem mapOne_X (f : R →ₐ[A] S) (P : E.X A R) :
    (E.X A).mapOne f P = Proj.map f.toRingHom P := rfl

theorem theta_act (t : (E.X A).Test S) :
    (E.theta A).act t = (Proj.gridFactor t.grid t.x)⁻¹ := rfl

theorem theta_act_one (f : R →ₐ[A] S) (P : E.X A R) :
    (E.theta A).act ⟨.one f, fun _ => P⟩ = (Proj.factor f.toRingHom P)⁻¹ := rfl

private theorem mem_pow_theta (n : ℕ) (s : (E.X A).Fn)
    (h : ∀ {S} (t : (E.X A).Test S),
      t.src s = t.tgt s * (Proj.gridFactor t.grid t.x : S) ^ n) :
    s ∈ (n • E.theta A).sects := by
  intro S t
  rw [h, Line.nsmul_act, theta_act, inv_pow, mul_left_comm,
    ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]

variable (A)

theorem sx_mem : E.sx A ∈ (2 • E.theta A).sects :=
  E.mem_pow_theta _ _ fun t => congrArg Raw.x (Proj.grid_spec t.grid t.x)

theorem sy_mem : E.sy A ∈ (3 • E.theta A).sects :=
  E.mem_pow_theta _ _ fun t => congrArg Raw.y (Proj.grid_spec t.grid t.x)

theorem sz_mem : E.sz A ∈ (E.theta A).sects := by
  intro S t
  have h : t.src (E.sz A) = t.tgt (E.sz A) * (Proj.gridFactor t.grid t.x : S) :=
    congrArg Raw.z (Proj.grid_spec t.grid t.x)
  rw [h, theta_act, mul_left_comm, Units.inv_mul, mul_one]

@[simp] theorem origin_apply {R : LR A} (o : pt A R) :
    E.origin A o = (0 : E.Proj R) := rfl

@[simp] theorem theta_origin : (E.theta A).pull (E.origin A) = 0 := by
  apply Line.ext
  intro S t
  have h : Proj.gridFactor (E := E) t.grid (fun _ => 0) = 1 :=
    Units.ext (grid_zero E A t.grid).2
  change (Proj.gridFactor (E := E) t.grid (fun _ => 0))⁻¹ = 1
  rw [h, inv_one]

variable {E A} {Y : Space A}

theorem theta_of_affine (f : Y ⟶ E.X A)
    (h : ∀ {R} (y : Y R), IsUnit (f y).z) :
    (E.theta A).pull f = 0 := by
  have e : f.comap (E.sz A) = 1 :=
    Fn.ext _ _ fun y => (f y).z_eq_one (h y)
  have hm := (E.theta A).comap_mem f (E.sz_mem A)
  rw [e] at hm
  apply Line.ext
  intro S t
  apply Units.ext
  simpa using (hm t).symm

theorem theta_pt {F : Type} [Field F] (x : pt F ⟶ E.X F) :
    (E.theta F).pull x = 0 := by
  let P : E.Proj F := value x
  by_cases h : P = 0
  · have e : x = E.origin F := value_injective h
    rw [e, theta_origin]
  have hu : IsUnit P.z := isUnit_iff_ne_zero.mpr (P.z_eq_zero.not.mpr h)
  apply theta_of_affine
  intro R o
  have hmap := hu.map (algebraMap F R)
  rw [P.map_z] at hmap
  rw [← ofValue_value x, ofValue_apply, mapOne_X]
  exact isUnit_of_mul_isUnit_left hmap

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/Mono.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

def Pole (n : ℕ) := {p : ℕ // p ≠ 1 ∧ p ≤ n}

namespace Pole

variable {n m : ℕ}

def val (p : Pole n) : ℕ := Subtype.val p

instance : CoeOut (Pole n) ℕ := ⟨val⟩

@[simp] theorem val_mk (p : ℕ) (h : p ≠ 1 ∧ p ≤ n) : val (n := n) ⟨p,h⟩ = p := rfl

theorem ext {p q : Pole n} (h : p.val = q.val) : p = q := Subtype.ext h

theorem ne_one (p : Pole n) : p.val ≠ 1 := p.2.1

theorem le (p : Pole n) : p.val ≤ n := p.2.2

instance : LinearOrder (Pole n) := LinearOrder.lift' val fun _ _ => ext

instance : Zero (Pole n) := ⟨⟨0,by omega⟩⟩

@[simp] theorem val_zero : (0 : Pole n).val = 0 := rfl

def top (h : n ≠ 1) : Pole n := ⟨n,h,le_rfl⟩

@[simp] theorem val_top (h : n ≠ 1) : (top h).val = n := rfl

def lift (p : Pole n) (h : n ≤ m) : Pole m := ⟨p,p.ne_one,p.le.trans h⟩

@[simp] theorem val_lift (p : Pole n) (h : n ≤ m) : (p.lift h).val = p := rfl

def equivFin (n : ℕ) : Pole n ≃ Fin (max n 1) where
  toFun p := ⟨p.val - 1, by have := p.le; omega⟩
  invFun i := ⟨if i.val = 0 then 0 else i.val + 1, by split <;> omega⟩
  left_inv p := by
    apply ext
    simp only [val_mk]
    have := p.ne_one
    split <;> omega
  right_inv i := by
    apply Fin.ext
    simp only [val_mk]
    split <;> omega

instance : Fintype (Pole n) := Fintype.ofEquiv _ (equivFin n).symm

@[simp] theorem card (n : ℕ) : Fintype.card (Pole n) = max n 1 :=
  (Fintype.card_congr (equivFin n)).trans (Fintype.card_fin _)

theorem card_of_pos (hn : 0 < n) : Fintype.card (Pole n) = n := by rw [card, max_eq_left hn]

end Pole

def yp (p : ℕ) : ℕ := p % 2

def xp (p : ℕ) : ℕ := p / 2 - p % 2

theorem xp_yp {p : ℕ} (hp : p ≠ 1) : 2 * xp p + 3 * yp p = p := by unfold xp yp; omega

theorem yp_le (p : ℕ) : yp p ≤ 1 := by unfold yp; omega

@[simp] theorem xp_zero : xp 0 = 0 := rfl

@[simp] theorem yp_zero : yp 0 = 0 := rfl

theorem xp_even (i : ℕ) : xp (2*i) = i := by unfold xp; omega

theorem yp_even (i : ℕ) : yp (2*i) = 0 := by unfold yp; omega

theorem xp_odd (i : ℕ) : xp (2*i+3) = i := by unfold xp; omega

theorem yp_odd (i : ℕ) : yp (2*i+3) = 1 := by unfold yp; omega

theorem pole_induction {motive : ℕ → Prop}
    (even : ∀ i, motive (2*i)) (odd : ∀ i, motive (2*i+3))
    (p : ℕ) (hp : p ≠ 1) : motive p := by
  have h := xp_yp hp
  have := yp_le p
  rcases (show yp p = 0 ∨ yp p = 1 by omega) with h0 | h1
  · rw [← h, h0, mul_zero, add_zero]; apply even
  · rw [← h, h1, mul_one]; apply odd

variable (E : Curve) (A : Type) [CommRing A] {n m : ℕ}

def mono (p : Pole n) : (E.X A).Fn :=
  E.sx A ^ xp p * E.sy A ^ yp p * E.sz A ^ (n-p.val)

theorem mono_mem (p : Pole n) :
    E.mono A p ∈ (n • E.theta A).sects := by
  have h := Line.mul_mem
    (Line.mul_mem (Line.pow_mem (E.sx_mem A) (xp p))
      (Line.pow_mem (E.sy_mem A) (yp p)))
    (Line.pow_mem (E.sz_mem A) (n-p.val))
  rw [← mul_nsmul, ← mul_nsmul, ← add_nsmul, ← add_nsmul,
    xp_yp p.ne_one,
    Nat.add_sub_of_le p.le] at h
  exact h

theorem mono_zero : E.mono A (0 : Pole n) = E.sz A ^ n := by
  simp [mono]

theorem mono_lift (p : Pole n) (h : n ≤ m) :
    E.mono A (p.lift h) = E.mono A p * E.sz A ^ (m-n) := by
  have he : m-p.val = (n-p.val)+(m-n) := by have := p.le; omega
  rw [mono, mono, Pole.val_lift, he, pow_add, ← mul_assoc]

variable {A}

theorem mono_apply (p : Pole n) {R : LR A} (P : E.X A R) :
    E.mono A p P = P.x ^ xp p * P.y ^ yp p * P.z ^ (n-p.val) := by
  simp [mono]

theorem mono_origin (p : Pole n) (R : LR A) :
    E.mono A p (R := R) 0 = if p.val = n then 1 else 0 := by
  rw [mono_apply]
  by_cases h : p.val = n
  · simp [h]
  · have he : n-p.val ≠ 0 := by have := p.le; omega
    simp [h, he]

theorem extend_mono {B : Type} [CommRing B] (φ : A →+* B) (p : Pole n) :
    (E.X A).extend φ (E.mono A p) = E.mono B p := by
  rfl

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/Affine.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open Polynomial (C)

open scoped Polynomial

open CategoryTheory AG AG.Space

variable (E : Curve) (A : Type) [CommRing A]

def cubicPoly : A[X] :=
  Polynomial.X ^ 3 + (E.a : A[X]) * Polynomial.X + (E.b : A[X])

abbrev Coord := Double (E.cubicPoly A)

def coordX : E.Coord A := Double.incl _ Polynomial.X

def coordY : E.Coord A := Double.gen _

theorem map_cubic {S : Type} [CommRing S] (f : A[X] →+* S) :
    f (E.cubicPoly A) = f Polynomial.X ^ 3 + E.a * f Polynomial.X + E.b := by
  simp only [cubicPoly, map_add, map_mul, map_pow, map_intCast]

theorem on_coord : E.On (E.coordX A) (E.coordY A) := by
  exact (Double.gen_sq _).trans (map_cubic ..)

namespace Coord

variable {E A}

variable {B : Type} [CommRing B]

def ringLift (f : A →+* B) (x y : B) (h : E.On x y) : E.Coord A →+* B :=
  Double.lift (m := E.cubicPoly A) (Polynomial.eval₂RingHom f x) y (by
    rw [map_cubic]
    simpa [On] using h)

@[simp] theorem ringLift_X (f : A →+* B) (x y : B) (h : E.On x y) :
    ringLift f x y h (E.coordX A) = x := by simp [ringLift, coordX]

@[simp] theorem ringLift_Y (f : A →+* B) (x y : B) (h : E.On x y) :
    ringLift f x y h (E.coordY A) = y :=
  Double.lift_gen ..

@[simp] theorem ringLift_algebraMap (f : A →+* B) (x y : B) (h : E.On x y) (a : A) :
    ringLift f x y h (algebraMap A _ a) = f a := by
  rw [← Double.incl_C]
  simp [ringLift]

theorem ringHom_ext {f g : E.Coord A →+* B}
    (hc : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hx : f (E.coordX A) = g (E.coordX A))
    (hy : f (E.coordY A) = g (E.coordY A)) :
    f = g :=
  Double.ringHom_ext_poly hc hx hy

def map (E : Curve) (f : A →+* B) : E.Coord A →+* E.Coord B :=
  ringLift ((algebraMap B _).comp f) _ _ (E.on_coord B)

@[simp] theorem map_X (f : A →+* B) : map E f (E.coordX A) = E.coordX B :=
  ringLift_X ..

@[simp] theorem map_Y (f : A →+* B) : map E f (E.coordY A) = E.coordY B :=
  ringLift_Y ..

@[simp] theorem map_algebraMap (f : A →+* B) (a : A) :
    map E f (algebraMap A _ a) = algebraMap B _ (f a) :=
  ringLift_algebraMap ..

variable [Algebra A B]

def lift (A : Type) [CommRing A] [Algebra A B] (x y : B) (h : E.On x y) :
    E.Coord A →ₐ[A] B :=
  ⟨ringLift (algebraMap A B) x y h, ringLift_algebraMap _ _ _ h⟩

@[simp] theorem lift_X (x y : B) (h : E.On x y) :
    lift A x y h (E.coordX A) = x :=
  ringLift_X _ x y h

@[simp] theorem lift_Y (x y : B) (h : E.On x y) :
    lift A x y h (E.coordY A) = y :=
  ringLift_Y _ x y h

theorem algHom_ext {f g : E.Coord A →ₐ[A] B}
    (hx : f (E.coordX A) = g (E.coordX A))
    (hy : f (E.coordY A) = g (E.coordY A)) :
    f = g :=
  Double.algHom_ext_poly hx hy

theorem on_map (f : E.Coord A →ₐ[A] B) :
    E.On (f (E.coordX A)) (f (E.coordY A)) :=
  Proj.on_map f.toRingHom _ _ (E.on_coord A)

end Coord

def chart : Spec A (E.Coord A) ⟶ E.X A where
  app f := Proj.affine _ _ (Coord.on_map f)
  natural g f := by
    symm
    refine (Proj.grid_eq' g _ ?_).1
    exact Raw.ext rfl rfl (map_one g)

def finiteSub : (E.X A).Subspace := (E.theta A).D (E.sz_mem A)

variable {E A} {R : LR A}

@[simp] theorem chart_x (f : Spec A (E.Coord A) R) :
    (E.chart A f).x = f (E.coordX A) := rfl

@[simp] theorem chart_y (f : Spec A (E.Coord A) R) :
    (E.chart A f).y = f (E.coordY A) := rfl

@[simp] theorem chart_z (f : Spec A (E.Coord A) R) :
    (E.chart A f).z = 1 := rfl

@[simp] theorem finiteSub_apply (P : E.X A R) : E.finiteSub A P ↔ IsUnit P.z := Iff.rfl

theorem chart_injective :
    Function.Injective (fun f : Spec A (E.Coord A) R => E.chart A f) :=
  fun _ _ h => Coord.algHom_ext
    (congrArg (fun P => P.x) h) (congrArg (fun P => P.y) h)

theorem chart_lift (x y : R) (h : E.On x y) :
    E.chart A (Coord.lift A x y h) = Proj.affine x y h := by
  apply Proj.ext <;> simp

theorem chart_surj (P : E.X A R) (h : IsUnit P.z) :
    ∃ f, E.chart A (R := R) f = P :=
  ⟨Coord.lift A P.x P.y (P.on h), (chart_lift ..).trans (P.affine_xy h)⟩

variable (E A)

def chartIso : Spec A (E.Coord A) ≅ (E.finiteSub A).space :=
  ((E.finiteSub A).lift (E.chart A) (fun _ => isUnit_one)).isoOfBijective (fun _ =>
    ⟨fun _ _ h => chart_injective (congrArg Subtype.val h), fun P => by
      obtain ⟨f, hf⟩ := chart_surj P.val P.property
      exact ⟨f, Subtype.ext hf⟩⟩)

theorem finiteSub_isAffine : (E.finiteSub A).space.IsAffine :=
  ⟨_, _, _, ⟨(E.chartIso A).symm⟩⟩

@[simp] theorem pull_theta_chart : (E.theta A).pull (E.chart A) = 0 :=
  theta_of_affine _ (fun _ => isUnit_one)

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end
