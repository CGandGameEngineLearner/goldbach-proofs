import Conjectures.Bsd.ClosureShaAvBgKitsV1.S01Base

/-!
Infinitesimal points, evaluation, pairing, pushforward, product, and group laws
for Conjectures.Bsd.ShaAvSmoothV1, wired directly onto ClosureShaAvCoarseV1.SAV.{PV, AV}.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Inf/{Aug,Basic,Arc,Fraction,Eval,Pair,Push,Product,Group}.lean
-/

open MvPolynomial hiding X
noncomputable section
namespace Conjectures.Bsd.ShaAvSmoothV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

private lemma pvh_eventually_ne_zero {X : PV} {x : X.pts} {d : ℕ} {g : X.pts → ℂ}
    (hg : g ∈ X.forms d) (hx : g x ≠ 0) : ∀ᶠ y in PVX.pnhds X x, g y ≠ 0 :=
  PVX.eventually_ne_zero X hg hx

private lemma pvh_regAt_div_forms {X : PV} {x : X.pts} {d : ℕ} {a b : X.pts → ℂ}
    (ha : a ∈ X.forms d) (hb : b ∈ X.forms d) (hx : b x ≠ 0) : X.RegAt x (a / b) :=
  PVX.regAt_div X ha hb hx

private lemma pvh_regAt_aff {X : PV} {x : X.pts} {i : X.ι} (hx : X.coord x i ≠ 0) (j : X.ι) :
    X.RegAt x (fun y => PVX.aff X y i j) :=
  PVX.regAt_div X (PVX.var_mem X j) (PVX.var_mem X i) hx

private lemma pvh_regAt_sum {X : PV} {x : X.pts} {α : Type*} (s : Finset α)
    {f : α → X.pts → ℂ} (h : ∀ a ∈ s, X.RegAt x (f a)) :
    X.RegAt x (fun y => ∑ a ∈ s, f a y) := by
  classical
  induction s using Finset.induction with
  | empty => exact PVX.regAt_congr X (PVX.regAt_zero X (x := x)) (Filter.Eventually.of_forall fun _ => by simp)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    exact PVX.regAt_congr X (PVX.regAt_add X h1 h2) (Filter.Eventually.of_forall fun y => (Finset.sum_insert ha).symm)

private lemma pvh_reg_fst (X Y : PV) : (X.prod Y).Reg X Prod.fst := by
  intro z
  refine ⟨1, Y.var (Y.lead z.2) ∘ Prod.snd, ?_, fun i => ?_⟩
  · change Y.coord z.2 (Y.lead z.2) ≠ 0; rw [PVH.coord_lead]; exact one_ne_zero
  · rw [mul_comm]; exact PVX.var_mem (X.prod Y) (toLex (i, Y.lead z.2))

private lemma pvh_reg_snd (X Y : PV) : (X.prod Y).Reg Y Prod.snd := by
  intro z
  refine ⟨1, X.var (X.lead z.1) ∘ Prod.fst, ?_, fun i => ?_⟩
  · change X.coord z.1 (X.lead z.1) ≠ 0; rw [PVH.coord_lead]; exact one_ne_zero
  · exact PVX.var_mem (X.prod Y) (toLex (X.lead z.1, i))

private lemma pvh_reg_pair {X Y Z : PV} {φ : Z.pts → X.pts} {ψ : Z.pts → Y.pts}
    (h : Z.Reg X φ) (k : Z.Reg Y ψ) : Z.Reg (X.prod Y) (fun z => (φ z, ψ z)) := by
  intro z
  obtain ⟨d, g, hx, hg⟩ := h z
  obtain ⟨e, t, kx, ht⟩ := k z
  refine ⟨d + e, g * t, mul_ne_zero hx kx, fun ij => ?_⟩
  change g * t * ((X.var (ofLex ij).1 ∘ φ) * (Y.var (ofLex ij).2 ∘ ψ)) ∈ _
  rw [mul_mul_mul_comm]
  exact PVX.mul_mem Z (hg _) (ht _)


/-! ### OAI.NumberTheory.ShaAV.Inf.Aug -/

/-!
# Augmented local algebras
-/

section



/-- A local ℂ-algebra with residue field ℂ. -/
class Aug (R : Type*) [CommRing R] [Algebra ℂ R] where
  /-- The residue homomorphism. -/
  res : R →ₐ[ℂ] ℂ
  /-- Residue detects units. -/
  unit : ∀ {x}, res x ≠ 0 → IsUnit x

namespace Aug

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

instance : Aug ℂ where
  res := .id ℂ ℂ
  unit := isUnit_iff_ne_zero.mpr

lemma res_complex (x : ℂ) : res x = x := rfl

lemma isUnit_iff (x : R) : IsUnit x ↔ res x ≠ 0 :=
  ⟨fun h => (h.map res).ne_zero, fun h => unit h⟩

lemma apply_eq_res (f : R →ₐ[ℂ] ℂ) (x : R) : f x = res x := by
  by_contra h
  have h' : IsUnit (algebraMap ℂ R (f x) - x) :=
    unit (by simpa [sub_eq_zero] using h)
  exact (h'.map f).ne_zero (by simp)

lemma res_map (f : R →ₐ[ℂ] S) (x : R) : res (f x) = res x :=
  apply_eq_res (res.comp f) x

lemma isUnit_map_iff (f : R →ₐ[ℂ] S) (x : R) : IsUnit (f x) ↔ IsUnit x := by
  rw [isUnit_iff, isUnit_iff, res_map]

omit [Algebra ℂ R] [Aug R] [Algebra ℂ S] [Aug S] in
lemma map_inverse_of (f : R →+* S) (x : R) (h : IsUnit (f x) → IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (u.map f.toMonoidHom)).symm
  · rw [Ring.inverse_non_unit _ hx, map_zero, Ring.inverse_non_unit _ (mt h hx)]

lemma map_inverse (f : R →ₐ[ℂ] S) (x : R) :
    f (Ring.inverse x) = Ring.inverse (f x) :=
  map_inverse_of f.toRingHom x (isUnit_map_iff f x).mp

lemma res_inverse (x : R) : res (Ring.inverse x) = (res x)⁻¹ := by
  rw [map_inverse, Ring.inverse_eq_inv]

end Aug

end

/-! ### OAI.NumberTheory.ShaAV.Inf.Basic -/

/-!
# Infinitesimal points in homogeneous coordinates

For a projective variety `X : PV` we will evaluate regular functions and sections
on infinitesimal points. Rings of multivariate formal power series are our
main example of a supporting ring; coefficients of evaluations encode jets.

We normalize an infinitesimal point using the *residual* leading coordinate of
the point, matching our normalization on complex points. Earlier coordinates
need not vanish in the supporting ring: they merely have residue zero.

-/

section




/-- Points valued in a local algebra: lifts of complex points satisfying the same
homogeneous relations. -/
structure Inf (X : PV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] where
  base : X.pts
  coord : X.ι → R
  reduce (i : X.ι) : Aug.res (coord i) = X.coord base i
  norm : coord (X.lead base) = 1
  vanish : ∀ {d : ℕ} {p : MvPolynomial X.ι ℂ}, p.IsHomogeneous d →
    (∀ x, p.eval (X.coord x) = 0) → MvPolynomial.aeval coord p = 0


variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

namespace Inf

theorem ext {p q : Inf X R} (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base :=
    X.coord_injective (funext fun i => by rw [← reduce, ← reduce, h])
  have hc := funext h
  cases p; cases q
  cases hb; cases hc; rfl

variable (p : Inf X R)

/-- Affine coordinates on `X.coord _ i ≠ 0`. -/
def aff (i j : X.ι) : R := p.coord j * Ring.inverse (p.coord i)

lemma unit_coord {i : X.ι} (hi : X.coord p.base i ≠ 0) : IsUnit (p.coord i) :=
  Aug.unit (by rwa [reduce])

lemma aff_lead (j : X.ι) : p.aff (X.lead p.base) j = p.coord j := by
  simp [aff, Inf.norm]

/-- Apply a ℂ-algebra homomorphism (automatically local). -/
def map (f : R →ₐ[ℂ] S) : Inf X S where
  base := p.base
  coord := fun i => f (p.coord i)
  reduce i := by simp [Aug.res_map, Inf.reduce]
  norm := by simp [Inf.norm]
  vanish h h' := by rw [← MvPolynomial.comp_aeval_apply, p.vanish h h', map_zero]

lemma map_base (f : R →ₐ[ℂ] S) : (p.map f).base = p.base := rfl
lemma map_coord (f : R →ₐ[ℂ] S) (i : X.ι) : (p.map f).coord i = f (p.coord i) := rfl

lemma map_aff (f : R →ₐ[ℂ] S) (i j : X.ι) : (p.map f).aff i j = f (p.aff i j) := by
  simp [aff, map_coord, Aug.map_inverse, map_mul]

lemma map_id : p.map (.id ℂ R) = p := Inf.ext fun _ => rfl

lemma map_map {T : Type*} [CommRing T] [Algebra ℂ T] [Aug T]
    (f : R →ₐ[ℂ] S) (g : S →ₐ[ℂ] T) : (p.map f).map g = p.map (g.comp f) :=
  Inf.ext fun _ => rfl

/-- A polynomial-fraction representation, valid on `q ≠ 0`, with identity on all points. -/
def IsFraction (X : PV) (x : X.pts) (f : X.pts → ℂ) (pq : MvPolynomial X.ι ℂ × MvPolynomial X.ι ℂ) :
    Prop :=
  (∃ d, pq.1.IsHomogeneous d ∧ pq.2.IsHomogeneous d) ∧
    X.ev pq.2 x ≠ 0 ∧ X.ev pq.2 * f = X.ev pq.1

open Classical in
/-- Evaluate a regular function, using homogeneous fractions at the base point.
On a function which is not regular there, this is just evaluation at the base. -/
def eval (f : X.pts → ℂ) : R :=
  if h : ∃ pq, IsFraction X p.base f pq then
    MvPolynomial.aeval p.coord h.choose.1 * Ring.inverse (MvPolynomial.aeval p.coord h.choose.2)
  else algebraMap ℂ R (f p.base)

/-- Evaluate a homogeneous form at the normalized coordinates. Via `eval` so this
also works for a section given locally. -/
def form (d : ℕ) (f : X.pts → ℂ) : R :=
  p.eval (fun x => f x / X.coord x (X.lead p.base) ^ d)



def liftComplex (X : PV) (x : X.pts) : Inf X ℂ where
  base := x
  coord := X.coord x
  reduce _ := rfl
  norm := (X.normalized x).choose_spec.1
  vanish _ h := by simpa using h x

/-- Lift a point as a constant. -/
def lift (X : PV) (x : X.pts) : Inf X R :=
  (liftComplex X x).map (Algebra.ofId ℂ R)

lemma lift_base (x : X.pts) : (lift X x : Inf X R).base = x := rfl

lemma lift_coord (x : X.pts) (i : X.ι) :
    (lift X x : Inf X R).coord i = algebraMap ℂ R (X.coord x i) := rfl

lemma lift_map (x : X.pts) (f : R →ₐ[ℂ] S) : (lift X x).map f = lift X x :=
  Inf.ext fun i => f.commutes (X.coord x i)

end Inf



end

/-! ### OAI.NumberTheory.ShaAV.Arc -/

/-!
# Formal points over power series rings
-/

section



instance {σ : Type*} : Aug (MvPowerSeries σ ℂ) where
  res :=
    { MvPowerSeries.constantCoeff with
      commutes' := by simp [MvPowerSeries.algebraMap_apply] }
  unit := fun h =>
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

lemma Aug.res_series {σ : Type*} (f : MvPowerSeries σ ℂ) :
    Aug.res f = f.constantCoeff := rfl

/-- By an arc with parameters `σ` we mean a formal point over `ℂ⟦σ⟧`. -/
abbrev Arc (X : PV) (σ : Type*) := Inf X (MvPowerSeries σ ℂ)

lemma Inf.constantCoeff_coord {X : PV} {σ : Type*} (p : Arc X σ) (i : X.ι) :
    (p.coord i).constantCoeff = X.coord p.base i := p.reduce i


end

/-! ### OAI.NumberTheory.ShaAV.Inf.Fraction -/

/-!
# Homogeneous fractions on infinitesimal points

Evaluation rules with polynomial input only. The key point is that identities between
homogeneous polynomials on closed points transfer to the infinitesimal point, even if
its ring of values is not reduced. In particular any homogeneous representation of a
regular function gives a true identity after evaluation; one doesn't need to verify
regularity of a chosen rational expression along the infinitesimal.

-/

section

namespace Inf


variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : Inf X R)
variable {d : ℕ} {P Q : MvPolynomial X.ι ℂ} {f g : X → ℂ}

/-- Homogeneous identities transfer. -/
lemma aeval_coord_eq (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (h : X.ev P = X.ev Q) : aeval p.coord P = aeval p.coord Q := by
  rw [← sub_eq_zero, ← map_sub]
  exact p.vanish (hp.sub hq) (fun x => by
    rw [map_sub, sub_eq_zero]
    have h' : aeval (X.coord x) P = aeval (X.coord x) Q := congrFun h x
    simpa using h')

lemma res_aeval_coord (Q : MvPolynomial X.ι ℂ) :
    Aug.res (aeval p.coord Q) = X.ev Q p.base := by
  rw [comp_aeval_apply]
  simp only [reduce]
  rfl

lemma unit_aeval_coord (h : X.ev Q p.base ≠ 0) : IsUnit (aeval p.coord Q) :=
  Aug.unit (by rwa [res_aeval_coord])

private lemma PVX.mem_forms_aux : f ∈ X.forms d ↔
    ∃ P : MvPolynomial X.ι ℂ, P.IsHomogeneous d ∧ X.ev P = f := Iff.rfl

lemma regAt_iff_exists_fraction {x : X} :
    X.RegAt x f ↔ ∃ pq, IsFraction X x f pq := by
  simp only [PV.RegAt, PVX.mem_forms_aux]
  constructor
  · rintro ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he⟩
    exact ⟨(P, Q), ⟨d, hp, hq⟩, hx, he.symm⟩
  · rintro ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hx, he⟩
    exact ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he.symm⟩

lemma exists_fraction {x : X} (hf : X.RegAt x f) :
    ∃ (d : ℕ) (P Q : MvPolynomial X.ι ℂ),
      P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ X.ev Q x ≠ 0 ∧ X.ev Q * f = X.ev P := by
  obtain ⟨⟨P,Q⟩, ⟨d, hp, hq⟩, hx, h⟩ := regAt_iff_exists_fraction.mp hf
  exact ⟨d, P, Q, hp, hq, hx, h⟩

/-- Cross-multiplied identities with any denominator, even vanishing. -/
lemma mul_eval_eq (hf : X.RegAt p.base f)
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (h : X.ev Q * f = X.ev P) :
    aeval p.coord Q * p.eval f = aeval p.coord P := by
  rw [eval, dif_pos (regAt_iff_exists_fraction.mp hf)]
  generalize he : (regAt_iff_exists_fraction.mp hf).choose = r
  rcases r with ⟨A,B⟩
  have h' := (regAt_iff_exists_fraction.mp hf).choose_spec
  rw [he] at h'
  change (∃ e, A.IsHomogeneous e ∧ B.IsHomogeneous e) ∧
    X.ev B p.base ≠ 0 ∧ X.ev B * f = X.ev A at h'
  rcases h' with ⟨⟨e, ha, hb⟩, hx, h'⟩
  have hab := p.aeval_coord_eq (hq.mul ha) (hp.mul hb) (by
    rw [map_mul, map_mul, ← h, ← h']
    ac_rfl)
  rw [map_mul, map_mul] at hab
  change _ * (aeval p.coord A * Ring.inverse (aeval p.coord B)) = _
  rw [← mul_assoc, hab, Ring.mul_inverse_cancel_right _ _ (p.unit_aeval_coord hx)]

lemma mul_eval_eq' (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    aeval p.coord Q * p.eval f = aeval p.coord P :=
  p.mul_eval_eq (regAt_iff_exists_fraction.mpr ⟨(P,Q), ⟨d,hp,hq⟩, hx, h⟩) hp hq h

lemma eval_eq (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    p.eval f = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  rw [← p.mul_eval_eq' hp hq hx h, mul_comm _ (p.eval f),
    Ring.mul_inverse_cancel_right _ _ (p.unit_aeval_coord hx)]

lemma eval_of_not_regAt (hf : ¬X.RegAt p.base f) :
    p.eval f = algebraMap ℂ R (f p.base) := by
  rw [eval, dif_neg (mt regAt_iff_exists_fraction.mpr hf)]

lemma res_eval (f : X.pts → ℂ) : Aug.res (p.eval f) = f p.base := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨d,P,Q,hp,hq,hx,h⟩ := exists_fraction hf
    apply mul_left_cancel₀ hx
    calc
      _ = Aug.res (aeval p.coord Q * p.eval f) := by rw [map_mul, res_aeval_coord]
      _ = _ := by rw [p.mul_eval_eq hf hp hq h, res_aeval_coord, ← h]; rfl
  · simp [eval_of_not_regAt _ hf]

lemma unit_eval : IsUnit (p.eval f) ↔ f p.base ≠ 0 := by
  rw [Aug.isUnit_iff, res_eval]

lemma map_eval (h : R →ₐ[ℂ] S) (f : X.pts → ℂ) :
    (p.map h).eval f = h (p.eval f) := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction hf
    rw [(p.map h).eval_eq hp hq hx he, p.eval_eq hp hq hx he, map_mul,
      Aug.map_inverse, comp_aeval_apply, comp_aeval_apply]
    rfl
  · rw [(p.map h).eval_of_not_regAt hf, p.eval_of_not_regAt hf, map_base, h.commutes]

lemma lift_eval (x : X.pts) (f : X.pts → ℂ) :
    (Inf.lift X x : Inf X R).eval f = algebraMap ℂ R (f x) := by
  rw [lift, map_eval]
  have he : (liftComplex X x).eval f = f x := (liftComplex X x).res_eval f
  rw [he]
  rfl

private lemma lead_aux (x : X.pts) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

lemma res_form (d : ℕ) (f : X.pts → ℂ) : Aug.res (p.form d f) = f p.base := by
  simp [form, res_eval, PVH.coord_lead]

lemma unit_form : IsUnit (p.form d f) ↔ f p.base ≠ 0 := by
  rw [Aug.isUnit_iff, res_form]

lemma map_form (h : R →ₐ[ℂ] S) (d : ℕ) (f : X.pts → ℂ) :
    (p.map h).form d f = h (p.form d f) := by
  simp [form, map_eval, map_base]

lemma lift_form (x : X.pts) (d : ℕ) (f : X.pts → ℂ) :
    (Inf.lift X x : Inf X R).form d f = algebraMap ℂ R (f x) := by
  simp [form, lift_eval, lift_base, PVH.coord_lead]

lemma eval_const (c : ℂ) :
    p.eval (fun _ => c) = algebraMap ℂ R c := by
  have he := p.eval_eq (f := fun _ => c) (isHomogeneous_C _ c)
    (isHomogeneous_one _ _) (by simp) (by
      rw [map_one, one_mul]
      funext x
      change c = aeval (X.coord x) _
      simp)
  simpa using he

lemma eval_zero : p.eval 0 = 0 := (p.eval_const 0).trans (map_zero _)
lemma eval_one : p.eval 1 = 1 := (p.eval_const 1).trans (map_one _)

lemma eval_add (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f + g) = p.eval f + p.eval g := by
  obtain ⟨d,P,Q,hp,hq,hq',h⟩ := exists_fraction hf
  obtain ⟨e,A,B,ha,hb,hb',h'⟩ := exists_fraction hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (p.unit_aeval_coord hu).mul_left_cancel
  rw [p.mul_eval_eq' ((hp.mul hb).add (hq.mul ha)) (hq.mul hb) hu (by
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_add, map_mul, map_mul, map_mul, ← p.mul_eval_eq hf hp hq h,
    ← p.mul_eval_eq hg ha hb h']
  ring

lemma eval_mul (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f * g) = p.eval f * p.eval g := by
  obtain ⟨d,P,Q,hp,hq,hq',h⟩ := exists_fraction hf
  obtain ⟨e,A,B,ha,hb,hb',h'⟩ := exists_fraction hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (p.unit_aeval_coord hu).mul_left_cancel
  rw [p.mul_eval_eq' (hp.mul ha) (hq.mul hb) hu (by
    rw [map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_mul, map_mul, ← p.mul_eval_eq hf hp hq h,
    ← p.mul_eval_eq hg ha hb h']
  ring

lemma eval_mul_apply (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (fun x => f x * g x) = p.eval f * p.eval g := p.eval_mul hf hg

lemma eval_add_apply (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (fun x => f x + g x) = p.eval f + p.eval g := p.eval_add hf hg

lemma eval_polynomial_ratio (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) :
    p.eval (X.ev P / X.ev Q) = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  apply ((p.unit_aeval_coord hx).mul (p.unit_aeval_coord hx)).mul_left_cancel
  rw [← map_mul]

  have hu : X.ev (Q * Q) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hx hx
  rw [p.mul_eval_eq' (hq.mul hp) (hq.mul hq) hu (by
    rw [map_mul,map_mul]
    funext x
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases h : X.ev Q x = 0
    · simp [h]
    · rw [mul_assoc, mul_div_cancel₀ _ h])]
  rw [map_mul, map_mul, mul_assoc, mul_comm _ (Ring.inverse _),
    Ring.mul_inverse_cancel_left _ _ (p.unit_aeval_coord hx)]

lemma form_ev (hp : P.IsHomogeneous d) : p.form d (X.ev P) = aeval p.coord P := by
  let Q : MvPolynomial X.ι ℂ := MvPolynomial.X (X.lead p.base) ^ d
  have hq : Q.IsHomogeneous d := by
    simpa using (isHomogeneous_X (R := ℂ) (X.lead p.base)).pow d
  have he (x : X.pts) : X.ev Q x = X.coord x (X.lead p.base) ^ d := by
    change aeval (X.coord x) Q = _
    simp [Q]
  have hu : X.ev Q p.base ≠ 0 := by simp [he, lead_aux]
  have hn : aeval p.coord Q = 1 := by simp [Q, Inf.norm]
  rw [form, show (fun x => X.ev P x / X.coord x (X.lead p.base) ^ d) = X.ev P / X.ev Q from
    funext fun x => by rw [Pi.div_apply, he], p.eval_polynomial_ratio hp hq hu, hn]
  simp

lemma eval_ratio (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g p.base ≠ 0) :
    p.eval (f / g) = p.form d f * Ring.inverse (p.form d g) := by
  obtain ⟨P,hp,rfl⟩ := PVX.mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := PVX.mem_forms_aux.mp hg
  rw [p.eval_polynomial_ratio hp hq hx, p.form_ev hp, p.form_ev hq]

lemma form_zero (d : ℕ) : p.form d 0 = 0 := by
  rw [← map_zero X.ev, p.form_ev (isHomogeneous_zero ..), map_zero]

lemma form_deg_zero (f : X.pts → ℂ) : p.form 0 f = p.eval f := by
  simp [form]

lemma form_add (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) :
    p.form d (f + g) = p.form d f + p.form d g := by
  obtain ⟨P,hp,rfl⟩ := PVX.mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := PVX.mem_forms_aux.mp hg
  rw [← map_add, p.form_ev (hp.add hq), p.form_ev hp, p.form_ev hq, map_add]

lemma form_smul (c : ℂ) (hf : f ∈ X.forms d) :
    p.form d (c • f) = c • p.form d f := by
  obtain ⟨P,hp,rfl⟩ := PVX.mem_forms_aux.mp hf
  rw [← map_smul, p.form_ev _, p.form_ev hp, map_smul]
  exact (homogeneousSubmodule X.ι ℂ d).smul_mem c hp

/-- Evaluation on the form space as a linear map. -/
def formLinear (d : ℕ) : X.forms d →ₗ[ℂ] R where
  toFun f := p.form d f
  map_add' f g := p.form_add f.property g.property
  map_smul' c f := p.form_smul c f.property

lemma formLinear_apply (f : X.forms d) : p.formLinear d f = p.form d f := rfl

lemma form_sub (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) :
    p.form d (f - g) = p.form d f - p.form d g := by
  show p.formLinear d ⟨f - g, sub_mem hf hg⟩ = p.formLinear d ⟨f, hf⟩ - p.formLinear d ⟨g, hg⟩
  exact (p.formLinear d).map_sub ⟨f, hf⟩ ⟨g, hg⟩

lemma form_neg (hf : f ∈ X.forms d) :
    p.form d (-f) = -p.form d f := by
  show p.formLinear d ⟨-f, neg_mem hf⟩ = -p.formLinear d ⟨f, hf⟩
  exact (p.formLinear d).map_neg ⟨f, hf⟩

lemma form_sum {ι : Type*} (s : Finset ι) {f : ι → X.pts → ℂ}
    (hf : ∀ i ∈ s, f i ∈ X.forms d) :
    p.form d (∑ i ∈ s, f i) = ∑ i ∈ s, p.form d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form_zero]
  | @insert i s hi ih =>
    have hf₁ := hf i (Finset.mem_insert_self ..)
    have hf₂ : ∀ j ∈ s, f j ∈ X.forms d :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      p.form_add hf₁ (Submodule.sum_mem _ hf₂), ih hf₂]

lemma form_mul {e : ℕ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    p.form (d+e) (f * g) = p.form d f * p.form e g := by
  obtain ⟨P,hp,rfl⟩ := PVX.mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := PVX.mem_forms_aux.mp hg
  rw [← map_mul, p.form_ev (hp.mul hq), p.form_ev hp, p.form_ev hq, map_mul]

lemma form_pow (hf : f ∈ X.forms d) (n : ℕ) :
    p.form (n*d) (f^n) = p.form d f ^ n := by
  obtain ⟨P,hp,rfl⟩ := PVX.mem_forms_aux.mp hf
  rw [← map_pow, p.form_ev _, p.form_ev hp, map_pow]
  simpa [Nat.mul_comm] using hp.pow n

lemma form_var (i : X.ι) : p.form 1 (X.var i) = p.coord i := by
  have h : X.var i = X.ev (MvPolynomial.X i) :=
    funext fun x => (aeval_X (X.coord x) i).symm
  rw [h, p.form_ev (isHomogeneous_X ℂ i), aeval_X]

end Inf
end

/-! ### OAI.NumberTheory.ShaAV.Inf.Eval -/

/-!
# Evaluation on infinitesimal points: local API

Evaluation depends only on the germ and is compatible with regular arithmetic operations.
One can compute evaluation in any affine chart meeting the infinitesimal point, reducing to
plain polynomial evaluation in affine coordinates. Conversely one can construct the point
by giving its affine coordinates in that chart.

-/

section




open Filter

namespace Inf

lemma aeval_homogeneous_smul {ι R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d) (c : S) (u : ι → S) :
    aeval (c • u) P = c ^ d * aeval u P := by
  have e := (h.map (algebraMap R S)).eval_smul c u
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at e
  exact e

variable {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : Inf X R) {f g : X → ℂ}

lemma eval_neg (hf : X.RegAt p.base f) : p.eval (-f) = -p.eval f :=
  eq_neg_of_add_eq_zero_left (by rw [← p.eval_add (PVX.regAt_neg _ hf) hf, neg_add_cancel, eval_zero])

lemma eval_sub (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f - g) = p.eval f - p.eval g := by
  rw [sub_eq_add_neg, p.eval_add hf (PVX.regAt_neg _ hg), p.eval_neg hg, sub_eq_add_neg]

lemma eval_eq_zero (he : ∀ᶠ x in PVX.pnhds X p.base, f x = 0) : p.eval f = 0 := by
  obtain ⟨d,g,hg,hx,hy⟩ := (PVX.mem_pnhds X).mp he
  obtain ⟨Q,hq,rfl⟩ := (PVX.mem_forms X).mp hg
  rw [p.eval_eq (isHomogeneous_zero ..) hq hx, map_zero, zero_mul]
  rw [map_zero]
  funext x
  by_cases h : X.ev Q x = 0
  · simp [h]
  · have hy' : f x = 0 := hy h
    simp [hy']

lemma eval_congr (he : f =ᶠ[PVX.pnhds X p.base] g) : p.eval f = p.eval g := by
  by_cases hf : X.RegAt p.base f
  · rw [← sub_eq_zero, ← p.eval_sub hf ((PVX.regAt_congr _ hf) he)]
    exact p.eval_eq_zero (he.mono fun x hx => sub_eq_zero.mpr hx)
  · have hg : ¬X.RegAt p.base g := fun hg => hf ((PVX.regAt_congr _ hg) he.symm)
    letI := X.top
    rw [p.eval_of_not_regAt hf, p.eval_of_not_regAt hg, he.eq_of_nhds]

lemma eval_inv (hf : X.RegAt p.base f) (hx : f p.base ≠ 0) :
    p.eval (f⁻¹) = Ring.inverse (p.eval f) := by
  apply (p.unit_eval.mpr hx).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (p.unit_eval.mpr hx),
    ← p.eval_mul hf ((PVX.regAt_inv _ hf) hx), ← p.eval_one]
  exact p.eval_congr (((PVX.regAt_eventually_ne _ hf) hx).mono fun x h => mul_inv_cancel₀ h)

lemma eval_div (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) (hx : g p.base ≠ 0) :
    p.eval (f / g) = p.eval f * Ring.inverse (p.eval g) := by
  rw [div_eq_mul_inv, p.eval_mul hf ((PVX.regAt_inv _ hg) hx), p.eval_inv hg hx]

lemma eval_pow (hf : X.RegAt p.base f) (n : ℕ) :
    p.eval (f ^ n) = p.eval f ^ n := by
  induction n with
  | zero => simp [eval_one]
  | succ n ih => rw [pow_succ, p.eval_mul ((PVX.regAt_pow _ hf) n) hf, ih, pow_succ]

lemma eval_smul (c : ℂ) (hf : X.RegAt p.base f) :
    p.eval (c • f) = c • p.eval f := by
  change p.eval ((fun _ => c) * f) = _
  rw [p.eval_mul (PVX.regAt_const X c) hf, eval_const, Algebra.smul_def]

lemma eval_sum {ι : Type*} (s : Finset ι) {f : ι → X.pts → ℂ}
    (hf : ∀ i ∈ s, X.RegAt p.base (f i)) :
    p.eval (∑ i ∈ s, f i) = ∑ i ∈ s, p.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, X.RegAt p.base (f j) :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      p.eval_add (hf i (Finset.mem_insert_self ..)) (PVX.regAt_congr X (pvh_regAt_sum s h) (Filter.Eventually.of_forall fun y => by simp [Finset.sum_apply])), ih h]

lemma regAt_eval_poly {ι : Type*} {x : X} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt x (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    X.RegAt x (fun x => P.eval (f x)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact PVX.regAt_const X _
  | add P Q hp hq => simp only [map_add]; exact PVX.regAt_add X hp hq
  | mul_X P i hp => simp only [map_mul, eval_X]; exact PVX.regAt_mul X hp (hf _)

lemma eval_poly {ι : Type*} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt p.base (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    p.eval (fun x => P.eval (f x)) =
      aeval (fun i => p.eval (fun x => f x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [eval_const]
  | add P Q hp hq =>
    simp only [map_add]
    rw [p.eval_add_apply (regAt_eval_poly hf _) (regAt_eval_poly hf _), hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, eval_X, aeval_X]
    rw [p.eval_mul_apply (regAt_eval_poly hf _) (hf _), hp]

lemma res_aff (i j : X.ι) : Aug.res (p.aff i j) = PVX.aff X p.base i j := by
  simp [aff, PVX.aff, div_eq_mul_inv, Aug.res_inverse, map_mul, Inf.reduce]

lemma aff_mul_coord {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.aff i j * p.coord i = p.coord j :=
  Ring.inverse_mul_cancel_right _ _ (p.unit_coord hi)

lemma aff_self {i : X.ι} (hi : X.coord p.base i ≠ 0) : p.aff i i = 1 :=
  Ring.mul_inverse_cancel _ (p.unit_coord hi)

lemma eval_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.eval (fun x => PVX.aff X x i j) = p.aff i j := by
  change p.eval (X.var j / X.var i) = _
  rw [p.eval_ratio (PVX.var_mem X _) (PVX.var_mem X _) hi, p.form_var, p.form_var]
  rfl

lemma eval_poly_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (P : MvPolynomial X.ι ℂ) :
    p.eval (fun x => P.eval (PVX.aff X x i)) = aeval (p.aff i) P := by
  rw [p.eval_poly (f := fun x => PVX.aff X x i) (fun j => pvh_regAt_aff hi j)]
  rw [show (fun j => p.eval (fun x => PVX.aff X x i j)) = p.aff i from
    funext (p.eval_aff hi)]

lemma aeval_aff {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (i : X.ι) :
    aeval (p.aff i) P = Ring.inverse (p.coord i)^d * aeval p.coord P := by
  rw [show p.aff i = Ring.inverse (p.coord i) • p.coord from
    funext fun _ => mul_comm _ _, aeval_homogeneous_smul hp]

lemma form_ratio {d : ℕ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g p.base ≠ 0) :
    p.eval (f / g) * p.form d g = p.form d f := by
  rw [p.eval_ratio hf hg hx, Ring.inverse_mul_cancel_right _ _ (p.unit_form.mpr hx)]

lemma form_congr (d : ℕ) (he : f =ᶠ[PVX.pnhds X p.base] g) :
    p.form d f = p.form d g :=
  p.eval_congr (he.mono fun _ hx => congrArg (· / _) hx)

lemma form_local {i : X.ι} (hi : X.coord p.base i ≠ 0) {d : ℕ}
    (hf : X.RegAt p.base (fun x => f x / X.coord x i ^ d)) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f := by
  let l := X.lead p.base
  have hl : X.coord p.base l ≠ 0 := by simp [l]
  have he : p.eval (fun x => PVX.aff X x l i) = p.coord i :=
    (p.eval_aff hl i).trans (p.aff_lead i)
  rw [← he, ← p.eval_pow (pvh_regAt_aff hl i),
    ← p.eval_mul hf (PVX.regAt_pow X (pvh_regAt_aff hl i) d)]
  apply p.eval_congr
  refine (pvh_eventually_ne_zero (PVX.var_mem X i) hi).mono fun x hx => ?_
  change f x / X.coord x i ^ d * PVX.aff X x l i ^ d = _
  rw [PVX.aff, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero d hx)]

lemma regAt_form_div {x : X} {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord x i ≠ 0) : X.RegAt x (fun y => f y / X.coord y i ^ d) := by
  have hg : X.var i ^ d ∈ X.forms d := by
    simpa using PVX.pow_mem X (PVX.var_mem X i) d
  exact pvh_regAt_div_forms hf hg (pow_ne_zero _ hi)

lemma form_coord {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f :=
  p.form_local hi (regAt_form_div hf hi)

lemma coord_via_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.coord j = p.aff i j * Ring.inverse (p.aff i (X.lead p.base)) := by
  change _ = _ * Ring.inverse (p.coord (X.lead p.base) * Ring.inverse (p.coord i))
  rw [p.norm, one_mul, Ring.inverse_inverse (p.unit_coord hi),
    p.aff_mul_coord hi]

lemma ext_aff {q : Inf X R} (hb : p.base = q.base) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) (he : p.aff i = q.aff i) : p = q :=
  Inf.ext fun j => by
    rw [p.coord_via_aff hi, q.coord_via_aff (hb ▸ hi), he, hb]

end Inf

/-- Construct an infinitesimal point using any chart meeting `x`. -/
lemma exists_inf_aff (X : PV) {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (x : X.pts) {i : X.ι} (hi : X.coord x i ≠ 0) (z : X.ι → R)
    (zi : z i = 1) (red : ∀ j, Aug.res (z j) = PVX.aff X x i j)
    (vanish : ∀ {d : ℕ} {P : MvPolynomial X.ι ℂ}, P.IsHomogeneous d →
      (∀ y, P.eval (X.coord y) = 0) → aeval z P = 0) :
    ∃ p : Inf X R, p.base = x ∧ p.aff i = z := by
  have hz : Aug.res (z (X.lead x)) = (X.coord x i)⁻¹ := by
    rw [red, PVX.aff, PVH.coord_lead X, one_div]
  have hu : IsUnit (z (X.lead x)) := Aug.unit (by simpa only [hz] using inv_ne_zero hi)
  let p : Inf X R :=
    { base := x
      coord := Ring.inverse (z (X.lead x)) • z
      reduce := by
        intro j
        rw [Pi.smul_apply, smul_eq_mul, map_mul, Aug.res_inverse, hz, inv_inv, red, PVX.aff,
          mul_div_cancel₀ _ hi]
      norm := Ring.inverse_mul_cancel _ hu
      vanish := fun hp h => by rw [Inf.aeval_homogeneous_smul hp, vanish hp h, mul_zero] }
  refine ⟨p,rfl,funext fun j => ?_⟩
  apply (p.unit_coord hi).mul_right_cancel
  rw [p.aff_mul_coord hi j]
  change _ * z j = z j * (_ * z i)
  rw [zi, mul_one, mul_comm]



end

/-! ### OAI.NumberTheory.ShaAV.Inf.Pair -/

/-!
# Pairing infinitesimal points

We can pair arbitrary infinitesimal points to a point on the Segre product. To see
that all the homogeneous identities hold there, evaluate in one slot at a time.
After the first-slot evaluation, some coefficients may be in the infinitesimal ring.
Expand these coefficients in a complex basis.

-/

section

namespace Inf


variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : Inf X R)

/-- Evaluating a relation with coefficients in `R` between complex forms. -/
lemma vanish_sum {σ : Type*} (s : Finset σ) (r : σ → R) {d : ℕ}
    (f : σ → X.pts → ℂ) (hf : ∀ j ∈ s, f j ∈ X.forms d)
    (h : ∀ x, ∑ j ∈ s, f j x • r j = 0) :
    ∑ j ∈ s, p.form d (f j) * r j = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ R
  let t := s.biUnion fun j => (b.repr (r j)).support
  have hr j (hj : j ∈ s) :
      ∑ i ∈ t, b.coord i (r j) • b i = r j := by
    have ht : (b.repr (r j)).support ⊆ t := fun _ hi => Finset.mem_biUnion.mpr ⟨j,hj,hi⟩
    exact (Finsupp.sum_of_support_subset _ ht (fun i c => c • b i) (by simp)).symm.trans
      (b.linearCombination_repr _)

  calc
    _ = ∑ j ∈ s, ∑ i ∈ t, p.form d (b.coord i (r j) • f j) * b i :=
      Finset.sum_congr rfl fun j hj => calc
        _ = ∑ i ∈ t, p.form d (f j) * (b.coord i (r j) • b i) := by
              rw [← Finset.mul_sum, hr _ hj]
        _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [p.form_smul _ (hf j hj), mul_smul_comm, smul_mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ∑ j ∈ s, b.coord i (r j) • f j = 0 := by
        funext x
        have h' := congrArg (b.coord i) (h x)
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
          map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using h'
      rw [← Finset.sum_mul, ← p.form_sum s (fun j hj =>
        (X.forms d).smul_mem (b.coord i (r j)) (hf j hj)), hi, form_zero, zero_mul]

lemma transfer {σ : Type*} (i : σ → X.ι) (u : σ → R) {d : ℕ}
    {P : MvPolynomial σ ℂ} (hp : P.IsHomogeneous d)
    (h : ∀ x, aeval (fun j => algebraMap ℂ R (X.coord x (i j)) * u j) P = 0) :
    aeval (fun j => p.coord (i j) * u j) P = 0 := by
  let Q (m : σ →₀ ℕ) := rename i (monomial m (P.coeff m))
  have hq m (hm : m ∈ P.support) : (Q m).IsHomogeneous d :=
    (isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm))).rename_isHomogeneous
  let r (m : σ →₀ ℕ) := m.prod fun j n => u j ^ n
  have he (q : Inf X R) :
      aeval (fun j => q.coord (i j) * u j) P =
        ∑ m ∈ P.support, q.form d (X.ev (Q m)) * r m := by
    nth_rw 1 [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [q.form_ev (hq m hm)]
    simp [Q, aeval_rename, aeval_monomial, r, mul_pow, Finsupp.prod,
      Finset.prod_mul_distrib, mul_assoc]
  rw [he]
  refine p.vanish_sum _ _ _ (fun m hm => ⟨Q m, hq m hm, rfl⟩) (fun x => ?_)
  simpa only [lift_form, Algebra.smul_def] using (he (Inf.lift X x)).symm.trans (h x)

variable {Y : PV}

private abbrev mkIdx {X Y : PV} (a : X.ι × Y.ι) : (X.prod Y).ι := toLex a


/-- Pair of infinitesimal points on the Segre product. -/
def pair (q : Inf Y R) : Inf (X.prod Y) R where
  base := (p.base, q.base)
  coord i := p.coord (ofLex (α := X.ι × Y.ι) i).1 * q.coord (ofLex (α := X.ι × Y.ι) i).2
  reduce i := by rw [map_mul, Inf.reduce, Inf.reduce]; rfl
  norm := by
    rw [PVH.prod_lead X Y]
    change p.coord (X.lead p.base) * q.coord (Y.lead q.base) = 1
    simp [Inf.norm]
  vanish := by
    intro d P hp h
    refine p.transfer _ _ hp (fun x => ?_)
    simp_rw [mul_comm (algebraMap ℂ R _)]
    refine q.transfer _ _ hp (fun y => ?_)
    simp_rw [mul_comm _ (algebraMap ℂ R (X.coord _ _)), ← map_mul]
    change aeval (fun i => Algebra.ofId ℂ R ((X.prod Y).coord (x,y) i)) P = 0
    rw [← comp_aeval_apply]
    have hh : aeval ((X.prod Y).coord (x,y)) P = 0 := by simpa using h (x,y)
    rw [hh, map_zero]

lemma pair_base (q : Inf Y R) :
    (p.pair q).base = (p.base,q.base) := rfl

lemma pair_coord (q : Inf Y R) (i : X.ι) (j : Y.ι) :
    (p.pair q).coord (mkIdx (i,j)) = p.coord i * q.coord j := rfl

lemma pair_map (q : Inf Y R) (f : R →ₐ[ℂ] S) :
    (p.pair q).map f = (p.map f).pair (q.map f) :=
  Inf.ext fun _ => map_mul f _ _

lemma pair_lift (x : X.pts) (y : Y.pts) :
    (Inf.lift X x : Inf X R).pair (Inf.lift Y y) = Inf.lift (X.prod Y) (x,y) :=
  Inf.ext fun _ => (map_mul (algebraMap ℂ R) _ _).symm

lemma prod_coord_mul (q : Inf (X.prod Y) R) (i i' : X.ι) (j j' : Y.ι) :
    q.coord (mkIdx (i,j)) * q.coord (mkIdx (i',j')) =
      q.coord (mkIdx (i,j')) * q.coord (mkIdx (i',j)) := by
  have hp (i : X.ι) (j : Y.ι) : (MvPolynomial.X (mkIdx (i,j)) :
      MvPolynomial (X.prod Y).ι ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ _
  have e := q.aeval_coord_eq ((hp i j).mul (hp i' j')) ((hp i j').mul (hp i' j)) (by
    funext z
    change aeval ((X.prod Y).coord z) _ = aeval ((X.prod Y).coord z) _
    simp only [map_mul, aeval_X]
    change X.coord z.1 i * Y.coord z.2 j * (X.coord z.1 i' * Y.coord z.2 j') =
      X.coord z.1 i * Y.coord z.2 j' * (X.coord z.1 i' * Y.coord z.2 j)
    ac_rfl)
  simpa only [map_mul, aeval_X] using e

end Inf
end

/-! ### OAI.NumberTheory.ShaAV.Inf.Push -/

/-!
# Functoriality of infinitesimal points
-/

section

namespace Inf


variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : Inf X R)
variable {Y Z : PV} {φ : X → Y} {ψ : Y → Z}

private lemma eval_poly_aff_eq {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : X.pts) (i : X.ι) :
    P.eval (PVX.aff X x i) = (X.coord x i)⁻¹ ^ d * X.ev P x := by
  rw [show PVX.aff X x i = (X.coord x i)⁻¹ • X.coord x from funext fun _ => by
        rw [PVX.aff, div_eq_mul_inv, mul_comm]; rfl,
    hp.eval_smul, PVX.ev_apply X]

/-- Apply a regular map to an infinitesimal point by evaluating affine coordinates. -/
def push (h : X.Reg Y φ) : Inf Y R where
  base := φ p.base
  coord := fun j => p.eval (fun x => PVX.aff Y (φ x) (Y.lead (φ p.base)) j)
  reduce j := by simp [PVX.aff, PVH.coord_lead, res_eval]
  norm := by
    rw [← p.eval_one]
    apply p.eval_congr
    have he := pvh_eventually_ne_zero (X := Y) (x := φ p.base)
      (PVX.var_mem Y (Y.lead (φ p.base))) (by change Y.coord (φ p.base) (Y.lead (φ p.base)) ≠ 0; rw [PVH.coord_lead]; exact one_ne_zero)
    exact ((PVX.reg_tendsto h p.base).eventually he).mono fun x hx => div_self hx
  vanish := by
    intro d P hp hp0
    rw [← p.eval_poly (f := fun x => PVX.aff Y (φ x) (Y.lead (φ p.base)))
      (fun j => PVX.regAt_comp (pvh_regAt_aff (X := Y) (by rw [PVH.coord_lead]; exact one_ne_zero) j) h)]
    apply p.eval_eq_zero
    exact Filter.Eventually.of_forall fun x => by
      rw [eval_poly_aff_eq hp, PVX.ev_apply, hp0, mul_zero]

lemma push_base (h : X.Reg Y φ) : (p.push h).base = φ p.base := rfl

lemma push_coord (h : X.Reg Y φ) (j : Y.ι) :
    (p.push h).coord j = p.eval (fun x => PVX.aff Y (φ x) (Y.lead (φ p.base)) j) := rfl

lemma push_eval (h : X.Reg Y φ) {f : Y → ℂ} (hf : Y.RegAt (φ p.base) f) :
    (p.push h).eval f = p.eval (f ∘ φ) := by
  obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction hf
  apply ((p.push h).unit_aeval_coord hx).mul_left_cancel
  rw [(p.push h).mul_eval_eq hf hp hq he]
  let z (x : X.pts) := PVX.aff Y (φ x) (Y.lead (φ p.base))
  have hz : ∀ j, X.RegAt p.base (fun x => z x j) := fun j =>
    PVX.regAt_comp (pvh_regAt_aff (X := Y) (by rw [PVH.coord_lead]; exact one_ne_zero) j) h
  rw [show (p.push h).coord = fun j => p.eval (fun x => z x j) by rfl,
    ← p.eval_poly hz, ← p.eval_poly hz,
    ← p.eval_mul (regAt_eval_poly hz _) (PVX.regAt_comp hf h)]
  congr 1
  funext x
  rw [Pi.mul_apply, eval_poly_aff_eq hp, eval_poly_aff_eq hq, ← he, mul_assoc]; rfl

lemma push_aff (h : X.Reg Y φ) {i : Y.ι} (hi : Y.coord (φ p.base) i ≠ 0) (j : Y.ι) :
    (p.push h).aff i j = p.eval (fun x => PVX.aff Y (φ x) i j) := by
  rw [← (p.push h).eval_aff hi, Inf.push_eval p h (pvh_regAt_aff hi j)]; rfl

lemma push_push (h : X.Reg Y φ) (k : Y.Reg Z ψ) :
    (p.push h).push k = p.push (PVX.reg_comp k h) :=
  Inf.ext fun j => Inf.push_eval p h (PVX.regAt_comp (pvh_regAt_aff (X := Z) (by change Z.coord (ψ (φ p.base)) (Z.lead (ψ (φ p.base))) ≠ 0; rw [PVH.coord_lead Z]; exact one_ne_zero) j) k)

lemma push_id : p.push (PVX.reg_id X) = p :=
  Inf.ext fun j => (p.eval_aff (show X.coord p.base (X.lead p.base) ≠ 0 by rw [PVH.coord_lead]; exact one_ne_zero) j).trans
    (p.aff_lead j)

lemma push_const (y : Y.pts) : p.push (PVX.reg_const X Y y) = Inf.lift Y y :=
  Inf.ext fun j => (p.eval_const _).trans (by simp only [PVX.aff, PVH.coord_lead, div_one]; rfl)

lemma push_congr {φ' : X → Y} {h : X.Reg Y φ} {h' : X.Reg Y φ'} (e : φ = φ') :
    p.push h = p.push h' := by cases e; rfl

lemma map_push (h : X.Reg Y φ) (f : R →ₐ[ℂ] S) :
    (p.map f).push h = (p.push h).map f :=
  Inf.ext fun _ => p.map_eval _ _

lemma lift_push (x : X.pts) (h : X.Reg Y φ) :
    (Inf.lift X x : Inf X R).push h = Inf.lift Y (φ x) := by
  exact Inf.ext fun _ => by simp only [push_coord, PVX.aff, lift_eval, lift_base, PVH.coord_lead, div_one]; rfl

/-- Factor converting evaluation of pulled forms into evaluation on the pushed point. -/
def factor (Y : PV) (φ : X.pts → Y.pts) (d : ℕ) (g : X → ℂ) : R :=
  p.form d (g * (Y.var (Y.lead (φ p.base)) ∘ φ))

lemma res_factor (φ : X.pts → Y.pts) (d : ℕ) (g : X → ℂ) :
    Aug.res (p.factor Y φ d g) = g p.base := by simp [factor, res_form, PV.var, PVH.coord_lead]

/-- Evaluations transform homogeneously for a presenting map. -/
lemma form_pull (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : PVX.Presents X Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    p.form (d*n) (g ^ n * (f ∘ φ)) =
      p.factor Y φ d g ^ n * (p.push h).form n f := by
  let i := Y.lead (φ p.base)
  let l := X.lead p.base
  have hi : Y.coord (φ p.base) i ≠ 0 := by simp [i]
  have hG := regAt_form_div (hg i) (show X.coord p.base l ≠ 0 by simp [l])
  have hF := regAt_form_div hf hi
  unfold factor form
  rw [push_base, Inf.push_eval p h hF, ← p.eval_pow hG, ← p.eval_mul (PVX.regAt_pow X hG n) (PVX.regAt_comp hF h)]
  apply p.eval_congr
  refine ((PVX.reg_tendsto h p.base).eventually (pvh_eventually_ne_zero (PVX.var_mem Y i) hi)).mono ?__
  intro x hx
  change Y.coord (φ x) i ≠ 0 at hx
  change g x ^ n * f (φ x) / X.coord x l ^ (d*n) =
    (g x * Y.coord (φ x) i / X.coord x l ^ d) ^ n *
      (f (φ x) / Y.coord (φ x) i ^ n)
  rw [div_pow, mul_pow, pow_mul, div_mul_eq_mul_div, mul_assoc (g x ^ n),
    mul_div_cancel₀ _ (pow_ne_zero _ hx)]

lemma form_presents (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : PVX.Presents X Y φ d g)
    (i : Y.ι) :
    p.form d (g * (Y.var i ∘ φ)) =
      p.factor Y φ d g * (p.push h).coord i := by
  simpa only [pow_one, Nat.mul_one, form_var] using p.form_pull h hg (PVX.var_mem Y i)

end Inf
end

/-! ### OAI.NumberTheory.ShaAV.Inf.Product -/

/-!
# Infinitesimal points commute with products
-/

section

namespace Inf

variable {X Y Z : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : Inf (X.prod Y) R)


def fst : Inf X R := p.push (pvh_reg_fst X Y)
def snd : Inf Y R := p.push (pvh_reg_snd X Y)

lemma fst_base : p.fst.base = p.base.1 := rfl
lemma snd_base : p.snd.base = p.base.2 := rfl

lemma fst_coord (i : X.ι) :
    p.fst.coord i = p.coord (mkIdx (i, Y.lead p.base.2)) := by
  let j := Y.lead p.base.2
  let g := Y.var j ∘ Prod.snd (α := X.pts)
  have he (i' : X.ι) :
      g * (X.var i' ∘ Prod.fst) = (X.prod Y).var (mkIdx (i',j)) :=
    funext fun z => mul_comm (Y.coord z.2 j) (X.coord z.1 i')
  have hg : PVX.Presents (X.prod Y) X Prod.fst 1 g := by
    intro i'
    have hm : (X.prod Y).var (mkIdx (i', j)) ∈ (X.prod Y).forms 1 := PVX.var_mem _ _
    exact (he i').symm ▸ hm
  have h := p.form_presents (pvh_reg_fst X Y) hg i
  have h1 : p.form 1 (g * (X.var i ∘ Prod.fst)) = p.coord (mkIdx (i, j)) :=
    (congrArg (p.form 1) (he i)).trans (form_var p (mkIdx (i, j)))
  have h2 : p.factor X Prod.fst 1 g = 1 :=
    ((congrArg (p.form 1) (he (X.lead p.base.1))).trans (form_var p (mkIdx (X.lead p.base.1, j)))).trans
      ((congrArg p.coord (PVH.prod_lead X Y p.base).symm).trans p.norm)
  exact ((one_mul _).symm.trans (by rw [← h2]; exact h.symm)).trans h1

lemma snd_coord (j : Y.ι) :
    p.snd.coord j = p.coord (mkIdx (X.lead p.base.1, j)) := by
  let i := X.lead p.base.1
  let g := X.var i ∘ Prod.fst (β := Y.pts)
  have he (j' : Y.ι) :
      g * (Y.var j' ∘ Prod.snd) = (X.prod Y).var (mkIdx (i,j')) := rfl
  have hg : PVX.Presents (X.prod Y) Y Prod.snd 1 g := by
    intro j'
    have hm : (X.prod Y).var (mkIdx (i, j')) ∈ (X.prod Y).forms 1 := PVX.var_mem _ _
    exact (he j').symm ▸ hm
  have h := p.form_presents (pvh_reg_snd X Y) hg j
  have h1 : p.form 1 (g * (Y.var j ∘ Prod.snd)) = p.coord (mkIdx (i, j)) :=
    (congrArg (p.form 1) (he j)).trans (form_var p (mkIdx (i, j)))
  have h2 : p.factor Y Prod.snd 1 g = 1 :=
    ((congrArg (p.form 1) (he (Y.lead p.base.2))).trans (form_var p (mkIdx (i, Y.lead p.base.2)))).trans
      ((congrArg p.coord (PVH.prod_lead X Y p.base).symm).trans p.norm)
  exact ((one_mul _).symm.trans (by rw [← h2]; exact h.symm)).trans h1

lemma pair_fst (a : Inf X R) (b : Inf Y R) : (a.pair b).fst = a :=
  Inf.ext fun i => by rw [fst_coord, pair_coord, pair_base, b.norm, mul_one]

lemma pair_snd (a : Inf X R) (b : Inf Y R) : (a.pair b).snd = b :=
  Inf.ext fun j => by rw [snd_coord, pair_coord, pair_base, a.norm, one_mul]

lemma fst_pair_snd : p.fst.pair p.snd = p := by
  apply ext
  intro ij
  obtain ⟨⟨i,j⟩,rfl⟩ := (toLex : X.ι × Y.ι ≃ (X.prod Y).ι).surjective ij
  change (p.fst.pair p.snd).coord (mkIdx (i, j)) = p.coord (mkIdx (i, j))
  rw [pair_coord, fst_coord, snd_coord, p.prod_coord_mul,
    show mkIdx (X.lead p.base.1, Y.lead p.base.2) = (X.prod Y).lead p.base from
      (PVH.prod_lead X Y p.base).symm, p.norm, mul_one]

lemma ext_prod {p q : Inf (X.prod Y) R} (h : p.fst = q.fst) (k : p.snd = q.snd) :
    p = q := by rw [← p.fst_pair_snd, h,k,q.fst_pair_snd]

lemma push_pair {f : Z.pts → X.pts} {g : Z.pts → Y.pts} (p : Inf Z R) (h : Z.Reg X f) (k : Z.Reg Y g) :
    p.push (pvh_reg_pair h k) = (p.push h).pair (p.push k) := by
  apply ext_prod
  · rw [pair_fst]
    exact p.push_push (pvh_reg_pair h k) (pvh_reg_fst X Y)
  · rw [pair_snd]
    exact p.push_push (pvh_reg_pair h k) (pvh_reg_snd X Y)

end Inf
end

/-! ### OAI.NumberTheory.ShaAV.Inf.Group -/

/-!
# Group structure on infinitesimal points

By functoriality the algebraic group laws extend to infinitesimal points over any
augmented algebra, compatibly with algebra maps, reduction and the action on arcs.

-/

section

namespace Inf

variable {X : AV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

instance : Zero (Inf X.toPV R) := ⟨Inf.lift X.toPV 0⟩

instance : Neg (Inf X.toPV R) := ⟨fun p => p.push X.reg_neg⟩

instance : Add (Inf X.toPV R) := ⟨fun p q => (p.pair q).push X.reg_add⟩

private def Models {Z : PV} (t : Inf Z R) (p : Inf X.toPV R) (f : Z.pts → X.pts) : Prop :=
  ∃ h : Z.Reg X.toPV f, p = t.push h

namespace Models

variable {Z : PV} {t : Inf Z R} {p q : Inf X.toPV R} {f g : Z.pts → X.pts}

private lemma eq (h : Models t p f) (k : Models t q g) (e : ∀ z, f z = g z) : p = q := by
  obtain ⟨hf,rfl⟩ := h
  obtain ⟨hg,rfl⟩ := k
  exact t.push_congr (funext e)

private lemma add (h : Models t p f) (k : Models t q g) :
    Models t (p+q) (fun z => f z + g z) := by
  obtain ⟨hf,rfl⟩ := h
  obtain ⟨hg,rfl⟩ := k
  refine ⟨PVX.reg_comp X.reg_add (pvh_reg_pair hf hg), ?_⟩
  change ((t.push hf).pair (t.push hg)).push X.reg_add = _
  rw [← t.push_pair hf hg]
  exact t.push_push _ _

private lemma neg (h : Models t p f) : Models t (-p) (fun z => -f z) := by
  obtain ⟨hf,rfl⟩ := h
  exact ⟨PVX.reg_comp X.reg_neg hf, t.push_push _ _⟩

private lemma zero : Models t (0 : Inf X.toPV R) (fun _ => 0) :=
  ⟨PVX.reg_const _ _ _, (t.push_const _).symm⟩

private lemma self (p : Inf X.toPV R) : Models p p id :=
  ⟨PVX.reg_id _, p.push_id.symm⟩

private lemma fst {Y : PV} (h : Models t p f) (s : Inf Y R) :
    Models (t.pair s) p (fun z => f z.1) := by
  obtain ⟨hf,rfl⟩ := h
  refine ⟨PVX.reg_comp hf (pvh_reg_fst Z Y), ?_⟩
  exact (congrArg (fun u => u.push hf) (t.pair_fst s).symm).trans
    ((t.pair s).push_push _ hf)

private lemma snd {Y : PV} (h : Models t p f) (s : Inf Y R) :
    Models (s.pair t) p (fun z => f z.2) := by
  obtain ⟨hf,rfl⟩ := h
  refine ⟨PVX.reg_comp hf (pvh_reg_snd Y Z), ?_⟩
  exact (congrArg (fun u => u.push hf) (s.pair_snd t).symm).trans
    ((s.pair t).push_push _ hf)

lemma assoc (p q r : Inf X.toPV R) : (p + q) + r = p + (q + r) := by
  have a := ((self p).fst q).fst r
  have b := ((self q).snd p).fst r
  have c := (self r).snd (p.pair q)
  exact ((a.add b).add c).eq (a.add (b.add c)) fun _ => add_assoc _ _ _

lemma comm (p q : Inf X.toPV R) : p + q = q + p := by
  have a := (self p).fst q
  have b := (self q).snd p
  exact (a.add b).eq (b.add a) fun _ => add_comm _ _

lemma right_unit (p : Inf X.toPV R) : p + 0 = p :=
  ((Models.self p).add Models.zero).eq (Models.self p) fun _ => add_zero _

lemma cancel (p : Inf X.toPV R) : -p + p = 0 :=
  ((Models.self p).neg.add (Models.self p)).eq Models.zero fun _ => neg_add_cancel _

end Models

instance : AddCommGroup (Inf X.toPV R) :=
  { zero_add := fun p => (Models.comm _ _).trans (Models.right_unit p), add_zero := Models.right_unit, add_assoc := Models.assoc, add_comm := Models.comm,
    neg_add_cancel := Models.cancel,
    nsmul := nsmulRec,
    zsmul := zsmulRec }

lemma add_eq (p q : Inf X.toPV R) : p + q = (p.pair q).push X.reg_add := rfl

lemma neg_eq (p : Inf X.toPV R) : -p = p.push X.reg_neg := rfl

lemma base_zero : (0 : Inf X.toPV R).base = 0 := rfl
lemma base_add (p q : Inf X.toPV R) : (p + q).base = p.base + q.base := rfl

lemma lift_zero : (Inf.lift X.toPV 0 : Inf X.toPV R) = 0 := rfl

lemma lift_add (x y : X.pts) : (Inf.lift X.toPV (x+y) : Inf X.toPV R) = Inf.lift X.toPV x + Inf.lift X.toPV y := by
  rw [add_eq, pair_lift]; exact (lift_push (X := X.toPV.prod X.toPV) (x, y) X.reg_add).symm

lemma zero_map (f : R →ₐ[ℂ] S) : (0 : Inf X.toPV R).map f = 0 := lift_map _ _

lemma add_map (p q : Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    (p + q).map f = p.map f + q.map f := by
  rw [add_eq, ← map_push, pair_map, add_eq]

/-- Residual point. -/
def infBase (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    Inf X.toPV R →+ X :=
  ⟨⟨base, base_zero⟩, base_add⟩

/-- Constant point. -/
def infLift (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    X →+ Inf X.toPV R :=
  ⟨⟨Inf.lift X.toPV, lift_zero⟩, lift_add⟩

/-- Apply an algebra map. -/
def infMap (X : AV) (f : R →ₐ[ℂ] S) : Inf X.toPV R →+ Inf X.toPV S :=
  ⟨⟨fun p => p.map f, zero_map f⟩, fun p q => add_map p q f⟩

lemma infBase_apply (p : Inf X.toPV R) : infBase X R p = p.base := rfl

lemma infLift_apply (x : X.pts) : infLift X R x = Inf.lift X.toPV x := rfl

lemma infMap_apply (f : R →ₐ[ℂ] S) (p : Inf X.toPV R) :
    Inf.infMap X f p = p.map f := rfl

lemma base_neg (p : Inf X.toPV R) :
    (-p).base = -p.base :=
  map_neg (Inf.infBase X R) p

lemma lift_neg (p : X) :
    (Inf.lift X.toPV (-p) : Inf X.toPV R) = -Inf.lift X.toPV p :=
  map_neg (Inf.infLift X R) p

lemma neg_map (p : Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    (-p).map f = -p.map f :=
  map_neg (Inf.infMap X f) p

lemma base_sub (p q : Inf X.toPV R) :
    (p - q).base = p.base - q.base :=
  map_sub (Inf.infBase X R) p q

lemma lift_sub (p q : X) :
    (Inf.lift X.toPV (p - q) : Inf X.toPV R) = Inf.lift X.toPV p - Inf.lift X.toPV q :=
  map_sub (Inf.infLift X R) p q

lemma sub_map (p q : Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    (p - q).map f = p.map f - q.map f :=
  map_sub (Inf.infMap X f) p q

lemma base_nsmul (n : ℕ) (p : Inf X.toPV R) :
    (n • p).base = n • p.base :=
  map_nsmul (Inf.infBase X R) n p

lemma lift_nsmul (n : ℕ) (p : X) :
    (Inf.lift X.toPV (n • p) : Inf X.toPV R) = n • Inf.lift X.toPV p :=
  map_nsmul (Inf.infLift X R) n p

lemma nsmul_map (n : ℕ) (p : Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    (n • p).map f = n • p.map f :=
  map_nsmul (Inf.infMap X f) n p

lemma base_zsmul (n : ℤ) (p : Inf X.toPV R) :
    (n • p).base = n • p.base :=
  map_zsmul (Inf.infBase X R) n p

lemma lift_zsmul (n : ℤ) (p : X) :
    (Inf.lift X.toPV (n • p) : Inf X.toPV R) = n • Inf.lift X.toPV p :=
  map_zsmul (Inf.infLift X R) n p

lemma zsmul_map (n : ℤ) (p : Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    (n • p).map f = n • p.map f :=
  map_zsmul (Inf.infMap X f) n p

variable {Z : PV}

lemma push_add (p : Inf Z R) {f g : Z.pts → X.pts}
    (hf : Z.Reg X.toPV f) (hg : Z.Reg X.toPV g) :
    p.push (PVX.reg_comp X.reg_add (pvh_reg_pair hf hg)) = p.push hf + p.push hg := by
  symm; rw [add_eq, ← push_pair]; exact Inf.push_push p (pvh_reg_pair hf hg) X.reg_add

lemma push_neg (p : Inf Z R) {f : Z.pts → X.pts} (hf : Z.Reg X.toPV f) :
    p.push (PVX.reg_comp X.reg_neg hf) = -(p.push hf) := by rw [neg_eq]; exact (p.push_push hf X.reg_neg).symm

private lemma models_nsmul (p : Inf Z R) {f : Z.pts → X.pts} (hf : Z.Reg X.toPV f)
    (m : ℕ) : Models p (m • p.push hf) (fun z => m • f z) := by
  induction m with
  | zero =>
    simp_rw [zero_smul]
    exact Models.zero
  | succ m ih =>
    simp_rw [succ_nsmul]
    exact ih.add ⟨hf, rfl⟩

lemma push_nsmul (p : Inf Z R) {f : Z.pts → X.pts} (hf : Z.Reg X.toPV f)
    (n : ℕ) (h : Z.Reg X.toPV (fun z => n • f z)) :
    p.push h = n • p.push hf :=
  ((models_nsmul p hf n).eq ⟨h,rfl⟩ fun _ => rfl).symm

lemma push_zsmul (p : Inf Z R) {f : Z.pts → X.pts} (hf : Z.Reg X.toPV f)
    (n : ℤ) (h : Z.Reg X.toPV (fun z => n • f z)) :
    p.push h = n • p.push hf := by
  have hm (n : ℤ) : Models p (n • p.push hf) (fun z => n • f z) := by
    cases n with
    | ofNat n => simpa using models_nsmul p hf n
    | negSucc n => simpa using (models_nsmul p hf (n+1)).neg
  exact ((hm n).eq ⟨h,rfl⟩ fun _ => rfl).symm

lemma lift_add_eval (p : Inf X.toPV R) (x : X.pts) {f : X → ℂ}
    (hf : X.RegAt (x + p.base) f) :
    (Inf.lift X.toPV x + p).eval f = p.eval (fun y => f (x+y)) := by
  have h := p.push_add (PVX.reg_const _ _ x) (PVX.reg_id _)
  rw [push_const, push_id] at h
  rw [← h]
  exact Inf.push_eval p _ hf

lemma add_lift_eval (p : Inf X.toPV R) (x : X.pts) {f : X → ℂ}
    (hf : X.RegAt (p.base + x) f) :
    (p + Inf.lift X.toPV x).eval f = p.eval (fun y => f (y+x)) := by
  have h := p.push_add (PVX.reg_id _) (PVX.reg_const _ _ x)
  rw [push_const, push_id] at h
  rw [← h]
  exact Inf.push_eval p _ hf

lemma add_eval (p q : Inf X.toPV R) {f : X → ℂ} (hf : X.RegAt (p.base + q.base) f) :
    (p + q).eval f = (p.pair q).eval (fun z => f (z.1 + z.2)) :=
  (p.pair q).push_eval X.reg_add hf

end Inf
end

end Conjectures.Bsd.ShaAvSmoothV1
