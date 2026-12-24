import Mathlib
import Conjectures.CenterManuscripts.IntegralPoleTest
import Conjectures.CenterManuscripts.FieldUnitEquation
import Conjectures.CenterManuscripts.IntegralSplitPoleValues
import Conjectures.CenterManuscripts.FieldIntegralDecision
import Conjectures.CenterManuscripts.UnitPlaceCriterion
import Conjectures.CenterManuscripts.IntegralAffineParameters

/- The public unit-equation theorem and the field-validity theorem have a
   duplicate declaration in their transitive dependencies. Use instead the validity
   test imported by IntegralPoleTest. Below I adapt my IntegralManyPoles,
   IntegralConjugatePoleValues and two-chart dispatch proofs to that test, sharing
   the polynomial and projective infrastructure imported from IntegralSplitPoleValues. -/

namespace UniformLine

lemma rationalPoly (p : Polynomial ℚ) : ∃ v, FieldSysCommon.pol v = p := by
  obtain ⟨r,h,_⟩ := DensePower.represent p (p.natDegree+1) (Nat.lt_succ_self _)
  exact ⟨DensePower.decodeVec r,h⟩

namespace PoleCharts
open FieldSysCommon Polynomial NumberField
open SplitPoleTable
variable {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hl : minpoly ℚ a = pol l)

section Local
variable (v : FinitePlace K) {x : K}

def safe (p : K[X]) := ∀ i, v (p.coeff i) ≤ 1

theorem safe_read {p : U} (hv : ∀ t ∈ p, v (val a t.1) ≤ 1) : safe v (read a p) := by
  intro i
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [cons_read,coeff_add,coeff_C_mul_X_pow]
    refine (v.add_le ..).trans (max_le ?_ (ih fun y h => hv _ (List.mem_cons_of_mem _ h)))
    split
    · exact hv _ List.mem_cons_self
    · simp

theorem estimate {p : K[X]} (hp : safe v p) (x : K) :
    v (eval x p) ≤ (max 1 (v x))^p.natDegree := by
  rw [eval_eq_sum_range]
  have h : IsNonarchimedean v := v.add_le
  refine (h.apply_sum_le_sup (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))).trans ?_
  apply Finset.sup'_le
  intro i hi
  rw [map_mul,map_pow]
  calc
    _ ≤ 1 * (max 1 (v x))^i := mul_le_mul (hp i)
      (pow_le_pow_left₀ (apply_nonneg v x) (le_max_right ..) _) (by positivity) zero_le_one
    _ ≤ _ := by
      rw [one_mul]
      exact pow_le_pow_right₀ (le_max_left ..) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem exact_large {p : K[X]} (hp : safe v p) (hx : 1 < v x)
    (hu : v p.leadingCoeff = 1) : v (eval x p) = (v x)^p.natDegree := by
  rw [eval_eq_sum_range]
  have h : IsNonarchimedean v := v.add_le
  refine (h.apply_sum_eq_of_lt (fun i => p.coeff i * x^i) (map_neg_eq_map v)
    (Finset.mem_range.mpr (Nat.lt_succ_self _)) ?_).trans ?_
  · intro i hi he
    have lt : i < p.natDegree :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he
    rw [map_mul,map_pow,map_mul,map_pow,coeff_natDegree,hu,one_mul]
    exact (mul_le_of_le_one_left (by positivity) (hp i)).trans_lt
      (pow_lt_pow_right₀ hx lt)
  · rw [map_mul,map_pow,coeff_natDegree,hu,one_mul]

def regular (z : K) := v z ≤ 1 ∧ v (z⁻¹) ≤ 1
lemma regular_eq {z : K} (hz : regular v z) (hn : z ≠ 0) : v z = 1 := by
  refine le_antisymm hz.1 ?_
  have h := hz.2
  rw [map_inv₀] at h
  exact (inv_le_one₀ (FinitePlace.pos_iff.mpr hn)).mp h

noncomputable def form (r : K × K) := C r.1 * X + C r.2
def sectionAt (r : K × K) (x : K) := r.1*x+r.2

/-- A constant affine form corresponds to the pole at infinity. -/
def witness (r : K × K) (q p u w : K[X]) :=
  (r.1 = 0 ∧ r.2 ≠ 0 ∧ q.natDegree < p.natDegree) ∨
  (r.1 ≠ 0 ∧ q = form r * (u*p+w*q))

omit [NumberField K] in
lemma section_ne {r : K × K} {q p u w : K[X]} (h : witness r q p u w)
    (hq : eval x q ≠ 0) : sectionAt r x ≠ 0 := by
  rcases h with ⟨h₁,h₂,_⟩ | ⟨_,h⟩
  · simpa [sectionAt,h₁] using h₂
  · have H := congrArg (eval x) h
    rw [form,eval_mul,eval_add,eval_mul,eval_C,eval_X,eval_C] at H
    exact left_ne_zero_of_mul (H ▸ hq)

theorem section_size {r : K × K} {q p u w : K[X]} (h : witness r q p u w)
    (hq : eval x q ≠ 0) (hi : v (eval x p / eval x q) ≤ 1)
    (hr : regular v r.1) (hs : regular v r.2)
    (hp : regular v p.leadingCoeff) (cq : safe v q) (cp : safe v p)
    (cu : safe v u) (cw : safe v w) :
    v (sectionAt r x) = max 1 (v x) := by
  have heval : v (eval x p) ≤ v (eval x q) := by
    rw [map_div₀,div_le_one (FinitePlace.pos_iff.mpr hq)] at hi
    exact hi
  rcases h with ⟨hz,hn,hd⟩ | ⟨hz,hw⟩
  · have small : v x ≤ 1 := by
      by_contra! big
      have ep : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
        intro e
        simp [e] at hd)
      rw [exact_large v cp big (regular_eq v hp ep)] at heval
      have bound := estimate v cq x
      rw [max_eq_right big.le] at bound
      exact (pow_lt_pow_right₀ big hd).not_ge (heval.trans bound)
    rw [sectionAt,hz,zero_mul,zero_add,max_eq_left small]
    exact regular_eq v hs hn
  · by_cases hx : v x ≤ 1
    · have bu := estimate v cu x
      have bw := estimate v cw x
      rw [max_eq_left hx,one_pow] at bu bw
      have h₁ : v (sectionAt r x) ≤ 1 := by
        refine (v.add_le ..).trans (max_le ?_ hs.1)
        rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg _ _) hr.1).trans hx
      have h₂ : v (eval x (u*p+w*q)) ≤ v (eval x q) := by
        rw [eval_add,eval_mul,eval_mul]
        refine (v.add_le ..).trans (max_le ?_ ?_)
        · rw [map_mul]; exact (mul_le_of_le_one_left (apply_nonneg _ _) bu).trans heval
        · rw [map_mul]; exact mul_le_of_le_one_left (apply_nonneg _ _) bw
      have eq := congrArg (fun z => v (eval x z)) hw
      simp only [form,eval_mul,eval_add,eval_C,eval_X] at eq
      rw [max_eq_left hx]
      refine le_antisymm h₁ (le_of_not_gt fun bad => ?_)
      have b : v (sectionAt r x) * v (eval x (u*p+w*q)) < v (eval x q) :=
        (mul_le_mul_of_nonneg_left h₂ (apply_nonneg _ _)).trans_lt
          (mul_lt_of_lt_one_left (FinitePlace.pos_iff.mpr hq) bad)
      rw [← map_mul,sectionAt,eval_add,eval_mul,eval_mul] at b
      exact b.ne eq.symm
    · have big := lt_of_not_ge hx
      have eq : v (r.1*x) = v x := by rw [map_mul,regular_eq v hr hz,one_mul]
      rw [max_eq_right big.le,sectionAt]
      exact (IsNonarchimedean.add_eq_left_of_lt (map_neg_eq_map v)
        (hs.1.trans_lt (big.trans_eq eq.symm)) v.add_le).trans eq
end Local

section Geometry
omit [NumberField K]

def pole (q p : K[X]) (z : Option K) : Prop :=
  p ≠ 0 ∧ match z with
    | none => q.natDegree < p.natDegree
    | some x => p.rootMultiplicity x < q.rootMultiplicity x

def ray : Option K → K × K
  | none => (0,1)
  | some x => (1,-x)

def det (r s : K × K) := r.1*s.2 - s.1*r.2

lemma separate {x y : Option K} (h : x ≠ y) : det (ray x) (ray y) ≠ 0 := by
  cases x <;> cases y <;> simp_all [ray,det,neg_add_eq_zero,eq_comm]

/-- Cancellation at a finite pole yields an identity in the original
    numerator and denominator, without computing any algebraic roots. -/
lemma obtain_form {z : Option K} {q p : K[X]} (hq : q ≠ 0)
    (hp : pole q p z) {c : K} (hc : c ≠ 0) :
    ∃ u w, witness (c • ray z) q p u w := by
  obtain ⟨hp,ht⟩ := hp
  cases z with
  | none => exact ⟨0,0,.inl (by simpa [ray,hc] using ht)⟩
  | some x =>
    change p.rootMultiplicity x < q.rootMultiplicity x at ht
    let g := IsBezout.gcd p q
    obtain ⟨d,ed⟩ : g ∣ q := IsBezout.gcd_dvd_right p q
    have hn : g*d ≠ 0 := ed ▸ hq
    have le : g.rootMultiplicity x ≤ p.rootMultiplicity x :=
      rootMultiplicity_le_rootMultiplicity_of_dvd hp (IsBezout.gcd_dvd_left p q) x
    rw [ed,rootMultiplicity_mul hn] at ht
    have hd := (rootMultiplicity_pos (right_ne_zero_of_mul hn) (x := x)).mp (by omega)
    obtain ⟨h,eh⟩ := dvd_iff_isRoot.mpr hd
    obtain ⟨u,v,hu⟩ : ∃ u v, u*p + v*q = g := IsBezout.gcd_eq_sum p q
    refine ⟨C c⁻¹*h*u,C c⁻¹*h*v,.inr ⟨by simpa [ray] using hc,?_⟩⟩
    have e : form (c • ray (some x)) = C c * (X - C x) := by
      simp [form,ray,mul_add,sub_eq_add_neg]
    have ee : (C c : K[X])*C c⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hc,map_one]
    rw [e]
    calc
      q = g * ((X-C x)*h) := by rw [ed,eh]
      _ = (C c*C c⁻¹)*(u*p+v*q)*((X-C x)*h) := by rw [ee,one_mul,hu]
      _ = _ := by ring

lemma triangle (r s t : K × K) :
    det s t • r + det t r • s = (-det r s) • t := by
  ext <;> simp [det] <;> ring

lemma independent {r s : K × K} {c d : K} (h : det r s ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) : det (c • r) (d • s) ≠ 0 := by
  have e : det (c • r) (d • s) = c*d*det r s := by simp [det]; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero hc hd) h

lemma recover {r s : K × K} (h : det r s ≠ 0) {x : K}
    (hn : sectionAt (r+s) x ≠ 0) (t : K)
    (he : t = sectionAt r x / sectionAt (r+s) x) :
    r.1 - t*(r+s).1 ≠ 0 ∧
    (t*(r+s).2 - r.2) * (r.1 - t*(r+s).1)⁻¹ = x := by
  have hd : r.1 - t*(r+s).1 ≠ 0 := by
    intro e
    apply h
    calc
      det r s = (r.1 - t*(r+s).1)*sectionAt (r+s) x := by
        rw [sub_mul,mul_right_comm t,(eq_div_iff hn).mp he]
        simp [det,sectionAt]
        ring
      _ = 0 := by rw [e,zero_mul]
  refine ⟨hd,?_⟩
  rw [← div_eq_mul_inv,div_eq_iff hd]
  unfold sectionAt at *
  linear_combination (eq_div_iff hn).mp he

end Geometry

variable (a)
noncomputable def uni (x : P) : (AlgebraicClosure K)[X] :=
  (read a (univar x)).map (algebraMap K _)

theorem uni_eq (p : P) :
    uni a p = (p.map (fun t => C (algebraMap K (AlgebraicClosure K)
      (val a t.1 * (0 : K)^t.2.2)) * (X : (AlgebraicClosure K)[X])^t.2.1)).sum := by
  induction p with
  | nil => simp [uni,univar]
  | cons t p ih =>
    unfold uni at *
    change ((read a ((mulA t.1 (powA [] t.2.2), t.2.1) :: univar p)).map _) = _
    rw [cons_read,Polynomial.map_add,ih]
    simp [val_mulA,val_powA]

noncomputable def line (p : P) := read a (univar p)

lemma line_eval (p : P) (x : K) : eval x (line a p) =
    (p.map fun t => val a t.1 * x^t.2.1 * (0 : K)^t.2.2).sum := by
  induction p with
  | nil => simp [line,univar]
  | cons t p ih =>
    unfold line at *
    change eval x (read a ((mulA t.1 (powA [] t.2.2), t.2.1) :: univar p)) = _
    rw [cons_read,eval_add,ih]
    simp [val_mulA,val_powA,mul_right_comm]

variable {L : Type} [Field L] [NumberField L]

lemma map_val (e : K →+* L) (x : A) : e (val a x) = val (e a) x := by
  induction x with
  | nil => simp
  | cons t l ih => simp [val_cons,ih]

lemma map_read {M : Type} [Field M] [CharZero M] (e : K →+* M) (x : U) :
    (read a x).map e = (x.map fun t => C (aeval (e a) (pol t.1)) * X^t.2).sum := by
  induction x with
  | nil => simp
  | cons t p ih =>
    have hv : e (val a t.1) = aeval (e a) (pol t.1) := by
      let b : K →ₐ[ℚ] M := e.toRatAlgHom
      change b (aeval a _) = aeval (b a) _
      rw [aeval_algHom]
      rfl
    rw [cons_read, Polynomial.map_add, ih, Polynomial.map_mul, Polynomial.map_C, hv,
      Polynomial.map_pow, Polynomial.map_X,List.map_cons,List.sum_cons]

lemma map_line (e : K →+* L) (x : P) :
    (line a x).map e = line (e a) x := map_read a e _

lemma map_eval (e : K →+* L) (p : P) (x : K) :
    e (eval x (line a p)) = eval (e x) (line (e a) p) := by
  rw [← map_line,eval_map,eval₂_at_apply]

variable {a}

def chart (y : L) (q : P) (F : List P) (r : L × L) :=
  ∃ p ∈ F, ∃ u w, witness r (line y q) (line y p) u w

def room (y : L) (q : P) (F : List P) :=
  ∃ r s, det r s ≠ 0 ∧ chart y q F r ∧ chart y q F s ∧ chart y q F (r+s)

def geom (a : K) (q : P) (F : List P) : Set (Option (AlgebraicClosure K)) :=
  {t | ∃ p ∈ F, pole (uni a q) (uni a p) t}

lemma lift_ray {y : L} {q : P} {F : List P} (e : L →+* AlgebraicClosure K)
    (he : e y = algebraMap K _ a) (hq : uni a q ≠ 0) {t : Option L}
    (ht : t.map e ∈ geom a q F) {c : L} (hc : c ≠ 0) :
    chart y q F (c • ray t) := by
  have h : ∀ p, uni a p = (line y p).map e := fun p => by
    change (line a p).map (algebraMap K _) = _
    unfold line
    rw [map_read,map_read,he]
  obtain ⟨p,hp,hn,hm⟩ := ht
  rw [h q, Polynomial.map_ne_zero_iff e.injective] at hq
  rw [h p, Polynomial.map_ne_zero_iff e.injective] at hn
  refine ⟨p,hp,obtain_form hq ⟨hn,?_⟩ hc⟩
  cases t with
  | none =>
    simpa only [Option.map_none,h,natDegree_map] using hm
  | some z =>
    simpa only [Option.map_some,h,← eq_rootMultiplicity_map e.injective] using hm

omit [NumberField K] in
lemma lift_point (E : IntermediateField K (AlgebraicClosure K))
    (x : Option (AlgebraicClosure K)) (h : x.getD 0 ∈ E) :
    ∃ t : Option E, t.map E.val.toRingHom = x := by
  cases x with
  | none => exact ⟨none,rfl⟩
  | some t => exact ⟨some ⟨t,h⟩,rfl⟩

lemma acquire {q : P} {F : List P} (hl : minpoly ℚ a = pol l)
    (hq : uni a q ≠ 0) (hm : 3 ≤ (geom a q F).ncard) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (y : L),
      val y l = 0 ∧ room y q F := by
  obtain ⟨x,y,z,hx,hy,hz,u,v,w⟩ :=
    (Set.two_lt_ncard_iff (Set.finite_of_ncard_ne_zero (by omega : (geom a q F).ncard ≠ 0))).mp hm
  let T : Set (AlgebraicClosure K) := {x.getD 0,y.getD 0,z.getD 0}
  let E := IntermediateField.adjoin K T
  have : Finite T := by unfold T; infer_instance
  have : Module.Finite K E :=
    IntermediateField.finiteDimensional_adjoin (fun b _ => Algebra.IsIntegral.isIntegral b)
  have : NumberField E := NumberField.of_module_finite K E
  let b := algebraMap K E a
  let e := E.val.toRingHom
  have he : e b = algebraMap K _ a := E.val.commutes a
  obtain ⟨r,rfl'⟩ := lift_point E x (IntermediateField.subset_adjoin K T (by simp [T]))
  obtain ⟨s,sfl⟩ := lift_point E y (IntermediateField.subset_adjoin K T (by simp [T]))
  obtain ⟨t,tfl⟩ := lift_point E z (IntermediateField.subset_adjoin K T (by simp [T]))
  rw [← rfl'] at hx u v
  rw [← sfl] at hy u w
  rw [← tfl] at hz v w
  have h₁ := separate (show r ≠ s from fun eq => u (congrArg (Option.map e) eq))
  have h₂ := separate (show s ≠ t from fun eq => w (congrArg (Option.map e) eq))
  have h₃ := separate (show t ≠ r from fun eq => v (congrArg (Option.map e) eq.symm))
  refine ⟨E, inferInstance, inferInstance, b, ?_, _, _,independent h₁ h₂ h₃,
    lift_ray e he hq hx h₂,lift_ray e he hq hy h₃,?_⟩
  · change val (algebraMap K E a) l = 0
    rw [← map_val, FieldSysCommon.val, ← hl, minpoly.aeval,map_zero]
  · rw [triangle]
    exact lift_ray e he hq hz (neg_ne_zero.mpr h₁)

open Computable
open AffineParameter (num numC vn valid)

lemma present (L : Type) [Field L] [NumberField L] :
    ∃ (z : L) (m : A), valid z m := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨m,hm⟩ := rationalPoly (minpoly ℚ z)
  refine ⟨z,m,hm.symm,?_⟩
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z),hz]
  rfl

lemma extend {y : L} (ha : valid a l) (hy : val y l = 0) :
    ∃ e : K →+* L, e a = y := by
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral a) ha.2
  have hb : B.gen = a := rfl
  have h : aeval y (minpoly ℚ B.gen) = 0 := by rw [hb,ha.1]; exact hy
  exact ⟨(B.lift y h).toRingHom,B.lift_gen y h⟩

abbrev B := List A
abbrev R := A × A
abbrev Row := P × U × U
abbrev Task := A × P × List P
abbrev Plan := (A × A) × (R × R) × Row × Row × Row

def substA (b v : A) := v.foldr (fun t r => addA [t] (mulA r b)) []
def base (b : A) (p : P) : U := (univar p).map fun t => (substA b t.1,t.2)
def joinR (r s : R) : R := (addA r.1 s.1,addA r.2 s.2)
def lin (r : R) : U := [(r.1,1),(r.2,0)]
noncomputable def vec (z : L) (r : R) := (val z r.1,val z r.2)
def minus (u v : A) := addA u (mulA [-1] v)

lemma subst_eval (z : L) (b v : A) : val z (substA b v) = val (val z b) v := by
  induction v with
  | nil => simp [substA]
  | cons t u ih =>
    change val z (addA [t] (mulA (substA b u) b)) = _
    simp [val_cons,val_addA,val_mulA,ih]

lemma base_eval (z : L) (b : A) (p : P) : read z (base b p) = line (val z b) p := by
  simp only [base,line,SplitPoleTable.read,List.map_map,Function.comp_def,subst_eval]

lemma minus_eval (z : L) (u v : A) : val z (minus u v) = val z u - val z v := by
  simp [minus,val_cons,val_addA,val_mulA,sub_eq_add_neg]

lemma vec_join (z : L) (r s : R) : vec z (joinR r s) = vec z r + vec z s := by
  simp [vec,joinR,val_addA,Prod.mk_add_mk]

lemma lin_eval (z : L) (r : R) : read z (lin r) = form (vec z r) := by
  simp [lin,cons_read,form,vec]

lemma vec_onto {z : L} {m : A} (hz : valid z m) : Function.Surjective (vec z) := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := val_onto z hz.2 x
  obtain ⟨v,rfl⟩ := val_onto z hz.2 y
  exact ⟨(u,v),rfl⟩

def certify (m : A) (r : R) (q p u w : U) : Bool :=
  bif isZeroA m r.1 then (!isZeroA m r.2 && decide (height m q < height m p))
  else equal m q (prod (lin r) (prod u p ++ prod w q))

def checkRow (t : Task) (d : A × A) (r : R) (w : Row) : Bool :=
  (t.2.2.any fun p => decide (p = w.1)) &&
  certify d.1 r (base d.2 t.2.1) (base d.2 w.1) w.2.1 w.2.2

def checkDet (m : A) (r s : R) : Bool :=
  !(isZeroA m (minus (mulA r.1 s.2) (mulA s.1 r.2)))

def checkPlan (legal : A → Bool) (t : Task) (w : Plan) : Bool :=
  let d := w.1
  let r := w.2.1.1
  let s := w.2.1.2
  let u := w.2.2
  legal d.1 && (isZeroA d.1 (substA d.2 t.1) && (checkDet d.1 r s &&
    (checkRow t d r u.1 && (checkRow t d s u.2.1 && checkRow t d (joinR r s) u.2.2))))

section Certification
variable {z : L} {m : A} (hz : valid z m)
include hz

lemma certify_spec (r : R) (q p u w : U) :
    certify m r q p u w = true ↔
    witness (vec z r) (read z q) (read z p) (read z u) (read z w) := by
  unfold certify
  cases h : isZeroA m r.1 with
  | false =>
    have h₀ : val z r.1 ≠ 0 := mt (isZeroA_iff z hz.1 _).mpr (by simp [h])
    simp only [Bool.cond_false,equal_spec hz.1,prod_read,app_read,lin_eval,witness,
      show (vec z r).1 ≠ 0 from h₀,ne_eq,not_false_eq_true,false_and,true_and,false_or]
  | true =>
    have h₀ := (isZeroA_iff z hz.1 _).mp h
    simp [witness,vec,h₀,height_spec hz.1,← Bool.not_eq_true,isZeroA_iff z hz.1]

lemma row_spec (t : Task) (b : A) (r : R) (w : Row) :
    checkRow t (m,b) r w = true ↔ w.1 ∈ t.2.2 ∧
      witness (vec z r) (line (val z b) t.2.1) (line (val z b) w.1)
        (read z w.2.1) (read z w.2.2) := by
  simp [checkRow,certify_spec hz,base_eval]

lemma det_spec (r s : R) : checkDet m r s = true ↔ det (vec z r) (vec z s) ≠ 0 := by
  simp [checkDet,vec,det,← Bool.not_eq_true,isZeroA_iff z hz.1,minus_eval,val_mulA]

lemma encode_row (t : Task) (b : A) (r : R)
    (h : chart (val z b) t.2.1 t.2.2 (vec z r)) :
    ∃ w, checkRow t (m,b) r w = true := by
  obtain ⟨p,hp,u,w,h⟩ := h
  obtain ⟨i,rfl⟩ := onto z hz.2 u
  obtain ⟨j,rfl⟩ := onto z hz.2 w
  exact ⟨(p,i,j),(row_spec hz ..).mpr ⟨hp,h⟩⟩

end Certification

section Algorithms
variable {V : Type} [Primcodable V]

lemma substC : Computable₂ substA := by
  refine Computable₂.mk ?_
  exact foldC snd (const []) (addAC.comp (list_cons.comp (fst.comp snd) (const []))
    (mulAC.comp (snd.comp snd) (fst.comp fst))).to₂

lemma baseC : Computable₂ base := by
  refine Computable₂.mk ?_
  exact mapC (univarC.comp snd)
    ((substC.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂

lemma linC : Computable lin :=
  list_cons.comp (fst.pair (const 1)) (list_cons.comp (snd.pair (const 0)) (const []))

lemma minusC : Computable₂ minus := (addAC.comp fst (mulAC.comp (const [-1]) snd)).to₂

lemma joinC : Computable₂ joinR :=
  ((addAC.comp (fst.comp fst) (fst.comp snd)).pair
    (addAC.comp (snd.comp fst) (snd.comp snd))).to₂

lemma notC {f : V → Bool} (cf : Computable f) :
    Computable (fun v => !(f v)) := Primrec.not.to_comp.comp cf

lemma certC {m : V → A} {r : V → R} {q p u w : V → U} (cm : Computable m)
    (cr : Computable r) (cq : Computable q) (cp : Computable p)
    (cu : Computable u) (cw : Computable w) :
    Computable (fun v => certify (m v) (r v) (q v) (p v) (u v) (w v)) :=
  Computable.cond (isZeroAC.comp cm (fst.comp cr))
    (bothC (notC (isZeroAC.comp cm (snd.comp cr)))
      (Primrec.nat_lt.decide.to_comp.comp (heightC.comp cm cq) (heightC.comp cm cp)))
    (eqC cm cq (prodC.comp (linC.comp cr) (list_append.comp
      (prodC.comp cu cp) (prodC.comp cw cq))))

lemma rowC {t : V → Task} {d : V → A × A} {r : V → R} {w : V → Row}
    (ct : Computable t) (cd : Computable d) (cr : Computable r) (cw : Computable w) :
    Computable (fun v => checkRow (t v) (d v) (r v) (w v)) :=
  bothC (anyC (snd.comp (snd.comp ct))
    (Primrec.eq.decide.to_comp.comp snd (fst.comp (cw.comp fst))).to₂)
    (certC (fst.comp cd) cr (baseC.comp (snd.comp cd) (fst.comp (snd.comp ct)))
      (baseC.comp (snd.comp cd) (fst.comp cw)) (fst.comp (snd.comp cw)) (snd.comp (snd.comp cw)))

lemma detC {m : V → A} {r s : V → R} (cm : Computable m)
    (cr : Computable r) (cs : Computable s) :
    Computable (fun v => checkDet (m v) (r v) (s v)) := by
  have h := isZeroAC.comp cm (minusC.comp (mulAC.comp (fst.comp cr) (snd.comp cs))
    (mulAC.comp (fst.comp cs) (snd.comp cr)))
  exact notC h

lemma planC {f : A → Bool} (cf : Computable f) : Computable₂ (checkPlan f) := by
  have d : Computable (fun v : Task × Plan => v.2.1) := fst.comp snd
  have r : Computable (fun v : Task × Plan => v.2.2.1.1) := fst.comp (fst.comp (snd.comp snd))
  have s : Computable (fun v : Task × Plan => v.2.2.1.2) := snd.comp (fst.comp (snd.comp snd))
  have u : Computable (fun v : Task × Plan => v.2.2.2) := snd.comp (snd.comp snd)
  refine Computable₂.mk ?_
  exact bothC (cf.comp (fst.comp d)) (bothC
    (isZeroAC.comp (fst.comp d) (substC.comp (snd.comp d) (fst.comp fst)))
    (bothC (detC (fst.comp d) r s) (bothC (rowC fst d r (fst.comp u))
      (bothC (rowC fst d s (fst.comp (snd.comp u)))
        (rowC fst d (joinC.comp r s) (snd.comp (snd.comp u)))))))

end Algorithms

def genuine (z : L) (t : Task) (w : Plan) :=
  valid z w.1.1 ∧ val (val z w.1.2) t.1 = 0 ∧
  det (vec z w.2.1.1) (vec z w.2.1.2) ≠ 0 ∧
  checkRow t w.1 w.2.1.1 w.2.2.1 = true ∧
  checkRow t w.1 w.2.1.2 w.2.2.2.1 = true ∧
  checkRow t w.1 (joinR w.2.1.1 w.2.1.2) w.2.2.2.2 = true

lemma validate {f : A → Bool}
    (hf : ∀ m, f m = true ↔ ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L), valid z m)
    (t : Task) (w : Plan) : checkPlan f t w = true ↔
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L), genuine z t w := by
  simp only [checkPlan,Bool.and_eq_true,hf]
  constructor
  · rintro ⟨⟨L,i,j,z,hz⟩,h₀,h₁,h⟩
    rw [isZeroA_iff z hz.1,subst_eval] at h₀
    exact ⟨L,i,j,z,hz,h₀,(det_spec hz ..).mp h₁,h⟩
  · rintro ⟨L,i,j,z,hz,h₀,h₁,h⟩
    refine ⟨⟨L,i,j,z,hz⟩,?_,(det_spec hz ..).mpr h₁,h⟩
    rw [isZeroA_iff z hz.1,subst_eval,h₀]

def many (a : K) (q : P) (F : List P) :=
  uni a q ≠ 0 ∧ 3 ≤ (geom a q F).ncard

theorem findPlan :
    ∃ f : Task →. Plan, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K)
      (l : A), valid a l → ∀ q F, many a q F → ∃ w ∈ f (l,q,F),
        ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L), genuine z (l,q,F) w := by
  obtain ⟨f,cf,hf⟩ := ReducedJointSplit.valid_test
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search (planC cf)
  refine ⟨g,cg,?_⟩
  intro K _ _ a l ha q F hm
  have ex : ∃ w, checkPlan f (l,q,F) w = true := by
    obtain ⟨L,i,j,y,h₀,r,s,hd,hr,hs,h⟩ := acquire ha.1 hm.1 hm.2
    obtain ⟨z,m,hz⟩ := present L
    obtain ⟨b,rfl⟩ := val_onto z hz.2 y
    obtain ⟨u,rfl⟩ := vec_onto hz r
    obtain ⟨v,rfl⟩ := vec_onto hz s
    obtain ⟨w₁,h₁⟩ := encode_row hz (l,q,F) b u hr
    obtain ⟨w₂,h₂⟩ := encode_row hz (l,q,F) b v hs
    rw [← vec_join] at h
    obtain ⟨w₃,h₃⟩ := encode_row hz (l,q,F) b _ h
    exact ⟨((m,b),(u,v),w₁,w₂,w₃),(validate hf ..).mpr ⟨L,i,j,z,hz,h₀,hd,h₁,h₂,h₃⟩⟩
  obtain ⟨w,hw,h⟩ := hg _ ex
  exact ⟨w,hw,(validate hf ..).mp h⟩


/-- The total inverse convention keeps the support finite even if a
    coefficient vanishes or if a candidate is the point at infinity. -/
lemma inverseProgram :
    ∃ f : A → A → A, Computable₂ f ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : L) (m : A), valid z m → ∀ x, val z (f m x) = (val z x)⁻¹ := by
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  refine ⟨fun m x => bif isZeroA m x then [] else f (m,x),
    Computable.cond isZeroAC (const []) cf,?_⟩
  intro L _ _ z m hz x
  dsimp only
  cases h : isZeroA m x with
  | true => simp [(isZeroA_iff z hz.1 x).mp h]
  | false =>
    have hn : val z x ≠ 0 := mt (isZeroA_iff z hz.1 _).mpr (by simp [h])
    exact eq_inv_of_mul_eq_one_right (hf L z m hz x hn).1

def stable (z : L) (v : FinitePlace L) (c : B) :=
  ∀ x ∈ c, regular v (val z x)

def cleared (z : L) (c : B) (n : ℕ) :=
  0 < n ∧ ∀ v : FinitePlace L, v (n : L) = 1 → stable z v c

lemma clearAll :
    ∃ f : A × B →. ℕ, Partrec f ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : L) (m : A), valid z m → ∀ c, ∃ n ∈ f (m,c), cleared z c n := by
  obtain ⟨test,ct,ht⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨inv,ci,hi⟩ := inverseProgram
  let ok (d : A × ℕ) (x : A) := test (d.1,mulA (num d.2) x)
  have co : Computable₂ ok :=
    (ct.comp ((fst.comp fst).pair (mulAC.comp (numC.comp (snd.comp fst)) snd))).to₂
  let testAll (u : A × B) (n : ℕ) :=
    decide (0 < n) && u.2.all fun x => ok (u.1,n) x && ok (u.1,n) (inv u.1 x)
  have ca : Computable₂ testAll := by
    have d : Computable (fun p : (A × B) × ℕ => (p.1.1,p.2)) := (fst.comp fst).pair snd
    refine Computable₂.mk ?_
    exact bothC (Primrec.nat_lt.decide.to_comp.comp (const 0) snd)
      (allC (snd.comp fst) (bothC (co.comp (d.comp fst) snd)
        (co.comp (d.comp fst) (ci.comp (fst.comp (d.comp fst)) snd))).to₂)
  obtain ⟨f,cf,hf⟩ := FieldSysCommon.search ca
  refine ⟨f,cf,?_⟩
  intro L _ _ z m hz c
  have ho (n : ℕ) (x : A) : ok (m,n) x = true ↔ IsIntegral ℤ ((n:L)*val z x) := by
    apply (ht L z m hz (mulA (num n) x)).trans
    change IsIntegral ℤ (val z (mulA (num n) x)) ↔ _
    rw [val_mulA,vn]
  have ex : ∃ n, testAll (m,c) n = true := by
    classical
    obtain ⟨n,hn,h⟩ := AffineParameter.allInt
      ((c.map (val z)) ++ c.map (fun x => (val z x)⁻¹)).toFinset
    refine ⟨n,?_⟩
    simp only [testAll,Bool.and_eq_true,List.all_eq_true,ho,hi L z m hz,decide_eq_true_eq]
    exact ⟨hn, fun x hx => ⟨h _ (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map_of_mem hx))),
      h _ (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hx)))⟩⟩
  obtain ⟨n,hn,h⟩ := hf _ ex
  simp only [testAll,Bool.and_eq_true,List.all_eq_true,ho,hi L z m hz,decide_eq_true_eq] at h
  refine ⟨n,hn,h.1,?_⟩
  intro v hv x hx
  have step {y : L} (hy : IsIntegral ℤ ((n:L)*y)) : v y ≤ 1 := by
    simpa only [map_mul,hv,one_mul] using (ClearByPowers.integral_iff _).mp hy v
  exact ⟨step (h.2 x hx).1,step (h.2 x hx).2⟩

def raw (u : U) : B := u.map Prod.fst
def dataRow (q : P) (d : A × A) (r : R) (w : Row) : B :=
  let p := base d.2 w.1
  r.1 :: r.2 :: atIndex (height d.1 p) p ::
    (raw (base d.2 q) ++ (raw p ++ (raw w.2.1 ++ raw w.2.2)))

def supportList (s : B) (q : P) (w : Plan) : B :=
  s.map (substA w.1.2) ++ (dataRow q w.1 w.2.1.1 w.2.2.1 ++
    (dataRow q w.1 w.2.1.2 w.2.2.2.1 ++
    dataRow q w.1 (joinR w.2.1.1 w.2.1.2) w.2.2.2.2))

lemma rawC : Computable raw := mapC Computable.id (fst.comp snd).to₂

lemma dataC {V : Type} [Primcodable V] {q : V → P} {d : V → A × A} {r : V → R} {w : V → Row}
    (cq : Computable q) (cd : Computable d) (cr : Computable r) (cw : Computable w) :
    Computable (fun v => dataRow (q v) (d v) (r v) (w v)) := by
  have p := baseC.comp (snd.comp cd) (fst.comp cw)
  exact list_cons.comp (fst.comp cr) (list_cons.comp (snd.comp cr)
    (list_cons.comp (atIndexC.comp (heightC.comp (fst.comp cd) p) p)
      (list_append.comp (rawC.comp (baseC.comp (snd.comp cd) cq))
        (list_append.comp (rawC.comp p) (list_append.comp (rawC.comp (fst.comp (snd.comp cw)))
          (rawC.comp (snd.comp (snd.comp cw))))))))

lemma supportC : Computable (fun v : B × P × Plan => supportList v.1 v.2.1 v.2.2) := by
  have d : Computable (fun v : B × P × Plan => v.2.2.1) := fst.comp (snd.comp snd)
  have r : Computable (fun v : B × P × Plan => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have u : Computable (fun v : B × P × Plan => v.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  exact list_append.comp (mapC fst (substC.comp (snd.comp (d.comp fst)) snd).to₂)
    (list_append.comp (dataC (fst.comp snd) d (fst.comp r) (fst.comp u))
      (list_append.comp (dataC (fst.comp snd) d (snd.comp r) (fst.comp (snd.comp u)))
        (dataC (fst.comp snd) d (joinC.comp (fst.comp r) (snd.comp r)) (snd.comp (snd.comp u)))))

lemma stable_raw {z : L} {v : FinitePlace L} {p : U} (h : stable z v (raw p)) :
    safe v (read z p) :=
  safe_read v (fun t ht => (h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)).1)

lemma stable_app (z : L) (v : FinitePlace L) (p q : B) :
    stable z v (p ++ q) ↔ stable z v p ∧ stable z v q := by
  simp only [stable,List.forall_mem_append]

lemma stable_cons (z : L) (v : FinitePlace L) (x : A) (p : B) :
    stable z v (x :: p) ↔ regular v (val z x) ∧ stable z v p :=
  List.forall_mem_cons


open Classical
open QuotientCover (normRing)
open ResidueCode (S)

def fits (a : K) (s : B) (q : P) (F : List P) (x : K) :=
  eval x (line a q) ≠ 0 ∧ ∀ p ∈ F, eval x (line a p) / eval x (line a q) ∈ normRing (S a s)

def answerSet (a : K) (s : B) (q : P) (F : List P) (D : B) (x : K) :=
  x ∉ D.map (val a) ∧ fits a s q F x

lemma control {z : L} {b : A} {s : B} (e : K →+* L) (he : e a = val z b)
    (v : FinitePlace L) (hv : stable z v (s.map (substA b))) {x : K}
    (hx : x ∈ normRing (S a s)) : v (e x) ≤ 1 := by
  refine Algebra.adjoin_induction (p := fun t _ => v (e t) ≤ 1) ?_ ?_ ?_ ?_ hx
  · intro t ht
    rcases ht with h | h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      rw [map_val,he,← subst_eval]
      exact (hv _ (List.mem_map_of_mem hy)).1
    · exact (ClearByPowers.integral_iff _).mp
        (IsIntegral.map_of_comp_eq (RingHom.id ℤ) e (by ext; simp) h) v
  · intro t
    change v (e (t:K)) ≤ 1
    rw [map_intCast]
    exact (ClearByPowers.integral_iff _).mp (isIntegral_intCast t) v
  · intro i j _ _ hi hj
    rw [map_add]
    exact (v.add_le ..).trans (max_le hi hj)
  · intro i j _ _ hi hj
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg v _) hi).trans hj

def tall (n : ℕ) (x : L) (r : L × L) :=
  sectionAt r x ≠ 0 ∧ ∀ v : FinitePlace L, v (n:L) = 1 →
    v (sectionAt r x) = max 1 (v x)

lemma row_height {z : L} {b m : A} {s : B} {q : P} {F : List P} {r : R}
    {w : Row} {x : K} {n : ℕ} (hz : valid z m) (e : K →+* L)
    (he : e a = val z b) (hr : checkRow (l,q,F) (m,b) r w = true)
    (hc : ∀ v : FinitePlace L, v (n:L) = 1 →
      stable z v (s.map (substA b)) ∧ stable z v (dataRow q (m,b) r w))
    (hx : fits a s q F x) : tall n (e x) (vec z r) := by
  obtain ⟨hp,hw⟩ := (row_spec hz _ _ _ _).mp hr
  change w.1 ∈ F at hp
  change witness _ (line (val z b) q) _ _ _ at hw
  have hq : eval (e x) (line (val z b) q) ≠ 0 := by
    rw [← he,← map_eval]
    exact fun h => hx.1 (e.injective (h.trans (map_zero e).symm))
  refine ⟨section_ne hw hq,?_⟩
  intro v hv
  obtain ⟨hs,hc⟩ := hc v hv
  have h := control e he v hs (hx.2 _ hp)
  rw [map_div₀,map_eval,map_eval,he] at h
  simp only [dataRow,stable_cons,stable_app,height_spec hz.1,coeff_read,coeff_natDegree] at hc
  obtain ⟨h₁,h₂,h₃,hq',hp',hu,hw'⟩ := hc
  have sq := stable_raw hq'
  have sp := stable_raw hp'
  rw [base_eval] at h₃ sq sp
  exact section_size v hw hq h h₁ h₂ h₃ sq sp (stable_raw hu) (stable_raw hw')

def isU (d x : L) := x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ (d^n*x)) ∧
  ∃ n : ℕ, IsIntegral ℤ (d^n*x⁻¹)

lemma tall_ratio {n : ℕ} (hn : 0 < n) {x : L} {r s : L × L}
    (hr : tall n x r) (hs : tall n x s) :
    isU (n : L) (sectionAt r x / sectionAt s x) := by
  apply (Conjectures.CenterManuscripts.UnitPlaceCriterion L n hn _).mpr
  refine ⟨div_ne_zero hr.1 hs.1,?_⟩
  intro v hv
  rw [map_div₀,hr.2 v hv,hs.2 v hv,div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _)))]

lemma reduce_to_units {z : L} {s : B} {q : P} {F : List P} {x : K} {w : Plan}
    {n : ℕ} (ha : valid a l) (hw : genuine z (l,q,F) w)
    (hc : cleared z (supportList s q w) n) (hx : fits a s q F x) :
    ∃ (e : K →+* L) (t : L), isU (n:L) t ∧ isU (n:L) (1-t) ∧
      let r := vec z w.2.1.1
      let u := vec z (joinR w.2.1.1 w.2.1.2)
      (t*u.2-r.2)*(r.1-t*u.1)⁻¹ = e x := by
  obtain ⟨hz,hb,hd,h₁,h₂,h₃⟩ := hw
  obtain ⟨e,he⟩ := extend ha hb
  obtain ⟨hn,hc⟩ := hc
  simp only [supportList,stable_app] at hc
  have hr := row_height hz e he h₁ (n := n) (fun v hv => ⟨(hc v hv).1,(hc v hv).2.1⟩) hx
  have hs := row_height hz e he h₂ (n := n) (fun v hv => ⟨(hc v hv).1,(hc v hv).2.2.1⟩) hx
  have hu := row_height hz e he h₃ (n := n) (fun v hv => ⟨(hc v hv).1,(hc v hv).2.2.2⟩) hx
  rw [vec_join] at hu
  let r := vec z w.2.1.1
  let y := vec z w.2.1.2
  refine ⟨e,_,tall_ratio hn hr hu,?_,?_⟩
  · have h : 1 - sectionAt r (e x) / sectionAt (r+y) (e x) =
        sectionAt y (e x) / sectionAt (r+y) (e x) := by
      rw [one_sub_div hu.1]
      congr 1
      simp [sectionAt,add_mul]
      ring
    rw [h]
    exact tall_ratio hn hs hu
  · dsimp only
    rw [vec_join]
    exact (recover hd hu.1 _ rfl).2


section Descent
open RootC (roots passes passes_spec passesC)

omit [NumberField K] [NumberField L] in
lemma down (e : K →+* L) (x : K) (n : ℕ) (hx : roots (e x) n) : roots x n := by
  obtain ⟨p,hp,hd,hb,he⟩ := hx
  refine ⟨p,hp,hd,hb,e.injective ?_⟩
  rw [map_zero]
  change aeval (e.toIntAlgHom x) p = 0 at he
  rw [aeval_algHom] at he
  exact he

lemma bounded (x : K) : ∃ n, roots x n := by
  obtain ⟨p,hp,he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsAlgebraic.of_finite ℚ x)
  refine ⟨max p.natDegree (p.support.sup (fun i => (p.coeff i).natAbs)),
    p,hp,le_max_left ..,?_,he⟩
  intro j
  apply le_max_of_le_right
  by_cases h : p.coeff j = 0
  · simp [h]
  · exact Finset.le_sup (f := fun i => (p.coeff i).natAbs) (mem_support_iff.mpr h)

omit [NumberField K] in
lemma widen {x : K} {m n : ℕ} (h : roots x m) (le : m ≤ n) : roots x n := by
  obtain ⟨f,hf,hd,hb,he⟩ := h
  exact ⟨f,hf,hd.trans le,fun j => (hb j).trans le,he⟩

lemma all_bounded (s : List K) : ∃ n, ∀ x ∈ s, roots x n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := bounded x
    exact ⟨max m n,List.forall_mem_cons.mpr
      ⟨widen hn (le_max_right ..),fun y hy => widen (hm y hy) (le_max_left ..)⟩⟩

theorem boundProgram :
    ∃ f : A × B →. ℕ, Partrec f ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : L) (m : A), valid z m → ∀ c : B, ∃ n ∈ f (m,c),
        ∀ x ∈ c.map (val z), roots x n := by
  let test (t : A × B) (n : ℕ) := t.2.all (passes t.1 n)
  have ct : Computable₂ test := by
    refine Computable₂.mk ?_
    exact allC (snd.comp fst) (passesC.comp ((fst.comp (fst.comp fst)).pair
      ((snd.comp fst).pair snd))).to₂
  obtain ⟨f,cf,hf⟩ := FieldSysCommon.search ct
  refine ⟨f,cf,?_⟩
  intro L _ _ z m hz c
  have spec (n : ℕ) : test (m,c) n = true ↔ ∀ x ∈ c.map (val z), roots x n := by
    simp [test,passes_spec z hz.1]
  obtain ⟨k,hk⟩ := all_bounded (c.map (val z))
  obtain ⟨n,hn,h⟩ := hf (m,c) ⟨k,(spec k).mpr hk⟩
  exact ⟨n,hn,(spec n).mp h⟩

def undo (inv : A → A → A) (w : Plan) (t : A) : A :=
  let r := w.2.1.1
  let u := joinR r w.2.1.2
  mulA (minus (mulA t u.2) r.2) (inv w.1.1 (minus r.1 (mulA t u.1)))

lemma undoC {inv : A → A → A} (ci : Computable₂ inv) : Computable₂ (undo inv) := by
  have r : Computable (fun v : Plan × A => v.1.2.1.1) := fst.comp (fst.comp (snd.comp fst))
  have u := joinC.comp r (snd.comp (fst.comp (snd.comp fst)))
  refine Computable₂.mk ?_
  exact mulAC.comp (minusC.comp (mulAC.comp snd (snd.comp u)) (snd.comp r))
    (ci.comp (fst.comp (fst.comp fst)) (minusC.comp (fst.comp r) (mulAC.comp snd (fst.comp u))))

def UnitLists := ∃ f : A × A →. B, Partrec f ∧
  ∀ (L : Type) [Field L] [NumberField L] (z : L) (m d : A), valid z m →
    val z d ≠ 0 → IsIntegral ℤ (val z d) →
    ∃ c ∈ f (m,d), (c.map (val z)).Nodup ∧
      ∀ x : L, x ∈ c.map (val z) ↔ isU (val z d) x ∧ isU (val z d) (1-x)

theorem prepareUnits (H : UnitLists) :
    ∃ f : A × B →. B, Partrec f ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : L) (m : A) (s : B), valid z m →
      ∃ c ∈ f (m,s), ∃ n, cleared z s n ∧
        ∀ t : L, t ∈ c.map (val z) ↔ isU (n:L) t ∧ isU (n:L) (1-t) := by
  obtain ⟨g,cg,hg⟩ := H
  obtain ⟨d,cd,hd⟩ := clearAll
  let units (v : A × B) := (d v).bind fun n => g (v.1,num n)
  have cu : Partrec units := cd.bind (cg.comp ((fst.comp fst).pair (numC.comp snd))).to₂
  refine ⟨units,cu,?_⟩
  intro L _ _ z m s hz
  obtain ⟨n,hn,hc⟩ := hd L z m hz s
  have h₀ : val z (num n) ≠ 0 := by rw [vn]; exact_mod_cast hc.1.ne'
  have h₁ : IsIntegral ℤ (val z (num n)) := by rw [vn]; exact isIntegral_natCast n
  obtain ⟨c,hc',_,h⟩ := hg L z m (num n) hz h₀ h₁
  simp only [vn] at h
  exact ⟨c,Part.mem_bind_iff.mpr ⟨n,hn,hc'⟩,n,hc,h⟩

def toUnits (v : B × P × Plan) : A × B :=
  (v.2.2.1.1,supportList v.1 v.2.1 v.2.2)
lemma toUnitsC : Computable toUnits :=
  (fst.comp (fst.comp (snd.comp snd))).pair supportC

theorem candidates (H : UnitLists) :
    ∃ f : B × P × Plan →. B, Partrec f ∧ ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] (a : K) (z : L) (l : A) (s : B) (q : P) (F : List P)
      (w : Plan), valid a l → genuine z (l,q,F) w →
      ∃ c ∈ f (s,q,w), ∀ x, fits a s q F x → ∃ e : K →+* L, e x ∈ c.map (val z) := by
  obtain ⟨units,cu,hu⟩ := prepareUnits H
  obtain ⟨inv,ci,hi⟩ := inverseProgram
  have w : Computable (fun v : B × P × Plan => v.2.2) := snd.comp snd
  have cm : Computable₂ (fun v : B × P × Plan => fun c : B => c.map (undo inv v.2.2)) := by
    refine Computable₂.mk ?_
    exact mapC snd ((undoC ci).comp (w.comp (fst.comp fst)) snd).to₂
  refine ⟨_,(cu.comp toUnitsC).map cm,?_⟩
  intro K L _ _ _ _ a z l s q F w ha hw
  obtain ⟨c,hmem,n,hc,h⟩ := hu L z w.1.1 (supportList s q w) hw.1
  refine ⟨c.map (undo inv w), Part.mem_map (List.map (undo inv w)) hmem,?_⟩
  intro x hx
  obtain ⟨e,t,ht,hu,he⟩ := reduce_to_units ha hw hc hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ((h t).mpr ⟨ht,hu⟩)
  refine ⟨e,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩⟩
  simp only [undo,val_mulA,minus_eval,hi L z _ hw.1]
  exact he

theorem boundOverPlan (H : UnitLists) :
    ∃ f : B × P × Plan →. ℕ, Partrec f ∧ ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] (a : K) (z : L) (l : A) (s : B) (q : P) (F : List P)
      (w : Plan), valid a l → genuine z (l,q,F) w →
      ∃ n ∈ f (s,q,w), ∀ x, fits a s q F x → roots x n := by
  obtain ⟨f,cf,hf⟩ := candidates H
  obtain ⟨g,cg,hg⟩ := boundProgram
  have cm : Computable (fun v : B × P × Plan => v.2.2.1.1) :=
    fst.comp (fst.comp (snd.comp snd))
  refine ⟨_,cf.bind (cg.comp ((cm.comp fst).pair snd)).to₂,?_⟩
  intro K L _ _ _ _ a z l s q F w ha hw
  obtain ⟨c,hc,h⟩ := hf K L a z l s q F w ha hw
  obtain ⟨n,hn,hb⟩ := hg L z w.1.1 hw.1 c
  refine ⟨n,Part.mem_bind_iff.mpr ⟨c,hc,hn⟩,fun x hx => ?_⟩
  obtain ⟨e,he⟩ := h x hx
  exact down e x n (hb _ he)

abbrev Job := A × B × P × List P × B

def jobTask (v : Job) : Task := (v.1,v.2.2.1,v.2.2.2.1)
lemma jobC : Computable jobTask :=
  fst.pair ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))

theorem globalBound (H : UnitLists) :
    ∃ f : Job →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ s q F D, many a q F →
      ∃ n ∈ f (l,s,q,F,D), ∀ x, fits a s q F x → roots x n := by
  obtain ⟨f,cf,hf⟩ := findPlan
  obtain ⟨g,cg,hg⟩ := boundOverPlan H
  have pack : Computable (fun t : Job × Plan => (t.1.2.1,t.1.2.2.1,t.2)) :=
    (fst.comp (snd.comp fst)).pair ((fst.comp (snd.comp (snd.comp fst))).pair snd)
  refine ⟨_,(cf.comp jobC).bind (cg.comp pack).to₂,?_⟩
  intro K _ _ a l ha s q F D hm
  obtain ⟨w,hw,L,i,j,z,hz⟩ := hf K a l ha q F hm
  obtain ⟨n,hn,h⟩ := hg K L a z l s q F w ha hz
  exact ⟨n,Part.mem_bind_iff.mpr ⟨w,hw,hn⟩,h⟩

theorem finiteTable (H : UnitLists) :
    ∃ f : Job →. B, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ s q F D, many a q F →
      ∃ c ∈ f (l,s,q,F,D), (c.map (val a)).Nodup ∧
        ∀ x, fits a s q F x → x ∈ c.map (val a) := by
  obtain ⟨f,cf,hf⟩ := globalBound H
  obtain ⟨g,cg,hg⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  have pack : Computable (fun t : Job × ℕ => (t.1.1,t.2)) := (fst.comp fst).pair snd
  refine ⟨_,cf.bind (cg.comp pack).to₂,?_⟩
  intro K _ _ a l ha s q F D hm
  obtain ⟨n,hn,h⟩ := hf K a l ha s q F D hm
  obtain ⟨c,hc,hnd,hc'⟩ := hg K a l ha n
  exact ⟨c,Part.mem_bind_iff.mpr ⟨n,hn,hc⟩,hnd,fun x hx => (hc' x).mpr (h x hx)⟩

end Descent

open RepTest

section Filter

variable {V : Type} [Primcodable V]

/-- A partially computable predicate that is defined throughout the input list
    suffices to return the exact sublist, in order. -/
def chooseList (test : V × A →. Bool) (u : V) (w : B) (n : ℕ) : Part B :=
  Nat.rec (motive := fun _ => Part B) (Part.some [])
    (fun i r => r.bind fun l => (test (u,w.getD i [])).map fun b =>
      bif b then l ++ [w.getD i []] else l) n

lemma chooseP {test : V × A →. Bool} (ct : Partrec test) :
    Partrec (fun u : V × B => chooseList test u.1 u.2 u.2.length) := by
  let item (t : (V × B) × ℕ × B) := t.1.2.getD t.2.1 []
  have ci : Computable item :=
    (Primrec.list_getD []).to_comp.comp (snd.comp fst) (fst.comp snd)
  have step : Partrec₂ (fun u : V × B => fun v : ℕ × B =>
      (test (u.1,u.2.getD v.1 [])).map fun b =>
        bif b then v.2 ++ [u.2.getD v.1 []] else v.2) := by
    have cw : Computable (fun t : ((V × B) × ℕ × B) × Bool => t.1.2.2) :=
      snd.comp (snd.comp fst)
    exact ((ct.comp ((fst.comp fst).pair ci)).map (Computable.cond snd
      (list_append.comp cw (list_cons.comp (ci.comp fst) (const []))) cw).to₂).to₂
  exact Partrec.nat_rec (list_length.comp snd) (Partrec.const' (Part.some [])) step

omit [Primcodable V] in
lemma choose_spec {test : V × A →. Bool} {u : V} (w : B) (Q : A → Prop)
    (ht : ∀ x, reflectsP (test (u,x)) (Q x)) (n : ℕ) (hn : n ≤ w.length) :
    (w.take n).filter (fun x => decide (Q x)) ∈ chooseList test u w n := by
  induction n with
  | zero => exact Part.mem_some _
  | succ n ih =>
    have h : n < w.length := hn
    obtain ⟨b,hb,he⟩ := ht w[n]
    have hi : w.getD n [] = w[n] := by simp [h]
    rw [List.take_succ_eq_append_getElem h,List.filter_append]
    change _ ∈ (chooseList test u w n).bind _
    refine Part.mem_bind_iff.mpr ⟨_,ih h.le,?_⟩
    rw [hi]
    refine (Part.mem_map_iff _).mpr ⟨b,hb,?_⟩
    cases b <;> simp [← he]

end Filter


section Decision
open AffineParameter (enlarge enlargeC clearProgram extRing)

lemma normProgram :
    ∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ (s : B) (x : A),
      reflectsP (f (l,s,x)) (val a x ∈ normRing (S a s)) := by
  obtain ⟨g,cg,hg⟩ := Conjectures.CenterManuscripts.SubringNormalizationTest
  obtain ⟨d,cd,hd⟩ := clearProgram
  have u : Computable (fun v : A × B × A => (v.1,v.2.1,([] : List P),([] : B))) :=
    fst.pair ((fst.comp snd).pair (const ([],[])))
  have v : Computable (fun t : (A × B × A) × ℕ =>
      (t.1.1,enlarge t.1.2.1 t.2,t.1.2.2)) := (fst.comp fst).pair
    ((enlargeC.comp (fst.comp (snd.comp fst)) snd).pair (snd.comp (snd.comp fst)))
  refine ⟨_,(cd.comp u).bind (cg.comp v).to₂,?_⟩
  intro K _ _ a l ha s x
  obtain ⟨n,hn,h⟩ := hd K a l ha s [] []
  obtain ⟨ht,he⟩ := extRing a l ha s [] n h
  obtain ⟨b,hb,hb'⟩ := hg K a l ha (enlarge s n) ht x
  rw [← he]
  exact ⟨b,Part.mem_bind_iff.mpr ⟨n,hn,hb⟩,hb'⟩

def atX (x : A) (p : P) := evalPolyA p x []
lemma atXC : Computable₂ atX :=
  (evalPolyAC.comp (fst.pair (const [])) snd).to₂

lemma atX_val (a : K) (x : A) (p : P) :
    val a (atX x p) = eval (val a x) (line a p) := by
  rw [atX,val_evalPolyA,empty,line_eval]

def presentX (t : Job × A) : Bool :=
  !(t.1.2.2.2.2.any fun y => isZeroA t.1.1 (minus t.2 y)) &&
    !isZeroA t.1.1 (atX t.2 t.1.2.2.1)

lemma presentXC : Computable presentX := by
  have cl : Computable (fun t : Job × A => t.1.1) := fst.comp fst
  have cq : Computable (fun t : Job × A => t.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have cd : Computable (fun t : Job × A => t.1.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  exact bothC (notC (anyC cd (isZeroAC.comp (cl.comp fst)
    (minusC.comp (snd.comp fst) snd)).to₂)) (notC (isZeroAC.comp cl (atXC.comp snd cq)))

lemma presentX_spec (ha : valid a l) (s : B) (q : P) (F : List P) (D : B) (x : A) :
    presentX ((l,s,q,F,D),x) = true ↔
      val a x ∉ D.map (val a) ∧ eval (val a x) (line a q) ≠ 0 := by
  simp only [presentX,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,isZeroA_iff a ha.1,
    minus_eval,sub_eq_zero,List.mem_map,atX_val]
  exact and_congr_left' (not_congr (exists_congr fun y => and_congr_right fun _ => eq_comm))

def fraction (inv : A → A → A) (t : Job × A) (p : P) :=
  mulA (atX t.2 p) (inv t.1.1 (atX t.2 t.1.2.2.1))

lemma fractionC {inv : A → A → A} (ci : Computable₂ inv) : Computable₂ (fraction inv) := by
  have cl : Computable (fun t : Job × A => t.1.1) := fst.comp fst
  have cq : Computable (fun t : Job × A => t.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  refine Computable₂.mk ?_
  exact mulAC.comp (atXC.comp (snd.comp fst) snd)
    (ci.comp (cl.comp fst) (atXC.comp (snd.comp fst) (cq.comp fst)))

def rowInput (inv : A → A → A) (v : (Job × A) × P) : A × B × A :=
  (v.1.1.1,v.1.1.2.1,fraction inv v.1 v.2)

lemma rowInputC {inv : A → A → A} (ci : Computable₂ inv) : Computable (rowInput inv) :=
  (fst.comp (fst.comp fst)).pair ((fst.comp (snd.comp (fst.comp fst))).pair
    ((fractionC ci).comp fst snd))

def rows (t : Job × A) := t.1.2.2.2.1

theorem decision :
    ∃ f : Job × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ s q F D x,
      reflectsP (f ((l,s,q,F,D),x)) (answerSet a s q F D (val a x)) := by
  obtain ⟨g,cg,hg⟩ := normProgram
  obtain ⟨inv,ci,hi⟩ := inverseProgram
  have cr : Computable rows := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have test := allP cr (cg.comp (rowInputC ci))
  refine ⟨_,bothP presentXC.partrec test,?_⟩
  intro K _ _ a l ha s q F D x
  unfold answerSet fits
  rw [← and_assoc]
  apply both_ok
  · exact ⟨_,Part.mem_some _,(presentX_spec ha s q F D x)⟩
  · apply all_ok (P := fun p =>
      eval (val a x) (line a p) / eval (val a x) (line a q) ∈ normRing (S a s))
    intro p _
    obtain ⟨b,hb,h⟩ := hg K a l ha s (fraction inv ((l,s,q,F,D),x) p)
    refine ⟨b,hb,h.trans ?_⟩
    simp only [fraction,val_mulA,atX_val,hi K a l ha,div_eq_mul_inv]

end Decision

theorem solve (H : UnitLists) :
    ∃ f : Job →. B, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ s q F D, many a q F →
      ∃ c ∈ f (l,s,q,F,D), (c.map (val a)).Nodup ∧
        ∀ x, x ∈ c.map (val a) ↔ answerSet a s q F D x := by
  obtain ⟨f,cf,hf⟩ := finiteTable H
  obtain ⟨g,cg,hg⟩ := decision
  refine ⟨_,cf.bind (chooseP cg).to₂,?_⟩
  intro K _ _ a l ha s q F D hm
  obtain ⟨w,hw,hnd,h⟩ := hf K a l ha s q F D hm
  let Q := fun x : A => answerSet a s q F D (val a x)
  have hd := choose_spec w Q (hg K a l ha s q F D) w.length le_rfl
  rw [List.take_length] at hd
  refine ⟨w.filter (fun x => decide (Q x)),Part.mem_bind_iff.mpr ⟨w,hw,hd⟩,
    (List.filter_sublist.map _).nodup hnd,?_⟩
  intro x
  constructor
  · intro he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · intro hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (h x hx.2)
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true hx⟩,rfl⟩

abbrev Result := Option B × A

theorem finish (H : UnitLists) :
    ∃ f : Job →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), valid a l → ∀ s q F D, many a q F →
      ∃ c : B, (some c,[]) ∈ f (l,s,q,F,D) ∧ (c.map (val a)).Nodup ∧
        ∀ x, x ∈ c.map (val a) ↔ answerSet a s q F D x := by
  obtain ⟨f,cf,hf⟩ := solve H
  have wrap : Computable₂ (fun _ : Job => fun c : B => (some c,([] : A))) :=
    ((option_some.comp snd).pair (const [])).to₂
  refine ⟨_,cf.map wrap,?_⟩
  intro K _ _ a l ha s q F D hm
  obtain ⟨w,hw,h⟩ := hf K a l ha s q F D hm
  exact ⟨w,Part.mem_map (fun c => (some c,([] : A))) hw,h⟩

end PoleCharts

namespace Twin
open FieldSysCommon Polynomial SplitPoleTable SplitCoordinates NumberField
open scoped nonZeroDivisors Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {l m : A} {a : K} {z : L} {q : P} {F : List P} {inv : Inv}

section Descent
omit [NumberField L]
abbrev Lattice (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

def hull (R : Subalgebra ℤ K) (e : K →+* L) (y : L) :=
  ∃ I : Lattice K, (∀ t ∈ I, t ∈ R) ∧ y ∈ Submodule.span (𝓞 L) (e '' (I : Set K))

variable {R : Subalgebra ℤ K} {e : K →+* L} {y v : L}

lemma hull.image (integers : ∀ t, IsIntegral ℤ t → t ∈ R) (e : K →+* L)
    {x : K} (hx : x ∈ R) : hull R e (e x) := by
  refine ⟨FractionalIdeal.spanSingleton _ x,?_,Submodule.subset_span
    ⟨x,FractionalIdeal.mem_spanSingleton_self _ _,rfl⟩⟩
  intro t ht
  obtain ⟨r,rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp ht
  exact R.mul_mem (integers _ r.2) hx

lemma hull.add (hy : hull R e y) (hv : hull R e v) : hull R e (y+v) := by
  obtain ⟨I,hI,hy⟩ := hy
  obtain ⟨J,hJ,hv⟩ := hv
  refine ⟨I+J,?_,Submodule.add_mem _
    (Submodule.span_mono (Set.image_mono ?_) hy) (Submodule.span_mono (Set.image_mono ?_) hv)⟩
  · intro t ht
    obtain ⟨x,hx,w,hw,rfl⟩ := (FractionalIdeal.mem_add ..).mp ht
    exact R.add_mem (hI _ hx) (hJ _ hw)
  · intro x hx
    exact (FractionalIdeal.mem_add ..).mpr ⟨x,hx,0,J.zero_mem,add_zero _⟩
  intro x hx
  exact (FractionalIdeal.mem_add ..).mpr ⟨0,I.zero_mem,x,hx,zero_add _⟩

lemma hull.mul (hy : hull R e y) (hv : hull R e v) : hull R e (y*v) := by
  obtain ⟨I,hI,hy⟩ := hy
  obtain ⟨J,hJ,hv⟩ := hv
  refine ⟨I*J,fun t ht => FractionalIdeal.mul_induction_on (C := fun z => z ∈ R) ht
    (fun i hi j hj => R.mul_mem (hI _ hi) (hJ _ hj)) (fun _ _ => R.add_mem),?_⟩
  have h := Submodule.mul_mem_mul hy hv
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
  exact ⟨i*j,FractionalIdeal.mul_mem_mul hi hj,map_mul e _ _⟩


lemma hull.integer (integers : ∀ t, IsIntegral ℤ t → t ∈ R) (e : K →+* L)
    (hy : IsIntegral ℤ y) : hull R e y := by
  refine ⟨1,?_,?_⟩
  · intro t ht
    obtain ⟨r,rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ht
    exact integers _ r.2
  have h : (1 : L) ∈ Submodule.span (𝓞 L) (e '' (↑(1 : Lattice K) : Set K)) :=
    Submodule.subset_span ⟨1,FractionalIdeal.one_mem_one _,map_one _⟩
  have k := Submodule.smul_mem _ (⟨y,hy⟩ : 𝓞 L) h
  rw [← mul_one y]
  exact k

omit [NumberField K] in
lemma int_map (e : K →+* L) (x : K) : IsIntegral ℤ (e x) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff e.toIntAlgHom e.injective

/- Every expression lives in an extended fractional ideal I contained in R.
   The inverse ideal detects descent even when I is not principal. -/
lemma hull.reflect (integers : ∀ t, IsIntegral ℤ t → t ∈ R) {x : K}
    (hx : hull R e (e x)) : x ∈ R := by
  obtain ⟨I,hI,h⟩ := hx
  let J := I + 1
  have ne : J ≠ 0 := by
    have h1 : (1 : K) ∈ J :=
      (FractionalIdeal.mem_add ..).mpr ⟨0,I.zero_mem,1,FractionalIdeal.one_mem_one _,zero_add _⟩
    intro h0
    simp [h0] at h1
  have hJ : ∀ t ∈ J, t ∈ R := by
    intro t ht
    obtain ⟨i,hi,w,hw,rfl⟩ := (FractionalIdeal.mem_add ..).mp ht
    obtain ⟨r,rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hw
    exact R.add_mem (hI _ hi) (integers _ r.2)
  have hmul (b : K) (hb : b ∈ J⁻¹) : IsIntegral ℤ (b*x) := by
    rw [← int_map e, map_mul]
    generalize e x = w at h ⊢
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i,hi,rfl⟩ := ht
      have hi' : i ∈ J := (FractionalIdeal.mem_add ..).mpr
        ⟨i,hi,0,FractionalIdeal.zero_mem _,add_zero _⟩
      obtain ⟨r,hr⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff ne).mp hb i hi')
      rw [← map_mul,int_map,← hr]
      exact r.2
    | zero => rw [mul_zero]; exact isIntegral_zero
    | add i j _ _ hi hj => rw [mul_add]; exact hi.add hj
    | smul t i _ hi =>
      rw [mul_smul_comm]
      exact IsIntegral.mul (show IsIntegral ℤ (t : L) from t.2) hi
  have h1 : (1 : K) ∈ J * J⁻¹ := by
    rw [mul_inv_cancel₀ ne]
    exact FractionalIdeal.one_mem_one _
  have aux : (1 : K)*x ∈ R := by
    refine FractionalIdeal.mul_induction_on (C := fun z => z*x ∈ R) h1 ?_ ?_
    · intro i hi b hb
      rw [mul_assoc]
      exact R.mul_mem (hJ _ hi) (integers _ (hmul b hb))
    · intro i j h k
      rw [add_mul]
      exact R.add_mem h k
  rwa [one_mul] at aux

theorem adjoin_reflect (S : Set K) (e : K →+* L) (x : K) :
    e x ∈ Algebra.adjoin ℤ (e '' S ∪ {z : L | IsIntegral ℤ z}) ↔
      x ∈ Algebra.adjoin ℤ (S ∪ {z : K | IsIntegral ℤ z}) := by
  let A := Algebra.adjoin ℤ (S ∪ {z : K | IsIntegral ℤ z})
  let B := Algebra.adjoin ℤ (e '' S ∪ {z : L | IsIntegral ℤ z})
  have ints : ∀ t, IsIntegral ℤ t → t ∈ A := fun _ ht => Algebra.subset_adjoin (Or.inr ht)
  constructor
  · intro h
    apply hull.reflect (e := e) ints
    refine Algebra.adjoin_induction (p := fun y _ => hull A e y) ?_ ?_
      (fun _ _ _ _ => hull.add) (fun _ _ _ _ => hull.mul) h
    · rintro y (⟨t,ht,rfl⟩|hy)
      · exact hull.image ints e (Algebra.subset_adjoin (Or.inl ht))
      · exact hull.integer ints e hy
    · exact fun n => hull.integer ints e (isIntegral_algebraMap)
  intro h
  refine Algebra.adjoin_induction (p := fun t _ => e t ∈ B) ?_ ?_ ?_ ?_ h
  · rintro t (ht|ht)
    · exact Algebra.subset_adjoin (Or.inl ⟨t,ht,rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ((int_map e t).mpr ht))
  · intro n
    exact Algebra.subset_adjoin (Or.inr ((int_map e _).mpr isIntegral_algebraMap))
  · intro i j _ _ hi hj
    rw [map_add]; exact B.add_mem hi hj
  · intro i j _ _ hi hj
    rw [map_mul]; exact B.mul_mem hi hj
end Descent

section Transport
variable (a)
lemma map_val (e : K →+* L) (x : A) : e (val a x) = val (e a) x := by
  induction x with
  | nil => simp
  | cons t l ih => simp [val_cons,ih]

lemma map_read {M : Type} [Field M] [CharZero M] (e : K →+* M) (x : U) :
    (read a x).map e = (x.map fun t => C (aeval (e a) (pol t.1)) * X^t.2).sum := by
  induction x with
  | nil => simp
  | cons t p ih =>
    have hv : e (val a t.1) = aeval (e a) (pol t.1) := by
      let b : K →ₐ[ℚ] M := e.toRatAlgHom
      change b (aeval a _) = aeval (b a) _
      rw [aeval_algHom]
      rfl
    rw [cons_read, Polynomial.map_add, ih, Polynomial.map_mul, Polynomial.map_C, hv,
      Polynomial.map_pow, Polynomial.map_X,List.map_cons,List.sum_cons]

lemma map_line (e : K →+* L) (x : P) :
    (line a x).map e = line (e a) x := map_read a e _

lemma map_eval (e : K →+* L) (p : P) (x : K) :
    e (eval x (line a p)) = eval (e x) (line (e a) p) := by
  rw [← map_line,eval_map,eval₂_at_apply]


end Transport

def substA (b v : A) := v.foldr (fun t r => addA [t] (mulA r b)) []
def rise (b : A) (p : P) : P := p.map fun t => (substA b t.1,t.2)
def liftList (b : A) (s : B) : B := s.map (substA b)

lemma subst_eval (z : L) (b v : A) : val z (substA b v) = val (val z b) v := by
  induction v with
  | nil => simp [substA]
  | cons t u ih =>
    change val z (addA [t] (mulA (substA b u) b)) = _
    simp [val_cons,val_addA,val_mulA,ih]


section Maps
variable {b : A} {e : K →+* L} (hb : val z b = e a)

include hb in
theorem val_up (x : A) : val z (substA b x) = e (val a x) := by
  rw [subst_eval,hb,map_val]

include hb in
lemma line_up (p : P) : line z (rise b p) = (line a p).map e := by
  rw [map_line]
  induction p with
  | nil => rfl
  | cons t p ih =>
    change read z ((mulA (substA b t.1) (powA [] t.2.2),t.2.1) :: univar (rise b p)) =
      read (e a) ((mulA t.1 (powA [] t.2.2),t.2.1) :: univar p)
    unfold line at ih
    rw [cons_read,cons_read,ih,val_mulA,val_mulA,val_up hb,map_val]
    simp [val_powA]

include hb in
lemma list_up (s : B) : (liftList b s).map (val z) = (s.map (val a)).map e := by
  simp only [liftList,List.map_map,Function.comp_def,val_up hb]

include hb in
lemma ring_up (s : B) (x : K) : e x ∈ ringAt z (liftList b s) ↔ x ∈ ringAt a s := by
  classical
  unfold ringAt
  rw [list_up hb]
  convert adjoin_reflect (↑(s.map (val a)).toFinset) e x using 4
  ext t
  simp

lemma carry {i : AlgebraicClosure L →+* AlgebraicClosure K}
    (h : ∀ x, i (algebraMap L _ (e x)) = algebraMap K _ x) (hb : val z b = e a)
    (p : P) : (uni z (rise b p)).map i = uni a p := by
  have eq : (i.comp (algebraMap L (AlgebraicClosure L))).comp e = algebraMap K _ :=
    RingHom.ext h
  change ((line z (rise b p)).map _).map _ = (line a p).map _
  rw [line_up hb,Polynomial.map_map,Polynomial.map_map,eq]

end Maps

section Orbit
abbrev Cl (K : Type) [Field K] := AlgebraicClosure K
abbrev Action (K : Type) [Field K] := Cl K ≃ₐ[K] Cl K

lemma permutes (g : Action K) {x : Cl K} (hx : some x ∈ poles a q F) :
    some (g x) ∈ poles a q F := by
  have k (p : P) : (uni a p).map g.toRingEquiv.toRingHom = uni a p := by
    unfold uni
    rw [Polynomial.map_map,show g.toRingEquiv.toRingHom.comp (algebraMap K (Cl K)) =
      algebraMap K _ from RingHom.ext g.commutes]
  have h (p : P) : rootMultiplicity (g x) (uni a p) = rootMultiplicity x (uni a p) := by
    conv => rhs; rw [eq_rootMultiplicity_map g.toRingEquiv.toRingHom.injective x,k]
    rfl
  obtain ⟨p,hp,hz,ht⟩ := hx
  exact ⟨p,hp,hz,show rootMultiplicity (g x) (uni a p) < rootMultiplicity (g x) (uni a q)
    by rw [h,h]; exact ht⟩

def pair (a : K) (q : P) (F : List P) (r s : Cl K) :=
  r ≠ s ∧ some r ∈ poles a q F ∧ some s ∈ poles a q F ∧
    ∀ t ∈ poles a q F, t = some r ∨ t = some s

lemma pair_exists (hn : uni a q ≠ 0) (hf : few a q F) (hs : ¬ rational a q F) :
    ∃ (g : Action K) (r : Cl K), pair a q F r (g r) := by
  classical
  unfold rational at hs
  push Not at hs
  obtain ⟨r,hr,hr'⟩ := hs
  have hm : ¬ ∀ g : Action K, g r = r := by
    intro h
    obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).mpr h
    exact hr' x hx
  push Not at hm
  obtain ⟨g,hg⟩ := hm
  have hk := permutes g hr
  refine ⟨g,r,Ne.symm hg,hr,hk,?_⟩
  intro t ht
  by_contra! h
  exact hf ⟨hn,(Set.two_lt_ncard_iff (finite_poles hn F)).mpr
    ⟨t,_,_,ht,hr,hk,h.1,h.2,fun e => hg (Option.some.inj e.symm)⟩⟩

variable {r s : Cl K}
lemma exchange (hp : pair a q F r s) (g : Action K) :
    g r = r ∧ g s = s ∨ g r = s ∧ g s = r := by
  have h := hp.2.2.2 _ (permutes g hp.2.1)
  have k := hp.2.2.2 _ (permutes g hp.2.2.1)
  simp only [Option.some.injEq] at h k
  have hne := g.injective.ne hp.1
  grind

noncomputable def room (r s : Cl K) := IntermediateField.adjoin K ({r,s} : Set (Cl K))

omit [NumberField K] in
lemma room_rules (g : Action K) (hr : g r = s) (hs : g s = r)
    {x : Cl K} (hx : x ∈ room r s) :
    g x ∈ room r s ∧ g (g x) = x ∧
    ∀ f : Action K, (f r = r ∧ f s = s → f x = x) ∧ (f r = s ∧ f s = r → f x = g x) := by
  have rr : r ∈ room r s := IntermediateField.subset_adjoin _ _ (by simp)
  have ss : s ∈ room r s := IntermediateField.subset_adjoin _ _ (by simp)
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by rw [hr]; exact ss, by rw [hr,hs],fun f => ⟨And.left,fun e => e.1.trans hr.symm⟩⟩
    · exact ⟨by rw [hs]; exact rr, by rw [hs,hr],fun f => ⟨And.right,fun e => e.2.trans hs.symm⟩⟩
  | algebraMap x =>
    simp only [AlgEquiv.commutes]
    exact ⟨(room r s).algebraMap_mem x,trivial,fun _ => ⟨fun _ => trivial,fun _ => trivial⟩⟩
  | add x y _ _ i j =>
    simp only [map_add,i.2.1,j.2.1]
    exact ⟨(room r s).add_mem i.1 j.1,trivial,fun f =>
      ⟨fun h => congrArg₂ (·+·) ((i.2.2 f).1 h) ((j.2.2 f).1 h),
       fun h => congrArg₂ (·+·) ((i.2.2 f).2 h) ((j.2.2 f).2 h)⟩⟩
  | mul x y _ _ i j =>
    simp only [map_mul,i.2.1,j.2.1]
    exact ⟨(room r s).mul_mem i.1 j.1,trivial,fun f =>
      ⟨fun h => congrArg₂ (·*·) ((i.2.2 f).1 h) ((j.2.2 f).1 h),
       fun h => congrArg₂ (·*·) ((i.2.2 f).2 h) ((j.2.2 f).2 h)⟩⟩
  | inv x _ i =>
    simp only [map_inv₀,i.2.1]
    exact ⟨(room r s).inv_mem i.1,trivial,fun f =>
      ⟨fun h => congrArg Inv.inv ((i.2.2 f).1 h),fun h => congrArg Inv.inv ((i.2.2 f).2 h)⟩⟩

def quadratic {L : Type} [Field L] [CharZero L] (e : K →+* L) (σ : L ≃ₐ[ℚ] L) :=
  (∀ x, σ (e x) = e x) ∧ (∀ t, σ (σ t) = t) ∧
    ∀ t, σ t = t → ∃ x, e x = t

lemma restriction (hp : pair a q F r s) (g : Action K) (hr : g r = s) :
    ∃ σ : (room r s) ≃ₐ[ℚ] (room r s), quadratic (algebraMap K (room r s)) σ ∧
      ∀ x, (σ x : Cl K) = g x := by
  have hs : g s = r := ((exchange hp g).resolve_left (fun h => hp.1 (h.1.symm.trans hr))).2
  let E := room r s
  let u := (g.toAlgHom.comp E.val).codRestrict E.toSubalgebra
    (fun y => (room_rules g hr hs y.2).1)
  have h : Function.Involutive u := fun y => Subtype.ext (room_rules g hr hs y.2).2.1
  let σ := (AlgEquiv.ofBijective u h.bijective).toRingEquiv
  let f := AlgEquiv.ofBijective σ.toRingHom.toRatAlgHom σ.bijective
  refine ⟨f,⟨fun x => Subtype.ext (g.commutes x),h,?_⟩,fun x => rfl⟩
  intro t ht
  have he : g t = t := congrArg Subtype.val ht
  have he' : ∀ k : Action K, k t = t := by
    intro k
    have w := (room_rules g hr hs t.2).2.2 k
    exact (exchange hp k).elim w.1 (fun c => (w.2 c).trans he)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) t.val).mpr he'
  exact ⟨x,Subtype.ext hx⟩


lemma transferred {i : Cl L →+* Cl K} {e : K →+* L} {b : A}
    (hi : ∀ x, i (algebraMap L _ (e x)) = algebraMap K _ x)
    (hb : val z b = e a)
    (t : Option (Cl L)) (ht : t ∈ poles z (rise b q) (F.map (rise b))) :
    t.map i ∈ poles a q F := by
  obtain ⟨p,hp,hz,h⟩ := ht
  obtain ⟨p,hpF,rfl⟩ := List.mem_map.mp hp
  refine ⟨p,hpF,?_,?_⟩
  · rw [← carry hi hb p]
    exact (Polynomial.map_ne_zero_iff i.injective).mpr hz
  rw [← carry hi hb p,← carry hi hb q]
  cases t with
  | none => simpa only [Option.map_none,natDegree_map] using h
  | some t =>
    simpa only [Option.map_some,← eq_rootMultiplicity_map i.injective] using h

lemma hit {e : K →+* L} {j : L →+* Cl K} {b : A}
    (hj : ∀ x, j (e x) = algebraMap K _ x) (hb : val z b = e a) (hn : uni a q ≠ 0)
    {x : L} (hx : some (j x) ∈ poles a q F) : eval x (line z (rise b q)) = 0 := by
  have h := root_at hn hx
  apply j.injective
  rw [map_zero,line_up hb,← eval₂_at_apply,← eval_map,Polynomial.map_map,
    show j.comp e = algebraMap K _ from RingHom.ext hj]
  exact h

lemma orbitChart {i : Cl L →+* Cl K} {e : K →+* L} {b : A}
    (hi : ∀ x, i (algebraMap L _ (e x)) = algebraMap K _ x)
    (hb : val z b = e a) (hn : uni a q ≠ 0)
    {x y : L} (hp : pair a q F (i (algebraMap L _ x)) (i (algebraMap L _ y))) :
    chart z (rise b q) (F.map (rise b)) true x (x-y) 1 := by
  let j := i.comp (algebraMap L (Cl L))
  have ne : x ≠ y := mt (congrArg j) hp.1
  have hx := hit (j := j) hi hb hn hp.2.1
  have hy := hit (j := j) hi hb hn hp.2.2.1
  refine ⟨by simp [allowed,sub_ne_zero.mpr ne,hx,hy],?_,?_⟩
  · intro _ he
    simpa using hp.2.2.2 _ (transferred hi hb _ he)
  intro t ht
  simpa [i.injective.eq_iff] using hp.2.2.2 _ (transferred hi hb _ ht)

end Orbit

noncomputable def clLift (E M : Type) [Field E] [Field M] [Algebra E M] [IsAlgClosed M] :
    Cl E →ₐ[E] M := IsAlgClosed.lift

lemma realize (hn : uni a q ≠ 0) (hf : few a q F) (hs : ¬ rational a q F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L) (x : L),
      quadratic e σ ∧ x ≠ σ x ∧ ∀ (z : L) (b : A), val z b = e a →
      chart z (rise b q) (F.map (rise b)) true x (x-σ x) 1 := by
  obtain ⟨g,r,hp⟩ := pair_exists hn hf hs
  let E := room r (g r)
  have ht : Finite ({r,g r} : Set (Cl K)) := by infer_instance
  have : Module.Finite K E :=
    IntermediateField.finiteDimensional_adjoin (fun b _ => Algebra.IsIntegral.isIntegral b)
  have : NumberField E := NumberField.of_module_finite K E
  obtain ⟨σ,hσ,he⟩ := restriction hp g rfl
  let x : E := ⟨r,IntermediateField.subset_adjoin _ _ (by simp)⟩
  have nx : x ≠ σ x := fun e => hp.1 ((congrArg E.val e).trans (he x))
  refine ⟨E,inferInstance,inferInstance,algebraMap K E,σ,x,hσ,nx,?_⟩
  intro z b hb
  let i := clLift E (Cl K)
  have hi (y : E) : i.toRingHom (algebraMap E _ y) = (y : Cl K) := i.commutes _
  apply orbitChart (i := i.toRingHom) (fun t => (hi _).trans (E.val.commutes t)) hb hn
  rw [hi,hi,he x]
  exact hp

lemma present (L : Type) [Field L] [NumberField L] :
    ∃ (z : L) (m : A), goodField z m := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨m,hm⟩ := rationalPoly (minpoly ℚ z)
  refine ⟨z,m,hm.symm,?_⟩
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z),hz]
  rfl

lemma extend {y : L} (ha : goodField a l) (hy : val y l = 0) :
    ∃ e : K →+* L, e a = y := by
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral a) ha.2
  have hb : B.gen = a := rfl
  have h : aeval y (minpoly ℚ B.gen) = 0 := by rw [hb,ha.1]; exact hy
  exact ⟨(B.lift y h).toRingHom,B.lift_gen y h⟩


lemma pack_rows (ha : goodField a l) (hq : line a q ≠ 0) (f : Frame)
    (hc : chart a q F f.1 (val a f.2.1) (val a f.2.2.1) (val a f.2.2.2)) :
    ∃ w : List Entry, faithful a q F (f,w) := by
  have row (p : P) (hp : p ∈ F) : ∃ e : Entry, e.1 = p ∧ represented a q f e := by
    obtain ⟨m,n,w,hm,hw,he⟩ := row_witness ha hq hc hp
    refine ⟨(p,m,n,w),rfl,hm,hw,?_⟩
    simp only [left_val,right_val]
    exact he
  have rows (G : List P) (hg : ∀ p ∈ G, p ∈ F) :
      ∃ w : List Entry, w.map Prod.fst = G ∧ ∀ e ∈ w, represented a q f e := by
    induction G with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons p g ih =>
      obtain ⟨e,rfl,he⟩ := row p (hg p List.mem_cons_self)
      obtain ⟨w,rfl,hw⟩ := ih (fun u hu => hg u (List.mem_cons_of_mem _ hu))
      exact ⟨e::w,rfl,List.forall_mem_cons.mpr ⟨he,hw⟩⟩
  obtain ⟨w,h₁,h₂⟩ := rows F (fun _ h => h)
  exact ⟨w,hc.1,h₁,h₂⟩



section Verification
lemma fixes (ha : goodField a l) {e : K →+* L} {f : L →+* L}
    (hb : f (e a) = e a) (x : K) : f (e x) = e x := by
  obtain ⟨v,rfl⟩ := val_onto a ha.2 x
  rw [map_val,map_val,hb]

lemma linear (hz : goodField z m) {e : K →+* L} {w : L} {t n : K}
    (ht : z + w = e t) (hn : z * w = e n) (y : L) :
    ∃ u v : K, y = e u + e v * z := by
  obtain ⟨p,rfl⟩ := val_onto z hz.2 y
  induction p with
  | nil => exact ⟨0,0,by simp⟩
  | cons r p ih =>
    obtain ⟨u,v,hu⟩ := ih
    refine ⟨r-v*n,u+v*t,?_⟩
    rw [val_cons,hu,map_sub,map_add,map_ratCast,map_mul,map_mul,← ht,← hn,show algebraMap ℚ L r = (r : L) from rfl]
    ring

lemma recover (ha : goodField a l) (hz : goodField z m) {e : K →+* L} {w : L} {t n : K}
    {b : A} (hw : val w m = 0) (ne : w ≠ z) (eq : val z b = e a)
    (hb : val w b = e a)
    (ht : z + w = e t) (hn : z * w = e n) :
    ∃ σ : L ≃ₐ[ℚ] L, σ z = w ∧ quadratic e σ := by
  obtain ⟨f,hf⟩ := extend hz hw
  have hfa : f (e a) = e a := by
    conv => lhs; rw [← eq,map_val,hf]
    exact hb
  have hf' := fixes ha hfa
  have hs : f w = z := by
    have h := congrArg f ht
    rw [map_add,hf,hf',← ht] at h
    exact add_left_cancel (h.trans (add_comm ..))
  have inv : Function.Involutive f := by
    intro y
    obtain ⟨v,rfl⟩ := val_onto z hz.2 y
    rw [map_val,map_val,hf,hs]
  refine ⟨AlgEquiv.ofBijective f.toRatAlgHom inv.bijective,hf,hf',inv,?_⟩
  intro y hy
  change f y = y at hy
  obtain ⟨u,v,rfl⟩ := linear hz ht hn y
  rw [map_add,map_mul,hf',hf',hf] at hy
  have h : e v = 0 := by
    by_contra h
    exact ne (mul_left_cancel₀ h (add_left_cancel hy))
  exact ⟨u,by rw [h,zero_mul,add_zero]⟩
end Verification

/- The certificate records a primitive polynomial, a base embedding, the conjugate
   of the generator and two base coefficients for its trace and norm. -/
abbrev Seed := (A × A) × A × A × A
abbrev Plan := Seed × A × List Entry

def Xcode : A := [0,1]

lemma vx (z : L) : val z Xcode = z := by simp [Xcode,val_cons]

def pretest (legal : A → Bool) (l : A) (u : Seed) : Bool :=
  legal u.1.1 && (isZeroA u.1.1 (substA u.1.2 l) &&
    isZeroA u.1.1 (substA u.2.1 u.1.1))

def moveTest (u : Seed) :=
  (!eqA u.1.1 u.2.1 Xcode) && eqA u.1.1 (substA u.2.1 u.1.2) u.1.2

def postTest (u : Seed) :=
  eqA u.1.1 (addA Xcode u.2.1) (substA u.1.2 u.2.2.1) &&
    eqA u.1.1 (mulA Xcode u.2.1) (substA u.1.2 u.2.2.2)

def seedTest (legal : A → Bool) (l : A) (u : Seed) : Bool :=
  pretest legal l u && (moveTest u && postTest u)

def stands (a : K) (u : Seed) (z : L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L) :=
  goodField z u.1.1 ∧ val z u.1.2 = e a ∧ val z u.2.1 = σ z ∧ σ z ≠ z ∧ quadratic e σ

def rightLegal (f : A → Bool) :=
  ∀ m, f m = true ↔ ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L), goodField z m

variable {f : A → Bool} {b d t n : A} {e : K →+* L} {σ : L ≃ₐ[ℚ] L}

lemma seed_vals (hz : goodField z m) :
    seedTest f l ((m,b),d,t,n) = true ↔ f m = true ∧ val (val z b) l = 0 ∧
      val (val z d) m = 0 ∧ val z d ≠ z ∧ val (val z d) b = val z b ∧
      z + val z d = val (val z b) t ∧ z * val z d = val (val z b) n := by
  simp only [seedTest,pretest,moveTest,postTest,and_assoc,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,eqA_iff z hz.1,
    isZeroA_iff z hz.1,subst_eval,vx,val_addA,val_mulA]

lemma interpret (hf : rightLegal f) (ha : goodField a l) {u : Seed}
    (h : seedTest f l u = true) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : L) (e : K →+* L)
      (σ : L ≃ₐ[ℚ] L), stands a u z e σ := by
  rcases u with ⟨⟨m,b⟩,d,t,n⟩
  obtain ⟨L,i,j,z,hz⟩ := (hf m).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (seed_vals hz).mp h
  obtain ⟨e,he⟩ := extend ha h₁
  rw [← he] at h₄ h₅ h₆
  rw [← map_val] at h₅ h₆
  obtain ⟨σ,hs,hq⟩ := recover ha hz h₂ h₃ he.symm h₄ h₅ h₆
  exact ⟨L,i,j,z,e,σ,hz,he.symm,hs.symm,hs.symm ▸ h₃,hq⟩

lemma record (hf : rightLegal f) (ha : goodField a l) (hz : goodField z m)
    (hq : quadratic e σ) (hx : ∃ x, x ≠ σ x) :
    ∃ u, seedTest f l u = true ∧ stands a u z e σ := by
  obtain ⟨b,hb⟩ := val_onto z hz.2 (e a)
  obtain ⟨d,hd⟩ := val_onto z hz.2 (σ z)
  obtain ⟨T,hT⟩ := hq.2.2 (z + σ z) (by rw [map_add,hq.2.1,add_comm])
  obtain ⟨N,hN⟩ := hq.2.2 (z * σ z) (by rw [map_mul,hq.2.1,mul_comm])
  obtain ⟨t,rfl⟩ := val_onto a ha.2 T
  obtain ⟨n,rfl⟩ := val_onto a ha.2 N
  have hne : σ z ≠ z := by
    intro h
    obtain ⟨x,hx⟩ := hx
    obtain ⟨v,rfl⟩ := val_onto z hz.2 x
    apply hx
    change val z v = σ.toRingEquiv.toRingHom (val z v)
    rw [map_val,show σ.toRingEquiv.toRingHom z = z from h]
  refine ⟨((m,b),d,t,n),(seed_vals hz).mpr ?_,hz,hb,hd,hne,hq⟩
  rw [hb,hd]
  refine ⟨(hf m).mpr ⟨L,_,_,z,hz⟩,?_,?_,hne,?_,?_,?_⟩
  · rw [← map_val,FieldSysCommon.val,← ha.1,minpoly.aeval,map_zero]
  · change val (σ.toRingEquiv.toRingHom z) m = 0
    rw [← map_val,FieldSysCommon.val,← hz.1,minpoly.aeval,map_zero]
  · change val (σ.toRingEquiv.toRingHom z) b = e a
    rw [← map_val,hb]
    exact hq.1 a
  · rw [← map_val,hT]
  · rw [← map_val,hN]

def frame (d u : A) : Frame := (true,u,minus u (substA d u),[1])
def charts (p : Plan) : Pack := (frame p.1.2.1 p.2.1,p.2.2)
def liftInput (t : Input) (u : Seed) : Input :=
  (u.1.1,rise u.1.2 t.2.1,t.2.2.map (rise u.1.2))
def test (f : A → Bool) (inv : Inv) (t : Input) (p : Plan) :=
  seedTest f t.1 p.1 && ok inv (liftInput t p.1) (charts p)

open Computable

lemma substC : Computable₂ substA := by
  refine Computable₂.mk ?_
  exact foldC snd (const []) (addAC.comp (list_cons.comp (fst.comp snd) (const []))
    (mulAC.comp (snd.comp snd) (fst.comp fst))).to₂


lemma riseC : Computable₂ rise := by
  refine Computable₂.mk ?_
  exact mapC snd ((substC.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂

lemma liftsC : Computable₂ liftList := by
  refine Computable₂.mk ?_
  exact mapC snd (substC.comp (fst.comp fst) snd).to₂

lemma pretestC (cf : Computable f) : Computable₂ (pretest f) := by
  have cm : Computable (fun v : A × Seed => v.2.1.1) := fst.comp (fst.comp snd)
  have cb : Computable (fun v : A × Seed => v.2.1.2) := snd.comp (fst.comp snd)
  have cd : Computable (fun v : A × Seed => v.2.2.1) := fst.comp (snd.comp snd)
  refine Computable₂.mk ?_
  exact bothC (cf.comp cm) (bothC (isZeroAC.comp cm (substC.comp cb fst))
    (isZeroAC.comp cm (substC.comp cd cm)))

lemma equalAt {V : Type} [Primcodable V] {l u v : V → A}
    (cl : Computable l) (cu : Computable u) (cv : Computable v) :
    Computable (fun t => eqA (l t) (u t) (v t)) := by
  have h := eqAC.comp (cl.pair (cu.pair cv))
  exact h

lemma moveC : Computable moveTest := by
  have cm : Computable (fun v : Seed => v.1.1) := fst.comp fst
  have cb : Computable (fun v : Seed => v.1.2) := snd.comp fst
  have cd : Computable (fun v : Seed => v.2.1) := fst.comp snd
  have h := equalAt cm cd (const Xcode)
  have k := equalAt cm (substC.comp cd cb) cb
  exact bothC (Primrec.not.to_comp.comp h) k

lemma postC : Computable postTest := by
  have cm : Computable (fun v : Seed => v.1.1) := fst.comp fst
  have cb : Computable (fun v : Seed => v.1.2) := snd.comp fst
  have cd : Computable (fun v : Seed => v.2.1) := fst.comp snd
  have ct : Computable (fun v : Seed => v.2.2.1) := fst.comp (snd.comp snd)
  have cn : Computable (fun v : Seed => v.2.2.2) := snd.comp (snd.comp snd)
  have h := equalAt cm (addAC.comp (const Xcode) cd) (substC.comp cb ct)
  have k := equalAt cm (mulAC.comp (const Xcode) cd) (substC.comp cb cn)
  exact bothC h k

lemma seedC (cf : Computable f) : Computable₂ (seedTest f) :=
  (bothC (pretestC cf) ((bothC moveC postC).comp snd)).to₂

lemma chartsC : Computable charts := by
  have cu : Computable (fun v : Plan => v.2.1) := fst.comp snd
  have cd : Computable (fun v : Plan => v.1.2.1) := fst.comp (snd.comp fst)
  exact ((const true).pair (cu.pair ((minusC.comp cu (substC.comp cd cu)).pair (const [1])))).pair
    (snd.comp snd)

lemma liftC : Computable₂ liftInput := by
  have cb : Computable (fun v : Input × Seed => v.2.1.2) := snd.comp (fst.comp snd)
  refine Computable₂.mk ?_
  exact (fst.comp (fst.comp snd)).pair ((riseC.comp cb (fst.comp (snd.comp fst))).pair
    (mapC (snd.comp (snd.comp fst)) (riseC.comp (cb.comp fst) snd).to₂))

lemma testC (cf : Computable f) (ci : Computable₂ inv) : Computable₂ (test f inv) := by
  refine Computable₂.mk ?_
  exact bothC ((seedC cf).comp (fst.comp fst) (fst.comp snd))
    ((okC ci).comp (liftC.comp fst (fst.comp snd)) (chartsC.comp snd))

def consistent (a : K) (q : P) (F : List P) (p : Plan) (z : L)
    (e : K →+* L) (σ : L ≃ₐ[ℚ] L) :=
  stands a p.1 z e σ ∧ faithful z (rise p.1.1.2 q) (F.map (rise p.1.1.2)) (charts p)

lemma frame_val (hd : val z d = σ z) (u : A) :
    val z (frame d u).2.2.1 = val z u - σ (val z u) := by
  change val z (minus u (substA d u)) = _ - σ.toRingEquiv.toRingHom (val z u)
  rw [minus_val,subst_eval,map_val,hd]
  rfl


lemma chart_frame (hz : goodField z m) (hn : line z q ≠ 0)
    (hd : val z d = σ z) {u : A}
    (h : chart z q F true (val z u) (val z u - σ (val z u)) 1) :
    ∃ w, faithful z q F (frame d u,w) := by
  apply pack_rows hz hn
  rw [frame_val hd, show val z (frame d u).2.2.2 = 1 by simp [frame,val_cons]]
  exact h

lemma existsPlan (hf : rightLegal f) (ha : goodField a l)
    (hi : ∀ (L : Type) [Field L] [NumberField L] (z : L) (m : A), goodField z m → rightInv z m inv)
    (hn : uni a q ≠ 0) (hF : few a q F) (hs : ¬ rational a q F) :
    ∃ p, test f inv (l,q,F) p = true := by
  obtain ⟨L,i,j,e,σ,x,hσ,hx,h⟩ := realize hn hF hs
  obtain ⟨z,m,hz⟩ := present L
  obtain ⟨s,ht,hw⟩ := record hf ha hz hσ ⟨_,hx⟩
  obtain ⟨u,rfl⟩ := val_onto z hz.2 x
  have nz : line z (rise s.1.2 q) ≠ 0 := by
    rw [line_up hw.2.1,Polynomial.map_ne_zero_iff e.injective]
    exact (Polynomial.map_ne_zero_iff (algebraMap K (Cl K)).injective).mp hn
  obtain ⟨w,hw'⟩ := chart_frame hw.1 nz hw.2.2.1 (h z s.1.2 hw.2.1)
  exact ⟨(s,u,w),Bool.and_eq_true_iff.mpr ⟨ht,
    (ok_spec hw.1 (hi L z _ hw.1) _).mpr hw'⟩⟩

def invOK (inv : Inv) :=
  ∀ (L : Type) [Field L] [NumberField L] (z : L) (m : A), goodField z m → rightInv z m inv

section Norm
variable {s D W : B} {p : Plan}

lemma ev_up (hb : val z b = e a) (x : K) (p : P) :
    eval (e x) (line z (rise b p)) = e (eval x (line a p)) := by
  rw [line_up hb,eval_map,eval₂_at_apply]

lemma source_up (hb : val z b = e a) (x : K) :
    e x ∈ source z (liftList b s) (rise b q) (F.map (rise b)) (liftList b D) ↔
      x ∈ source a s q F D := by
  simp only [source,Set.mem_ofPred_eq,list_up hb,List.mem_map_of_injective e.injective,
    ev_up hb,map_ne_zero_iff _ e.injective,List.forall_mem_map,← map_div₀,ring_up hb]

lemma act (hd : val z d = σ z) (u : A) (y : L) :
    σ (forward z (frame d u) y) =
      (σ y - σ (val z u)) / (σ (val z u) - σ (σ (val z u)) + (σ y - σ (val z u))) := by
  unfold forward
  rw [frame_val hd,show val z (frame d u).2.2.2 = 1 by simp [frame,val_cons],
    one_mul,map_div₀,map_add,map_sub,map_sub]
  rfl

lemma conjugate (hd : val z d = σ z) (hσ : ∀ t, σ (σ t) = t) (u : A) (y : L) :
    σ (forward z (frame d u) y) = (forward z (frame d u) (σ y))⁻¹ := by
  rw [act hd]
  unfold forward
  rw [frame_val hd,show val z (frame d u).2.2.2 = 1 by simp [frame,val_cons],
    one_mul,inv_div,hσ]
  change (_ / _ : L) = (_ + (σ y - val z u)) / (σ y - val z u)
  congr 1 <;> ring

omit [NumberField K] in
lemma norm_fixed (hc : consistent a q F p z e σ) (x : K)
    (hx : forward z (charts p).1 (e x) ≠ 0) :
    forward z (charts p).1 (e x) * σ (forward z (charts p).1 (e x)) = 1 := by
  have hσ := hc.1.2.2.2.2
  have h : σ (forward z (charts p).1 (e x)) =
      (forward z (charts p).1 (σ (e x)))⁻¹ :=
    conjugate hc.1.2.2.1 hσ.2.1 _ _
  rw [h,hσ.1,mul_inv_cancel₀ hx]

omit [NumberField K] in
lemma fixed_restore (hc : consistent a q F p z e σ) {t : L} (hn : t * σ t = 1)
    (ht : forward z (charts p).1 (restore z (charts p).1 t) = t)
    (hq : eval (restore z (charts p).1 t) (line z (rise p.1.1.2 q)) ≠ 0) :
    ∃ x, e x = restore z (charts p).1 t := by
  have hσ := hc.1.2.2.2.2
  apply hσ.2.2
  let y := restore z (charts p).1 t
  have he : forward z (charts p).1 y = t := ht
  have hf : σ (forward z (charts p).1 y) =
      (forward z (charts p).1 (σ y))⁻¹ := conjugate hc.1.2.2.1 hσ.2.1 _ _
  rw [he,eq_inv_of_mul_eq_one_right hn] at hf
  have hf' := (inv_injective hf).symm
  exact unique_fiber hc.2.1 hq (hf'.trans he.symm)

def normSet (z : L) (s : B) (w : Pack) (E : B) (σ : L ≃ₐ[ℚ] L) :=
  {t | t ∈ target z s w.1.1 (arguments w) E ∧ t * σ t = 1}

def matchesOn (X : Set L) (Y : Set L) (f g : L → L) :=
  (∀ x ∈ X, f x ∈ Y ∧ g (f x) = x) ∧
  (∀ y ∈ Y, g y ∈ X ∧ f (g y) = y)

lemma orbitMatch (hc : consistent a q F p z e σ) (hi : invOK inv)
    (he : exceptions z (rise p.1.1.2 q) (liftList p.1.1.2 D) W) :
    matchesOn (e '' source a s q F D)
      (normSet z (liftList p.1.1.2 s) (charts p) (delete inv p.1.1.1 (charts p).1 W) σ)
      (forward z (charts p).1) (restore z (charts p).1) := by
  have hz := hc.1.1
  have hj := hi L z _ hz
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := (source_up hc.1.2.1 x).mpr hx
    have ht := project_source hz hj hc.2 he hx'
    exact ⟨⟨ht,norm_fixed hc x (ht.1 rfl)⟩,(unproject hc.2.1 hx'.2.1).2⟩
  rintro t ⟨ht,hn⟩
  obtain ⟨hy,h⟩ := restore_target hz hj hc.2 he ht
  obtain ⟨x,hx⟩ := fixed_restore hc hn h hy.2.1
  exact ⟨⟨x,(source_up hc.1.2.1 x).mp (hx.symm ▸ hy),hx⟩,h⟩

lemma changeValues {X Y : Set L} {r : Result} {w : Pack} (hi : rightInv z m inv)
    (hw : matchesOn X Y (forward z w.1) (restore z w.1)) (hr : quality z Y r) :
    quality z X (convertAnswer inv m w.1 r) := by
  obtain ⟨k,h⟩ := hw
  rcases r with ⟨_|u,y⟩
  · change Y.Infinite ∧ val z y ∈ Y at hr
    change X.Infinite ∧ val z (back inv m w.1 y) ∈ X
    rw [back_val hi]
    refine ⟨fun hx => hr.1 ((hx.image (forward z w.1)).subset ?_), (h _ hr.2).1⟩
    intro t ht
    exact ⟨_,(h _ ht).1,(h _ ht).2⟩
  · change (u.map (val z)).Nodup ∧ ∀ t, t ∈ u.map (val z) ↔ t ∈ Y at hr
    let v := (u.map (back inv m w.1)).map (val z)
    change v.Nodup ∧ ∀ x, x ∈ v ↔ x ∈ X
    have eq : v = (u.map (val z)).map (restore z w.1) := by
      simp [v,Function.comp_def,back_val hi]
    rw [eq]
    constructor
    · apply List.Nodup.map_on _ hr.1
      intro t ht y₂ hz e
      have h₁ := (h _ ((hr.2 _).mp ht)).2
      have h₂ := (h _ ((hr.2 _).mp hz)).2
      exact h₁.symm.trans ((congrArg (forward z w.1) e).trans h₂)
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (h t ((hr.2 _).mp ht)).1
    · intro hx
      exact ⟨_,(hr.2 _).mpr (k _ hx).1,(k _ hx).2⟩


end Norm

/- Recovering a finite list or one infinite-set witness is the same computational
   problem: search for a base answer whose canonical embedded values agree. -/
def normal (m : A) (r : Result) : Result :=
  (r.1.map (List.map (fun x => canon (m,x))),bif r.1.isSome then [] else canon (m,r.2))

def send (b : A) (r : Result) : Result :=
  (r.1.map (liftList b),substA b r.2)

abbrev Return := (A × A) × Result

def compareValues (v : Return) (r : Result) :=
  decide (normal v.1.1 (send v.1.2 r) = normal v.1.1 v.2)

lemma normal_iff (hz : goodField z m) {X : Set L} (r : Result) :
    quality z X (normal m r) ↔ quality z X r := by
  have h (x : A) := (canon_spec z hz.1 x).1
  rcases r with ⟨_|v,y⟩ <;> simp [normal,quality,Function.comp_def,h]

lemma send_down (hb : val z b = e a) {X : Set K} {r : Result}
    (h : quality z (e '' X) (send b r)) : quality a X r := by
  rcases r with ⟨_|v,y⟩
  · change (e '' X).Infinite ∧ val z (substA b y) ∈ e '' X at h
    rw [val_up hb,e.injective.mem_set_image] at h
    exact ⟨fun he => h.1 (he.image _),h.2⟩
  · change ((liftList b v).map (val z)).Nodup ∧
      ∀ t, t ∈ (liftList b v).map (val z) ↔ t ∈ e '' X at h
    rw [list_up hb] at h
    refine ⟨List.Nodup.of_map e h.1,fun x => ?_⟩
    simpa only [List.mem_map_of_injective e.injective,
      e.injective.mem_set_image] using h.2 (e x)

lemma has_preimage (hz : goodField z m) (ha : goodField a l) (hb : val z b = e a)
    {X : Set K} {r : Result} (h : quality z (e '' X) r) :
    ∃ u, compareValues ((m,b),r) u = true := by
  have pre (v : A) (hv : val z v ∈ e '' X) :
      ∃ y, canon (m,substA b y) = canon (m,v) := by
    obtain ⟨x,_,hx⟩ := hv
    obtain ⟨y,rfl⟩ := val_onto a ha.2 x
    refine ⟨y,(canon_eq_iff z hz.1 ..).mpr ?_⟩
    exact (val_up hb y).trans hx
  rcases r with ⟨_|v,y⟩
  · change (e '' X).Infinite ∧ val z y ∈ e '' X at h
    obtain ⟨x,hx⟩ := pre y h.2
    exact ⟨(none,x),by simp [compareValues,send,normal,hx]⟩
  · change (v.map (val z)).Nodup ∧ ∀ t, t ∈ v.map (val z) ↔ t ∈ e '' X at h
    have aux (w : B) (hw : ∀ t ∈ w, t ∈ v) :
        ∃ u, (liftList b u).map (fun t => canon (m,t)) = w.map (fun t => canon (m,t)) := by
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons t w ih =>
        obtain ⟨x,hx⟩ := pre t ((h.2 _).mp (List.mem_map_of_mem (hw t List.mem_cons_self)))
        obtain ⟨u,hu⟩ := ih (fun _ h => hw _ (List.mem_cons_of_mem _ h))
        exact ⟨x::u,congrArg₂ List.cons hx hu⟩
    obtain ⟨w,hw⟩ := aux v (fun _ h => h)
    exact ⟨(some w,[]),by simp only [compareValues,send,normal,Option.map_some,Option.isSome_some,
      Bool.cond_true,hw,decide_eq_true_eq]⟩

lemma normalC : Computable₂ normal := by
  have cm : Computable (fun v : A × Result => v.1) := fst
  have cc : Computable₂ (fun v : A × Result => List.map (fun x => canon (v.1,x))) := by
    refine Computable₂.mk ?_
    exact mapC snd (canonC.comp ((cm.comp (fst.comp fst)).pair snd)).to₂
  refine Computable₂.mk ?_
  exact (option_map (fst.comp snd) cc).pair (Computable.cond
    (Primrec.option_isSome.to_comp.comp (fst.comp snd)) (const [])
    (canonC.comp (cm.pair (snd.comp snd))))

lemma sendC : Computable₂ send := by
  refine Computable₂.mk ?_
  exact (option_map (fst.comp snd) (liftsC.comp (fst.comp fst) snd).to₂).pair
    (substC.comp fst (snd.comp snd))

lemma compareC : Computable₂ compareValues := by
  have h : Computable (fun v : Return × Result => v.1.1.1) := fst.comp (fst.comp fst)
  refine Computable₂.mk ?_
  exact Primrec.eq.decide.to_comp.comp
    (normalC.comp h (sendC.comp (snd.comp (fst.comp fst)) snd))
    (normalC.comp h (snd.comp fst))

theorem down :
    ∃ g : Return →. Result, Partrec g ∧ ∀ (K L : Type) [Field K] [NumberField K] [Field L]
      [NumberField L] (a : K) (l : A) (z : L) (m b : A) (e : K →+* L),
      goodField a l → goodField z m → val z b = e a → ∀ X r,
      quality z (e '' X) r → ∃ u ∈ g ((m,b),r), quality a X u := by
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search compareC
  refine ⟨g,cg,?_⟩
  intro K L _ _ _ _ a l z m b e ha hz hb X r h
  obtain ⟨u,hu,he⟩ := hg ((m,b),r) (has_preimage hz ha hb h)
  have eq : normal m (send b u) = normal m r := of_decide_eq_true he
  refine ⟨u,hu,send_down hb ((normal_iff hz _).mp ?_)⟩
  rw [eq]
  exact (normal_iff hz _).mpr h

abbrev Call := (A × A) × A × Prepared

def runInput (inv : Inv) (v : Call) : Big :=
  let t := makeQuery inv v.2.2
  (t.1,t.2.1,t.2.2.2.1,t.2.2.2.2,some v.2.1)

def build (s D : B) (p : Plan) (u : B) : Call :=
  let b := p.1.1.2
  (p.1.1,p.1.2.1,p.1.1.1,liftList b s,charts p,liftList b D ++ u)

def respond (inv : Inv) (v : Call) (r : Result) : Return :=
  (v.1,convertAnswer inv v.2.2.1 v.2.2.2.2.1.1 r)

lemma runC (ci : Computable₂ inv) : Computable (runInput inv) := by
  have h : Computable (fun v : Call => makeQuery inv v.2.2) := (queryC ci).comp (snd.comp snd)
  have c := snd.comp (snd.comp (snd.comp h))
  exact (fst.comp h).pair ((fst.comp (snd.comp h)).pair ((fst.comp c).pair
    ((snd.comp c).pair (option_some.comp (fst.comp snd)))))

lemma respondC (ci : Computable₂ inv) : Computable₂ (respond inv) := by
  refine Computable₂.mk ?_
  exact (fst.comp fst).pair ((convertC ci).comp (snd.comp (snd.comp fst)) snd)

def Unitary :=
  ∃ g : Big →. Result, Partrec g ∧ ∀ (L : Type) [Field L] [NumberField L] (z : L) (m : A),
    goodField z m → ∀ s (w : Pack) E d (σ : L ≃ₐ[ℚ] L), w.1.1 = true →
    (∀ t, σ (σ t) = t) → val z d = σ z → σ z ≠ z →
    ∃ r ∈ g (m,s,arguments w,E,some d), quality z (normSet z s w E σ) r

lemma dispatch (H : Unitary) (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ g : Call →. Result, Partrec g ∧ ∀ (K L : Type) [Field K] [NumberField K] [Field L]
      [NumberField L] (a : K) (l : A) (z : L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L),
      goodField a l → ∀ s q F D p u, consistent a q F p z e σ →
      exceptions z (rise p.1.1.2 q) (liftList p.1.1.2 D) (liftList p.1.1.2 D ++ u) →
      ∃ r ∈ g (build s D p u), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := H
  obtain ⟨g,cg,hg⟩ := down
  refine ⟨_,((cf.comp (runC ci)).map (respondC ci)).bind (cg.comp snd).to₂,?_⟩
  intro K L _ _ _ _ a l z e σ ha s q F D p u hc he
  have hz := hc.1.1
  let E := delete inv p.1.1.1 (charts p).1 (liftList p.1.1.2 D ++ u)
  obtain ⟨r,hr,h⟩ := hf L z _ hz (liftList p.1.1.2 s) (charts p) E p.1.2.1 σ rfl
    hc.1.2.2.2.2.2.1 hc.1.2.2.1 hc.1.2.2.2.1
  have h' := changeValues (hi L z _ hz) (orbitMatch hc hi he) h
  obtain ⟨t,ht,ht'⟩ := hg K L a l z _ _ e ha hz hc.1.2.1 _ _ h'
  exact ⟨t,Part.mem_bind_iff.mpr ⟨_,Part.mem_map (respond inv (build s D p u)) hr,ht⟩,ht'⟩

def task (u : Job) : Input := (u.1,u.2.2.1,u.2.2.2.1)

lemma taskC : Computable task :=
  fst.pair ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))

lemma buildC :
    Computable₂ (fun v : Job × Plan => build v.1.2.1 v.1.2.2.2.2 v.2) := by
  have p : Computable (fun t : (Job × Plan) × B => t.1.2) := snd.comp fst
  have j : Computable (fun t : (Job × Plan) × B => t.1.1) := fst.comp fst
  have mb := fst.comp (fst.comp p)
  have cs := liftsC.comp (snd.comp mb) (fst.comp (snd.comp j))
  have cd := liftsC.comp (snd.comp mb) (snd.comp (snd.comp (snd.comp (snd.comp j))))
  refine Computable₂.mk ?_
  exact mb.pair ((fst.comp (snd.comp (fst.comp p))).pair ((fst.comp mb).pair
    (cs.pair ((chartsC.comp p).pair (list_append.comp cd snd)))))

lemma nz (hs : ¬ rational a q F) : uni a q ≠ 0 := by
  intro h
  apply hs
  rintro t ⟨p,_,_,hm⟩
  change rootMultiplicity t (uni a p) < rootMultiplicity t (uni a q) at hm
  simp [h] at hm

end Twin

namespace ChartChoice
open Computable FieldSysCommon Polynomial SplitPoleTable SplitCoordinates Twin

variable {inv : Inv}

lemma pipe {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {f : X →. Y} {g : Y →. Z} (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun x => (f x).bind g) := hf.bind (hg.comp snd).to₂

lemma baseCase (H : Aff) (J : Tor) (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ f : Job × Pack →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ s q F D w, line a q ≠ 0 → faithful a q F w →
        ∃ r ∈ f ((l,s,q,F,D),w), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := runReady H J ci
  obtain ⟨g,cg,hg⟩ := SplitPoleTable.table
  have head : Computable (fun t : Job × Pack => (t.1.1,univar t.1.2.2.1)) :=
    (fst.comp fst).pair (univarC.comp (fst.comp (snd.comp (snd.comp fst))))
  have out : Computable₂ (fun t : Job × Pack => fun roots : B =>
      (t.1.1,t.1.2.1,t.2,t.1.2.2.2.2 ++ roots)) := by
    have v : Computable (fun t : (Job × Pack) × B => t.1.1) := fst.comp fst
    exact ((fst.comp v).pair ((fst.comp (snd.comp v)).pair ((snd.comp fst).pair
      (list_append.comp (snd.comp (snd.comp (snd.comp (snd.comp v)))) snd)))).to₂
  refine ⟨_,pipe ((cg.comp head).map out) cf,?_⟩
  intro K _ _ a l ha s q F D w hq hw
  obtain ⟨u,hu,_,hspec⟩ := hg K a l ha.1 ha.2 (univar q) hq
  have he : exceptions a q D (D ++ u) := by
    intro x
    rw [List.map_append,List.mem_append,hspec]
    rfl
  obtain ⟨r,hr,h⟩ := hf K a l ha (hi K a l ha) s q F D w _ hw he
  exact ⟨r,Part.mem_bind_iff.mpr ⟨_,Part.mem_map (fun t => (l,s,w,D ++ t)) hu,hr⟩,h⟩

lemma torusCase (H : Unitary) (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ f : Job × Plan →. Result, Partrec f ∧ ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] (a : K) (l : A) (z : L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L),
      goodField a l → ∀ s q F D p, line a q ≠ 0 → consistent a q F p z e σ →
        ∃ r ∈ f ((l,s,q,F,D),p), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := Twin.dispatch H ci hi
  obtain ⟨g,cg,hg⟩ := SplitPoleTable.table
  have c : Computable (fun v : Job × Plan =>
      (v.2.1.1.1,univar (rise v.2.1.1.2 v.1.2.2.1))) := by
    have mb : Computable (fun v : Job × Plan => v.2.1.1) := fst.comp (fst.comp snd)
    exact (fst.comp mb).pair
      (univarC.comp (riseC.comp (snd.comp mb) (fst.comp (snd.comp (snd.comp fst)))))
  refine ⟨_,pipe ((cg.comp c).map buildC) cf,?_⟩
  intro K L _ _ _ _ a l z e σ ha s q F D p hq hz
  have hn : line z (rise p.1.1.2 q) ≠ 0 := by
    rw [line_up hz.1.2.1,Polynomial.map_ne_zero_iff e.injective]
    exact hq
  obtain ⟨u,hu,_,ht⟩ := hg L z _ hz.1.1.1 hz.1.1.2 (univar (rise p.1.1.2 q)) hn
  have he : exceptions z (rise p.1.1.2 q) (liftList p.1.1.2 D) (liftList p.1.1.2 D ++ u) := by
    intro x
    rw [List.map_append,List.mem_append,ht]
    rfl
  obtain ⟨r,hr,h⟩ := hf K L a l z e σ ha s q F D p u hz he
  exact ⟨r,Part.mem_bind_iff.mpr ⟨_,Part.mem_map (build s D p) hu,hr⟩,h⟩

abbrev Choice := Bool × Pack × Plan

def accepts (f : A → Bool) (inv : Inv) (j : Job) (c : Choice) :=
  bif c.1 then ok inv (task j) c.2.1 else Twin.test f inv (task j) c.2.2

lemma acceptsC {f : A → Bool} (cf : Computable f) (ci : Computable₂ inv) :
    Computable₂ (accepts f inv) := by
  refine Computable₂.mk ?_
  exact Computable.cond (fst.comp snd) ((okC ci).comp (taskC.comp fst) (fst.comp (snd.comp snd)))
    ((Twin.testC cf ci).comp (taskC.comp fst) (snd.comp (snd.comp snd)))

lemma existsChoice {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    {f : A → Bool} (hf : rightLegal f) (ha : goodField a l) (hi : invOK inv)
    (s D : B) {q : P} {F : List P} (hq : line a q ≠ 0) (hF : few a q F) :
    ∃ c, accepts f inv (l,s,q,F,D) c = true := by
  by_cases hs : rational a q F
  · obtain ⟨w,hw⟩ := pack_exists ha hq hF hs
    exact ⟨(true,w,default),(ok_spec ha (hi K a l ha) _).mpr hw⟩
  obtain ⟨p,hp⟩ := existsPlan hf ha hi (Twin.nz hs) hF hs
  exact ⟨(false,default,p),hp⟩

theorem solve (H : Aff) (J : Tor) (U : Unitary) :
    ∃ f : Job →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ s q F D, few a q F →
        ∃ r ∈ f (l,s,q,F,D), quality a (source a s q F D) r := by
  obtain ⟨inv,ci,hi⟩ := inverseProgram
  obtain ⟨f,cf,hf⟩ := ReducedJointSplit.valid_test
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search (acceptsC cf ci)
  obtain ⟨u,cu,hu⟩ := baseCase H J ci hi
  obtain ⟨v,cv,hv⟩ := torusCase U ci hi
  have ct : Computable trivialQ := zeroTestC.comp fst (univarC.comp (fst.comp (snd.comp snd)))
  have cLeft : Computable (fun w : Job × Choice => (w.1,w.2.2.1)) :=
    fst.pair (fst.comp (snd.comp snd))
  have cRight : Computable (fun w : Job × Choice => (w.1,w.2.2.2)) :=
    fst.pair (snd.comp (snd.comp snd))
  refine ⟨_,Partrec.cond ct (const emptyAnswer).partrec (cg.bind
    (Partrec.cond (fst.comp snd) (cu.comp cLeft) (cv.comp cRight)).to₂),?_⟩
  intro K _ _ a l ha s q F D hF
  have ht : trivialQ (l,s,q,F,D) = true ↔ line a q = 0 := zero_spec ha.1 _
  dsimp only
  cases h : trivialQ (l,s,q,F,D) with
  | true =>
    have hq := ht.mp h
    exact ⟨emptyAnswer,Part.mem_some _,by simp [quality,emptyAnswer,source,hq]⟩
  | false =>
    have hq : line a q ≠ 0 := mt ht.mpr (by simp [h])
    obtain ⟨⟨b,w,p⟩,hc,ha'⟩ := hg _ (existsChoice hf ha hi s D hq hF)
    cases b with
    | true =>
      have hw := (ok_spec ha (hi K a l ha) (q := q) (F := F) w).mp ha'
      obtain ⟨r,hr,ans⟩ := hu K a l ha s q F D w hq hw
      refine ⟨r,?_,ans⟩
      simp only [Bool.cond_false]
      exact Part.mem_bind_iff.mpr ⟨_,hc,hr⟩
    | false =>
      change Twin.test f inv (l,q,F) p = true at ha'
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ha'
      obtain ⟨L,i,j,z,e,σ,hz⟩ := interpret hf ha h₁
      have hPlan : consistent a q F p z e σ :=
        ⟨hz,(ok_spec hz.1 (hi L z _ hz.1) _).mp h₂⟩
      obtain ⟨r,hr,ans⟩ := hv K L a l z e σ ha s q F D p hq hPlan
      refine ⟨r,?_,ans⟩
      simp only [Bool.cond_false]
      exact Part.mem_bind_iff.mpr ⟨_,hc,hr⟩
end ChartChoice


open Computable SplitCoordinates FieldSysCommon

lemma polar :
    ∃ g : Input →. Bool, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ q F, ∃ b ∈ g (l,q,F), (b = true ↔ ¬ few a q F) := by
  obtain ⟨g,cg,hg⟩ := Conjectures.CenterManuscripts.IntegralPoleTest
  refine ⟨g,cg,?_⟩
  intro K _ _ a l ha q F
  obtain ⟨b,hb,h⟩ := hg K a l ha q F
  refine ⟨b,hb,h.trans ?_⟩
  simp only [few,not_not]
  have e (p : P) := uni_eq a p
  unfold poles
  simp only [e]
  apply Iff.of_eq
  congr 3

lemma mainCase :
    ∃ f : Job →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ s q F D, ¬ few a q F →
      ∃ r ∈ f (l,s,q,F,D), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := PoleCharts.finish Conjectures.CenterManuscripts.FieldUnitEquation
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha s q F D hm
  have h : PoleCharts.many a q F := by
    have hb := not_not.mp hm
    refine ⟨hb.1,?_⟩
    convert hb.2 using 2
    ext t
    cases t <;> rfl
  obtain ⟨c,hc,hnd,he⟩ := hf K a l ha s q F D h
  refine ⟨(some c,[]),hc,hnd,fun x => (he x).trans ?_⟩
  unfold PoleCharts.answerSet PoleCharts.fits
  rfl

theorem solve (H : Aff) (J : Tor) (U : Twin.Unitary) :
    ∃ f : Job →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ s q F D,
      ∃ r ∈ f (l,s,q,F,D), quality a (source a s q F D) r := by
  obtain ⟨d,cd,hd⟩ := polar
  obtain ⟨g,cg,hg⟩ := mainCase
  obtain ⟨f,cf,hf⟩ := ChartChoice.solve H J U
  refine ⟨_,(cd.comp Twin.taskC).bind (Partrec.cond snd (cg.comp fst) (cf.comp fst)).to₂,?_⟩
  intro K _ _ a l ha s q F D
  obtain ⟨b,hb,h⟩ := hd K a l ha q F
  cases b with
  | true =>
    obtain ⟨r,hr,h⟩ := hg K a l ha s q F D (h.mp rfl)
    exact ⟨r,Part.mem_bind_iff.mpr ⟨true,hb,hr⟩,h⟩
  | false =>
    obtain ⟨r,hr,h⟩ := hf K a l ha s q F D (not_not.mp <| mt h.mpr (by decide))
    exact ⟨r,Part.mem_bind_iff.mpr ⟨false,hb,hr⟩,h⟩
end UniformLine

open UniformLine
theorem Conjectures.CenterManuscripts.IntegralLineFractions : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); (∃ f : A × B × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B), ∃ r ∈ f (l,s,F,D), answer a {x | x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,0) p ∈ O a s} r) → (∃ f : A × B × List P × B × Option A →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → ∃ r ∈ f (l,s,F,D,b), answer a {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s} r) → (∃ f : A × B × P × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (q : P) (F : List P) (D : B), ∃ r ∈ f (l,s,q,F,D), answer a {x | x ∉ D.map (val a) ∧ ev a (x,0) q ≠ 0 ∧ ∀ p ∈ F, ev a (x,0) p / ev a (x,0) q ∈ O a s} r)) := by
  classical
  intro A P pol valid val Z B T S R O ev answer H J
  have qual (K : Type) [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) :
      answer a Y r ↔ SplitCoordinates.quality a Y r := by
    rcases r with ⟨_|u,y⟩ <;> rfl
  have aff : SplitCoordinates.Aff := by
    obtain ⟨g,cg,hg⟩ := H
    refine ⟨g,cg,?_⟩
    intro K _ _ a l ha s G D
    obtain ⟨r,hr,h⟩ := hg K a l ha s G D
    exact ⟨r,hr,(qual K a _ r).mp h⟩
  have tor : SplitCoordinates.Tor := by
    obtain ⟨g,cg,hg⟩ := J
    refine ⟨g,cg,?_⟩
    intro K _ _ a l ha s G D
    obtain ⟨r,hr,h⟩ := hg K a l ha s G D none (AlgEquiv.refl : K ≃ₐ[ℚ] K) (fun _ => rfl) (by simp)
    refine ⟨r,hr,?_⟩
    simp only [Option.isSome_none,Bool.false_eq_true,false_implies,true_and] at h
    exact (qual K a _ r).mp h
  have hJ : Twin.Unitary := by
    obtain ⟨g,cg,hg⟩ := J
    refine ⟨g,cg,?_⟩
    intro K _ _ a l ha s w D d σ hw hs hd hn
    obtain ⟨r,hr,h⟩ := hg K a l ha s (SplitCoordinates.arguments w) D (some d) σ hs
      (by simp only [Option.mem_some_iff]; rintro _ rfl; exact ⟨hd,hn⟩)
    refine ⟨r,hr,?_⟩
    have h' := (qual K a _ r).mp h
    convert h' using 1
    ext x
    simp only [Twin.normSet,SplitCoordinates.target,Set.mem_ofPred_eq,hw,
      true_implies,SplitCoordinates.other,Bool.cond_true,Option.isSome_some]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  obtain ⟨f,cf,hf⟩ := UniformLine.solve aff tor hJ
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha s q F D
  obtain ⟨r,hr,h⟩ := hf K a l ha s q F D
  refine ⟨r,hr,?_⟩
  unfold SplitCoordinates.source at h
  simp only [SplitCoordinates.line_eval] at h
  exact (qual K a _ r).mpr h
