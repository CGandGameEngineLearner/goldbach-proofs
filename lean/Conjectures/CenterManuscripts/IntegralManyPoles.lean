import Mathlib
import Conjectures.CenterManuscripts.FieldValidityTest
import Conjectures.CenterManuscripts.FieldIntegralDecision
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldBoundedRootTable
import Conjectures.CenterManuscripts.UnitPlaceCriterion
import Conjectures.CenterManuscripts.IntegralAffineParameters

/-!
Three poles via three linear forms. Each finite pole gives an identity for
the reciprocal of a linear form. After clearing a finite set of constants
the three forms have exactly the same absolute value away from the exceptional
places. This gives a unit equation. To descend the finite output we use
integer annihilators, avoiding any need to recognize subfields.

Sparse polynomial arithmetic from our local pole-count algorithm. The field
operations, validity test, bounded root search, and normalization algorithm
are imported from the verified Center Manuscripts library.
-/

namespace PoleCharts
open FieldSysCommon Polynomial NumberField

abbrev U := List (A × ℕ)

def one : U := [([1],0)]
def shift (w : A × ℕ) (y : U) : U :=
  y.map fun t => (mulA w.1 t.1,w.2 + t.2)
def prod (x y : U) : U := x.foldr (fun t r => shift t y ++ r) []
def univar (x : P) : U := x.map fun t => (mulA t.1 (powA [] t.2.2), t.2.1)

variable {K : Type} [Field K] [NumberField K] (a : K)

noncomputable def read (x : U) : K[X] := (x.map fun t => C (val a t.1) * X^t.2).sum

@[simp] theorem empty : val a [] = 0 := by simp [val,pol]
@[simp] theorem nil_read : read a [] = 0 := by simp [read]
theorem cons_read (t : A × ℕ) (x : U) :
    read a (t::x) = C (val a t.1) * X^t.2 + read a x := by simp [read]
@[simp] theorem one_read : read a one = 1 := by simp [one,cons_read,val_cons]
@[simp] theorem app_read (x y : U) : read a (x ++ y) = read a x + read a y := by
  simp [read]

theorem ontoVal (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (val a) := FieldRect.val_onto a ha

theorem onto (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) : Function.Surjective (read a) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    exact ⟨x ++ y, app_read ..⟩
  | monomial n b =>
    obtain ⟨x,rfl⟩ := ontoVal a ha b
    exact ⟨[(x,n)], by simp [cons_read, C_mul_X_pow_eq_monomial]⟩

lemma shift_read (w : A × ℕ) (y : U) :
    read a (shift w y) = (C (val a w.1) * X^w.2) * read a y := by
  induction y with
  | nil => simp [shift]
  | cons t l ih =>
    change read a ((mulA w.1 t.1, w.2 + t.2) :: shift w l) = _
    rw [cons_read, ih,cons_read, mul_add]
    simp only [val_mulA,map_mul,pow_add]
    ring

@[simp] theorem prod_read (x y : U) : read a (prod x y) = read a x * read a y := by
  induction x with
  | nil => simp [prod]
  | cons t l ih =>
    change read a (shift t y ++ prod l y) = _
    rw [app_read,shift_read,ih,cons_read,add_mul]

def atIndex (n : ℕ) (x : U) : A :=
  x.foldr (fun t r => bif decide (n = t.2) then addA t.1 r else r) []

theorem coeff_read (x : U) (n : ℕ) : val a (atIndex n x) = (read a x).coeff n := by
  induction x with
  | nil => simp [atIndex]
  | cons t l ih =>
    rw [cons_read,coeff_add,coeff_C_mul_X_pow]
    change val a (bif decide (n = t.2) then addA t.1 (atIndex n l) else atIndex n l) = _
    by_cases h : n = t.2
    · subst n
      simp [val_addA,ih]
    · simp [h,ih]

lemma occurs {x : U} {n : ℕ} (h : (read a x).coeff n ≠ 0) :
    ∃ t ∈ x, t.2 = n := by
  induction x with
  | nil => simp at h
  | cons t l ih =>
    by_cases e : n = t.2
    · exact ⟨t,List.mem_cons_self,e.symm⟩
    rw [cons_read,coeff_add,coeff_C_mul_X_pow,ite_eq_right e,zero_add] at h
    obtain ⟨b,hb,r⟩ := ih h
    exact ⟨b,List.mem_cons_of_mem _ hb,r⟩

def zeroTest (l : A) (x : U) : Bool := x.all fun t => isZeroA l (atIndex t.2 x)
def equal (l : A) (x y : U) : Bool := zeroTest l (x ++ shift ([-1],0) y)
def height (l : A) (x : U) : ℕ :=
  x.foldr (fun t r => bif isZeroA l (atIndex t.2 x) then r else max t.2 r) 0

variable {a} {l : A} (hl : minpoly ℚ a = pol l)
include hl

theorem zero_spec (x : U) : zeroTest l x = true ↔ read a x = 0 := by
  simp only [zeroTest,List.all_eq_true,isZeroA_iff a hl,coeff_read]
  constructor
  · intro h
    ext n
    rw [coeff_zero]
    by_contra bad
    obtain ⟨t,ht,rfl⟩ := occurs a bad
    exact bad (h t ht)
  · intro e t _
    rw [e,coeff_zero]

theorem equal_spec (x y : U) : equal l x y = true ↔ read a x = read a y := by
  rw [equal,zero_spec hl,app_read,shift_read]
  simp [val_cons,← sub_eq_add_neg,sub_eq_zero]

private theorem height_le (x y : U) (n : ℕ) :
    y.foldr (fun t r => bif isZeroA l (atIndex t.2 x) then r else max t.2 r) 0 ≤ n ↔
      ∀ t ∈ y, n < t.2 → (read a x).coeff t.2 = 0 := by
  induction y with
  | nil => simp
  | cons t y ih =>
    simp only [List.foldr_cons,List.forall_mem_cons]
    rw [← ih]
    by_cases h : isZeroA l (atIndex t.2 x) = true
    · have z := (isZeroA_iff a hl _).mp h
      rw [coeff_read] at z
      simp [h,z]
    · have z : (read a x).coeff t.2 ≠ 0 := by
        rw [ne_eq,← coeff_read,← isZeroA_iff a hl]
        exact h
      simp [h,z, max_le_iff]

theorem height_spec (x : U) : height l x = (read a x).natDegree := by
  apply le_antisymm
  · exact (height_le hl x x _).mpr (fun _ _ h => coeff_eq_zero_of_natDegree_lt h)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra bad
    obtain ⟨t,ht,rfl⟩ := occurs a bad
    exact bad ((height_le hl x x _).mp (le_refl (height l x)) t ht hn)
omit hl

section Effective
open Computable

theorem shiftC : Computable₂ shift := by
  refine Computable₂.mk ?_
  exact mapC snd ((mulAC.comp (fst.comp (fst.comp fst)) (fst.comp snd)).pair
    (Primrec.nat_add.to_comp.comp (snd.comp (fst.comp fst)) (snd.comp snd))).to₂

theorem prodC : Computable₂ prod := by
  refine Computable₂.mk ?_
  exact foldC fst (const []) (list_append.comp
    (shiftC.comp (fst.comp snd) (snd.comp fst)) (snd.comp snd)).to₂

theorem univarC : Computable univar :=
  mapC Computable.id ((mulAC.comp (fst.comp snd)
    (powAC.comp (const []) (snd.comp (snd.comp snd)))).pair (fst.comp (snd.comp snd))).to₂

theorem atIndexC : Computable₂ atIndex := by
  refine Computable₂.mk ?_
  exact foldC snd (const []) (Computable.cond
    (Primrec.eq.decide.to_comp.comp (fst.comp fst) (snd.comp (fst.comp snd)))
    (addAC.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂

theorem zeroTestC : Computable₂ zeroTest := by
  refine Computable₂.mk ?_
  exact allC snd (isZeroAC.comp (fst.comp fst) (atIndexC.comp (snd.comp snd) (snd.comp fst))).to₂

theorem heightC : Computable₂ height := by
  refine Computable₂.mk ?_
  exact foldC snd (const 0) (Computable.cond
    (isZeroAC.comp (fst.comp fst) (atIndexC.comp (snd.comp (fst.comp snd)) (snd.comp fst)))
    (snd.comp snd)
    (Primrec.nat_max.to_comp.comp (snd.comp (fst.comp snd)) (snd.comp snd))).to₂

variable {V : Type} [Primcodable V]
lemma eqC {x : V → A} {p q : V → U} (cx : Computable x) (cp : Computable p) (cq : Computable q) :
    Computable (fun v => equal (x v) (p v) (q v)) :=
  zeroTestC.comp cx (list_append.comp cp (shiftC.comp (const ([-1],0)) cq))

lemma bothC {x y : V → Bool} (cx : Computable x) (cy : Computable y) :
    Computable (fun v => x v && y v) := Primrec.and.to_comp.comp cx cy

end Effective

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
    rw [← map_val, val, ← hl, minpoly.aeval,map_zero]
  · rw [triangle]
    exact lift_ray e he hq hz (neg_ne_zero.mpr h₁)

open Computable
open AffineParameter (num numC vn valid)

lemma present (L : Type) [Field L] [NumberField L] :
    ∃ (z : L) (m : A), valid z m := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨m,hm⟩ := FieldRect.pol_onto (minpoly ℚ z)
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
  simp only [base,line,read,List.map_map,Function.comp_def,subst_eval]

lemma minus_eval (z : L) (u v : A) : val z (minus u v) = val z u - val z v := by
  simp [minus,val_cons,val_addA,val_mulA,sub_eq_add_neg]

lemma vec_join (z : L) (r s : R) : vec z (joinR r s) = vec z r + vec z s := by
  simp [vec,joinR,val_addA,Prod.mk_add_mk]

lemma lin_eval (z : L) (r : R) : read z (lin r) = form (vec z r) := by
  simp [lin,cons_read,form,vec]

lemma vec_onto {z : L} {m : A} (hz : valid z m) : Function.Surjective (vec z) := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := ontoVal z hz.2 x
  obtain ⟨v,rfl⟩ := ontoVal z hz.2 y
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
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldValidityTest
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search (planC cf)
  refine ⟨g,cg,?_⟩
  intro K _ _ a l ha q F hm
  have ex : ∃ w, checkPlan f (l,q,F) w = true := by
    obtain ⟨L,i,j,y,h₀,r,s,hd,hr,hs,h⟩ := acquire ha.1 hm.1 hm.2
    obtain ⟨z,m,hz⟩ := present L
    obtain ⟨b,rfl⟩ := ontoVal z hz.2 y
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

theorem Conjectures.CenterManuscripts.IntegralManyPoles : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); let uni := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => (p.map (fun t => Polynomial.C (algebraMap K (AlgebraicClosure K) (val a t.1 * (0 : K)^t.2.2)) * (Polynomial.X : Polynomial (AlgebraicClosure K))^t.2.1)).sum; let many := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; let poles : Set (Option (AlgebraicClosure K)) := {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with | none => Q.natDegree < (uni a p).natDegree | some x => (uni a p).rootMultiplicity x < Q.rootMultiplicity x}; Q ≠ 0 ∧ 3 ≤ poles.ncard; (∃ F : A × A →. List A, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ v ∈ F (l,b), let w := v.map (val a); w.Nodup ∧ ∀ x : K, (x ∈ w ↔ U x ∧ U (1-x))) → (∃ f : A × B × P × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (q : P) (F : List P) (D : B), many a q F → ∃ r ∈ f (l,s,q,F,D), r.1.isSome = true ∧ answer a {x | x ∉ D.map (val a) ∧ ev a (x,0) q ≠ 0 ∧ ∀ p ∈ F, ev a (x,0) p / ev a (x,0) q ∈ O a s} r)) := by
  classical
  intro A P pol valid val Z B T S R O ev answer uni many H
  obtain ⟨f,cf,hf⟩ := PoleCharts.finish H
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha s q F D hm
  have e : uni a = PoleCharts.uni a := funext fun p => (PoleCharts.uni_eq a p).symm
  unfold many at hm
  rw [e] at hm
  have hw : PoleCharts.many a q F := by
    refine ⟨hm.1,?_⟩
    convert hm.2 using 2
    ext t
    cases t <;> rfl
  obtain ⟨c,hc,hnd,h⟩ := hf K a l ha s q F D hw
  refine ⟨(some c,[]),hc,rfl,hnd,?_⟩
  intro x
  apply (h x).trans
  unfold PoleCharts.answerSet PoleCharts.fits
  simp only [PoleCharts.line_eval]
  rfl
