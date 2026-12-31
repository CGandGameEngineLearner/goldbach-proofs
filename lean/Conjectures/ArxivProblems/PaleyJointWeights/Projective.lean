import Mathlib
import Conjectures.ArxivProblems.PaleySupportGap
import Conjectures.ArxivProblems.PowerCliqueSpectrum

/-!
# Conference eigenvectors, changes of chart and circle geometry

A circle here is the support of a signed minimum mode of either sign.
The affine classification in PaleySupportGap applies after a chart change.
The completed lines will test signs in the reduced kernel.
-/

/-!
# Eigenvectors of the projective conference matrix

We keep mode entries integral. The two scalar specializations needed for
lifting are complex eigenvectors and vectors in the reduced kernel.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

/-- The augmented quadratic character matrix. -/
def conf : Option E → Option E → ℤ
  | none, none => 0
  | some x, some y => quadraticChar E (x-y)
  | _, _ => 1

lemma symmetry (D : OrderData E p) (x y : Option E) : conf x y = conf y x := by
  cases x <;> cases y <;> first | rfl | exact D.symm _ _

def Law {R : Type*} [CommRing R] (t : R) (w : Option E → R) : Prop :=
  ∀ x, ∑ y, (conf x y : R)*w y = t*w x

abbrev Eigen (p : ℕ) (e : ℤ) (f : Option E → ℂ) := Law ((e:ℂ)*p) f

/-- The sign parameter is specified separately. -/
structure Mode (p : ℕ) (e : ℤ) (h : Option E → ℤ) : Prop where
  signed : ∀ x, h x ≠ 0 → PM (h x)
  size : (marks h).card = p+1
  law : Law (e*p) h

def HasMode (p : ℕ) (e : ℤ) (A : Finset (Option E)) : Prop :=
  ∃ h, Mode p e h ∧ marks h = A

def Circle (p : ℕ) (A : Finset (Option E)) := ∃ e, PM e ∧ HasMode p e A

lemma Circle.size (H : Circle p A) : A.card = p+1 := by
  obtain ⟨_,_,_,hh,rfl⟩ := H
  exact hh.size

section

variable {R : Type*} [CommRing R] {t : R} {v w : Option E → R}

lemma Law.diff (hw : Law t w) (hv : Law t v) (b : R) :
    Law t (fun x => w x - b*v x) := by
  intro x
  simp only [mul_sub,sum_sub_distrib,hw x]
  rw [show (∑ y, (conf x y:R)*(b*v y)) = b*∑ y, (conf x y:R)*v y by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _,hv x,mul_left_comm b]

lemma Law.total {ι : Type*} {a : ι → Option E → R} {U : Finset ι}
    (ha : ∀ i ∈ U, Law t (a i)) (b : ι → R) :
    Law t (fun x => ∑ i ∈ U, a i x * b i) := by
  intro x
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_mul,ha i hi x]

lemma Law.cast (R : Type*) [CommRing R] {n : ℤ} (H : Law n h) :
    Law (n:R) (fun x => (h x:R)) := by
  intro x
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_id] using congrArg (Int.cast (R := R)) (H x)

lemma Mode.eigen (M : Mode p e h) : Eigen p e (fun x => (h x:ℂ)) := by
  simpa only [Int.cast_mul,Int.cast_natCast] using M.law.cast ℂ

lemma Mode.kernel [CharP E p] (M : Mode p e h) : Law 0 (fun x => (h x:E)) := by
  simpa only [Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero E p,mul_zero] using M.law.cast E

lemma integer_of_cast (h₀ : Eigen p e (fun x => (h x:ℂ))) :
    Law (e*p) h := by
  intro x
  apply Int.cast_injective (α := ℂ)
  simpa only [Int.cast_sum,Int.cast_id,Int.cast_mul,Int.cast_natCast] using h₀ x

end

lemma opposite (D : OrderData E p) (he : PM e)
    {f : Option E → ℂ} (hf : Eigen p e f) (hh : Mode p (-e) h) :
    ∑ x, (h x:ℂ)*f x = 0 := by
  have h₁ : ((e:ℂ)*p) * ∑ x, (h x:ℂ)*f x = ((-e:ℤ):ℂ)*p * ∑ x, (h x:ℂ)*f x := by
    rw [Finset.mul_sum,Finset.mul_sum]
    simp_rw [mul_left_comm ((e:ℂ)*p) (h _ : ℂ),← hf _,← mul_assoc (((-e:ℤ):ℂ)*p),
      ← hh.eigen _,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [symmetry D x y]
    ring
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast D.power.one_lt.ne_zero
  apply (mul_eq_zero.mp (show ((e:ℂ)*p-((-e:ℤ):ℂ)*p)*(∑ x, (h x:ℂ)*f x) = 0 by
    rw [sub_mul,h₁,sub_self])).resolve_left
  rw [Int.cast_neg,neg_mul,sub_neg_eq_add,← two_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero he.cast_ne hn)

/-- The extra integer relations that remember the original sign. -/
structure Reduced (p : ℕ) (e : ℤ) (w : Option E → E) : Prop where
  kernel : Law 0 w
  perp : ∀ h, Mode p (-e) h → ∑ x, (h x:E)*w x = 0

lemma transfer [CharP E p] (D : OrderData E p) (he : PM e)
    {f : Option E → ℂ} (hf : Eigen p e f) (hn : f ≠ 0) :
    ∃ w : Option E → E, w ≠ 0 ∧ Reduced p e w ∧ marks w ⊆ marks f := by
  obtain ⟨w,hw,ht⟩ := reduce (E := E) hn
  refine ⟨w,hw,⟨?_,fun g hg => ht g (opposite D he hf hg)⟩,ht.subset⟩
  intro x
  let r := fun y => conf x y - (if x = y then e*(p:ℤ) else 0)
  have hr : ∑ i, (r i : ℂ) * f i = 0 := by
    simp only [r,Int.cast_sub,apply_ite (Int.cast (R := ℂ)),Int.cast_mul,Int.cast_natCast,
      Int.cast_zero,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    exact sub_eq_zero.mpr (hf x)
  simpa [r,CharP.cast_eq_zero E p] using ht r hr


end PaleyJoint
end

/-!
# A signed chart change

Use the involution that exchanges a and infinity and agrees with reciprocal
translation away from this pair. The signs in the multiplier make it an
exact symmetry of the conference matrix.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

def flipAt : Option E → Option E → Option E
  | none, x => x
  | some a, none => some a
  | some a, some x => if x = a then none else some (a + (x-a)⁻¹)

def multiplier : Option E → Option E → ℤ
  | none, _ => 1
  | some _, none => 1
  | some a, some x => if x = a then 1 else quadraticChar E (x-a)

variable (a : Option E)

omit [Fintype E] in
@[simp] lemma flip_none : flipAt a none = a := by cases a <;> rfl

omit [Fintype E] in
@[simp] lemma flip_twice (x : Option E) : flipAt a (flipAt a x) = x := by
  cases a with
  | none => rfl
  | some c =>
    cases x with
    | none => simp [flipAt]
    | some x =>
      by_cases hx : x = c
      · simp [flipAt,hx]
      have h := sub_ne_zero.mpr hx
      simp [flipAt,hx,h,add_sub_cancel_left]

omit [Fintype E] in
def perm : Equiv.Perm (Option E) :=
  Function.Involutive.toPerm (flipAt a) (flip_twice a)

omit [Fintype E] in
lemma flip_inj : Function.Injective (flipAt a) := (perm a).injective

lemma multiplier_pm (x : Option E) : PM (multiplier a x) := by
  cases a with
  | none => exact Or.inl rfl
  | some c =>
    cases x with
    | none => exact Or.inl rfl
    | some x =>
      by_cases hx : x = c
      · simp [hx,multiplier,PM]
      simpa only [PM,multiplier,ite_eq_right hx] using
        (quadraticChar_dichotomy (sub_ne_zero.mpr hx) : PM (quadraticChar E (x-c)))

lemma multiplier_eq (x : Option E) : multiplier a (flipAt a x) = multiplier a x := by
  cases a with
  | none => rfl
  | some c =>
    cases x with
    | none => simp [flipAt,multiplier]
    | some x =>
      by_cases hx : x = c
      · simp [flipAt,hx,multiplier]
      have h := sub_ne_zero.mpr hx
      simp [flipAt,hx,h,multiplier,chi_inv h]

lemma flip_conf (D : OrderData E p) (x y : Option E) :
    conf (flipAt a x) (flipAt a y) = multiplier a x * multiplier a y * conf x y := by
  cases a with
  | none => simp [flipAt,multiplier]
  | some c =>
    cases x with
    | none =>
      cases y with
      | none => simp [flipAt,conf]
      | some y =>
        by_cases hy : y = c
        · simp [hy,flipAt,conf,multiplier]
        simp only [flipAt,ite_eq_right hy,conf,multiplier,one_mul,mul_one]
        rw [D.symm,add_sub_cancel_left,chi_inv (sub_ne_zero.mpr hy)]
    | some x =>
      cases y with
      | none =>
        by_cases hx : x = c
        · simp [hx,flipAt,conf,multiplier]
        simp [flipAt,conf,multiplier,hx,chi_inv (sub_ne_zero.mpr hx)]
      | some y =>
        by_cases hx : x = c
        · subst x
          by_cases hy : y = c
          · simp [hy,flipAt,conf,multiplier]
          simp only [flipAt,multiplier,ite_true,ite_eq_right hy,conf,one_mul]
          rw [D.symm c y]
          exact (show PM (quadraticChar E (y-c)) from
            quadraticChar_dichotomy (sub_ne_zero.mpr hy)).sq.symm
        by_cases hy : y = c
        · subst y
          simp only [flipAt,multiplier,ite_true,ite_eq_right hx,conf,mul_one]
          exact (show PM (quadraticChar E (x-c)) from
            quadraticChar_dichotomy (sub_ne_zero.mpr hx)).sq.symm
        have ha := sub_ne_zero.mpr hx
        have hb := sub_ne_zero.mpr hy
        have he : (x-c)⁻¹-(y-c)⁻¹ = (y-x)*(x-c)⁻¹*(y-c)⁻¹ := by field_simp; ring
        simp only [flipAt,multiplier,ite_eq_right hx,ite_eq_right hy,conf,add_sub_add_left_eq_sub]
        rw [he,map_mul,map_mul,chi_inv ha,chi_inv hb,D.symm y x]
        ring

def chart (A : Finset (Option E)) := A.image (flipAt a)

omit [Fintype E] in
@[simp] lemma in_chart (x : Option E) : x ∈ chart a A ↔ flipAt a x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [flip_twice]
  exact fun h => mem_image.mpr ⟨_,h,flip_twice a x⟩

omit [Fintype E] in
@[simp] lemma chart_twice (A : Finset (Option E)) : chart a (chart a A) = A := by
  ext; simp

omit [Fintype E] in
@[simp] lemma chart_size (A : Finset (Option E)) : (chart a A).card = A.card :=
  card_image_of_injective _ (flip_inj a)

omit [Fintype E] in
@[simp] lemma chart_inter (A B : Finset (Option E)) :
    chart a (A ∩ B) = chart a A ∩ chart a B := by ext; simp

def twist {R : Type*} [CommRing R] (w : Option E → R) (x : Option E) :=
  (multiplier a x:R)*w (flipAt a x)

lemma twist_marks {R : Type*} [CommRing R] (w : Option E → R) :
    marks (twist a w) = chart a (marks w) := by
  ext x
  rw [marked,in_chart,marked,twist]
  rcases multiplier_pm a x with he|he <;> simp [he]

lemma Law.change {R : Type*} [CommRing R] {t : R} {w : Option E → R}
    (D : OrderData E p) (H : Law t w) : Law t (twist a w) := by
  intro x
  rw [twist,mul_left_comm,← H (flipAt a x),
    ← Equiv.sum_comp (perm a) (fun z => (conf (flipAt a x) z:R)*w z),Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change _ = _ * ((conf (flipAt a x) (flipAt a y):R) * w (flipAt a y))
  rw [flip_conf a D,Int.cast_mul,Int.cast_mul,twist]
  rcases multiplier_pm a x with he|he <;> simp only [he,Int.cast_neg,Int.cast_one] <;> ring

lemma Mode.change (D : OrderData E p) (H : Mode p e h) : Mode p e (twist a h) := by
  refine ⟨?_,by rw [twist_marks,chart_size,H.size],H.law.change a D⟩
  intro x hx
  rw [twist,Int.cast_id] at hx ⊢
  exact (multiplier_pm a x).mul (H.signed _ (right_ne_zero_of_mul hx))

lemma HasMode.change (D : OrderData E p) (H : HasMode p e A) : HasMode p e (chart a A) := by
  obtain ⟨h,hh,rfl⟩ := H
  exact ⟨_,hh.change a D,twist_marks a h⟩

lemma Circle.change (D : OrderData E p) (H : Circle p A) : Circle p (chart a A) := by
  obtain ⟨e,he,hh⟩ := H
  exact ⟨e,he,hh.change a D⟩

lemma Reduced.change {w : Option E → E} (D : OrderData E p) (H : Reduced p e w) :
    Reduced p e (twist a w) := by
  refine ⟨H.kernel.change a D,?_⟩
  intro h hh
  have he := H.perp _ (hh.change a D)
  rw [← Equiv.sum_comp (perm a)] at he
  refine Eq.trans (sum_congr rfl fun x _ => ?_) he
  change _ = ((twist a h (flipAt a x):ℤ):E)*w (flipAt a x)
  rw [twist,twist,multiplier_eq,flip_twice,Int.cast_id,Int.cast_mul]
  ring


end PaleyJoint
end

/-!
# Circle intersections by change of frame

The previously verified classification of affine minimum eigenfunctions
suffices also for projective circles, by putting a point outside the union
at infinity.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

def affine {I : Type*} (S : Finset I) : Finset (Option I) := S.map ⟨some,Option.some_injective _⟩

@[simp] lemma mem_affine {I : Type*} {S : Finset I} {x : I} :
    some x ∈ affine S ↔ x ∈ S := by simp [affine]

@[simp] lemma none_affine {I : Type*} {S : Finset I} : none ∉ affine S := by simp [affine]

@[simp] lemma card_affine {I : Type*} (S : Finset I) : (affine S).card = S.card :=
  card_map _

@[simp] lemma affine_inter {I : Type*} [DecidableEq I] (S T : Finset I) :
    affine (S ∩ T) = affine S ∩ affine T := by
  ext x
  cases x <;> simp

def extend {I R : Type*} [Zero R] (g : I → R) : Option I → R
  | none => 0
  | some x => g x

lemma extend_marks {I R : Type*} [Zero R] [Fintype I] (g : I → R) :
    marks (extend g) = affine (marks g) := by
  ext x
  cases x <;> simp [extend]

lemma off_marks {I R : Type*} [Zero R] [Fintype I] {w : Option I → R} (h : w none = 0) :
    affine (marks fun x => w (some x)) = marks w := by
  ext x
  cases x <;> simp [h]

lemma off_eigen {f : Option E → ℂ} (h : f none = 0) (hf : Eigen p e f) :
    Wave p e (fun x => f (some x)) := by
  intro x
  have := hf (some x)
  rw [Fintype.sum_option,h,mul_zero,zero_add] at this
  exact this

lemma off_kernel {w : Option E → E} (h : w none = 0) (hw : Law 0 w) :
    Null (fun x => w (some x)) := by
  intro x
  have := hw (some x)
  rw [Fintype.sum_option,h,mul_zero,zero_add,zero_mul] at this
  exact this

lemma extend_eigen (D : OrderData E p) (he : PM e) {g : E → ℂ} (hw : Wave p e g) :
    Eigen p e (extend g) := by
  intro x
  rw [Fintype.sum_option]
  cases x with
  | none => simp [extend,conf,D.wave_zero he hw]
  | some x => simpa [extend,conf,action] using hw x

lemma oval_mode (D : OrderData E p) (c : E) {u : E} (hu : u ≠ 0) :
    Mode p (parity p (-(u^(p-1)))) (extend (mode p c u)) := by
  refine ⟨?_,by rw [extend_marks,mode_mark,card_affine,D.oval_card _ hu],?_⟩
  · rintro (_|x) h
    · exact (h rfl).elim
    exact signed (by rw [← mode_mark,marked]; exact h)
  apply integer_of_cast
  convert extend_eigen D (pm _ _) (D.mode_wave c hu) using 1
  ext x
  cases x <;> simp [extend,vec]

lemma Circle.ordinary (D : OrderData E p) (H : Circle p A) (hn : none ∉ A) :
    ∃ c u : E, u ≠ 0 ∧ A = affine (oval p c u) := by
  obtain ⟨e,he,h,hh,rfl⟩ := H
  rw [marked,not_not] at hn
  let g : E → ℂ := vec fun z => h (some z)
  have hv : affine (marks g) = marks h := by rw [vec_marks,off_marks hn]
  have hs := hh.size
  rw [← hv,card_affine] at hs
  have hg : Wave p e g := off_eigen (by rw [hn,Int.cast_zero]) hh.eigen
  have h₀ : g ≠ 0 := by intro hz; simp [hz,marks] at hs
  obtain ⟨c,u,hu,hm⟩ := D.minimum_oval he hg h₀ hs.le
  exact ⟨c,u,hu,by rw [← hm,hv]⟩

theorem Circle.agree (D : OrderData E p) (H : Circle p A) (J : Circle p B)
    (h : 2 < (A ∩ B).card) : A = B := by
  have hd : (A ∪ B).card < (univ : Finset (Option E)).card := by
    rw [card_univ,Fintype.card_option,D.size]
    have := card_union_le A B
    rw [H.size,J.size] at this
    nlinarith [D.large]
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hd
  obtain ⟨c,u,hu,ha⟩ := (H.change x D).ordinary D (by
    rw [in_chart,flip_none];exact fun hx' => hx (mem_union_left _ hx'))
  obtain ⟨d,v,hv,hb⟩ := (J.change x D).ordinary D (by
    rw [in_chart,flip_none];exact fun hx' => hx (mem_union_right _ hx'))
  rw [← chart_size x,chart_inter,ha,hb,← affine_inter,card_affine] at h
  have he : chart x A = chart x B := by rw [ha,hb,(D.three hu hv h).2]
  rw [← chart_twice x A,he,chart_twice]

lemma Circle.bound (D : OrderData E p) (H : Circle p A) (J : Circle p B) (hn : A ≠ B) :
    (A ∩ B).card ≤ 2 := le_of_not_gt fun h => hn (H.agree D J h)

end PaleyJoint
end

/-!
# Completed affine lines

At an exterior point the directions to a line exhaust all directions but
the direction of the line itself.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {x y z c u v : E} (D : OrderData E p)

def base (E : Type*) [Field E] [Fintype E] [DecidableEq E] (p : ℕ) :=
  (univ : Finset E).filter fun t => t^p = t

@[simp] lemma fixed : x ∈ base E p ↔ x^p = x := by simp [base]

include D in
lemma base_size [Fact p.Prime] [CharP E p] : (base E p).card = p := by
  obtain ⟨T,h⟩ := PowerLimit.Axis.make (pow_one p) (by decide) D.size
    (le_refl 2) (c := (p+1)/2) (by have := D.large; omega) D.half
  rw [show base E p = T by ext; rw [fixed,h.fixed], h.size]

def flat (p : ℕ) (c v : E) := (base E p).image (fun t => c+v*t)
def completed (p : ℕ) (c v : E) := insert none (affine (flat p c v))

@[simp] lemma in_completed : some x ∈ completed p c v ↔ x ∈ flat p c v := by
  simp [completed]

@[simp] lemma end_completed : none ∈ completed p c v := by simp [completed]

lemma flat_iff (hv : v ≠ 0) : x ∈ flat p c v ↔ ((x-c)/v)^p = (x-c)/v := by
  rw [flat,mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hv]
    exact fixed.mp ht
  exact fun h => ⟨_,fixed.mpr h,by rw [mul_div_cancel₀ _ hv,add_sub_cancel]⟩

include D

lemma flat_dir (hv : v ≠ 0) :
    x ∈ flat p c v ↔ v^(p-1)*(x-c) = x^p-c^p := by
  rw [flat_iff hv,div_pow,D.sub,div_eq_div_iff (pow_ne_zero _ hv) hv]
  rw [← pow_sub_one_mul D.power.one_lt.ne_zero v,← mul_assoc,mul_comm (x-c),
    mul_left_inj' hv,eq_comm]

lemma flat_extend (hv : v ≠ 0) (hy : y ∈ flat p c v) :
    x ∈ flat p c v ↔ v^(p-1)*(x-y) = x^p-y^p := by
  rw [flat_dir D hv] at hy ⊢
  constructor <;> intro h
  · linear_combination h-hy
  · linear_combination h+hy

lemma same_dir (hv : v ≠ 0) (hx : x ∈ flat p c v) (hy : y ∈ flat p c v)
    (h : x ≠ y) : (x-y)^(p-1) = v^(p-1) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [pow_sub_one_mul D.power.one_lt.ne_zero,D.sub,(flat_extend D hv hy).mp hx]

lemma diff_dir (hv : v ≠ 0) (hx : x ∉ flat p c v) (hy : y ∈ flat p c v) :
    (x-y)^(p-1) ≠ v^(p-1) := by
  intro h
  apply hx
  rw [flat_extend D hv hy,← h,pow_sub_one_mul D.power.one_lt.ne_zero,D.sub]

lemma directions (hv : v ≠ 0) (hx : x ∉ flat p c v) :
    Set.InjOn (fun y => (x-y)^(p-1)) ↑(flat p c v) := by
  intro y hy z hz he
  by_contra hne
  apply diff_dir D hv hx hy
  rw [← same_dir D hv hy hz hne]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [pow_sub_one_mul D.power.one_lt.ne_zero,D.sub]
  have h₁ : (x-y)^(p-1)*(x-y) = x^p-y^p := by
    rw [pow_sub_one_mul D.power.one_lt.ne_zero,D.sub]
  have h₂ : (x-y)^(p-1)*(x-z) = x^p-z^p := by
    rw [show (x-y)^(p-1) = (x-z)^(p-1) from he,pow_sub_one_mul D.power.one_lt.ne_zero,D.sub]
  linear_combination h₂-h₁

variable [Fact p.Prime] [CharP E p]

lemma flat_size (c : E) (hv : v ≠ 0) : (flat p c v).card = p := by
  have hi : Function.Injective (fun t => c+v*t) :=
    (add_right_injective c).comp (mul_right_injective₀ hv)
  rw [flat,card_image_of_injective _ hi,base_size D]

lemma outside (hv : v ≠ 0) (hx : x ∉ flat p c v) :
    (∑ y ∈ flat p c v, quadraticChar E (x-y)) + quadraticChar E v = 0 := by
  let g := fun y => (x-y)^(p-1)
  have hy (y : E) (h : y ∈ flat p c v) : x-y ≠ 0 :=
    sub_ne_zero.mpr fun he => hx (he.symm ▸ h)
  have hs : (flat p c v).image g = (roots E p).erase (v^(p-1)) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,h,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨diff_dir D hv hx h,D.dir_mem (hy y h)⟩
    rw [card_image_of_injOn (directions D hv hx),flat_size D _ hv,
      card_erase_of_mem (D.dir_mem hv),D.count]
    omega
  have h := sum_erase_add _ (parity p) (D.dir_mem hv)
  rw [← hs,sum_image (directions D hv hx),D.sum_zero,← D.chi hv] at h
  refine Eq.trans ?_ h
  congr 1
  exact sum_congr rfl fun y h => D.chi (hy y h)

lemma inside (hv : v ≠ 0) (hx : x ∈ flat p c v) :
    (∑ y ∈ flat p c v, quadraticChar E (x-y)) + quadraticChar E v =
      quadraticChar E v * p := by
  calc
    _ = ∑ y ∈ flat p c v, (quadraticChar E (x-y) + if x = y then quadraticChar E v else 0) :=
      by rw [sum_add_distrib,sum_ite_eq,ite_eq_left hx]
    _ = ∑ _y ∈ flat p c v, quadraticChar E v := by
      refine sum_congr rfl fun y hy => ?_
      by_cases h : x = y
      · simp [h]
      rw [ite_eq_right h,add_zero,D.chi (sub_ne_zero.mpr h),same_dir D hv hx hy h,D.chi hv]
    _ = _ := by rw [sum_const,flat_size D c hv,nsmul_eq_mul,mul_comm]


end PaleyJoint
end

/-!
# Standard modes through infinity

The affine part is constant one and the value at infinity records the
eigensign. Orthogonality against these modes gives an exact line sum.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {x y z c u v : E} (D : OrderData E p)

def standard (p : ℕ) (c v : E) : Option E → ℤ
  | none => quadraticChar E v
  | some x => if x ∈ flat p c v then 1 else 0

lemma standard_marks (p : ℕ) (c : E) (hv : v ≠ 0) :
    marks (standard p c v) = completed p c v := by
  have h : PM (quadraticChar E v) := quadraticChar_dichotomy hv
  ext x
  cases x with
  | none => exact iff_of_true ((marked _ _).mpr h.ne) end_completed
  | some x => simp [standard]

variable [Fact p.Prime] [CharP E p]

include D

lemma standard_mode (c : E) (hv : v ≠ 0) : Mode p (quadraticChar E v) (standard p c v) := by
  have h : PM (quadraticChar E v) := quadraticChar_dichotomy hv
  refine ⟨?_,?_,?_⟩
  · rintro (_|x)
    · exact fun _ => h
    simp only [standard]
    split
    · exact fun _ => Or.inl rfl
    exact fun hx => (hx rfl).elim
  · rw [standard_marks p c hv,completed,card_insert_of_notMem none_affine,card_affine,
      flat_size D c hv]
  intro x
  rw [Fintype.sum_option]
  cases x with
  | none =>
    simp only [Int.cast_id,conf,standard,zero_mul,zero_add,one_mul,sum_ite_mem,univ_inter,
      sum_const,nsmul_eq_mul,mul_one,flat_size D c hv]
    rw [mul_right_comm,h.sq,one_mul]
  | some x =>
    simp only [Int.cast_id,conf,standard,one_mul,mul_ite,mul_one,mul_zero,
      sum_ite_mem,univ_inter]
    rw [add_comm]
    split
    · exact inside D hv (by assumption)
    exact outside D hv (by assumption)

lemma line_circle (c : E) (hv : v ≠ 0) : Circle p (completed p c v) :=
  ⟨_,quadraticChar_dichotomy hv,_,standard_mode D c hv,standard_marks _ _ hv⟩

lemma Circle.line (H : Circle p A) (ha : none ∈ A) :
    ∃ c v : E, v ≠ 0 ∧ A = completed p c v := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < (A.erase none).card by
    rw [card_erase_of_mem ha,H.size];have := D.large;omega)
  obtain ⟨hx₀,hx'⟩ := mem_erase.mp hx
  obtain ⟨hy₀,hy'⟩ := mem_erase.mp hy
  obtain _|x := x
  · exact (hx₀ rfl).elim
  obtain _|y := y
  · exact (hy₀ rfl).elim
  have hv : x-y ≠ 0 := sub_ne_zero.mpr fun h => hne (congrArg some h)
  refine ⟨y,x-y,hv,H.agree D (line_circle D _ hv) ?_⟩
  apply two_lt_card.mpr
  refine ⟨some x,mem_inter.mpr ⟨hx',?_⟩,some y,mem_inter.mpr ⟨hy',?_⟩,
    none,mem_inter.mpr ⟨ha,end_completed⟩,hne,hx₀,hy₀⟩
  · rw [in_completed,flat_iff hv,div_self hv,one_pow]
  rw [in_completed,flat_iff hv,sub_self,zero_div,zero_pow D.power.one_lt.ne_zero]

omit D in
lemma Reduced.sum_line {w : Option E → E} (H : Reduced p e w) (D : OrderData E p)
    (c : E) (hv : v ≠ 0) (he : quadraticChar E v = -e) :
    ∑ x ∈ flat p c v, w (some x) = (e:E)*w none := by
  have hh := standard_mode D c hv
  rw [he] at hh
  have := H.perp _ hh
  rw [Fintype.sum_option] at this
  simp only [standard,he,Int.cast_neg,apply_ite (Int.cast (R := E)),Int.cast_one,Int.cast_zero,
    ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter,neg_mul,neg_add_eq_zero] at this
  exact this.symm

end PaleyJoint
end
