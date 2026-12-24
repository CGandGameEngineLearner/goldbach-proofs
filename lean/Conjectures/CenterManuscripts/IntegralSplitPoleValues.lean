import Mathlib
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldBoundedRootTable
/- Sparse arithmetic and the bounded base-field root table are drawn from my
   PoleSplit proof (IntegralPoleSplitTest). -/
namespace SplitPoleTable
open FieldSysCommon Polynomial

abbrev U := List (A × ℕ)

def one : U := [([1],0)]
def shift (w : A × ℕ) (y : U) : U :=
  y.map fun t => (mulA w.1 t.1,w.2 + t.2)
def prod (x y : U) : U := x.foldr (fun t r => shift t y ++ r) []
def power (x : U) (n : ℕ) : U := Nat.rec one (fun _ r => prod r x) n
def scaleNat (x : A) (n : ℕ) : A := Nat.rec [] (fun _ r => addA r x) n
def diff (x : U) : U := x.map fun t => (scaleNat t.1 t.2, t.2-1)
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

lemma val_onto (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) : Function.Surjective (val a) := by
  intro t
  have ht : t ∈ Algebra.adjoin ℚ ({a} : Set K) := by simp [ha]
  refine Algebra.adjoin_induction (p := fun x _ => ∃ v, val a v = x) ?_ ?_ ?_ ?_ ht
  · rintro _ rfl
    exact ⟨[0,1],by simp [val_cons]⟩
  · intro r
    exact ⟨[r],by simp [val_cons]⟩
  · rintro _ _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨addA x y,val_addA ..⟩
  · rintro _ _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨mulA x y,val_mulA ..⟩

theorem onto (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) : Function.Surjective (read a) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    exact ⟨x ++ y, app_read ..⟩
  | monomial n b =>
    obtain ⟨x,rfl⟩ := val_onto a ha b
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

@[simp] theorem power_read (x : U) (n : ℕ) : read a (power x n) = read a x ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    change read a (prod (power x n) x) = _
    rw [prod_read,ih,pow_succ]

theorem scaleNat_read (x : A) (n : ℕ) : val a (scaleNat x n) = val a x * n := by
  induction n with
  | zero => simp [scaleNat]
  | succ n ih =>
    change val a (addA (scaleNat x n) x) = _
    rw [val_addA,ih,Nat.cast_succ,mul_add,mul_one]

@[simp] theorem diff_read (x : U) : read a (diff x) = derivative (read a x) := by
  induction x with
  | nil => simp [diff]
  | cons t l ih =>
    change read a ((scaleNat t.1 t.2,t.2-1) :: diff l) = _
    rw [cons_read,ih,cons_read,map_add,derivative_C_mul_X_pow]
    simp [scaleNat_read]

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

theorem scaleNatC : Computable₂ scaleNat := by
  refine Computable₂.mk ?_
  exact Computable.nat_rec snd (const []) (addAC.comp (snd.comp snd) (fst.comp fst)).to₂

theorem powerC : Computable₂ power := by
  refine Computable₂.mk ?_
  exact Computable.nat_rec snd (const one) (prodC.comp (snd.comp snd) (fst.comp fst)).to₂

theorem diffC : Computable diff :=
  mapC Computable.id ((scaleNatC.comp (fst.comp snd) (snd.comp snd)).pair
    (Primrec.nat_sub.to_comp.comp (snd.comp snd) (const 1))).to₂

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

open Computable
open RootC (iz nz nz_iff nzP intRatP size sizeP roots)

def axis : U := [([1],1)]
def istep (s : ℤ × U) : U := ([(s.1 : ℚ)], (0:ℕ)) :: prod s.2 axis
def castI (w : List ℤ) : U :=
  List.foldr (fun t r => istep (t,r)) [] w

lemma castI_spec (a : K) (w : List ℤ) :
    read a (castI w) = (iz w).map (algebraMap ℤ K) := by
  induction w with
  | nil => simp [castI,iz]
  | cons t w ih =>
    change read a (([(t:ℚ)],0) :: prod (castI w) axis) = _
    rw [cons_read,prod_read,ih]
    simp [axis,iz,cons_read,val_cons]

lemma castIC : Computable castI := by
  let step := fun (_ : List ℤ) => istep
  have h : Computable₂ step := (list_cons.comp
    ((list_cons.comp (intRatP.to_comp.comp (fst.comp snd)) (const [])).pair (const 0))
    (prodC.comp (snd.comp snd) (const axis))).to₂
  exact foldC Computable.id (const []) h

/-- All the roots of an arbitrary nonzero polynomial over a number
    field share a single nonzero integer annihilator. -/
lemma multiple {d : K[X]} (hd : d ≠ 0) :
    ∃ p : ℤ[X], p ≠ 0 ∧ d ∣ p.map (algebraMap ℤ K) := by
  have : Module.Finite K (AdjoinRoot d) := (AdjoinRoot.powerBasis hd).finite
  have : Module.Finite ℚ (AdjoinRoot d) := Module.Finite.trans K _
  obtain ⟨p,hp,h⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ (AdjoinRoot d)).mpr
    (IsAlgebraic.of_finite ℚ (AdjoinRoot.root d))
  refine ⟨p,hp,AdjoinRoot.mk_eq_zero.mp ?_⟩
  rw [← AdjoinRoot.aeval_eq,aeval_map_algebraMap]
  exact h

def divides (v : A × U) (e : List ℤ × U) :=
  nz e.1 && equal v.1 (castI e.1) (prod v.2 e.2)

lemma dividesC : Computable₂ divides := by
  refine Computable₂.mk ?_
  exact bothC (nzP.to_comp.comp (fst.comp snd))
    (eqC (fst.comp fst) (castIC.comp (fst.comp snd)) (prodC.comp (snd.comp fst) (snd.comp snd)))

include hl in
lemma certificate (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) {d : U} (hd : read a d ≠ 0) :
    ∃ e, divides (l,d) e = true := by
  obtain ⟨p,hp,u,hu⟩ := multiple hd
  obtain ⟨w,rfl,_,_⟩ := RootC.all_iz p
  obtain ⟨v,rfl⟩ := onto a ha u
  refine ⟨(w,v),?_⟩
  simp only [divides,Bool.and_eq_true,nz_iff,equal_spec hl,castI_spec,prod_read]
  exact ⟨hp,hu⟩

def capI (w : List ℤ) := w.length + size w

include hl in
lemma covers {d : U} {e : List ℤ × U} (h : divides (l,d) e = true) {x : K}
    (hx : eval x (read a d) = 0) : roots x (capI e.1) := by
  simp only [divides,Bool.and_eq_true,nz_iff,equal_spec hl,castI_spec,prod_read] at h
  refine ⟨iz e.1,h.1,RootC.support_iz _ (by unfold capI; omega),RootC.small_iz ?_,?_⟩
  · intro i hi
    have hle : i.natAbs ≤ size e.1 := List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have hi' : |i| ≤ (size e.1:ℤ) := by simpa using Int.ofNat_le.mpr hle
    unfold capI
    omega
  · rw [aeval_def,← eval_map,h.2,eval_mul,hx,zero_mul]


lemma capC : Computable capI :=
  Primrec.nat_add.to_comp.comp list_length sizeP.to_comp

def atA (x : A) (p : U) := p.foldr (fun t r => addA (mulA t.1 (powA x t.2)) r) []

lemma atAC : Computable₂ atA := by
  refine Computable₂.mk ?_
  exact foldC snd (const []) (addAC.comp (mulAC.comp (fst.comp (fst.comp snd))
    (powAC.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂

lemma at_spec (a : K) (x : A) (p : U) : val a (atA x p) = eval (val a x) (read a p) := by
  induction p with
  | nil => simp [atA]
  | cons t p ih =>
    change val a (addA (mulA t.1 (powA x t.2)) (atA x p)) = _
    simp [val_addA,val_mulA,val_powA,ih,cons_read]

def keeps (v : A × U) (w : List A) := w.filter fun x => isZeroA v.1 (atA x v.2)
lemma keepsC : Computable₂ keeps := by
  refine Computable₂.mk ?_
  exact RootC.filterC snd (isZeroAC.comp (fst.comp (fst.comp fst))
    (atAC.comp snd (snd.comp (fst.comp fst)))).to₂

include hl in
lemma keeps_spec (d : U) (w : List A) (x : K) :
    x ∈ (keeps (l,d) w).map (val a) ↔ x ∈ w.map (val a) ∧ eval x (read a d) = 0 := by
  simp only [keeps,List.mem_map,List.mem_filter,isZeroA_iff a hl,at_spec]
  constructor
  · rintro ⟨t,⟨ht,he⟩,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,he⟩
  · rintro ⟨⟨t,ht,rfl⟩,he⟩
    exact ⟨t,⟨ht,he⟩,rfl⟩

theorem table :
    ∃ f : A × U →. List A, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), minpoly ℚ a = pol l → Algebra.adjoin ℚ ({a} : Set K) = ⊤ →
      ∀ d, read a d ≠ 0 → ∃ w ∈ f (l,d),
        (w.map (val a)).Nodup ∧ ∀ x, x ∈ w.map (val a) ↔ eval x (read a d) = 0 := by
  obtain ⟨s,cs,hs⟩ := FieldSysCommon.search dividesC
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  have step : Partrec₂ (fun v : A × U => fun e : List ℤ × U => f (v.1,capI e.1)) :=
    (cf.comp ((fst.comp fst).pair (capC.comp (fst.comp snd)))).to₂
  refine ⟨_,(cs.bind step).map keepsC,?_⟩
  intro K _ _ a l hl ha d hd
  obtain ⟨e,he,h⟩ := hs (l,d) (certificate hl ha hd)
  obtain ⟨w,hw,hn,hx⟩ := hf K a l ⟨hl,ha⟩ (capI e.1)
  refine ⟨keeps (l,d) w, Part.mem_map (keeps (l,d))
    (Part.mem_bind_iff.mpr ⟨e,he,hw⟩), (List.filter_sublist.map _).nodup hn,fun x => ?_⟩
  rw [keeps_spec hl]
  exact and_iff_right_of_imp fun hz => (hx x).mpr (covers hl h hz)


end SplitPoleTable

/-!
Classify split systems by a simultaneous change of variable.
The certificate is homogeneous in two linear polynomials. It deals
with affine and toric charts, including cancelled and deleted points.
-/
namespace SplitCoordinates
open FieldSysCommon Polynomial SplitPoleTable

abbrev B := List A
variable {K : Type} [Field K] [NumberField K] (a : K)

def goodField (a : K) (l : A) := minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤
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


noncomputable def first (r : K) : K[X] := X - C r
noncomputable def second (r c h : K) : K[X] := C c + C h * first r

section Homogeneous
noncomputable def form (u v : K[X]) (n : ℕ) (w : U) :=
  (w.map fun t => C (val a t.1) * u^t.2 * v^(n-t.2)).sum

def express (u v : K[X]) (n : ℕ) (p : K[X]) :=
  ∃ w : U, (∀ t ∈ w, t.2 ≤ n) ∧ form a u v n w = p

variable {a} {l : A} (ha : goodField a l) {u v p q : K[X]} {n : ℕ}

lemma plus (hp : express a u v n p) (hq : express a u v n q) :
    express a u v n (p+q) := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  exact ⟨x++y,List.forall_mem_append.mpr ⟨hx,hy⟩, by simp [form]⟩

include ha in
lemma times (hp : express a u v n p) (c : K) :
    express a u v n (C c*p) := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨z,rfl⟩ := val_onto a ha.2 c
  refine ⟨x.map (fun t => (mulA z t.1,t.2)),?_,?_⟩
  · exact List.forall_mem_map.mpr hx
  · rw [form,form,← List.sum_map_mul_left]
    simp [val_mulA,mul_assoc,Function.comp_def]

lemma stepU (hp : express a u v n p) : express a u v (n+1) (p*u) := by
  obtain ⟨x,hx,rfl⟩ := hp
  refine ⟨x.map (fun t => (t.1,t.2+1)),?_,?_⟩
  · exact List.forall_mem_map.mpr (fun t ht => Nat.succ_le_succ (hx t ht))
  · rw [form,form,List.map_map,← List.sum_map_mul_right]
    apply congrArg List.sum
    simp only [Function.comp_def,Nat.add_sub_add_right,pow_succ]
    apply List.map_congr_left
    intro t _
    ring

lemma stepV (hp : express a u v n p) : express a u v (n+1) (p*v) := by
  obtain ⟨x,hx,rfl⟩ := hp
  refine ⟨x,fun t ht => (hx t ht).trans (Nat.le_succ _),?_⟩
  rw [form,form,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [show n+1-t.2=n-t.2+1 by have := hx t ht; omega,pow_succ]
  ring

variable {r c h : K} (hc : c ≠ 0)
include ha hc

lemma raise (hp : express a (first r) (second r c h) n p) :
    express a (first r) (second r c h) (n+1) p := by
  have lift := times ha (plus (stepV hp) (times ha (stepU hp) (-h))) c⁻¹
  have eq : C c⁻¹ * (p*second r c h + C (-h)*(p*first r)) = p := by
    rw [second,map_neg]
    calc
      _ = (C c⁻¹*C c)*p := by ring
      _ = p := by rw [← map_mul, inv_mul_cancel₀ hc,map_one,one_mul]
  rwa [eq] at lift

lemma constant (n : ℕ) (x : K) : express a (first r) (second r c h) n (C x) := by
  induction n with
  | zero =>
    obtain ⟨s,rfl⟩ := val_onto a ha.2 x
    exact ⟨[(s,0)],by simp,by simp [form]⟩
  | succ n ih => exact raise ha hc ih

/-- Independent affine forms span every bounded degree by their
    homogeneous products. Multiplication by X and elevation of degree
    suffice, so the construction also covers a constant second form. -/
lemma express_all (r h : K) (n : ℕ) (p : K[X]) (hp : p.natDegree ≤ n) :
    express a (first r) (second r c h) n p := by
  induction n generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    exact constant ha hc _ _
  | succ n ih =>
    have hq := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    have hs := plus (stepU hq) (times ha (raise ha hc hq) r)
    have eq : p.divX * first r + C r * p.divX = p.divX * X := by unfold first;ring
    rw [eq] at hs
    exact divX_mul_X_add p ▸ plus hs (constant ha hc _ (p.coeff 0))
end Homogeneous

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

def poles (a : K) (q : P) (F : List P) : Set (Option (AlgebraicClosure K)) :=
  {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with
    | none => (uni a q).natDegree < (uni a p).natDegree
    | some x => rootMultiplicity x (uni a p) < rootMultiplicity x (uni a q)}


def few (q : P) (F : List P) := ¬ (uni a q ≠ 0 ∧ 3 ≤ (poles a q F).ncard)
def rational (q : P) (F : List P) :=
  ∀ z, some z ∈ poles a q F → ∃ x, algebraMap K _ x = z

def allowed (q : P) (b : Bool) (r c h : K) :=
  c ≠ 0 ∧ (b = true → eval r (line a q) = 0) ∧
    (h ≠ 0 → b = true ∧ eval (r-c/h) (line a q) = 0)

def chart (q : P) (F : List P) (b : Bool) (r c h : K) :=
  allowed a q b r c h ∧ (h ≠ 0 → none ∉ poles a q F) ∧
  ∀ z, some z ∈ poles a q F → (b = true ∧ z = algebraMap K _ r) ∨
    (h = 1 ∧ z = algebraMap K _ (r-c))

variable {a} {q : P} {F : List P}

lemma root_at {z : AlgebraicClosure K} (hq : uni a q ≠ 0)
    (hz : some z ∈ poles a q F) : eval z (uni a q) = 0 := by
  obtain ⟨p,_,_,hp⟩ := hz
  exact (rootMultiplicity_pos hq).mp (lt_of_le_of_lt (Nat.zero_le _) hp)

lemma pole_root {x : K} (hq : uni a q ≠ 0)
    (hz : some (algebraMap K _ x) ∈ poles a q F) : eval x (line a q) = 0 := by
  have h := root_at hq hz
  rw [uni,eval_map,eval₂_at_apply] at h
  exact (algebraMap K (AlgebraicClosure K)).injective (h.trans (map_zero _).symm)

lemma finite_poles (hq : uni a q ≠ 0) (F : List P) : (poles a q F).Finite := by
  classical
  refine ((Set.Finite.image some (uni a q).roots.toFinset.finite_toSet).insert none).subset ?_
  rintro (_|z) hz
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr
        (root_at hq hz)),rfl⟩

lemma exists_chart (hq : line a q ≠ 0) (hf : few a q F) (hs : rational a q F) :
    ∃ b r c h, chart a q F b r c h := by
  classical
  have hn : uni a q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K _).injective).mpr hq
  by_cases H : ∃ z, some z ∈ poles a q F
  case neg =>
    exact ⟨false,0,1,0,by simp [allowed],by simp,fun z hz => (H ⟨z,hz⟩).elim⟩
  obtain ⟨z,hz⟩ := H
  obtain ⟨r,rfl⟩ := hs z hz
  let i := algebraMap K (AlgebraicClosure K)
  by_cases H : ∃ w, some w ∈ poles a q F ∧ w ≠ i r
  case neg =>
    exact ⟨true,r,1,0,by simp [allowed,pole_root hn hz],by simp,
      fun w hw => .inl ⟨rfl,by_contra fun e => H ⟨w,hw,e⟩⟩⟩
  obtain ⟨w,hw,ne⟩ := H
  obtain ⟨s,rfl⟩ := hs w hw
  have hne : r ≠ s := fun eq => ne (congrArg i eq.symm)
  have only : ∀ t ∈ poles a q F, t = some (i r) ∨ t = some (i s) := by
    intro t ht
    by_contra! e
    apply hf
    exact ⟨hn,(Set.two_lt_ncard_iff (finite_poles hn F)).mpr
      ⟨t,_,_,ht,hz,hw,e.1,e.2,fun he => ne (Option.some.inj he.symm)⟩⟩
  refine ⟨true,r,r-s,1,?_,?_,?_⟩
  · simp [allowed,sub_ne_zero.mpr hne,pole_root hn hz,pole_root hn hw]
  · intro _ he
    simpa using only none he
  · intro t ht
    simpa [i] using only _ ht

section Divisibility
variable {b : Bool} {r c h : K} {p : P}

lemma clear_poles (hq : line a q ≠ 0) (hc : chart a q F b r c h) (hp : p ∈ F) :
    line a q ∣ line a p * ((first r)^(bif b then (line a q).natDegree else 0) *
      (second r c h)^((line a q).natDegree + (line a p).natDegree)) := by
  classical
  let i := algebraMap K (AlgebraicClosure K)
  rw [← Polynomial.map_dvd_map' i, Polynomial.map_mul]
  have hq' := (Polynomial.map_ne_zero_iff i.injective).mpr hq
  by_cases h0 : (line a p).map i *
      ((first r ^ (bif b then (line a q).natDegree else 0) *
        second r c h ^ ((line a q).natDegree + (line a p).natDegree)).map i) = 0
  · rw [h0]
    exact dvd_zero _
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hq'
  apply Multiset.le_iff_count.mpr
  intro z
  have le : rootMultiplicity z ((line a q).map i) ≤ (line a q).natDegree := by
    rw [← count_roots]
    exact (Multiset.count_le_card ..).trans ((card_roots' _).trans_eq (natDegree_map i))
  rw [count_roots,count_roots]
  by_cases bad : rootMultiplicity z ((line a p).map i) <
      rootMultiplicity z ((line a q).map i)
  · have hz : some z ∈ poles a q F := ⟨p,hp,left_ne_zero_of_mul h0,bad⟩
    refine le.trans ((le_rootMultiplicity_iff h0).mpr ?_)
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
    apply dvd_mul_of_dvd_right
    rcases hc.2.2 z hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply dvd_mul_of_dvd_left
      simp [first,i]
    · have e : (second r c 1).map i = X - C (i (r-c)) := by
        simp [second,first]; ring
      rw [e]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_add_right ..)) _
  · rw [rootMultiplicity_mul h0]
    exact (le_of_not_gt bad).trans (Nat.le_add_right ..)

omit [NumberField K] in
lemma second_le (r c h : K) : (second r c h).natDegree ≤ 1 := by
  rw [second,natDegree_C_add]
  exact (natDegree_mul_le).trans (by simp [first])

lemma degree_cap {m n : ℕ} (hq : line a q ≠ 0) (hc : chart a q F b r c h)
    (hp : p ∈ F) (hn : (line a p).natDegree ≤ n) {d : K[X]}
    (hd : line a p * ((first r)^m * (second r c h)^n) = line a q * d) :
    d.natDegree ≤ m+n := by
  by_cases hz : d = 0
  · simp [hz]
  have he := natDegree_mul_le (p := line a p) (q := first r ^ m * second r c h ^ n)
  rw [hd,natDegree_mul hq hz] at he
  have hl := natDegree_mul_le (p := first r ^ m) (q := second r c h ^ n)
  rw [natDegree_pow,natDegree_pow,first,natDegree_X_sub_C,mul_one] at hl
  by_cases hh : h = 0
  · have h2 : (second r c h).natDegree = 0 := by simp [second,hh]
    rw [h2,mul_zero] at hl
    unfold first at he
    omega
  · have hdeg : (line a p).natDegree ≤ (line a q).natDegree := by
      by_contra! bad
      apply hc.2.1 hh
      have ht : (uni a q).natDegree < (uni a p).natDegree := by
        rw [uni,uni,natDegree_map,natDegree_map]; exact bad
      refine ⟨p,hp,?_,ht⟩
      intro e
      simp [e] at ht
    have hu := Nat.mul_le_mul_left n (second_le r c h)
    rw [mul_one] at hu
    unfold first at he
    omega

lemma row_witness {l : A} (ha : goodField a l) (hq : line a q ≠ 0)
    (hc : chart a q F b r c h) (hp : p ∈ F) :
    ∃ (m n : ℕ) (w : U), (b = false → m = 0) ∧ (∀ t ∈ w, t.2 ≤ m+n) ∧
      line a p * (first r ^ m * second r c h ^ n) =
      line a q * form a (first r) (second r c h) (m+n) w := by
  obtain ⟨d,hd⟩ := clear_poles hq hc hp
  have le := degree_cap hq hc hp (Nat.le_add_left ..) hd
  obtain ⟨w,hw,eq⟩ := express_all ha hc.1.1 r h _ d le
  exact ⟨_,_,w,by intro he; simp [he],hw,by rw [eq]; exact hd⟩
end Divisibility

open Computable

lemma inverseProgram :
    ∃ f : A → A → A, Computable₂ f ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : L) (m : A), goodField z m → ∀ x, val z (f m x) = (val z x)⁻¹ := by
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


abbrev Inv := A → A → A
def rightInv (a : K) (l : A) (inv : Inv) := ∀ x, val a (inv l x) = (val a x)⁻¹

abbrev Frame := Bool × A × A × A
abbrev Entry := P × ℕ × ℕ × U
abbrev Pack := Frame × List Entry
abbrev Input := A × P × List P

def minus (x y : A) := addA x (mulA [-1] y)
def scalar (x : A) : U := [(x,0)]
def left (f : Frame) : U := axis ++ scalar (mulA [-1] f.2.1)
def right (f : Frame) : U := scalar f.2.2.1 ++ prod (scalar f.2.2.2) (left f)
def negative (f : Frame) (x : A) := minus x f.2.1
def positive (f : Frame) (x : A) := addA f.2.2.1 (mulA f.2.2.2 (negative f x))
def ratio (inv : Inv) (l : A) (f : Frame) (x : A) :=
  mulA (negative f x) (inv l (positive f x))
def back (inv : Inv) (l : A) (f : Frame) (t : A) :=
  addA f.2.1 (mulA (mulA f.2.2.1 t) (inv l (minus [1] (mulA f.2.2.2 t))))

def mono (v : Frame × ℕ) (t : A × ℕ) :=
  prod (prod (scalar t.1) (power (left v.1) t.2)) (power (right v.1) (v.2-t.2))
def total (v : Frame × ℕ) (w : U) : U := w.foldr (fun t r => mono v t ++ r) []
def goodEntry (l : A) (q : U) (f : Frame) (e : Entry) :=
  let m := e.2.1
  let n := e.2.2.1
  let w := e.2.2.2
  (f.1 || decide (m = 0)) && (w.all (fun t => decide (t.2 ≤ m+n)) &&
  equal l (prod (univar e.1) (prod (power (left f) m) (power (right f) n)))
    (prod q (total (f,m+n) w)))

def goodFrame (inv : Inv) (l : A) (q : U) (f : Frame) : Bool :=
  let r := f.2.1
  let c := f.2.2.1
  let h := f.2.2.2
  !(isZeroA l c) && ((!f.1 || isZeroA l (atA r q)) &&
    (isZeroA l h || (f.1 && isZeroA l (atA (minus r (mulA c (inv l h))) q))))

def ok (inv : Inv) (v : Input) (w : Pack) : Bool :=
  let q := univar v.2.1
  goodFrame inv v.1 q w.1 && (decide (w.2.map Prod.fst = v.2.2) &&
    w.2.all (goodEntry v.1 q w.1))

lemma minus_val (a : K) (x y : A) : val a (minus x y) = val a x - val a y := by
  simp [minus,val_addA,val_mulA,val_cons,sub_eq_add_neg]

lemma scalar_val (a : K) (x : A) : read a (scalar x) = C (val a x) := by
  simp [scalar,cons_read]

lemma left_val (a : K) (f : Frame) : read a (left f) = first (val a f.2.1) := by
  rw [left,app_read,scalar_val]
  simp [axis,cons_read,val_cons,val_mulA,first,sub_eq_add_neg]

lemma right_val (a : K) (f : Frame) :
    read a (right f) = second (val a f.2.1) (val a f.2.2.1) (val a f.2.2.2) := by
  rw [right,app_read,prod_read,scalar_val,scalar_val,left_val,second]

lemma total_val (a : K) (f : Frame) (n : ℕ) (w : U) :
    read a (total (f,n) w) = form a (read a (left f)) (read a (right f)) n w := by
  induction w with
  | nil => simp [total,form]
  | cons t w ih =>
    change read a (mono (f,n) t ++ total (f,n) w) = _
    rw [app_read,ih]
    simp [mono,prod_read,power_read,scalar_val,form]

variable {l : A} {inv : Inv}
def nice (a : K) (q : P) (f : Frame) :=
  allowed a q f.1 (val a f.2.1) (val a f.2.2.1) (val a f.2.2.2)

def represented (a : K) (q : P) (f : Frame) (e : Entry) :=
  let m := e.2.1
  let n := e.2.2.1
  let w := e.2.2.2
  let u := read a (left f)
  let v := read a (right f)
  (f.1 = false → m = 0) ∧ (∀ t ∈ w, t.2 ≤ m+n) ∧
    line a e.1 * (u^m * v^n) = line a q * form a u v (m+n) w

def faithful (a : K) (q : P) (F : List P) (w : Pack) :=
  nice a q w.1 ∧ w.2.map Prod.fst = F ∧ ∀ e ∈ w.2, represented a q w.1 e

lemma frame_spec (ha : goodField a l) (hi : rightInv a l inv) (f : Frame) :
    goodFrame inv l (univar q) f = true ↔ nice a q f := by
  simp only [goodFrame,nice,allowed,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,isZeroA_iff a ha.1,at_spec,minus_val,
    val_mulA,show ∀ x, val a (inv l x) = (val a x)⁻¹ from hi,line,div_eq_mul_inv]
  tauto

lemma entry_spec (ha : goodField a l) (f : Frame) (e : Entry) :
    goodEntry l (univar q) f e = true ↔ represented a q f e := by
  simp only [goodEntry,represented,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,List.all_eq_true,equal_spec ha.1,prod_read,power_read,total_val,line]
  cases f.1 <;> simp

lemma ok_spec (ha : goodField a l) (hi : rightInv a l inv) (w : Pack) :
    ok inv (l,q,F) w = true ↔ faithful a q F w := by
  simp only [ok,faithful,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    frame_spec ha hi,entry_spec ha]

lemma pack_exists (ha : goodField a l) (hq : line a q ≠ 0)
    (hf : few a q F) (hs : rational a q F) : ∃ w, faithful a q F w := by
  obtain ⟨b,r,c,h,hc⟩ := exists_chart hq hf hs
  obtain ⟨x,rfl⟩ := val_onto a ha.2 r
  obtain ⟨y,rfl⟩ := val_onto a ha.2 c
  obtain ⟨z,rfl⟩ := val_onto a ha.2 h
  let f : Frame := (b,x,y,z)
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
  exact ⟨(f,w),hc.1,h₁,h₂⟩


section Recursive

lemma minusC : Computable₂ minus := (addAC.comp fst (mulAC.comp (const [-1]) snd)).to₂

lemma scalarC : Computable scalar :=
  list_cons.comp (Computable.id.pair (const 0)) (const [])

lemma leftC : Computable left :=
  list_append.comp (const axis) (scalarC.comp (mulAC.comp (const [-1]) (fst.comp snd)))

lemma rightC : Computable right :=
  list_append.comp (scalarC.comp (fst.comp (snd.comp snd)))
    (prodC.comp (scalarC.comp (snd.comp (snd.comp snd))) leftC)

lemma monoC : Computable₂ mono :=
  (prodC.comp (prodC.comp (scalarC.comp (fst.comp snd))
    (powerC.comp (leftC.comp (fst.comp fst)) (snd.comp snd)))
    (powerC.comp (rightC.comp (fst.comp fst))
      (Primrec.nat_sub.to_comp.comp (snd.comp fst) (snd.comp snd)))).to₂

lemma concatC {V : Type} [Primcodable V] {g : V → A × ℕ → U}
    (cg : Computable₂ g) :
    Computable₂ (fun v : V => fun w : U => w.foldr (fun t r => g v t ++ r) []) := by
  refine Computable₂.mk ?_
  exact foldC snd (const []) (list_append.comp
    (cg.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂

lemma totalC : Computable₂ total := concatC monoC

variable {V : Type} [Primcodable V]

lemma eitherC {x y : V → Bool} (cx : Computable x) (cy : Computable y) :
    Computable (fun v => x v || y v) := Primrec.or.to_comp.comp cx cy

lemma entryC {l : V → A} {q : V → U} {f : V → Frame} {e : V → Entry}
    (cl : Computable l) (cq : Computable q) (cf : Computable f) (ce : Computable e) :
    Computable (fun v => goodEntry (l v) (q v) (f v) (e v)) := by
  have m := fst.comp (snd.comp ce)
  have n := fst.comp (snd.comp (snd.comp ce))
  have s := Primrec.nat_add.to_comp.comp m n
  have w := snd.comp (snd.comp (snd.comp ce))
  exact bothC (eitherC (fst.comp cf) (Primrec.eq.decide.to_comp.comp m (const 0)))
    (bothC (allC w (Primrec.nat_le.decide.to_comp.comp (snd.comp snd) (s.comp fst)).to₂)
      (eqC cl (prodC.comp (univarC.comp (fst.comp ce))
        (prodC.comp (powerC.comp (leftC.comp cf) m) (powerC.comp (rightC.comp cf) n)))
        (prodC.comp cq (totalC.comp (cf.pair s) w))))

lemma frameC (ci : Computable₂ inv) {l : V → A} {q : V → U} {f : V → Frame}
    (cl : Computable l) (cq : Computable q) (cf : Computable f) :
    Computable (fun v => goodFrame inv (l v) (q v) (f v)) := by
  have b := fst.comp cf
  have r := fst.comp (snd.comp cf)
  have c := fst.comp (snd.comp (snd.comp cf))
  have h := snd.comp (snd.comp (snd.comp cf))
  have t := minusC.comp r (mulAC.comp c (ci.comp cl h))
  exact bothC (Primrec.not.to_comp.comp (isZeroAC.comp cl c)) (bothC
    (eitherC (Primrec.not.to_comp.comp b) (isZeroAC.comp cl (atAC.comp r cq)))
    (eitherC (isZeroAC.comp cl h) (bothC b (isZeroAC.comp cl (atAC.comp t cq)))))

lemma okC (ci : Computable₂ inv) : Computable₂ (ok inv) := by
  have cl : Computable (fun v : Input × Pack => v.1.1) := fst.comp fst
  have cq : Computable (fun v : Input × Pack => univar v.1.2.1) :=
    univarC.comp (fst.comp (snd.comp fst))
  have cf : Computable (fun v : Input × Pack => v.2.1) := fst.comp snd
  have cw : Computable (fun v : Input × Pack => v.2.2) := snd.comp snd
  refine Computable₂.mk ?_
  exact bothC (frameC ci cl cq cf)
    (bothC (Primrec.eq.decide.to_comp.comp (mapC cw (fst.comp snd).to₂) (snd.comp (snd.comp fst)))
      (allC cw (entryC (cl.comp fst) (cq.comp fst) (cf.comp fst) snd).to₂))

lemma ratioC (ci : Computable₂ inv) {l x : V → A} {f : V → Frame}
    (cl : Computable l) (cf : Computable f) (cx : Computable x) :
    Computable (fun v => ratio inv (l v) (f v) (x v)) := by
  have d := minusC.comp cx (fst.comp (snd.comp cf))
  have v := addAC.comp (fst.comp (snd.comp (snd.comp cf)))
    (mulAC.comp (snd.comp (snd.comp (snd.comp cf))) d)
  exact mulAC.comp d (ci.comp cl v)

lemma backC (ci : Computable₂ inv) {l t : V → A} {f : V → Frame}
    (cl : Computable l) (cf : Computable f) (ct : Computable t) :
    Computable (fun v => back inv (l v) (f v) (t v)) := by
  have c := fst.comp (snd.comp (snd.comp cf))
  have h := snd.comp (snd.comp (snd.comp cf))
  exact addAC.comp (fst.comp (snd.comp cf)) (mulAC.comp (mulAC.comp c ct)
    (ci.comp cl (minusC.comp (const [1]) (mulAC.comp h ct))))

end Recursive

lemma discover (ci : Computable₂ inv) :
    ∃ f : Input →. Pack, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → rightInv a l inv →
      ∀ q F, line a q ≠ 0 → few a q F → rational a q F →
      ∃ w ∈ f (l,q,F), faithful a q F w := by
  obtain ⟨f,cf,hf⟩ := FieldSysCommon.search (okC ci)
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha hi q F hq hfew hs
  obtain ⟨w,hw⟩ := pack_exists ha hq hfew hs
  obtain ⟨u,hu,h⟩ := hf (l,q,F) ⟨w,(ok_spec ha hi _).mpr hw⟩
  exact ⟨u,hu,(ok_spec ha hi _).mp h⟩


section Values
noncomputable def ev (a : K) (t y : K) (p : P) :=
  (p.map fun z => val a z.1 * t ^ z.2.1 * y ^ z.2.2).sum

def expand (m : ℕ) (w : U) : P := w.map fun t => (t.1,t.2,m)
def rewriteRow (e : Entry) := expand e.2.1 e.2.2.2
def arguments (w : Pack) := w.2.map rewriteRow

def other (b : Bool) (t : K) := bif b then t⁻¹ else 0
noncomputable def forward (a : K) (f : Frame) (x : K) :=
  (x-val a f.2.1)/(val a f.2.2.1+val a f.2.2.2*(x-val a f.2.1))
noncomputable def restore (a : K) (f : Frame) (t : K) :=
  val a f.2.1 + (val a f.2.2.1*t)/(1-val a f.2.2.2*t)

omit [NumberField K] in
lemma turn {u v t y : K} {m n : ℕ} (ht : u = t*v) (hy : y^m * t^m = 1)
    (d : K) {j : ℕ} (hj : j ≤ m+n) :
    d * u^j * v^(m+n-j) = (d * t^j * y^m) * (u^m * v^n) := by
  rw [ht,mul_pow,mul_pow]
  calc
    _ = d * t^j * (v^j * v^(m+n-j)) := by ring
    _ = d * t^j * (v^m * v^n) := by rw [← pow_add,Nat.add_sub_of_le hj,pow_add]
    _ = d * t^j * (v^m * v^n) * (y^m * t^m) := by rw [hy,mul_one]
    _ = _ := by ring

lemma form_eval {x t y : K} {u v : K[X]} {m n : ℕ}
    (ht : eval x u = t * eval x v) (hy : y^m * t^m = 1) {w : U}
    (hw : ∀ z ∈ w, z.2 ≤ m+n) :
    eval x (form a u v (m+n) w) =
      ev a t y (expand m w) * (eval x u ^ m * eval x v ^ n) := by
  induction w with
  | nil => simp [form,ev,expand]
  | cons z w ih =>
    obtain ⟨hz,hw⟩ := List.forall_mem_cons.mp hw
    rw [show form a u v (m+n) (z::w) = C (val a z.1) * u^z.2 * v^(m+n-z.2) +
      form a u v (m+n) w by simp [form]]
    rw [eval_add,ih hw,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,
      turn ht hy _ hz]
    simp [ev,expand,add_mul]

lemma regular_at {f : Frame} (h : nice a q f) {x : K} (hx : eval x (line a q) ≠ 0) :
    (f.1 = true → x - val a f.2.1 ≠ 0) ∧
    val a f.2.2.1 + val a f.2.2.2 * (x-val a f.2.1) ≠ 0 := by
  obtain ⟨hc,hr,hs⟩ := h
  refine ⟨fun b h => hx ((sub_eq_zero.mp h).symm ▸ hr b),?_⟩
  intro e
  by_cases hh : val a f.2.2.2 = 0
  · simp [hh,hc] at e
  apply hx
  have he : x = val a f.2.1 - val a f.2.2.1 / val a f.2.2.2 := by
    apply (eq_sub_iff_add_eq).mpr
    field_simp
    linear_combination e
  rw [he]
  exact (hs hh).2

lemma eval_row {f : Frame} {e : Entry} (h : nice a q f) (he : represented a q f e)
    {x : K} (hx : eval x (line a q) ≠ 0) :
    eval x (line a e.1) / eval x (line a q) =
      ev a (forward a f x) (other f.1 (forward a f x)) (rewriteRow e) := by
  obtain ⟨hm,hw,he⟩ := he
  obtain ⟨hr,hv⟩ := regular_at h hx
  let t := forward a f x
  let u := read a (left f)
  let v := read a (right f)
  have eu : eval x u = x - val a f.2.1 := by simp [u,left_val,first]
  have ev' : eval x v = val a f.2.2.1 + val a f.2.2.2 * (x-val a f.2.1) := by
    simp [v,right_val,second,first]
  have et : eval x u = t * eval x v := by rw [eu,ev']; exact (div_mul_cancel₀ _ hv).symm
  have hy : other f.1 t ^ e.2.1 * t ^ e.2.1 = 1 := by
    cases b : f.1 with
    | false => simp [hm b]
    | true =>
      have hn : t ≠ 0 := div_ne_zero (hr b) hv
      simp [other,hn]
  have hn : eval x u ^ e.2.1 * eval x v ^ e.2.2.1 ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ (ev'.symm ▸ hv))
    cases b : f.1 with
    | false => simp [hm b]
    | true => rw [eu]; exact pow_ne_zero _ (hr b)
  have eq := congrArg (eval x) he
  rw [eval_mul,eval_mul,eval_pow,eval_pow,eval_mul,form_eval et hy hw] at eq
  rw [div_eq_iff hx]
  apply mul_right_cancel₀ hn
  rw [eq]
  unfold rewriteRow
  ring

end Values


section Deletion
def blocked (inv : Inv) (l : A) (f : Frame) :=
  bif isZeroA l f.2.2.2 then [] else [inv l f.2.2.2]

def delete (inv : Inv) (l : A) (f : Frame) (W : B) :=
  blocked inv l f ++ W.map (ratio inv l f)

lemma ratio_val (hi : rightInv a l inv) (f : Frame) (x : A) :
    val a (ratio inv l f x) = forward a f (val a x) := by
  simp only [ratio,positive,negative,val_mulA,val_addA,minus_val,
    show ∀ x, val a (inv l x) = (val a x)⁻¹ from hi,forward,div_eq_mul_inv]

lemma back_val (hi : rightInv a l inv) (f : Frame) (t : A) :
    val a (back inv l f t) = restore a f (val a t) := by
  simp only [back,val_addA,val_mulA,minus_val,show val a [1] = 1 by simp [val_cons],
    show ∀ x, val a (inv l x) = (val a x)⁻¹ from hi,restore,div_eq_mul_inv]

lemma blocked_val (ha : goodField a l) (hi : rightInv a l inv) (f : Frame) (t : K) :
    t ∉ (blocked inv l f).map (val a) ↔ 1-val a f.2.2.2*t ≠ 0 := by
  unfold blocked
  cases hz : isZeroA l f.2.2.2 with
  | true => simp [(isZeroA_iff a ha.1 _).mp hz]
  | false =>
    have hn : val a f.2.2.2 ≠ 0 := mt (isZeroA_iff a ha.1 _).mpr (by simp [hz])
    simp only [Bool.cond_false,List.map_cons,List.map_nil,List.mem_singleton,
      show ∀ x, val a (inv l x) = (val a x)⁻¹ from hi,ne_eq,sub_eq_zero]
    apply not_congr
    constructor
    · rintro rfl
      rw [mul_inv_cancel₀ hn]
    · exact fun e => eq_inv_of_mul_eq_one_right e.symm

lemma delete_val (ha : goodField a l) (hi : rightInv a l inv)
    (f : Frame) (W : B) (t : K) :
    t ∉ (delete inv l f W).map (val a) ↔ 1-val a f.2.2.2*t ≠ 0 ∧
      ∀ x ∈ W.map (val a), forward a f x ≠ t := by
  rw [delete,List.map_append,List.mem_append,not_or,blocked_val ha hi]
  simp [List.mem_map,ratio_val hi,Function.comp_def]

variable {f : Frame}

omit [NumberField K] in
lemma fraction_inv (r c h x : K) (hc : c ≠ 0) (hv : c + h*(x-r) ≠ 0) :
    let t := (x-r)/(c+h*(x-r))
    1-h*t ≠ 0 ∧ r+c*t/(1-h*t) = x := by
  have eq : 1-h*((x-r)/(c+h*(x-r))) = c/(c+h*(x-r)) := by field_simp; ring
  dsimp only
  rw [eq]
  refine ⟨div_ne_zero hc hv,?_⟩
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hv,mul_div_cancel_left₀ _ hc,add_sub_cancel]

omit [NumberField K] in
lemma inverse_fraction (r c h t : K) (hc : c ≠ 0) (ht : 1-h*t ≠ 0) :
    let x := r+c*t/(1-h*t)
    (x-r)/(c+h*(x-r)) = t := by
  dsimp only
  rw [add_sub_cancel_left]
  have e : c + h * (c*t/(1-h*t)) = c/(1-h*t) := by field_simp; ring
  rw [e,div_div_div_cancel_right₀ ht,mul_div_cancel_left₀ _ hc]

lemma unproject (hn : nice a q f) {x : K} (hx : eval x (line a q) ≠ 0) :
    1-val a f.2.2.2*forward a f x ≠ 0 ∧ restore a f (forward a f x) = x :=
  fraction_inv _ _ _ _ hn.1 (regular_at hn hx).2

lemma project (hn : nice a q f) {t : K} (ht : 1-val a f.2.2.2*t ≠ 0) :
    forward a f (restore a f t) = t := inverse_fraction _ _ _ _ hn.1 ht

lemma unique_fiber (hn : nice a q f) {x y : K} (hx : eval x (line a q) ≠ 0)
    (he : forward a f y = forward a f x) : y = x := by
  have h : val a f.2.2.1 + val a f.2.2.2 * (y-val a f.2.1) ≠ 0 := by
    intro e
    have h2 : val a f.2.2.2 ≠ 0 := by
      intro hz
      simp [hz,hn.1] at e
    have hy : forward a f y = 0 := by simp [forward,e]
    exact (div_ne_zero ((regular_at hn hx).1 (hn.2.2 h2).1) (regular_at hn hx).2)
      (he.symm.trans hy)
  exact (fraction_inv _ _ _ _ hn.1 h).2.symm.trans
    ((congrArg (restore a f) he).trans (unproject hn hx).2)

open Classical

noncomputable def ringAt (a : K) (s : B) :=
  Algebra.adjoin ℤ (↑(s.map (val a)).toFinset ∪ {x : K | IsIntegral ℤ x})

def source (a : K) (s : B) (q : P) (F : List P) (D : B) : Set K :=
  {x | x ∉ D.map (val a) ∧ eval x (line a q) ≠ 0 ∧
    ∀ p ∈ F, eval x (line a p) / eval x (line a q) ∈ ringAt a s}

def target (a : K) (s : B) (b : Bool) (G : List P) (E : B) : Set K :=
  {t | (b = true → t ≠ 0) ∧ t ∉ E.map (val a) ∧
    ∀ p ∈ G, ev a t (other b t) p ∈ ringAt a s}

def exceptions (a : K) (q : P) (D W : B) :=
  ∀ x, x ∈ W.map (val a) ↔ x ∈ D.map (val a) ∨ eval x (line a q) = 0

variable {s D W : B} {w : Pack}

lemma project_source (ha : goodField a l) (hi : rightInv a l inv)
    (hw : faithful a q F w) (he : exceptions a q D W) {x : K}
    (hx : x ∈ source a s q F D) :
    forward a w.1 x ∈ target a s w.1.1 (arguments w) (delete inv l w.1 W) := by
  obtain ⟨hd,hq,hp⟩ := hx
  obtain ⟨hn,rfl,hw⟩ := hw
  obtain ⟨hr,hv⟩ := regular_at hn hq
  refine ⟨fun b => div_ne_zero (hr b) hv,(delete_val ha hi ..).mpr
    ⟨(unproject hn hq).1,?_⟩,?_⟩
  · intro y hy h
    rw [unique_fiber hn hq h] at hy
    exact ((he x).mp hy).elim hd hq
  · intro p hp'
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hp'
    rw [← eval_row hn (hw e hem) hq]
    exact hp _ (List.mem_map_of_mem hem)

lemma restore_target (ha : goodField a l) (hi : rightInv a l inv)
    (hw : faithful a q F w) (he : exceptions a q D W) {t : K}
    (ht : t ∈ target a s w.1.1 (arguments w) (delete inv l w.1 W)) :
    restore a w.1 t ∈ source a s q F D ∧ forward a w.1 (restore a w.1 t) = t := by
  obtain ⟨hn,rfl,hw⟩ := hw
  obtain ⟨_,hd,hp⟩ := ht
  obtain ⟨h,hh⟩ := (delete_val ha hi ..).mp hd
  have eq := project hn h
  have hx := mt ((he _).mpr) (show restore a w.1 t ∉ W.map (val a) from fun e => hh _ e eq)
  obtain ⟨hd,hq⟩ := not_or.mp hx
  refine ⟨⟨hd,hq,?_⟩,eq⟩
  intro p hmem
  obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hmem
  rw [eval_row hn (hw e hem) hq,eq]
  exact hp _ (List.mem_map_of_mem hem)

end Deletion


abbrev Result := Option B × A
def quality (a : K) (Y : Set K) (r : Result) : Prop := match r.1 with
  | none => Y.Infinite ∧ val a r.2 ∈ Y
  | some w => let v := w.map (val a); v.Nodup ∧ ∀ x, x ∈ v ↔ x ∈ Y

def convertAnswer (inv : Inv) (l : A) (f : Frame) (r : Result) : Result :=
  (r.1.map (List.map (back inv l f)),back inv l f r.2)

lemma transfer {w : Pack} {W s D : B} (ha : goodField a l) (hi : rightInv a l inv)
    (hw : faithful a q F w) (he : exceptions a q D W) {r : Result}
    (hr : quality a (target a s w.1.1 (arguments w) (delete inv l w.1 W)) r) :
    quality a (source a s q F D) (convertAnswer inv l w.1 r) := by
  let X := source a s q F D
  let Y := target a s w.1.1 (arguments w) (delete inv l w.1 W)
  have h (t : K) (ht : t ∈ Y) : restore a w.1 t ∈ X ∧ forward a w.1 (restore a w.1 t) = t :=
    restore_target ha hi hw he ht
  have k (x : K) (hx : x ∈ X) : forward a w.1 x ∈ Y ∧ restore a w.1 (forward a w.1 x) = x :=
    ⟨project_source ha hi hw he hx,(unproject hw.1 hx.2.1).2⟩
  rcases r with ⟨_|u,y⟩
  · change Y.Infinite ∧ val a y ∈ Y at hr
    change X.Infinite ∧ val a (back inv l w.1 y) ∈ X
    rw [back_val hi]
    refine ⟨fun hx => hr.1 ((hx.image (forward a w.1)).subset ?_), (h _ hr.2).1⟩
    intro t ht
    exact ⟨_,(h _ ht).1,(h _ ht).2⟩
  · change (u.map (val a)).Nodup ∧ ∀ t, t ∈ u.map (val a) ↔ t ∈ Y at hr
    let v := (u.map (back inv l w.1)).map (val a)
    change v.Nodup ∧ ∀ x, x ∈ v ↔ x ∈ X
    have eq : v = (u.map (val a)).map (restore a w.1) := by
      simp [v,Function.comp_def,back_val hi]
    rw [eq]
    constructor
    · apply List.Nodup.map_on _ hr.1
      intro t ht z hz e
      have h₁ := (h _ ((hr.2 _).mp ht)).2
      have h₂ := (h _ ((hr.2 _).mp hz)).2
      exact h₁.symm.trans ((congrArg (forward a w.1) e).trans h₂)
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (h t ((hr.2 _).mp ht)).1
    · intro hx
      exact ⟨_,(hr.2 _).mpr (k _ hx).1,(k _ hx).2⟩

abbrev Small := A × B × List P × B
abbrev Big := A × B × List P × B × Option A
abbrev Query := A × B × Bool × List P × B

def Aff := ∃ f : Small →. Result, Partrec f ∧
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), goodField a l →
    ∀ s G D, ∃ r ∈ f (l,s,G,D), quality a
      {x | x ∉ D.map (val a) ∧ ∀ p ∈ G, ev a x 0 p ∈ ringAt a s} r

def Tor := ∃ f : Big →. Result, Partrec f ∧
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), goodField a l →
    ∀ s G D, ∃ r ∈ f (l,s,G,D,none), quality a
      {x | x ≠ 0 ∧ x ∉ D.map (val a) ∧ ∀ p ∈ G, ev a x x⁻¹ p ∈ ringAt a s} r

lemma dispatch (H : Aff) (J : Tor) :
    ∃ f : Query →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ s b G D, ∃ r ∈ f (l,s,b,G,D),
        quality a (target a s b G D) r := by
  obtain ⟨f,cf,hf⟩ := H
  obtain ⟨g,cg,hg⟩ := J
  have cs : Computable (fun v : Query => (v.1,v.2.1,v.2.2.2)) :=
    fst.pair ((fst.comp snd).pair (snd.comp (snd.comp snd)))
  have cb : Computable (fun v : Query =>
      (v.1,v.2.1,v.2.2.2.1,v.2.2.2.2,(none : Option A))) :=
    fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp (snd.comp snd))).pair
      ((snd.comp (snd.comp (snd.comp snd))).pair (const none))))
  refine ⟨_,Partrec.cond (fst.comp (snd.comp (snd.comp Computable.id))) (cg.comp cb) (cf.comp cs),?_⟩
  intro K _ _ a l ha s b G D
  cases b with
  | false =>
    obtain ⟨r,hr,h⟩ := hf K a l ha s G D
    exact ⟨r,hr,by simpa only [target,Bool.false_eq_true,false_implies,true_and,other,
      Bool.cond_false] using h⟩
  | true =>
    obtain ⟨r,hr,h⟩ := hg K a l ha s G D
    exact ⟨r,hr,by simpa only [target,true_implies,other,Bool.cond_true] using h⟩

abbrev Prepared := A × B × Pack × B

def makeQuery (inv : Inv) (v : Prepared) : Query :=
  (v.1,v.2.1,v.2.2.1.1.1,arguments v.2.2.1,delete inv v.1 v.2.2.1.1 v.2.2.2)

lemma rewriteC : Computable rewriteRow := by
  have w : Computable (fun e : Entry => e.2.2.2) := snd.comp (snd.comp snd)
  exact mapC w ((fst.comp snd).pair ((snd.comp snd).pair
    (fst.comp (snd.comp fst)))).to₂

lemma argumentsC : Computable arguments := mapC snd (rewriteC.comp snd).to₂

lemma blockedC {V : Type} [Primcodable V] (ci : Computable₂ inv)
    {l : V → A} {f : V → Frame} (cl : Computable l) (cf : Computable f) :
    Computable (fun v => blocked inv (l v) (f v)) := by
  have h := snd.comp (snd.comp (snd.comp cf))
  exact Computable.cond (isZeroAC.comp cl h) (const []) (list_cons.comp (ci.comp cl h) (const []))

lemma queryC (ci : Computable₂ inv) : Computable (makeQuery inv) := by
  have p : Computable (fun v : Prepared => v.2.2.1) := fst.comp (snd.comp snd)
  have w : Computable (fun v : Prepared => v.2.2.2) := snd.comp (snd.comp snd)
  have f := fst.comp p
  have d : Computable (fun v : Prepared => delete inv v.1 v.2.2.1.1 v.2.2.2) :=
    list_append.comp (blockedC ci fst f) (mapC w (ratioC ci (fst.comp fst) (f.comp fst) snd).to₂)
  exact fst.pair ((fst.comp snd).pair ((fst.comp f).pair ((argumentsC.comp p).pair d)))

lemma convertC (ci : Computable₂ inv) :
    Computable₂ (fun v : Prepared => convertAnswer inv v.1 v.2.2.1.1) := by
  have f : Computable (fun v : Prepared × Result => v.1.2.2.1.1) :=
    fst.comp (fst.comp (snd.comp (snd.comp fst)))
  have cl : Computable (fun v : Prepared × Result => v.1.1) := fst.comp fst
  have cm : Computable₂ (fun v : Prepared × Result => List.map (back inv v.1.1 v.1.2.2.1.1)) := by
    refine Computable₂.mk ?_
    exact mapC snd (backC ci (cl.comp (fst.comp fst)) (f.comp (fst.comp fst)) snd).to₂
  refine Computable₂.mk ?_
  exact (option_map (fst.comp snd) cm).pair (backC ci cl f (snd.comp snd))


theorem runReady (H : Aff) (J : Tor) (ci : Computable₂ inv) :
    ∃ f : Prepared →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → rightInv a l inv →
      ∀ s q F D w W, faithful a q F w → exceptions a q D W →
        ∃ r ∈ f (l,s,w,W), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := dispatch H J
  refine ⟨_,(cf.comp (queryC ci)).map (convertC ci),?_⟩
  intro K _ _ a l ha hi s q F D w W hw he
  obtain ⟨r,hr,h⟩ := hf K a l ha s w.1.1 (arguments w) (delete inv l w.1 W)
  exact ⟨_,Part.mem_map (convertAnswer inv l w.1) hr,transfer ha hi hw he h⟩

abbrev Job := A × B × P × List P × B

lemma prepare (ci : Computable₂ inv) :
    ∃ f : Job →. Prepared, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → rightInv a l inv →
      ∀ s q F D, line a q ≠ 0 → few a q F → rational a q F →
        ∃ w W, (l,s,w,W) ∈ f (l,s,q,F,D) ∧ faithful a q F w ∧ exceptions a q D W := by
  obtain ⟨f,cf,hf⟩ := discover ci
  obtain ⟨g,cg,hg⟩ := SplitPoleTable.table
  have taskC : Computable (fun v : Job => (v.1,v.2.2.1,v.2.2.2.1)) :=
    fst.pair ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))
  have head : Computable (fun t : Job × Pack => (t.1.1,univar t.1.2.2.1)) :=
    (fst.comp fst).pair (univarC.comp (fst.comp (snd.comp (snd.comp fst))))
  have out : Computable₂ (fun t : Job × Pack => fun roots : B =>
      (t.1.1,t.1.2.1,t.2,t.1.2.2.2.2 ++ roots)) := by
    have v : Computable (fun t : (Job × Pack) × B => t.1.1) := fst.comp fst
    exact ((fst.comp v).pair ((fst.comp (snd.comp v)).pair ((snd.comp fst).pair
      (list_append.comp (snd.comp (snd.comp (snd.comp (snd.comp v)))) snd)))).to₂
  refine ⟨_,(cf.comp taskC).bind ((cg.comp head).map out).to₂,?_⟩
  intro K _ _ a l ha hi s q F D hq hF hs
  obtain ⟨w,hw,how⟩ := hf K a l ha hi q F hq hF hs
  obtain ⟨u,hu,_,hspec⟩ := hg K a l ha.1 ha.2 (univar q) hq
  refine ⟨w,D ++ u,Part.mem_bind_iff.mpr ⟨w,hw,Part.mem_map (fun t => (l,s,w,D ++ t)) hu⟩,how,?_⟩
  intro x
  rw [List.map_append,List.mem_append,hspec]
  rfl

def trivialQ (v : Job) := zeroTest v.1 (univar v.2.2.1)
def emptyAnswer : Result := (some [],[])

theorem solve (H : Aff) (J : Tor) :
    ∃ f : Job →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l →
      ∀ s q F D, few a q F → rational a q F →
        ∃ r ∈ f (l,s,q,F,D), quality a (source a s q F D) r := by
  obtain ⟨inv,ci,hi⟩ := inverseProgram
  obtain ⟨f,cf,hf⟩ := prepare ci
  obtain ⟨g,cg,hg⟩ := runReady H J ci
  have ct : Computable trivialQ :=
    zeroTestC.comp fst (univarC.comp (fst.comp (snd.comp snd)))
  refine ⟨_,Partrec.cond ct (const emptyAnswer).partrec (cf.bind (cg.comp snd).to₂),?_⟩
  intro K _ _ a l ha s q F D hF hs
  have ht : trivialQ (l,s,q,F,D) = true ↔ line a q = 0 := zero_spec ha.1 _
  dsimp only
  cases h : trivialQ (l,s,q,F,D) with
  | true =>
    have hq := ht.mp h
    exact ⟨emptyAnswer,Part.mem_some _,by simp [quality,emptyAnswer,source,hq]⟩
  | false =>
    have hq : line a q ≠ 0 := mt ht.mpr (by simp [h])
    obtain ⟨w,W,hw,how,he⟩ := hf K a l ha (hi K a l ha) s q F D hq hF hs
    obtain ⟨r,hr,ok⟩ := hg K a l ha (hi K a l ha) s q F D w W how he
    exact ⟨r,Part.mem_bind_iff.mpr ⟨_,hw,hr⟩,ok⟩
end SplitCoordinates

theorem Conjectures.CenterManuscripts.IntegralSplitPoleValues : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); let uni := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => (p.map (fun t => Polynomial.C (algebraMap K (AlgebraicClosure K) (val a t.1 * (0 : K)^t.2.2)) * (Polynomial.X : Polynomial (AlgebraicClosure K))^t.2.1)).sum; let many := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; let poles : Set (Option (AlgebraicClosure K)) := {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with | none => Q.natDegree < (uni a p).natDegree | some x => (uni a p).rootMultiplicity x < Q.rootMultiplicity x}; Q ≠ 0 ∧ 3 ≤ poles.ncard; let split := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; ∀ x : AlgebraicClosure K, (∃ p ∈ F, uni a p ≠ 0 ∧ (uni a p).rootMultiplicity x < Q.rootMultiplicity x) → ∃ t : K, algebraMap K (AlgebraicClosure K) t = x; (∃ f : A × B × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B), ∃ r ∈ f (l,s,F,D), answer a {x | x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,0) p ∈ O a s} r) → (∃ f : A × B × List P × B × Option A →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → ∃ r ∈ f (l,s,F,D,b), answer a {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s} r) → (∃ f : A × B × P × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (q : P) (F : List P) (D : B), ¬ many a q F → split a q F → ∃ r ∈ f (l,s,q,F,D), answer a {x | x ∉ D.map (val a) ∧ ev a (x,0) q ≠ 0 ∧ ∀ p ∈ F, ev a (x,0) p / ev a (x,0) q ∈ O a s} r)) := by
  classical
  intro A P pol valid val Z B T S R O ev answer uni many split H J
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
  obtain ⟨f,cf,hf⟩ := SplitCoordinates.solve aff tor
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha s q F D hm hs
  have e : uni a = SplitCoordinates.uni a := funext fun p => (SplitCoordinates.uni_eq a p).symm
  unfold many at hm
  unfold split at hs
  rw [e] at hm hs
  have few : SplitCoordinates.few a q F := by
    rintro ⟨hn,hc⟩
    apply hm
    refine ⟨hn,?_⟩
    convert hc using 2
    ext t
    cases t <;> rfl
  obtain ⟨r,hr,h⟩ := hf K a l ha s q F D few hs
  refine ⟨r,hr,?_⟩
  unfold SplitCoordinates.source at h
  simp only [SplitCoordinates.line_eval] at h
  exact (qual K a _ r).mpr h
