import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/-!
Decide rationality of all finite poles, with no bound on their number.
After cancelling each fraction, use a squarefree representative of the
pole support. Construct an integer multiple in the sense of divisibility
by working in the finite algebra K[X]/(d). Compare the size of the full
base-field root list with the geometric degree. The bounded search uses
the verified FieldBoundedRootTable, and the sparse certificate routines
come from my local geometric pole-count implementation.
-/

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

abbrev Row := P × U × U × U × U × U

/-- A numerator, a common factor, the two reduced polynomials and a Bezout pair. -/
def rowTest (l : A) (q : U) (w : Row) : Bool :=
  let g := w.2.1
  let n := w.2.2.1
  let d := w.2.2.2.1
  let z := w.2.2.2.2
  equal l (univar w.1) (prod n g) && equal l q (prod d g) &&
    equal l (prod z.1 n ++ prod z.2 d) one

def denoms (w : List Row) : U :=
  w.foldr (fun t r => prod t.2.2.2.1 r) one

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

variable {a}
include hl in
lemma rows_exist (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) {q : U}
    (hq : read a q ≠ 0) (F : List P) :
    ∃ w : List Row, w.map Prod.fst = F ∧ ∀ t ∈ w, rowTest l q t = true := by
  classical
  let := EuclideanDomain.gcdMonoid K[X]
  induction F with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨w,rfl,hw⟩ := ih
    let A₀ := read a (univar p)
    let B₀ := read a q
    let G := GCDMonoid.gcd A₀ B₀
    have hb : B₀ ≠ 0 := hq
    obtain ⟨u,v,h⟩ := isCoprime_div_gcd_div_gcd (p := A₀) hb
    obtain ⟨g,hg⟩ := onto a ha G
    obtain ⟨n,hn⟩ := onto a ha (A₀ / G)
    obtain ⟨d,hd⟩ := onto a ha (B₀ / G)
    obtain ⟨r,hr⟩ := onto a ha u
    obtain ⟨s,hs⟩ := onto a ha v
    refine ⟨(p,g,n,d,r,s)::w,rfl, List.forall_mem_cons.mpr ⟨?_,hw⟩⟩
    simp only [rowTest,Bool.and_eq_true,equal_spec hl,prod_read,app_read,one_read,hg,hn,hd,hr,hs]
    have gn : G ≠ 0 := gcd_ne_zero_of_right hb
    exact ⟨⟨(EuclideanDomain.mul_div_cancel' gn (gcd_dvd_left A₀ B₀)).symm.trans (mul_comm ..),
      (EuclideanDomain.mul_div_cancel' gn (gcd_dvd_right A₀ B₀)).symm.trans (mul_comm ..)⟩,h⟩

private lemma pole_division {L : Type} [Field L] {n d g : L[X]}
    (hq : d*g ≠ 0) (h : IsCoprime n d) (z : L) :
    (n*g ≠ 0 ∧ rootMultiplicity z (n*g) < rootMultiplicity z (d*g)) ↔ d.IsRoot z := by
  obtain ⟨hd,hg⟩ := mul_ne_zero_iff.mp hq
  rw [rootMultiplicity_mul hq]
  constructor
  · rintro ⟨hp,ht⟩
    rw [rootMultiplicity_mul hp] at ht
    exact (rootMultiplicity_pos hd).mp (by omega)
  · intro hz
    have hn : ¬ n.IsRoot z := by
      intro hn
      obtain ⟨u,v,huv⟩ := h
      have e := congrArg (Polynomial.eval z) huv
      simp [show eval z n = 0 from hn,show eval z d = 0 from hz] at e
    have hp := mul_ne_zero (show n ≠ 0 by intro e; apply hn; simp [e]) hg
    refine ⟨hp,?_⟩
    rw [rootMultiplicity_mul hp,rootMultiplicity_eq_zero hn]
    exact add_lt_add_left ((rootMultiplicity_pos hd).mpr hz) _

omit [NumberField K] in
private lemma mapped_pole {L : Type} [Field L] [Algebra K L] {p q n d g : K[X]}
    (hp : p = n*g) (he : q = d*g) (hc : IsCoprime n d)
    (hq : q.map (algebraMap K L) ≠ 0) (z : L) :
    (p.map (algebraMap K L) ≠ 0 ∧ rootMultiplicity z (p.map (algebraMap K L)) <
      rootMultiplicity z (q.map (algebraMap K L))) ↔ aeval z d = 0 := by
  subst p q
  let φ := algebraMap K L
  have hc' : IsCoprime (n.map φ) (d.map φ) := hc.map (Polynomial.mapRingHom φ)
  rw [Polynomial.map_mul] at hq
  rw [Polynomial.map_mul,Polynomial.map_mul,← eval_map_algebraMap d z]
  exact pole_division hq hc' z

include hl in
lemma pole_iff {q : P} (hq : uni a q ≠ 0) {t : Row}
    (ht : rowTest l (univar q) t = true) (z : AlgebraicClosure K) :
    (uni a t.1 ≠ 0 ∧ rootMultiplicity z (uni a t.1) < rootMultiplicity z (uni a q)) ↔
      aeval z (read a t.2.2.2.1) = 0 := by
  simp only [rowTest,Bool.and_eq_true,equal_spec hl,prod_read,app_read,one_read] at ht
  obtain ⟨⟨hp,he⟩,hu⟩ := ht
  exact mapped_pole hp he ⟨_,_,hu⟩ hq z

include hl in
lemma denoms_nonzero {q : U} (hq : read a q ≠ 0) {w : List Row}
    (hw : ∀ t ∈ w, rowTest l q t = true) : read a (denoms w) ≠ 0 := by
  induction w with
  | nil => simp [denoms]
  | cons t w ih =>
    obtain ⟨ht,hw'⟩ := List.forall_mem_cons.mp hw
    simp only [rowTest,Bool.and_eq_true,equal_spec hl,prod_read] at ht
    rw [ht.1.2] at hq
    change read a (prod _ (denoms w)) ≠ 0
    rw [prod_read]
    exact mul_ne_zero (left_ne_zero_of_mul hq) (ih hw')

lemma denoms_eval (a : K) (w : List Row) (z : AlgebraicClosure K) :
    aeval z (read a (denoms w)) = 0 ↔ ∃ t ∈ w, aeval z (read a t.2.2.2.1) = 0 := by
  induction w with
  | nil => simp [denoms]
  | cons t w ih =>
    change aeval z (read a (prod t.2.2.2.1 (denoms w))) = 0 ↔ _
    rw [prod_read,map_mul,mul_eq_zero,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

/-- The squarefree part is specified by two divisibilities and separability. -/
abbrev Rad := U × ℕ × U × U × U × U
def radTest (l : A) (d : U) (r : Rad) : Bool :=
  equal l d (prod r.1 r.2.2.1) &&
  equal l (power r.1 r.2.1) (prod d r.2.2.2.1) &&
  equal l (prod r.2.2.2.2.1 r.1 ++ prod r.2.2.2.2.2 (diff r.1)) one

include hl in
lemma rad_exists (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) {d : U}
    (hd : read a d ≠ 0) : ∃ r, radTest l d r = true := by
  obtain ⟨R,n,hs,⟨u,hu⟩,⟨v,hv⟩⟩ := exists_squarefree_dvd_pow_of_ne_zero hd
  obtain ⟨b,c,he⟩ := (separable_def R).mp (PerfectField.separable_iff_squarefree.mpr hs)
  obtain ⟨r,hr⟩ := onto a ha R
  obtain ⟨i,hi⟩ := onto a ha u
  obtain ⟨j,hj⟩ := onto a ha v
  obtain ⟨x,hx⟩ := onto a ha b
  obtain ⟨y,hy⟩ := onto a ha c
  refine ⟨(r,n,i,j,x,y),?_⟩
  simp only [radTest,Bool.and_eq_true,equal_spec hl,prod_read,power_read,app_read,
    diff_read,one_read,hr,hi,hj,hx,hy]
  exact ⟨⟨hu,hv⟩,he⟩

include hl in
lemma rad_spec {d : U} (hd : read a d ≠ 0) {r : Rad} (hr : radTest l d r = true) :
    (read a r.1).Separable ∧ ∀ z : AlgebraicClosure K,
      z ∈ (read a r.1).rootSet (AlgebraicClosure K) ↔ aeval z (read a d) = 0 := by
  simp only [radTest,Bool.and_eq_true,equal_spec hl,prod_read,power_read,app_read,
    diff_read,one_read] at hr
  obtain ⟨⟨hu,hv⟩,he⟩ := hr
  refine ⟨(separable_def _).mpr ⟨_,_,he⟩,fun z => ?_⟩
  have hn : read a r.1 ≠ 0 := left_ne_zero_of_mul (hu ▸ hd)
  rw [mem_rootSet,and_iff_right hn]
  constructor
  · intro hz
    rw [hu,map_mul,hz,zero_mul]
  · intro hz
    have eq := congrArg (aeval z) hv
    rw [map_pow,map_mul,hz,zero_mul] at eq
    exact eq_zero_of_pow_eq_zero eq

abbrev Cert := List Row × Rad
abbrev Data := A × P × List P
def valid (u : Data) (c : Cert) : Bool :=
  zeroTest u.1 (univar u.2.1) ||
  (decide (c.1.map Prod.fst = u.2.2) && c.1.all (rowTest u.1 (univar u.2.1)) &&
    radTest u.1 (denoms c.1) c.2)

include hl in
theorem complete (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (q : P) (F : List P) :
    ∃ c, valid (l,q,F) c = true := by
  by_cases hq : read a (univar q) = 0
  · exact ⟨default, by simp [valid,(zero_spec hl _).mpr hq]⟩
  obtain ⟨w,hw,h⟩ := rows_exist hl ha hq F
  obtain ⟨r,hr⟩ := rad_exists hl ha (denoms_nonzero hl hq h)
  exact ⟨(w,r),by simp only [valid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true]; exact Or.inr ⟨⟨hw,h⟩,hr⟩⟩

def poles (a : K) (q : P) (F : List P) : Set (Option (AlgebraicClosure K)) :=
  {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with
    | none => (uni a q).natDegree < (uni a p).natDegree
    | some x => rootMultiplicity x (uni a p) < rootMultiplicity x (uni a q)}

include hl in
lemma finitePole {q : P} (hq : uni a q ≠ 0) {w : List Row}
    (hw : ∀ t ∈ w, rowTest l (univar q) t = true) (z : AlgebraicClosure K) :
    some z ∈ poles a q (w.map Prod.fst) ↔ aeval z (read a (denoms w)) = 0 := by
  rw [denoms_eval]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact ⟨t,ht,(pole_iff hl hq (hw t ht) z).mp h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨_,List.mem_map_of_mem ht,(pole_iff hl hq (hw t ht) z).mpr h⟩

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

lemma rowC {x : V → A} {p : V → U} {t : V → Row}
    (cx : Computable x) (cp : Computable p) (ct : Computable t) :
    Computable (fun v => rowTest (x v) (p v) (t v)) := by
  have g := fst.comp (snd.comp ct)
  have n := fst.comp (snd.comp (snd.comp ct))
  have d := fst.comp (snd.comp (snd.comp (snd.comp ct)))
  have z := snd.comp (snd.comp (snd.comp (snd.comp ct)))
  exact bothC (bothC (eqC cx (univarC.comp (fst.comp ct)) (prodC.comp n g))
    (eqC cx cp (prodC.comp d g)))
    (eqC cx (list_append.comp (prodC.comp (fst.comp z) n) (prodC.comp (snd.comp z) d)) (const one))

theorem denomsC : Computable denoms :=
  foldC Computable.id (const one) (prodC.comp
    (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp snd))))) (snd.comp snd)).to₂

lemma radC {x : V → A} {d : V → U} {r : V → Rad}
    (cx : Computable x) (cd : Computable d) (cr : Computable r) :
    Computable (fun v => radTest (x v) (d v) (r v)) := by
  have w := fst.comp cr
  have k := fst.comp (snd.comp cr)
  have i := fst.comp (snd.comp (snd.comp cr))
  have j := fst.comp (snd.comp (snd.comp (snd.comp cr)))
  have z := snd.comp (snd.comp (snd.comp (snd.comp cr)))
  exact bothC (bothC (eqC cx cd (prodC.comp w i))
    (eqC cx (powerC.comp w k) (prodC.comp cd j)))
    (eqC cx (list_append.comp (prodC.comp (fst.comp z) w)
      (prodC.comp (snd.comp z) (diffC.comp w))) (const one))

theorem validC : Computable₂ valid := by
  let : Primcodable (Data × Cert) := inferInstance
  let : Primcodable Row := inferInstance
  refine Computable₂.mk ?_
  have l : Computable (fun v : Data × Cert => v.1.1) := fst.comp fst
  have q : Computable (fun v : Data × Cert => univar v.1.2.1) :=
    univarC.comp (fst.comp (snd.comp fst))
  have w : Computable (fun v : Data × Cert => v.2.1) := fst.comp snd
  exact Primrec.or.to_comp.comp (zeroTestC.comp l q)
    (bothC (bothC (Primrec.eq.decide.to_comp.comp (mapC w (fst.comp snd).to₂)
      (snd.comp (snd.comp fst))) (allC w (rowC (l.comp fst) (q.comp fst) snd).to₂))
      (radC l (denomsC.comp w) (snd.comp snd)))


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

omit [NumberField K] in
lemma card_criterion {d : K[X]} (hd : d ≠ 0) (hs : d.Separable)
    {w : List K} (hw : w.Nodup) (h : ∀ x, x ∈ w ↔ eval x d = 0) :
    w.length = d.natDegree ↔
      ∀ x ∈ d.rootSet (AlgebraicClosure K), ∃ t : K, algebraMap K _ t = x := by
  classical
  let e := algebraMap K (AlgebraicClosure K)
  let Z := d.rootSet (AlgebraicClosure K)
  let W := e '' (w.toFinset : Set K)
  have he (x : K) : e x ∈ Z ↔ x ∈ w := by
    rw [h]
    change algebraMap K (AlgebraicClosure K) x ∈ d.rootSet _ ↔ _
    rw [mem_rootSet,and_iff_right hd,← eval_map_algebraMap,eval_map,eval₂_at_apply]
    exact map_eq_zero_iff _ e.injective
  have hsub : W ⊆ Z := by
    rintro _ ⟨t,ht,rfl⟩
    exact (he t).mpr (List.mem_toFinset.mp ht)
  have cw : W.ncard = w.length := by
    unfold W
    rw [Set.ncard_image_of_injective _ e.injective,
      Set.ncard_coe_finset,List.toFinset_card_of_nodup hw]
  have cz : Z.ncard = d.natDegree := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  rw [← cw,← cz]
  constructor
  · intro hc x hx
    obtain ⟨t,_,ht⟩ : x ∈ W := (Set.eq_of_subset_of_ncard_le hsub hc.ge).symm ▸ hx
    exact ⟨t,ht⟩
  · intro hr
    have hrev : Z ⊆ W := by
      intro x hx
      obtain ⟨t,rfl⟩ := hr x hx
      exact ⟨t,List.mem_toFinset.mpr ((he t).mp hx),rfl⟩
    exact congrArg Set.ncard (Set.Subset.antisymm hsub hrev)

def rep (v : Data) (c : Cert) : U :=
  bif zeroTest v.1 (univar v.2.1) then one else c.2.1
lemma repC : Computable₂ rep :=
  (Computable.cond (zeroTestC.comp (fst.comp fst) (univarC.comp (fst.comp (snd.comp fst))))
    (const one) (fst.comp (snd.comp snd))).to₂

include hl in
lemma rep_spec {q : P} {F : List P} {c : Cert} (h : valid (l,q,F) c = true) :
    let d := read a (rep (l,q,F) c)
    d ≠ 0 ∧ d.Separable ∧ ∀ z : AlgebraicClosure K,
      z ∈ d.rootSet _ ↔ some z ∈ poles a q F := by
  dsimp only [rep]
  by_cases hn : read a (univar q) = 0
  · have he : uni a q = 0 := by simp [uni,hn]
    rw [(zero_spec hl _).mpr hn,Bool.cond_true,one_read]
    exact ⟨one_ne_zero, Polynomial.separable_one,by simp [poles,he]⟩
  have hz : zeroTest l (univar q) = false := Bool.eq_false_iff.mpr (mt (zero_spec hl _).mp hn)
  rw [hz,Bool.cond_false]
  have hq : uni a q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K _).injective).mpr hn
  simp only [valid,Bool.or_eq_true,zero_spec hl,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨rfl,hw⟩,hc⟩ := h.resolve_left hn
  have hd := denoms_nonzero hl hn hw
  obtain ⟨hs,hr⟩ := rad_spec hl hd hc
  refine ⟨?_,hs,fun z => (hr z).trans (finitePole hl hq hw z).symm⟩
  simp only [radTest,Bool.and_eq_true,equal_spec hl,prod_read] at hc
  exact left_ne_zero_of_mul (hc.1.1 ▸ hd)

def test (v : A × U) (w : List A) := decide (w.length = height v.1 v.2)
lemma testC : Computable₂ test :=
  (Primrec.eq.decide.to_comp.comp (list_length.comp snd)
    (heightC.comp (fst.comp fst) (snd.comp fst))).to₂

lemma solve :
    ∃ f : Data →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), minpoly ℚ a = pol l → Algebra.adjoin ℚ ({a} : Set K) = ⊤ →
      ∀ q F, ∃ b ∈ f (l,q,F), (b = true ↔ ∀ z : AlgebraicClosure K,
        some z ∈ poles a q F → ∃ t : K, algebraMap K _ t = z) := by
  obtain ⟨f,cf,hf⟩ := table
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search validC
  have cp : Computable (fun v : Data × Cert => (v.1.1,rep v.1 v.2)) :=
    (fst.comp fst).pair (repC.comp fst snd)
  refine ⟨_,cg.bind (((cf.map testC).comp cp).to₂),?_⟩
  intro K _ _ a l hl ha q F
  obtain ⟨c,hc,h⟩ := hg (l,q,F) (complete hl ha q F)
  obtain ⟨hd,hs,hr⟩ := rep_spec hl h
  obtain ⟨w,hw,hn,he⟩ := hf K a l hl ha _ hd
  refine ⟨test (l,rep (l,q,F) c) w,Part.mem_bind_iff.mpr
    ⟨c,hc,Part.mem_map (test (l,rep (l,q,F) c)) hw⟩,?_⟩
  simp only [test,decide_eq_true_eq,height_spec hl]
  have len : (w.map (val a)).length = w.length := List.length_map _
  rw [← len,card_criterion hd hs hn he]
  simp only [hr]

end SplitPoleTable

theorem Conjectures.CenterManuscripts.IntegralPoleSplitTest : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); let uni := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => (p.map (fun t => Polynomial.C (algebraMap K (AlgebraicClosure K) (val a t.1 * (0 : K)^t.2.2)) * (Polynomial.X : Polynomial (AlgebraicClosure K))^t.2.1)).sum; let many := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; let poles : Set (Option (AlgebraicClosure K)) := {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with | none => Q.natDegree < (uni a p).natDegree | some x => (uni a p).rootMultiplicity x < Q.rootMultiplicity x}; Q ≠ 0 ∧ 3 ≤ poles.ncard; let split := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; ∀ x : AlgebraicClosure K, (∃ p ∈ F, uni a p ≠ 0 ∧ (uni a p).rootMultiplicity x < Q.rootMultiplicity x) → ∃ t : K, algebraMap K (AlgebraicClosure K) t = x; (∃ g : A × P × List P →. Bool, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (q : P) (F : List P), ¬ many a q F → ∃ b ∈ g (l,q,F), (b = true ↔ split a q F))) := by
  classical
  intro A P pol valid val Z B T S R O ev answer uni many split
  obtain ⟨f,cf,hf⟩ := SplitPoleTable.solve
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha q F _
  have e : uni a = SplitPoleTable.uni a := funext fun p => (SplitPoleTable.uni_eq a p).symm
  unfold split
  rw [e]
  exact hf K a l ha.1 ha.2 q F
