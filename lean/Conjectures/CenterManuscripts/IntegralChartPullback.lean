import Mathlib
import Conjectures.CenterManuscripts.IntegralChartFromCover
import Conjectures.CenterManuscripts.FieldRationalOpenCover
import Conjectures.CenterManuscripts.FieldSmoothRationalInfinite
import Conjectures.CenterManuscripts.FieldConicNormDecision

/- Two tests for a geometrically rational plane curve.
   A regular point yields a parametrization. On the other side an anisotropic
   ternary form forces an extra equation at every rational point. Two eliminants
   certify finiteness directly, so one need not resolve the singularities.
   The effective conic test, smoothness criterion and polynomial operations use
   verified Goldbach results, with the geometric obstruction from
   FieldSmoothRationalInfinite and the eliminants from FieldRationalOpenCover. -/
namespace RationalDesk
open MvPolynomial FieldSmoothRatInf
abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type} [Field K] [NumberField K]

def absolute (p : Poly K) :=
  Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)

def rational (p : Poly K) :=
  ∃ x y : RatFunc (AlgebraicClosure K),
    aeval ![x,y] (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) = 0 ∧
    ¬ (IsAlgebraic (AlgebraicClosure K) x ∧ IsAlgebraic (AlgebraicClosure K) y)

def locus (p : Poly K) : Set (K × K) := {u | aeval ![u.1,u.2] p = 0}
def regular (p : Poly K) : Set (K × K) :=
  {u ∈ locus p | ∃ i, aeval ![u.1,u.2] (pderiv i p) ≠ 0}

variable {p d : Poly K} {j : Fin 2}

def elim (p d : Poly K) (j : Fin 2) :=
  ∃ g : Polynomial ℤ, g ≠ 0 ∧ ∃ r s : Poly K,
    r*p+s*d = Polynomial.aeval (X j : Poly K) g

omit [NumberField K] in
lemma annihilate (h : elim p d j) {L : Type} [Field L] [Algebra K L] (v : Fin 2 → L)
    (h₁ : aeval v p = 0) (h₂ : aeval v d = 0) : IsAlgebraic ℤ (v j) := by
  obtain ⟨g,hg,r,s,he⟩ := h
  refine ⟨g,hg,?_⟩
  let f : Poly K →ₐ[ℤ] L := (aeval v).restrictScalars ℤ
  have hj : f (X j) = v j := by simp [f]
  rw [← hj,Polynomial.aeval_algHom_apply,← he,map_add,map_mul,map_mul]
  change _ * aeval v p + _ * aeval v d = 0
  rw [h₁,h₂,mul_zero,mul_zero,add_zero]

lemma cut_axis (h : elim p d j) :
    ∃ t : Set K, t.Finite ∧ ∀ u ∈ locus p ∩ locus d, ![u.1,u.2] j ∈ t := by
  obtain ⟨g,hg,r,s,he⟩ := h
  refine ⟨g.rootSet K,g.rootSet_finite _,?_⟩
  intro u hu
  rw [Polynomial.mem_rootSet_of_ne hg]
  let f : Poly K →ₐ[ℤ] K := (aeval ![u.1,u.2]).restrictScalars ℤ
  have hj : f (X j) = ![u.1,u.2] j := by simp [f]
  rw [← hj,Polynomial.aeval_algHom_apply,← he,map_add,map_mul,map_mul]
  have hp : f p = 0 := hu.1
  have hd : f d = 0 := hu.2
  rw [hp,hd,mul_zero,mul_zero,add_zero]

lemma finite_inter (h₀ : elim p d 0) (h₁ : elim p d 1) :
    (locus p ∩ locus d).Finite := by
  obtain ⟨s,hs,hx⟩ := cut_axis h₀
  obtain ⟨t,ht,hy⟩ := cut_axis h₁
  exact (hs.prod ht).subset (fun u h => ⟨hx u h,hy u h⟩)

lemma regular_if_infinite (hp : absolute p) (hinf : (locus p).Infinite) :
    (regular p).Nonempty := by
  obtain ⟨i,h⟩ := SplitDim.eliminants _ (RatCoverGeom.irred_of_map p hp)
  by_contra he
  apply hinf
  apply (finite_inter (p := p) (d := pderiv i p) (h 0) (h 1)).subset
  intro u hu
  exact ⟨hu,by_contra fun hd => he ⟨u,hu,i,hd⟩⟩

lemma to_base {A L : Type} [Field A] [Field L] [CharZero A] [Algebra A L] {x : L}
    (h : Transcendental A x) : Transcendental ℤ x :=
  h.restrictScalars (FaithfulSMul.algebraMap_injective ℤ A)

lemma kernel (hp : absolute p) {v : Chart K} (he : aeval v p = 0)
    (ht : ∃ j, Transcendental (AC K) (v j)) (hd : aeval v d = 0) : p ∣ d := by
  obtain ⟨j,hj⟩ := ht
  by_contra h
  have halg := annihilate (p := p) (d := d) (j := j)
    (RatCoverGeom.eliminants_pair p d (RatCoverGeom.irred_of_map _ hp) h j) v he hd
  exact to_base hj halg

open FieldSysCommon (A P)
variable {a : K} {l : A} {q : P}

lemma infinite_of_param {x y : RatFunc K} (h : aeval ![x,y] (SplitCert.H a q) = 0)
    (ht : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) : (locus (SplitCert.H a q)).Infinite := by
  let terms := q.map fun t => (SplitCert.val a t.1,t.2)
  have he : (terms.map fun t => C t.1 * X (0 : Fin 2)^t.2.1 * X 1^t.2.2).sum =
      SplitCert.H a q := by simp [terms,SplitCert.H,Function.comp_def]
  have hi := FieldSmoothRatInf.ratFunc_to_infinite terms x y (he.symm ▸ h) ht
  have hx : locus (SplitCert.H a q) =
      {u : K × K | (terms.map fun t => t.1*u.1^t.2.1*u.2^t.2.2).sum = 0} := by
    ext u
    simp only [locus,Set.mem_ofPred_eq,SplitCert.Hval,terms,List.map_map,Function.comp_def]
  rwa [hx]

lemma infinite_of_regular (hp : absolute (SplitCert.H a q)) (hr : rational (SplitCert.H a q))
    (hs : (regular (SplitCert.H a q)).Nonempty) : (locus (SplitCert.H a q)).Infinite := by
  obtain ⟨u,hu,i,hi⟩ := hs
  obtain ⟨w,hw,_,ht⟩ := RatCoverGeom.birational_param _ hp hr ![u.1,u.2] hu i hi
  apply infinite_of_param _ ht
  rwa [show (![w 0,w 1] : Fin 2 → RatFunc K) = w by funext j; fin_cases j <;> rfl]

lemma ratio {v : Chart K} {x : Geo K} (hx : x ∈ FieldSmoothRatInf.coords v) :
    ∃ d r : Poly K, aeval v d ≠ 0 ∧ aeval v r = x * aeval v d := by
  obtain ⟨r,d,h⟩ := (IntermediateField.mem_adjoin_range_iff K v x).mp hx
  by_cases hd : aeval v d = 0
  · have e : x = 0 := by simpa [hd] using h
    exact ⟨1,0,by simp,by simp [e]⟩
  exact ⟨d,r,hd,(div_eq_iff hd).mp h.symm⟩

def witness (p : Poly K) (b c : K) (d u w r : Poly K) :=
  (¬ CasselsBox.hasZero (![1,-b,-c] : Fin 3 → K)) ∧
  u*u + C b * (w*w) * C (-1) + C c * (d*d) * C (-1) = r*p ∧ elim p d 0 ∧ elim p d 1

lemma obstruction_witness (hp : absolute p) {v : Chart K} (he : aeval v p = 0)
    (ht : ∃ i, Transcendental (AC K) (v i)) (ho : obstructs (coords v)) :
    ∃ b c d u w r, witness p b c d u w r := by
  obtain ⟨b,c,x,y,hx,hy,han,hrel⟩ := ho
  obtain ⟨e,f,ne,ef⟩ := ratio hx
  obtain ⟨g,h,ng,gh⟩ := ratio hy
  let d := e * g
  let u := f * g
  let w := h * e
  have hn : aeval v d ≠ 0 := by rw [show d = e*g from rfl,map_mul]; exact mul_ne_zero ne ng
  have hu : aeval v u = x * aeval v d := by simp only [u,d,map_mul,ef,mul_assoc]
  have hw : aeval v w = y * aeval v d := by simp only [w,d,map_mul,gh]; ring
  have hz : aeval v (u*u + C b * (w*w) * C (-1) + C c * (d*d) * C (-1)) = 0 := by
    simp only [map_add,map_mul,hu,hw,aeval_C,map_neg,map_one]
    linear_combination -(aeval v d)^2 * hrel
  obtain ⟨r,hr⟩ := kernel hp he ht hz
  have hnd : ¬ p ∣ d := by
    rintro ⟨m,hm⟩
    exact hn (by rw [hm,map_mul,he,zero_mul])
  have hE (j) := RatCoverGeom.eliminants_pair p d (RatCoverGeom.irred_of_map _ hp) hnd j
  refine ⟨b,c,d,u,w,r,?_,hr.trans (mul_comm ..),hE 0,hE 1⟩
  rintro ⟨t,ht',hz'⟩
  simp [CasselsBox.form,Fin.sum_univ_three] at hz'
  obtain ⟨h₀,h₁,h₂⟩ := han (t 0) (t 1) (t 2) (by linear_combination -hz')
  exact ht' (by funext i; fin_cases i <;> assumption)

lemma forced (hp : absolute (SplitCert.H a q)) (hr : rational (SplitCert.H a q))
    (hs : ¬ (regular (SplitCert.H a q)).Nonempty) :
    ∃ b c d u w r, witness (SplitCert.H a q) b c d u w r := by
  obtain ⟨v,hv,hfull,ht⟩ := FieldSmoothRatInf.normalize _ hr
  apply obstruction_witness hp hv ht
  apply FieldSmoothRatInf.obstruction hfull (FieldSmoothRatInf.constants_eq _ hp hv ht)
  intro hsp
  obtain ⟨x,y,h,hn⟩ := FieldSmoothRatInf.split_to_ratFunc _ hv ht hsp
  exact hs (regular_if_infinite hp (infinite_of_param h hn))

lemma forces_finite {b c : K} {u w r : Poly K} (h : witness p b c d u w r) :
    (locus p).Finite := by
  obtain ⟨hn,he,h₀,h₁⟩ := h
  apply (finite_inter h₀ h₁).subset
  intro t ht
  refine ⟨ht,?_⟩
  let f : Poly K →ₐ[K] K := aeval ![t.1,t.2]
  by_contra hnd
  apply hn
  refine ⟨![f u,f w,f d],fun h => hnd (congrFun h 2),?_⟩
  have e := congrArg f he
  have e₀ : f p = 0 := ht
  simp only [map_add,map_mul,map_neg,map_one,e₀,mul_zero] at e
  have ef (x : K) : f (C x) = x := by simp [f]
  rw [ef,ef] at e
  simp [CasselsBox.form,Fin.sum_univ_three]
  linear_combination e

open FieldAnisotropicMergeAux (times timesC)
open SplitCert (H val)
open SplitBound (ux uy Hux Huy poly)
open RatCoverPoly (subP subPC H_subP)
abbrev Axis := List ℤ × P × P
abbrev Norm := (A × A) × ConicDrop.Cert
abbrev Forms := (P × P) × P × P
abbrev Record := Norm × Forms × Axis × Axis
abbrev Input := A × P
abbrev Tester := A × P → Bool

def forbidden (l : A) (n : Norm) :=
  let t := (l,n.1)
  ConicDrop.check t n.2 && !(ConicDrop.decideZero t n.2)

def side (z : Tester) (g : List ℤ → P) (j : Input) (d : P) (w : Axis) :=
  RootC.nz w.1 && z (j.1,subP (times w.2.1 j.2 ++ times w.2.2 d) (g w.1))

def square (p : P) := times p p
def coeff (b : A) (u : P) := times [(b,0,0)] (square u)
def equation (b c : A) (p : P) (f : Forms) :=
  subP (subP (subP (square f.1.2) (coeff b f.2.1)) (coeff c f.1.1)) (times f.2.2 p)

def verify (z : Tester) (v : Input) (s : Record) :=
  let f := s.2.1
  forbidden v.1 s.1 && (z (v.1,equation s.1.1.1 s.1.1.2 v.2 f) &&
    (side z ux v f.1.1 s.2.2.1 && side z uy v f.1.1 s.2.2.2))

def possible (a : K) (b c : A) :=
  CasselsBox.hasZero (![1,-val a b,-val a c] : Fin 3 → K)

variable {z : Tester}
def correct (z : Tester) (a : K) (l : A) := ∀ p, z (l,p) = true ↔ H a p = 0

lemma forbidden_iff (ha : ConicDrop.valid a l) (b c : A) :
    (∃ w, forbidden l ((b,c),w) = true) ↔ ¬ possible a b c := by
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral a) ha.2
  have hp : p.gen = a := rfl
  let t := (l,b,c)
  have h (w) (hw : ConicDrop.check t w = true) :
      ConicDrop.decideZero t w = true ↔ possible a b c := by
    rw [ConicDrop.decision hp ha hw]
    unfold t
    rw [ConicDrop.weight_eq]
    rfl
  simp only [forbidden,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
  constructor
  · rintro ⟨w,hw,he⟩
    exact mt (h w hw).mpr he
  intro hn
  obtain ⟨w,hw⟩ := ConicDrop.complete (t := t) hp ha
  exact ⟨w,hw,mt (h w hw).mp hn⟩

lemma side_iff (hz : correct z a l) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    {g : List ℤ → P} (hg : ∀ w, H a (g w) = Polynomial.aeval (X j : Poly K) (poly w))
    (d : P) :
    (∃ w, side z g (l,q) d w = true) ↔ elim (H a q) (H a d) j := by
  have eq (w : Axis) : side z g (l,q) d w = true ↔
      poly w.1 ≠ 0 ∧ H a w.2.1 * H a q + H a w.2.2 * H a d =
        Polynomial.aeval (X j : Poly K) (poly w.1) := by
    simp only [side,Bool.and_eq_true,RootC.nz_iff,hz _,H_subP,SplitCert.H_append,
      SplitCert.H_times,hg,sub_eq_zero]
    rfl
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hn,h⟩ := (eq w).mp hw
    exact ⟨_,hn,_,_,h⟩
  rintro ⟨g,hg,r,s,h⟩
  obtain ⟨b,rfl⟩ := SplitBound.onto g
  obtain ⟨u,rfl⟩ := SplitCert.ontoH a ha r
  obtain ⟨v,rfl⟩ := SplitCert.ontoH a ha s
  exact ⟨(b,u,v),(eq _).mpr ⟨hg,h⟩⟩

lemma poly_eq (b c : A) (d u w r : P) :
    H a (equation b c q ((d,u),w,r)) = 0 ↔
    H a u*H a u + C (val a b) * (H a w*H a w) * C (-1) +
      C (val a c) * (H a d*H a d) * C (-1) = H a r*H a q := by
  have hc (k : A) : H a [(k,0,0)] = C (val a k) := by simp [H]
  simp only [equation,coeff,square,H_subP,SplitCert.H_times,hc,
    sub_eq_add_neg,map_neg,map_one,mul_neg,mul_one]
  rw [← sub_eq_add_neg,sub_eq_zero]

lemma verify_iff (ha : ConicDrop.valid a l) (hz : correct z a l) :
    (∃ s, verify z (l,q) s = true) ↔ ∃ b c d u w r, witness (H a q) b c d u w r := by
  constructor
  · rintro ⟨⟨⟨⟨b,c⟩,n⟩,⟨⟨d,u⟩,w,r⟩,x,y⟩,h⟩
    simp only [verify,Bool.and_eq_true,hz _,poly_eq] at h
    exact ⟨_,_,_,_,_,_,(forbidden_iff ha b c).mp ⟨n,h.1⟩,h.2.1,
      (side_iff hz ha.2 (Hux a) d).mp ⟨x,h.2.2.1⟩,(side_iff hz ha.2 (Huy a) d).mp ⟨y,h.2.2.2⟩⟩
  rintro ⟨b,c,d,u,w,r,h₁,h₂,h₃,h₄⟩
  obtain ⟨b,rfl⟩ := SplitCert.valCover a ha.2 b
  obtain ⟨c,rfl⟩ := SplitCert.valCover a ha.2 c
  obtain ⟨d,rfl⟩ := SplitCert.ontoH a ha.2 d
  obtain ⟨u,rfl⟩ := SplitCert.ontoH a ha.2 u
  obtain ⟨w,rfl⟩ := SplitCert.ontoH a ha.2 w
  obtain ⟨r,rfl⟩ := SplitCert.ontoH a ha.2 r
  obtain ⟨n,hn⟩ := (forbidden_iff ha b c).mpr h₁
  obtain ⟨x,hx⟩ := (side_iff hz ha.2 (Hux a) d).mpr h₃
  obtain ⟨y,hy⟩ := (side_iff hz ha.2 (Huy a) d).mpr h₄
  refine ⟨(((b,c),n),((d,u),w,r),x,y),?_⟩
  simp only [verify,Bool.and_eq_true,hz _,poly_eq]
  exact ⟨hn,h₂,hx,hy⟩

def smooth (t : Input) (v : A × A) :=
  let test (f : P) := FieldSysCommon.evalZero t.1 f v.1 v.2
  test t.2 && !(test (SplitCert.dx t.2) && test (SplitCert.dy t.2))

lemma gate (b c d : Bool) : (b && !(c && d)) = true ↔
    b = true ∧ (c ≠ true ∨ d ≠ true) := by cases b <;> cases c <;> cases d <;> decide

lemma smooth_iff (ha : ConicDrop.valid a l) (v : A × A) :
    smooth (l,q) v = true ↔ (val a v.1,val a v.2) ∈ regular (H a q) := by
  have h (u : P) : FieldSysCommon.evalZero l u v.1 v.2 = true ↔
      aeval ![val a v.1,val a v.2] (H a u) = 0 := by
    have e := SplitCert.Hval a u (val a v.1,val a v.2)
    exact (FieldSysCommon.evalZero_iff a ha.1 u v.1 v.2).trans (Iff.of_eq (congrArg (· = 0) e.symm))
  unfold smooth
  dsimp only
  rw [gate,h,ne_eq,ne_eq,h,h,SplitCert.H_dx,SplitCert.H_dy]
  change _ ↔ aeval ![val a v.1,val a v.2] (H a q) = 0 ∧
    ∃ i, aeval ![val a v.1,val a v.2] (pderiv i (H a q)) ≠ 0
  rw [Fin.exists_fin_two]

abbrev Trial := Bool × (A × A) × Record
def check (z : Tester) (t : Input) (w : Trial) :=
  bif w.1 then smooth t w.2.1 else verify z t w.2.2

def point (w : Trial) := bif w.1 then some w.2.1 else none

lemma available (ha : ConicDrop.valid a l) (hz : correct z a l)
    (hp : absolute (H a q)) (hr : rational (H a q)) :
    ∃ w, check z (l,q) w = true := by
  classical
  by_cases h : (regular (H a q)).Nonempty
  · obtain ⟨⟨x,y⟩,h⟩ := h
    obtain ⟨r,rfl⟩ := SplitCert.valCover a ha.2 x
    obtain ⟨s,rfl⟩ := SplitCert.valCover a ha.2 y
    exact ⟨(true,(r,s),default),(smooth_iff ha _).mpr h⟩
  obtain ⟨s,hs⟩ := (verify_iff ha hz).mpr (forced hp hr h)
  exact ⟨(false,default,s),hs⟩

lemma valid_output (ha : ConicDrop.valid a l) (hz : correct z a l)
    (hp : absolute (H a q)) (hr : rational (H a q)) {w : Trial}
    (hw : check z (l,q) w = true) :
    (point w = none ↔ regular (H a q) = ∅) ∧
    ∀ v ∈ point w, (val a v.1,val a v.2) ∈ regular (H a q) := by
  rcases w with ⟨_|_,v,w⟩
  · obtain ⟨_,_,_,_,_,_,h⟩ := (verify_iff (q := q) ha hz).mp ⟨w,hw⟩
    have hn : regular (H a q) = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun hs => infinite_of_regular hp hr hs (forces_finite h))
    simp [point,hn]
  have h := (smooth_iff (q := q) ha v).mp hw
  have hn : regular (H a q) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨_,h⟩
  simp [point,h,hn]

open Computable
section Algorithms
variable {V : Type} [Primcodable V]
lemma forbiddenC : Computable₂ forbidden := by
  have ct : Computable (fun v : A × Norm => (v.1,v.2.1)) := fst.pair (fst.comp snd)
  exact (Primrec.and.to_comp.comp (ConicDrop.checkC.comp ct (snd.comp snd))
    (Primrec.not.to_comp.comp (ConicDrop.decideC.comp ct (snd.comp snd)))).to₂

lemma sideC (cz : Computable z) {g : List ℤ → P} (cg : Computable g) {t : V → Input}
    {d : V → P} {w : V → Axis} (ct : Computable t) (cd : Computable d) (cw : Computable w) :
    Computable (fun i => side z g (t i) (d i) (w i)) := by
  have h := timesC.comp (fst.comp (snd.comp cw)) (snd.comp ct)
  have k := timesC.comp (snd.comp (snd.comp cw)) cd
  have l := fst.comp cw
  exact Primrec.and.to_comp.comp (RootC.nzP.to_comp.comp l)
    (cz.comp ((fst.comp ct).pair (subPC.comp (list_append.comp h k) (cg.comp l))))

lemma coeffC : Computable₂ coeff :=
  (timesC.comp (list_cons.comp (fst.pair (const (0,0))) (const [])) (timesC.comp snd snd)).to₂

lemma equationC {u v : V → A} {p : V → P} {f : V → Forms}
    (cu : Computable u) (cv : Computable v) (cp : Computable p) (cf : Computable f) :
    Computable (fun i => equation (u i) (v i) (p i) (f i)) := by
  have x := snd.comp (fst.comp cf)
  have h := subPC.comp (timesC.comp x x) (coeffC.comp cu (fst.comp (snd.comp cf)))
  exact subPC.comp (subPC.comp h (coeffC.comp cv (fst.comp (fst.comp cf))))
    (timesC.comp (snd.comp (snd.comp cf)) cp)

lemma verifyC (cz : Computable z) : Computable₂ (verify z) := by
  have n : Computable (fun v : Input × Record => v.2.1) := fst.comp snd
  have w : Computable (fun v : Input × Record => v.2.2.1) := fst.comp (snd.comp snd)
  have g : Computable (fun v : Input × Record => v.2.2.2) := snd.comp (snd.comp snd)
  have d := fst.comp (fst.comp w)
  have eq := equationC (fst.comp (fst.comp n)) (snd.comp (fst.comp n)) (snd.comp fst) w
  have h := sideC cz SplitBound.uxC fst d (fst.comp g)
  have k := sideC cz SplitBound.uyC fst d (snd.comp g)
  exact (Primrec.and.to_comp.comp (forbiddenC.comp (fst.comp fst) n)
    (Primrec.and.to_comp.comp (cz.comp ((fst.comp fst).pair eq))
      (Primrec.and.to_comp.comp h k))).to₂

lemma smoothC : Computable₂ smooth := by
  have h {f : Input × (A × A) → P} (cf : Computable f) :
      Computable (fun t => FieldSysCommon.evalZero t.1.1 (f t) t.2.1 t.2.2) :=
    by
      have ch := FieldSysCommon.evalZeroC.comp ((fst.comp fst).pair (cf.pair snd))
      exact ch
  have k : Computable (fun v : Input × (A × A) => v.1.2) := snd.comp fst
  exact (Primrec.and.to_comp.comp (h k) (Primrec.not.to_comp.comp (Primrec.and.to_comp.comp
    (h (SplitCert.dxC.comp k)) (h (SplitCert.dyC.comp k))))).to₂

lemma branchC {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {p : X → Y → Bool} {q : X → Z → Bool} (cp : Computable₂ p) (cq : Computable₂ q) :
    Computable₂ (fun v (w : Bool × Y × Z) => bif w.1 then p v w.2.1 else q v w.2.2) :=
  (Computable.cond (fst.comp snd) (cp.comp fst (fst.comp (snd.comp snd)))
    (cq.comp fst (snd.comp (snd.comp snd)))).to₂

lemma checkC (cz : Computable z) : Computable₂ (check z) := branchC smoothC (verifyC cz)

lemma pointC : Computable point :=
  Computable.cond fst (option_some.comp (fst.comp snd)) (const none)
end Algorithms

lemma post {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {f : X →. Y} {g : Y → Z} (cf : Partrec f) (cg : Computable g) :
    Partrec (fun t => (f t).map g) := cf.map (cg.comp snd).to₂

theorem solve :
    ∃ f : A × P →. Option (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), ConicDrop.valid a l → ∀ p, absolute (H a p) → rational (H a p) →
      ∃ r ∈ f (l,p), let Y := {u : K × K | ((p.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0 ∧ (∃ i : Fin 2, aeval ![u.1,u.2] (pderiv i (H a p)) ≠ 0))};
      (r = none ↔ Y = ∅) ∧ ∀ t ∈ r, (val a t.1,val a t.2) ∈ Y := by
  obtain ⟨z,cz,hz⟩ := SplitCert.identTest
  obtain ⟨f,cf,hf⟩ := FieldSysCommon.search (checkC cz)
  refine ⟨_,post cf pointC,?_⟩
  intro K _ _ a l ha p hp hr
  have h : correct z a l := hz K a l ha
  obtain ⟨w,hw,hw'⟩ := hf _ (available ha h hp hr)
  refine ⟨_,Part.mem_map point hw,?_⟩
  have out := valid_output ha h hp hr hw'
  simpa only [regular,locus,Set.mem_ofPred_eq,SplitCert.Hval] using out
end RationalDesk

theorem Conjectures.CenterManuscripts.IntegralChartPullback : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; let Ans := List (A × A) ⊕ (A × A); let ans := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set (K × K)) (z : Ans) => (match z with | .inl v => let w := v.map (fun t : A × A => (val a t.1,val a t.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Y | .inr t => Y.Infinite ∧ (val a t.1,val a t.2) ∈ Y); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); (∃ f : A × B × P × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (q : P) (F : List P) (D : B), ∃ r ∈ f (l,s,q,F,D), answer a {x | x ∉ D.map (val a) ∧ ev a (x,0) q ≠ 0 ∧ ∀ p ∈ F, ev a (x,0) p / ev a (x,0) q ∈ O a s} r) → (∃ f : A × B × C →. Ans, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : C, good a c → Z a c.1 ≠ Set.univ → Abs a c.1 → Par a c.1 → ∃ z ∈ f (l,s,c), ans a (dom a c (O a s)) z)) := by
  classical
  exact Conjectures.CenterManuscripts.IntegralChartFromCover
    (Conjectures.CenterManuscripts.FieldRationalOpenCover RationalDesk.solve)
