import Conjectures.CenterManuscripts.HilbertSingularDecision.Part1
import Conjectures.CenterManuscripts.ConicRationalDecision
import Conjectures.CenterManuscripts.SparsePlaneEquality
import Conjectures.CenterManuscripts.EliminationQuotient
import Conjectures.CenterManuscripts.EliminationIntegralWitness
import Mathlib.RingTheory.Filtration
import Conjectures.CenterManuscripts.PlaneRationalFamily
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.TrivSqZeroExt.Basic

noncomputable section
namespace PlaneG0
open HilbertSingularDecisionAux MvPolynomial

abbrev Code := List (ℤ × ℕ × ℕ)
abbrev Point := ℚ × ℚ
abbrev FractionCode := ℤ × ℕ
abbrev PairCode := FractionCode × FractionCode
abbrev AC := AlgebraicClosure ℚ

def zeros (l : Code) : Set Point :=
  {u | aeval ![u.1,u.2] (poly l) = 0}

def singular (l : Code) (u : Point) : Prop :=
  u ∈ zeros l ∧ ∀ i : Fin 2, aeval ![u.1,u.2] (pderiv i (poly l)) = 0

def smooth (l : Code) : Prop := ∃ u ∈ zeros l, ¬ singular l u

def overQ (l : Code) := MvPolynomial.map (Int.castRingHom ℚ) (poly l)

def absolute (l : Code) := Irreducible (MvPolynomial.map (Int.castRingHom AC) (poly l))

def parametrized (l : Code) : Prop :=
  ∃ x y : RatFunc AC, aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic AC x ∧ IsAlgebraic AC y)

lemma rational_irred {l : Code} (h : absolute l) : Irreducible (overQ l) := by
  let f := algebraMap ℚ AC
  have hi : Irreducible (MvPolynomial.map f (overQ l)) := by
    unfold overQ
    rw [map_map, show f.comp (Int.castRingHom ℚ) = Int.castRingHom AC by ext; simp]
    exact h
  have reflect (p : MvPolynomial (Fin 2) ℚ) (hp : IsUnit (MvPolynomial.map f p)) :
      IsUnit p := by
    obtain ⟨h₁,h₂⟩ := isUnit_iff_totalDegree_of_isReduced.mp hp
    rw [coeff_map, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective] at h₁
    rw [totalDegree_eq_zero_iff_eq_C, coeff_map, ← map_C] at h₂
    exact isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_, isUnit_iff_ne_zero.mpr h₁, map_injective f f.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he, map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

lemma infinite_smooth {l : Code} (h : absolute l) (hz : (zeros l).Infinite) :
    smooth l := by
  obtain ⟨w, hw⟩ := checkSing_complete (rational_irred h)
  by_contra hs
  apply hz
  apply (List.finite_toSet (findSingInBox l (singBoxBound l w))).subset
  intro u hu
  have hb := Classical.byContradiction (fun hn => hs ⟨u,hu,hn⟩)
  exact (mem_findSingInBox _ _ _).mpr ⟨checkSing_sound hw hu hb.2, hb⟩

def valid (p : FractionCode) := 0 < p.2 ∧ p.1.natAbs.Coprime p.2

def hit (l : Code) (p : PairCode) : Prop :=
  valid p.1 ∧ valid p.2 ∧ evalPolyClear l p = 0 ∧
  ¬ (evalPolyClear (pderiv0List l) p = 0 ∧ evalPolyClear (pderiv1List l) p = 0)

lemma hit_rec : PrimrecRel hit := by
  have hv : PrimrecPred valid :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd
  have he : PrimrecRel (fun l p => evalPolyClear l p = 0) :=
    Primrec.eq.comp primrec_evalPolyClear (Primrec.const 0)
  exact (hv.comp (Primrec.fst.comp Primrec.snd)).and
    ((hv.comp (Primrec.snd.comp Primrec.snd)).and
      (he.and (((he.comp (primrec_pderiv0List.comp Primrec.fst) Primrec.snd).and
        (he.comp (primrec_pderiv1List.comp Primrec.fst) Primrec.snd)).not)))

lemma hit_iff (l : Code) (p : PairCode) (ha : valid p.1) (hb : valid p.2) :
    hit l p ↔ let u := (mkRatSafe p.1, mkRatSafe p.2)
              u ∈ zeros l ∧ ¬ singular l u := by
  simp only [hit, ha, hb, true_and, evalPolyClear_eq_zero_iff _ p ha hb,
    poly_pderiv0List, poly_pderiv1List, zeros, Set.mem_ofPred_eq, singular, Fin.forall_fin_two]
  tauto

lemma positive (l : Code) : (∃ p, hit l p) ↔ smooth l := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_, (hit_iff l p hp.1 hp.2.1).mp hp⟩
  · rintro ⟨⟨x,y⟩,hz,hn⟩
    refine ⟨((x.num,x.den),(y.num,y.den)), (hit_iff _ _ ⟨x.pos,x.reduced⟩
      ⟨y.pos,y.reduced⟩).mpr ?_⟩
    simpa only [mkRatSafe_rat] using And.intro hz hn

section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
  [Inhabited β] [Inhabited γ] {yes : α → β → Prop} {no : α → γ → Prop}

theorem dovetail (hy : PrimrecRel yes) (hn : PrimrecRel no) :
    ∃ f : α →. Bool, Partrec f ∧ ∀ a, ((∃ b, yes a b) ∨ ∃ c, no a c) →
      ∃ v ∈ f a, (v = true → ∃ b, yes a b) ∧ (v = false → ∃ c, no a c) := by
  classical
  let test (a : α) (w : β × γ) := if yes a w.1 then some true
    else if no a w.2 then some false else none
  let step (a : α) (n : ℕ) := (Encodable.decode (α := β × γ) n).bind (test a)
  have ht : Primrec₂ test :=
    Primrec.ite (hy.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const _)
      (Primrec.ite (hn.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.const _) (Primrec.const _))
  have hr : Primrec₂ step :=
    Primrec.option_bind (Primrec.decode.comp Primrec.snd)
      (ht.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine ⟨_, Partrec.rfindOpt hr.to_comp, ?_⟩
  intro a ha
  have dom : (Nat.rfindOpt (step a)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    rcases ha with ⟨b,hb⟩ | ⟨c,hc⟩
    · exact ⟨Encodable.encode (b, (default : γ)), true, by simp [step, test, hb]⟩
    · by_cases h : yes a default
      · exact ⟨Encodable.encode ((default : β), c), true, by simp [step, test, h]⟩
      · exact ⟨Encodable.encode ((default : β), c), false, by simp [step, test, h, hc]⟩
  refine ⟨_, Part.get_mem dom, ?_⟩
  obtain ⟨n,hn'⟩ := Nat.rfindOpt_spec (Part.get_mem dom)
  obtain ⟨w,_,hw⟩ := Option.mem_bind_iff.mp hn'
  unfold test at hw
  split_ifs at hw with h k
  · exact ⟨fun _ => ⟨_,h⟩, fun e => by simp [e] at hw⟩
  · exact ⟨fun e => by simp [e] at hw, fun _ => ⟨_,k⟩⟩
  · simp at hw
end
end PlaneG0
end

noncomputable section
namespace PlaneG0
open HilbertSingularDecisionAux MvPolynomial
abbrev Triple := ℤ × ℤ × ℤ
abbrev Uni := List (ℤ × ℕ)
abbrev Bez := Uni × Code × Code
abbrev Obstruction := (Triple × ℤ) × (Code × Code × Code × Code) × Bez × Bez

def scalar (c : ℤ) : Code := [(c,0,0)]
def term (c : ℤ) (n : Code) := mulList (scalar c) (mulList n n)
def diag (a : Triple) (n m d : Code) :=
  term a.1 n ++ term a.2.1 m ++ term a.2.2 d

def substitute (i : Fin 2) (r : Uni) : Code :=
  r.map fun z => (z.1, if i = 0 then z.2 else 0, if i = 0 then 0 else z.2)

def uni (r : Uni) : Polynomial ℤ :=
  (r.map fun z => Polynomial.C z.1 * Polynomial.X ^ z.2).sum

def elim (i : Fin 2) (p d : Code) (e : Bez) : Prop :=
  poly (substitute i e.1) ≠ 0 ∧
  poly (substitute i e.1) = poly (mulList e.2.1 p ++ mulList e.2.2 d)

def reject (l : Code) (w : Obstruction) : Prop :=
  let a := w.1.1
  let k := w.1.2
  let n := w.2.1.1
  let m := w.2.1.2.1
  let d := w.2.1.2.2.1
  let q := w.2.1.2.2.2
  ¬ ConicRationalDecision.sol a ∧ k ≠ 0 ∧
    poly (mulList (scalar k) (diag a n m d)) = poly (mulList q l) ∧
    elim 0 l d w.2.2.1 ∧ elim 1 l d w.2.2.2

section
open Primrec
lemma equal_rec : PrimrecRel (fun p q : Code => poly p = poly q) :=
  Conjectures.CenterManuscripts.SparsePlaneEquality

lemma scalar_rec : Primrec scalar :=
  list_cons.comp (pair Primrec.id (const (0,0))) (const [])

lemma term_rec : Primrec₂ term :=
  primrec_mulList.comp (scalar_rec.comp fst) (primrec_mulList.comp snd snd)

lemma sub_rec (i : Fin 2) : Primrec (substitute i) := by
  unfold substitute
  by_cases h : i = 0
  · simp only [h, ↓reduceIte]
    exact list_map Primrec.id (pair (fst.comp snd) (pair (snd.comp snd) (const 0)))
  · simp only [h, ↓reduceIte]
    exact list_map Primrec.id (pair (fst.comp snd) (pair (const 0) (snd.comp snd)))

variable {α : Type} [Primcodable α]

lemma elim_rec (i : Fin 2) {p d : α → Code} {e : α → Bez}
    (hp : Primrec p) (hd : Primrec d) (he : Primrec e) :
    PrimrecPred (fun a => elim i (p a) (d a) (e a)) := by
  have hs := (sub_rec i).comp (fst.comp he)
  exact (equal_rec.comp hs (const [])).not.and
    (equal_rec.comp hs (list_append.comp (primrec_mulList.comp (fst.comp (snd.comp he)) hp)
      (primrec_mulList.comp (snd.comp (snd.comp he)) hd)))

lemma diag_rec {a : α → Triple} {n m d : α → Code}
    (ha : Primrec a) (hn : Primrec n) (hm : Primrec m) (hd : Primrec d) :
    Primrec (fun x => diag (a x) (n x) (m x) (d x)) :=
  list_append.comp
    (list_append.comp (term_rec.comp (fst.comp ha) hn)
      (term_rec.comp (fst.comp (snd.comp ha)) hm))
    (term_rec.comp (snd.comp (snd.comp ha)) hd)

set_option maxHeartbeats 800000 in
lemma reject_rec : PrimrecRel reject := by
  have h : PrimrecPred ConicRationalDecision.sol := Conjectures.CenterManuscripts.ConicRationalDecision
  have ha : Primrec (fun x : Code × Obstruction => x.2.1.1) := fst.comp (fst.comp snd)
  have hk : Primrec (fun x : Code × Obstruction => x.2.1.2) := snd.comp (fst.comp snd)
  have hc : Primrec (fun x : Code × Obstruction => x.2.2.1) := fst.comp (snd.comp snd)
  have hd := fst.comp (snd.comp (snd.comp hc))
  have hq := snd.comp (snd.comp (snd.comp hc))
  have he : Primrec (fun x : Code × Obstruction => x.2.2.2) := snd.comp (snd.comp snd)
  have ht := diag_rec ha (fst.comp hc) (fst.comp (snd.comp hc)) hd
  exact (h.comp ha).not.and (((Primrec.eq.comp hk (const 0)).not).and
    ((equal_rec.comp (primrec_mulList.comp (scalar_rec.comp hk) ht)
      (primrec_mulList.comp hq fst)).and
      ((elim_rec 0 fst hd (fst.comp he)).and (elim_rec 1 fst hd (snd.comp he)))))
end

lemma poly_scalar (k : ℤ) : poly (scalar k) = C k := by
  simp [scalar,poly]

lemma poly_diag (a : Triple) (n m d : Code) :
    poly (diag a n m d) = C a.1 * (poly n)^2 + C a.2.1 * (poly m)^2 +
      C a.2.2 * (poly d)^2 := by
  simp only [diag, term, poly_append, poly_mulList, poly_scalar, pow_two]

lemma sub_eq (i : Fin 2) (r : Uni) :
    poly (substitute i r) = Polynomial.aeval (X i) (uni r) := by
  induction r with
  | nil => simp [substitute,poly,uni]
  | cons z r ih =>
    have e : uni (z :: r) = Polynomial.C z.1 * Polynomial.X ^ z.2 + uni r := rfl
    rw [e, map_add, ← ih]
    fin_cases i <;> simp [substitute,poly]

lemma elim_zero {p d : Code} {i : Fin 2} {e : Bez} (he : elim i p d e)
    {u : Fin 2 → ℚ} (hp : aeval u (poly p) = 0) (hd : aeval u (poly d) = 0) :
    u i ∈ (uni e.1).aroots ℚ := by
  obtain ⟨hn,heq⟩ := he
  rw [sub_eq, poly_append, poly_mulList, poly_mulList] at heq
  apply Polynomial.mem_aroots.mpr
  refine ⟨fun h => hn (by rw [sub_eq,h,map_zero]), ?_⟩
  rw [← aeval_X (R := ℤ) u i, Polynomial.aeval_algHom_apply, heq,
    map_add, map_mul, map_mul, hp, hd, mul_zero, mul_zero, zero_add]

lemma reject_finite {l : Code} {w : Obstruction} (hw : reject l w) :
    (zeros l).Finite := by
  classical
  rcases w with ⟨⟨a,k⟩,⟨n,m,d,q⟩,e,f⟩
  change ¬ ConicRationalDecision.sol a ∧ k ≠ 0 ∧
    poly (mulList (scalar k) (diag a n m d)) = poly (mulList q l) ∧
    elim 0 l d e ∧ elim 1 l d f at hw
  obtain ⟨ha,hk,he,hx,hy⟩ := hw
  rw [poly_mulList, poly_scalar, poly_diag, poly_mulList] at he
  apply (((uni e.1).aroots ℚ).toFinset.finite_toSet.prod
    ((uni f.1).aroots ℚ).toFinset.finite_toSet).subset
  intro u hu
  let v := ![u.1,u.2]
  have hp : aeval v (poly l) = 0 := hu
  have h := congrArg (aeval v) he
  simp only [map_mul, map_add, map_pow, map_intCast, eq_intCast, hp, mul_zero] at h
  have hd : aeval v (poly d) = 0 := by
    by_contra hh
    refine ha ⟨(aeval v (poly n), aeval v (poly m), aeval v (poly d)), ?_, ?_⟩
    · exact fun e' => hh (congrArg (fun t : ℚ × ℚ × ℚ => t.2.2) e')
    · exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hk)
  exact ⟨Multiset.mem_toFinset.mpr (elim_zero hx hp hd),
    Multiset.mem_toFinset.mpr (elim_zero hy hp hd)⟩

end PlaneG0
end

noncomputable section
namespace PlaneG0
open MvPolynomial
abbrev Plane := MvPolynomial (Fin 2) ℚ

section
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R] [IsNoetherianRing R]

def form (a : Triple) (x y z : R) := (a.1 : R) * x^2 + a.2.1 * y^2 + a.2.2 * z^2

lemma force_zero (a : Triple) (ha : ¬ ConicRationalDecision.sol a)
    (φ : R →ₐ[ℚ] ℚ) (s t : R) (hs : φ s ≠ 0) (ht : φ t = 0)
    (divide : ∀ x, φ x = 0 → ∃ u, s*x = t*u)
    (x y z : R) (hf : form a x y z = 0) : z = 0 := by
  let I := RingHom.ker φ
  have aux (n : ℕ) : ∀ x y z : R, form a x y z = 0 → z ∈ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro b c d h
      have hv : (φ b,φ c,φ d) = 0 := by
        by_contra hn
        refine ha ⟨_,hn,?_⟩
        simpa only [form,map_add,map_mul,map_pow,map_intCast,map_zero] using congrArg φ h
      obtain ⟨u,hu⟩ := divide b (congrArg Prod.fst hv)
      obtain ⟨v,hv'⟩ := divide c (congrArg (fun r : ℚ × ℚ × ℚ => r.2.1) hv)
      obtain ⟨w,hw⟩ := divide d (congrArg (fun r : ℚ × ℚ × ℚ => r.2.2) hv)
      have hsd : s*d ∈ I^(n+1) := by
        rw [hw,pow_succ']
        by_cases h0 : t = 0
        · simp [h0]
        have h' : t^2 * form a u v w = 0 := by
          calc
            _ = form a (t*u) (t*v) (t*w) := by unfold form; ring
            _ = s^2 * form a b c d := by rw [← hu,← hv',← hw]; unfold form; ring
            _ = 0 := by rw [h,mul_zero]
        exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr ht)
          (ih u v w ((mul_eq_zero.mp h').resolve_left (pow_ne_zero _ h0)))
      let r := algebraMap ℚ R (φ s)⁻¹
      have hr : 1 - r*s ∈ I := by
        apply RingHom.mem_ker.mpr
        rw [map_sub,map_one,map_mul,show φ r = (φ s)⁻¹ from φ.commutes _,inv_mul_cancel₀ hs,sub_self]
      have hc : (1-r*s)*d ∈ I^(n+1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul hr (ih b c d h)
      convert (I^(n+1)).add_mem hc ((I^(n+1)).mul_mem_left r hsd) using 1
      ring
  apply Ideal.mem_bot.mp
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain I (RingHom.ker_ne_top φ)]
  exact Ideal.mem_iInf.mpr fun i => aux i x y z hf
end

def offset (v : Fin 2 → ℚ) (i : Fin 2) : Plane := X i - C (v i)

lemma expand (v : Fin 2 → ℚ) (i j : Fin 2) (cover : ∀ k, k = i ∨ k = j) (p : Plane) :
    ∃ a b : Plane, p - C (eval v p) = a * offset v i + b * offset v j := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,d,k⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [map_add,map_add]
    linear_combination h + k
  | mul_X p k hp =>
    obtain ⟨a,b,h⟩ := hp
    rw [map_mul,eval_X,map_mul]
    rcases cover k with rfl|rfl
    · refine ⟨a * X k + C (eval v p), b * X k, ?_⟩
      unfold offset at *
      linear_combination X k * h
    · refine ⟨a * X k, b * X k + C (eval v p), ?_⟩
      unfold offset at *
      linear_combination X k * h

lemma local_data (p : Plane) (v : Fin 2 → ℚ) (hp : eval v p = 0)
    (i j : Fin 2) (hne : j ≠ i) (cover : ∀ k, k = i ∨ k = j)
    (hi : eval v (pderiv i p) ≠ 0) :
    ∃ s t : Plane, eval v s ≠ 0 ∧ eval v t = 0 ∧
      ∀ x : Plane, eval v x = 0 → ∃ u : Plane, p ∣ s*x - t*u := by
  obtain ⟨a,b,h⟩ := expand v i j cover p
  rw [hp,map_zero,sub_zero] at h
  have ha : eval v a ≠ 0 := by
    rw [h] at hi
    simpa [offset,pderiv_mul,pderiv_X_of_ne hne] using hi
  refine ⟨a,offset v j,ha,by simp [offset],?_⟩
  intro x hx
  obtain ⟨c,d,h'⟩ := expand v i j cover x
  rw [hx,map_zero,sub_zero] at h'
  exact ⟨a*d-b*c,c,by rw [h,h']; ring⟩
end PlaneG0

namespace PlaneG0
open MvPolynomial

def blocked (p : Plane) : Prop :=
  ∃ (a : Triple) (n m d : Plane), ¬ ConicRationalDecision.sol a ∧
    p ∣ form a n m d ∧ ¬ p ∣ d

lemma no_smooth_point {p : Plane} (hi : Irreducible p) (hb : blocked p)
    (v : Fin 2 → ℚ) (hp : eval v p = 0) (i : Fin 2) : eval v (pderiv i p) = 0 := by
  by_contra h
  obtain ⟨j,hj,hc⟩ : ∃ j : Fin 2, j ≠ i ∧ ∀ k, k = i ∨ k = j := by
    fin_cases i
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
  obtain ⟨s,t,hs,ht,hl⟩ := local_data p v hp i j hj hc h
  obtain ⟨a,n,m,d,ha,hf,hd⟩ := hb
  let I := Ideal.span ({p} : Set Plane)
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  have lift (x : Plane) (hx : x ∈ I) : aeval v x = 0 := by
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,aeval_eq_eval,hp,zero_mul]
  let φ := Ideal.Quotient.liftₐ I (aeval v) lift
  have reduce (x : Plane) : φ (π x) = eval v x := rfl
  have divs : ∀ x, φ x = 0 → ∃ u, π s * x = π t * u := by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u,hu⟩ := hl y hx
    refine ⟨π u,sub_eq_zero.mp ?_⟩
    rw [← map_mul,← map_mul,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hu)
  have hzero : π (form a n m d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hf)
  have hz := force_zero a ha φ (π s) (π t) (by rwa [reduce]) (by rwa [reduce])
    divs (π n) (π m) (π d) (by
      simpa only [form,map_add,map_mul,map_pow,map_intCast] using hzero)
  exact hd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))

lemma blocked_excludes {l : Code} (ha : absolute l) (hb : blocked (overQ l)) :
    ¬ smooth l := by
  rintro ⟨u,hu,hn⟩
  apply hn
  refine ⟨hu,fun i => ?_⟩
  have hp : eval ![u.1,u.2] (overQ l) = 0 := by
    rw [overQ,eval_map]
    exact hu
  have hz := no_smooth_point (rational_irred ha) hb _ hp i
  rw [overQ,pderiv_map,eval_map] at hz
  exact hz
end PlaneG0
end

noncomputable section
namespace PlaneG0
open HilbertSingularDecisionAux MvPolynomial

lemma encode_uni (f : Polynomial ℤ) : ∃ r, uni r = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a ++ b,by simp [uni]⟩
  | monomial k c => exact ⟨[(c,k)],by rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [uni]⟩

lemma scale (f : Plane) : ∃ (k : ℕ) (l : Code), 0 < k ∧ overQ l = k * f := by
  obtain ⟨k,p,hk,hp⟩ := clear_denom_mv f
  exact ⟨k,toBivList p,hk,by rw [overQ,poly_toBivList,hp,C_eq_natCast]⟩

def scaled (k : ℕ) (l : Code) : Code := mulList (scalar k) l

lemma scaled_eq (k : ℕ) (l : Code) : overQ (scaled k l) = k * overQ l := by
  simp only [overQ,scaled,poly_mulList,poly_scalar,map_mul,map_natCast]
lemma scale_pair (a b : Plane) :
    ∃ (k : ℕ) (x y : Code), 0 < k ∧ overQ x = k*a ∧ overQ y = k*b := by
  obtain ⟨j,x,hj,hx⟩ := scale a
  obtain ⟨k,y,hk,hy⟩ := scale b
  exact ⟨j*k,scaled k x,scaled j y,Nat.mul_pos hj hk,
    by rw [scaled_eq,hx,Nat.cast_mul]; ring,by rw [scaled_eq,hy,Nat.cast_mul]; ring⟩

lemma reflect_eq {x y : Code} (h : overQ x = overQ y) : poly x = poly y :=
  MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective) h

lemma subQ (i : Fin 2) (r : Uni) :
    overQ (substitute i r) = Polynomial.aeval (X i : Plane) (uni r) := by
  rw [overQ,sub_eq]
  let g : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Plane :=
    (MvPolynomial.map (Int.castRingHom ℚ)).toIntAlgHom
  change g _ = _
  rw [← Polynomial.aeval_algHom_apply]
  rw [show g (X i) = (X i : Plane) from MvPolynomial.map_X _ _]

lemma elimination {l d : Code} (hi : Irreducible (overQ l)) (hd : ¬ overQ l ∣ overQ d)
    (i : Fin 2) : ∃ e, elim i l d e := by
  have hf := Conjectures.CenterManuscripts.EliminationQuotient _ _ hi hd
  obtain ⟨f,a,b,hf0,h⟩ :=
    Conjectures.CenterManuscripts.EliminationIntegralWitness _ _ hf i
  obtain ⟨k,x,y,hk,hx,hy⟩ := scale_pair a b
  obtain ⟨r,hr⟩ := encode_uni ((k : Polynomial ℤ) * f)
  refine ⟨(r,x,y),?_,?_⟩
  · change poly (substitute i r) ≠ 0
    rw [sub_eq,hr]
    intro he
    exact (transcendental_X ℤ i) ⟨_,mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hf0,he⟩
  · apply reflect_eq
    change overQ (substitute i r) = overQ (mulList x l ++ mulList y d)
    rw [subQ,hr,map_mul,map_natCast,h]
    have e : overQ (mulList x l ++ mulList y d) =
        overQ x * overQ l + overQ y * overQ d := by
      simp only [overQ,poly_append,poly_mulList,map_add,map_mul]
    rw [e,hx,hy]
    ring

lemma diagQ (a : Triple) (n m d : Code) :
    overQ (diag a n m d) = form a (overQ n) (overQ m) (overQ d) := by
  simp only [overQ,poly_diag,map_add,map_mul,map_pow,eq_intCast,map_intCast,form]

lemma realize {l : Code} (hi : Irreducible (overQ l)) (hb : blocked (overQ l)) :
    ∃ w, reject l w := by
  obtain ⟨a,n,m,d,ha,⟨q,hq⟩,hd⟩ := hb
  obtain ⟨u,x,y,hu,hx,hy⟩ := scale_pair n m
  obtain ⟨v,z,hv,hz⟩ := scale d
  let N := scaled v x
  let M := scaled v y
  let D := scaled u z
  let k := u*v
  have hn : overQ N = k*n := by rw [scaled_eq,hx]; unfold k; push_cast; ring
  have hm : overQ M = k*m := by rw [scaled_eq,hy]; unfold k; push_cast; ring
  have hd' : overQ D = k*d := by rw [scaled_eq,hz]; unfold k; push_cast; ring
  have hnd : ¬ overQ l ∣ overQ D := by
    rw [hd']
    have hunit : IsUnit (k : Plane) := by
      rw [← C_eq_natCast]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.mul_pos hu hv).ne')).map _
    exact fun h => hd ((hunit.dvd_mul_left).mp h)
  obtain ⟨e,he⟩ := elimination hi hnd 0
  obtain ⟨f,hf⟩ := elimination hi hnd 1
  obtain ⟨c,r,hc,hr⟩ := scale ((k : Plane)^2*q)
  refine ⟨((a,c),(N,M,D,r),e,f),ha,Int.ofNat_ne_zero.mpr hc.ne',?_,he,hf⟩
  apply reflect_eq
  change overQ (scaled c (diag a N M D)) = overQ (mulList r l)
  rw [scaled_eq,diagQ,hn,hm,hd']
  have heq : overQ (mulList r l) = overQ r * overQ l := by
    simp only [overQ,poly_mulList,map_mul]
  rw [heq,hr]
  calc
    _ = c * ((k : Plane)^2 * form a n m d) := by unfold form; ring
    _ = _ := by rw [hq]; ring

def rational (l : Code) : Prop :=
  ∃ x y : RatFunc ℚ, aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y)

lemma rational_infinite {l : Code} (hr : rational l) : (zeros l).Infinite := by
  classical
  intro h
  obtain ⟨u,hu,hout⟩ := Conjectures.CenterManuscripts.PlaneRationalFamily l hr h.toFinset
  exact hout (h.mem_toFinset.mpr hu)

def Dichotomy : Prop :=
  ∀ l : Code, absolute l → parametrized l → rational l ∨ blocked (overQ l)

theorem assemble (theory : Dichotomy) :
    ∃ f : Code →. Bool, Partrec f ∧ ∀ l, absolute l → parametrized l →
      ∃ b ∈ f l, (b = true ↔ smooth l) ∧ (b = true ↔ (zeros l).Infinite) := by
  obtain ⟨f,hf,hs⟩ := dovetail hit_rec reject_rec
  refine ⟨f,hf,fun l ha hp => ?_⟩
  have hiff : smooth l ↔ (zeros l).Infinite := by
    refine ⟨fun h => ?_,infinite_smooth ha⟩
    exact rational_infinite ((theory l ha hp).resolve_right (fun hb => blocked_excludes ha hb h))
  have existsW : (∃ p,hit l p) ∨ ∃ w,reject l w := by
    rcases theory l ha hp with hr|hb
    · exact Or.inl ((positive l).mpr (hiff.mpr (rational_infinite hr)))
    · exact Or.inr (realize (rational_irred ha) hb)
  obtain ⟨b,hb,ht,hn⟩ := hs l existsW
  have ans : b = true ↔ smooth l := by
    refine ⟨fun h => (positive l).mp (ht h),fun h => ?_⟩
    by_contra hne
    obtain ⟨w,hw⟩ := hn (Bool.eq_false_iff.mpr hne)
    exact hiff.mp h (reject_finite hw)
  exact ⟨b,hb,ans,ans.trans hiff⟩
end PlaneG0
end

noncomputable section
namespace PlaneG0
open MvPolynomial
abbrev Geo := RatFunc AC
abbrev Chart := Fin 2 → Geo
abbrev coords (v : Chart) := IntermediateField.adjoin ℚ (Set.range v)
def full (v : Chart) := IntermediateField.adjoin AC (Set.range v) = ⊤

lemma normalize {l : Code} (hp : parametrized l) :
    ∃ v : Chart, aeval v (HilbertSingularDecisionAux.poly l) = 0 ∧ full v ∧
      ∃ i, Transcendental AC (v i) := by
  obtain ⟨x,y,hxy,ht⟩ := hp
  let w : Chart := ![x,y]
  let E := IntermediateField.adjoin AC (Set.range w)
  have hw (i : Fin 2) : w i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, Transcendental AC (w i) := by
    by_contra! h
    exact ht ⟨not_not.mp (h 0),not_not.mp (h 1)⟩
  have hE : E ≠ ⊥ := by
    intro he
    have hm := hw i
    rw [he,IntermediateField.mem_bot] at hm
    obtain ⟨c,hc⟩ := hm
    exact hi (hc ▸ isAlgebraic_algebraMap c)
  let e := RatFunc.Luroth.algEquiv hE
  let g : Geo →ₐ[AC] Geo := E.val.comp e.toAlgHom
  let v : Chart := fun j => e.symm ⟨w j,hw j⟩
  have gv (j : Fin 2) : g (v j) = w j := by
    change (e (e.symm ⟨w j,hw j⟩)).val = _
    rw [e.apply_symm_apply]
  refine ⟨v,?_,?_,i,fun h => hi (by rw [← gv]; exact h.algHom g)⟩
  · apply g.injective
    let G := g.restrictScalars ℤ
    change G _ = G 0
    rw [comp_aeval_apply,map_zero]
    have hgw : (fun j => G (v j)) = w := funext gv
    rw [hgw]
    exact hxy
  · unfold full
    apply top_unique
    intro z _
    have hm : g z ∈ E := (e z).property
    obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_range_iff AC w _).mp hm
    apply (IntermediateField.mem_adjoin_range_iff AC v z).mpr
    refine ⟨p,q,g.injective ?_⟩
    change g z = g (aeval v p / aeval v q)
    rw [map_div₀]
    change g z = g (aeval v p) / g (aeval v q)
    rw [comp_aeval_apply,comp_aeval_apply,show (fun j => g (v j)) = w from funext gv,h]

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma plane_kernel (p : MvPolynomial (Fin 2) K) (v : Fin 2 → L)
    (hi : Irreducible p) (hp : aeval v p = 0) (hv : ∃ i, Transcendental K (v i))
    (q : MvPolynomial (Fin 2) K) (hq : aeval v q = 0) : p ∣ q := by
  let A := MvPolynomial (Fin 2) K
  let I := Ideal.span ({p} : Set A)
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  let f : (A ⧸ I) →ₐ[K] L := Ideal.Quotient.liftₐ I (aeval v) (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hp,zero_mul])
  have eq (a : A) : f (π a) = aeval v a := rfl
  by_contra h
  have hq0 : π q ≠ 0 := fun hh => h (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hh))
  let J := Ideal.span ({π q} : Set (A ⧸ I))
  have small : Module.Finite K ((A ⧸ I) ⧸ J) := by
    apply (Module.finite_iff_krullDimLE_zero (R := K) (A := ((A ⧸ I) ⧸ J))).mpr
    rw [Ring.krullDimLE_iff,Nat.cast_zero]
    have a := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hi.ne_zero)
    have b := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hq0)
    have hd : ringKrullDim A = 2 := by
      unfold A
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (inferInstance : Ring.KrullDimLE 0 K)]
      norm_num [Nat.card_eq_fintype_card]
    have cancel : ∀ x y : WithBot ℕ∞, x + 1 ≤ y + 1 → x ≤ y :=
      fun _ _ => (WithBot.add_le_add_iff_right' (c := 1) (show (1 : WithBot ℕ∞) ≠ ⊥ from @WithBot.coe_ne_bot ℕ∞ 1)
        (fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
    apply cancel
    apply cancel
    exact (add_le_add b le_rfl).trans (a.trans (by rw [hd]; norm_num))
  let g : ((A ⧸ I) ⧸ J) →ₐ[K] L := Ideal.Quotient.liftₐ J f (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,eq,hq,zero_mul])
  obtain ⟨i,hi'⟩ := hv
  have halg : IsAlgebraic K (Ideal.Quotient.mk J (π (X i))) :=
    isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.isIntegral _)
  apply hi'
  rw [← aeval_X (R := K) v i]
  exact halg.algHom g
end
end PlaneG0
end

noncomputable section
namespace PlaneG0
open MvPolynomial HilbertSingularDecisionAux

lemma extend_eval {K : Type} [Field K] [Algebra K Geo]
    (v : Chart) (l : Code) :
    aeval v (MvPolynomial.map (Int.castRingHom K) (poly l)) = aeval v (poly l) := by
  rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,aeval_eq_eval₂Hom]
  rw [show (algebraMap K Geo).comp (Int.castRingHom K) = algebraMap ℤ Geo from
    Subsingleton.elim _ _]

lemma change_field {E : Type} [Field E] [Algebra ℚ E] (g : E →+* Geo)
    {x : E} (h : IsAlgebraic ℚ x) : IsAlgebraic AC (g x) :=
  h.ringHom_of_comp_eq (algebraMap ℚ AC) g (algebraMap ℚ AC).injective
    (Subsingleton.elim _ _)

lemma simple_map {K E : Type} [Field K] [Field E] [Algebra K E] (x : E)
    (h : Transcendental K x) :
    ∃ g : RatFunc K →+* E, ∀ y ∈ IntermediateField.adjoin K {x}, ∃ a, g a = y := by
  let D := IntermediateField.adjoin K ({x} : Set E)
  let e := RatFunc.algEquivOfTranscendental x h
  refine ⟨D.val.toRingHom.comp e.toRingEquiv.toRingHom,fun y hy => ?_⟩
  refine ⟨e.symm ⟨y,hy⟩,?_⟩
  change (e (e.symm ⟨y,hy⟩)).val = y
  rw [e.apply_symm_apply]

def constants (F : IntermediateField ℚ Geo) :=
  ∀ c : AC, algebraMap AC Geo c ∈ F → c ∈ Set.range (algebraMap ℚ AC)

lemma constants_eq {l : Code} {v : Chart} (ha : absolute l)
    (h : aeval v (poly l) = 0) (ht : ∃ i,Transcendental AC (v i)) :
    constants (coords v) := by
  intro c hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr
  intro σ
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_range_iff ℚ v _).mp hc
  by_cases hs : aeval v s = 0
  · rw [hs,div_zero] at he
    have h0 := (algebraMap AC Geo).injective (he.trans (map_zero _).symm)
    rw [h0,map_zero]
  let P := MvPolynomial.map (Int.castRingHom AC) (poly l)
  let f := MvPolynomial.map (σ := Fin 2) (algebraMap ℚ AC)
  have fixed (q : Plane) : MvPolynomial.map σ.toRingEquiv.toRingHom (f q) = f q := by
    unfold f
    rw [map_map,show σ.toRingEquiv.toRingHom.comp (algebraMap ℚ AC) = algebraMap ℚ AC
      from RingHom.ext (fun x => σ.commutes x)]
  have compat (q : Plane) : aeval v (f q) = aeval v q := by
    unfold f
    rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,show (algebraMap AC Geo).comp
      (algebraMap ℚ AC) = algebraMap ℚ Geo from Subsingleton.elim _ _,aeval_eq_eval₂Hom]
  have ph : aeval v P = 0 := (extend_eval v l).trans h
  have hd : P ∣ f r - C c * f s := by
    apply plane_kernel _ _ ha ph ht
    rw [map_sub,map_mul,aeval_C,compat,compat,← (eq_div_iff hs).mp he,sub_self]
  have hd' := map_dvd (MvPolynomial.map (σ := Fin 2) σ.toRingEquiv.toRingHom) hd
  have ip : MvPolynomial.map σ.toRingEquiv.toRingHom P = P := by
    unfold P
    rw [map_map,show σ.toRingEquiv.toRingHom.comp (Int.castRingHom AC) =
      Int.castRingHom AC by ext; simp]
  rw [ip,map_sub,map_mul,map_C,fixed,fixed] at hd'
  obtain ⟨q,hq⟩ := hd'
  have hh := congrArg (aeval v) hq
  rw [map_sub,map_mul,aeval_C,compat,compat,map_mul,ph,zero_mul,sub_eq_zero] at hh
  apply (algebraMap AC Geo).injective
  apply mul_right_cancel₀ hs
  exact hh.symm.trans ((eq_div_iff hs).mp he).symm

def splits (F : IntermediateField ℚ Geo) :=
  ∃ z : Geo, Transcendental ℚ z ∧ F = IntermediateField.adjoin ℚ {z}

def obstructs (F : IntermediateField ℚ Geo) :=
  ∃ (a : Triple) (x y : Geo), x ∈ F ∧ y ∈ F ∧ ¬ ConicRationalDecision.sol a ∧
    form a x y (1 : Geo) = 0

lemma split_param {v : Chart} {l : Code} (h : aeval v (poly l) = 0)
    (ht : ∃ i, Transcendental AC (v i)) (hs : splits (coords v)) : rational l := by
  obtain ⟨z,hz,he⟩ := hs
  obtain ⟨G,hG⟩ := simple_map z hz
  have mem (i : Fin 2) : v i ∈ IntermediateField.adjoin ℚ {z} := by
    rw [← he]
    exact IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  choose w gw using fun i => hG (v i) (mem i)
  refine ⟨w 0,w 1,?_,?_⟩
  · apply G.injective
    rw [MvPolynomial.map_aeval,map_zero,show G.comp (algebraMap ℤ (RatFunc ℚ)) =
      algebraMap ℤ Geo from Subsingleton.elim _ _]
    have heq : (fun i => G (![w 0,w 1] i)) = v := by
      funext i
      fin_cases i
      · exact gw 0
      · exact gw 1
    rw [heq]
    exact h
  · rintro ⟨h0,h1⟩
    obtain ⟨i,hi⟩ := ht
    apply hi
    rw [← gw]
    have hw : IsAlgebraic ℚ (w i) := by fin_cases i <;> assumption
    exact change_field G hw

lemma represent {v : Chart} {x : Geo} (hx : x ∈ coords v) :
    ∃ n d : Plane, aeval v d ≠ 0 ∧ aeval v n = x * aeval v d := by
  obtain ⟨n,d,e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ v _).mp hx
  by_cases h : aeval v d = 0
  · exact ⟨0,1,by simp,by simp [e,h]⟩
  exact ⟨n,d,h,((eq_div_iff h).mp e).symm⟩

lemma get_blocked {v : Chart} {l : Code} (ha : absolute l) (h : aeval v (poly l) = 0)
    (ht : ∃ i, Transcendental AC (v i)) (hb : obstructs (coords v)) : blocked (overQ l) := by
  obtain ⟨a,x,y,hx,hy,ha',he⟩ := hb
  obtain ⟨n,r,hr,hn⟩ := represent hx
  obtain ⟨m,s,hs,hm⟩ := represent hy
  have hp : aeval v (overQ l) = 0 := (extend_eval v l).trans h
  refine ⟨a,n*s,m*r,r*s,ha',?_,?_⟩
  · apply plane_kernel _ v (rational_irred ha) hp
    · obtain ⟨i,hi⟩ := ht
      exact ⟨i,fun hh => hi (change_field (RingHom.id Geo) hh)⟩
    · simp only [form,map_add,map_mul,map_pow,map_intCast,hn,hm]
      unfold form at he
      linear_combination (aeval v r * aeval v s)^2 * he
  · rintro ⟨q,hq⟩
    exact mul_ne_zero hr hs (by rw [← map_mul,hq,map_mul,hp,zero_mul])

def FieldCase : Prop :=
  ∀ v : Chart, full v → (∃ i, Transcendental AC (v i)) →
    constants (coords v) → splits (coords v) ∨ obstructs (coords v)

theorem reduce_geometry (hc : FieldCase) : Dichotomy := by
  intro l ha hp
  obtain ⟨v,h,hv,ht⟩ := normalize hp
  exact (hc v hv ht (constants_eq ha h ht)).imp (split_param h ht) (get_blocked ha h ht)

end PlaneG0
end

noncomputable section
namespace PlaneG0
open IntermediateField
abbrev base := algebraMap AC Geo

lemma generated {v : Chart} (hv : full v) :
    adjoin (coords v) (Set.range base) = ⊤ := by
  apply top_unique
  intro z _
  have h : z ∈ adjoin AC (Set.range v) := by rw [show adjoin AC (Set.range v) = ⊤ from hv]; trivial
  refine ((adjoin_subset_adjoin_iff AC).mpr ?_ : (adjoin AC (Set.range v) : Set Geo) ⊆
    adjoin (coords v) (Set.range base)) h
  refine ⟨subset_adjoin _ _,?_⟩
  rintro _ ⟨i,rfl⟩
  exact IntermediateField.algebraMap_mem _ (⟨v i,subset_adjoin _ _ ⟨i,rfl⟩⟩ : coords v)

lemma normal_constants (F : IntermediateField ℚ Geo) (h : adjoin F (Set.range base) = ⊤) :
    Normal F Geo := by
  have split (y : Geo) (hy : y ∈ Set.range base) :
      IsIntegral F y ∧ ((minpoly F y).map (algebraMap F Geo)).Splits := by
    obtain ⟨c,rfl⟩ := hy
    have hc := Algebra.IsIntegral.isIntegral (R := ℚ) c
    have hb : IsIntegral ℚ (base c) := (hc.isAlgebraic.ringHom_of_comp_eq
      (RingHom.id ℚ) base Function.injective_id (Subsingleton.elim _ _)).isIntegral
    have hm : ((minpoly ℚ (base c)).map (algebraMap ℚ Geo)).Splits := by
      rw [show algebraMap ℚ Geo = base.comp (algebraMap ℚ AC) from
        Subsingleton.elim _ _,← Polynomial.map_map]
      exact IsAlgClosed.splits_domain _
    rw [IsScalarTower.algebraMap_eq ℚ F Geo,← Polynomial.map_map] at hm
    exact ⟨hb.tower_top,hm.of_dvd (Polynomial.map_ne_zero
      (Polynomial.map_ne_zero (minpoly.ne_zero hb)))
      ((Polynomial.map_dvd_map' _).mpr (minpoly.dvd_map_of_isScalarTower ℚ F _))⟩
  have halg := IntermediateField.isAlgebraic_adjoin (K := F) (S := Set.range base)
    (fun x hx => (split x hx).1)
  rw [h] at halg
  apply normal_iff.mpr
  intro x
  have ha : IsAlgebraic F (⟨x,mem_top⟩ : (⊤ : IntermediateField F Geo)) :=
    Algebra.IsAlgebraic.isAlgebraic _
  refine ⟨(ha.algHom (⊤ : IntermediateField F Geo).val).isIntegral,?_⟩
  exact IntermediateField.splits_of_mem_adjoin F Geo split (by rw [h]; trivial)

lemma fixed_iff {v : Chart} (hv : full v) (x : Geo) :
    x ∈ coords v ↔ ∀ σ : Geo ≃ₐ[coords v] Geo, σ x = x := by
  have hn := normal_constants _ (generated hv)
  have hg : IsGalois (coords v) Geo := isGalois_iff.mpr ⟨inferInstance,hn⟩
  rw [← InfiniteGalois.mem_range_algebraMap_iff_fixed]
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩ => hy ▸ y.property⟩
end PlaneG0
end

noncomputable section
namespace PlaneG0
open IntermediateField

abbrev T : Geo := RatFunc.X

lemma constant_image (σ : Geo ≃+* Geo) (c : AC) : ∃ b, σ (base c) = base b := by
  by_contra hn
  apply RatFunc.transcendental_of_ne_C (σ (base c)) hn
  have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c
  exact h.ringHom_of_comp_eq (algebraMap ℚ AC) (σ.toRingHom.comp base)
    (algebraMap ℚ AC).injective (Subsingleton.elim _ _)

lemma aut_top (σ : Geo ≃+* Geo) : adjoin AC {σ T} = ⊤ := by
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨x,rfl⟩ := σ.surjective y
  have hx : x ∈ adjoin AC {T} := by rw [RatFunc.adjoin_X]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact mem_adjoin_simple_self _ _
  | algebraMap a =>
    obtain ⟨b,hb⟩ := constant_image σ a
    rw [show σ (algebraMap AC Geo a) = base b from hb]
    exact IntermediateField.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact inv_mem ha

lemma linear_fraction (s : Geo) (hs : adjoin AC {s} = ⊤) :
    ∃ a b c d : AC, base c * T + base d ≠ 0 ∧ a*d-b*c ≠ 0 ∧
      s = (base a * T + base b) / (base c * T + base d) := by
  have deg := s.finrank_eq_max_natDegree
  rw [finrank_eq_one_iff_eq_top.mpr hs] at deg
  obtain ⟨a,b,hn⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    ((le_max_left _ _).trans deg.ge)
  obtain ⟨c,d,hd⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    ((le_max_right _ _).trans deg.ge)
  have nz := RatFunc.map_denom_ne_zero (algebraMap (Polynomial AC) Geo)
    (IsFractionRing.injective (Polynomial AC) Geo) s
  have e := s.num_div_denom.symm
  rw [hd,map_add,map_mul,RatFunc.algebraMap_X,RatFunc.algebraMap_C,RatFunc.algebraMap_C] at nz
  change base c * T + base d ≠ 0 at nz
  rw [hn,hd,map_add,map_mul,map_add,map_mul] at e
  change s = (base a * T + base b) / (base c * T + base d) at e
  refine ⟨a,b,c,d,nz,?_,e⟩
  have tr : Transcendental AC s := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨z,he⟩
    have hb := adjoin_simple_eq_bot_iff.mpr (show s ∈ (⊥ : IntermediateField AC Geo)
      from ⟨z,he.symm⟩)
    have hm : T ∈ (⊥ : IntermediateField AC Geo) := by rw [← hb,hs]; trivial
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hm
    exact RatFunc.transcendental_X (hr ▸ isAlgebraic_algebraMap r)
  intro h
  have heq := congrArg base h
  rw [map_sub,map_mul,map_mul,map_zero] at heq
  have val := (eq_div_iff nz).mp e
  by_cases hc : base c = 0
  · have hd' : base d ≠ 0 := by simpa only [hc,zero_mul,zero_add] using nz
    have ha : base a = 0 :=
      (mul_eq_zero.mp (by simpa only [hc,mul_zero,sub_zero] using heq)).resolve_right hd'
    have eq : s = base (b/d) := by
      rw [map_div₀,eq_div_iff hd']
      simpa only [ha,hc,zero_mul,zero_add] using val
    exact tr (eq.symm ▸ isAlgebraic_algebraMap (b/d))
  · have eq : s = base (a/c) := by
      rw [map_div₀,eq_div_iff hc]
      apply mul_right_cancel₀ nz
      linear_combination base c * val - heq
    exact tr (eq.symm ▸ isAlgebraic_algebraMap (a/c))
end PlaneG0
end

noncomputable section
namespace PlaneG0
open Submodule
abbrev GroupFor (v : Chart) := Geo ≃ₐ[coords v] Geo

lemma algebraic_const (c : AC) : IsAlgebraic ℚ (base c) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq
    (RingHom.id ℚ) base Function.injective_id (Subsingleton.elim _ _)

lemma scalar_span (F : IntermediateField ℚ Geo) (hg : IntermediateField.adjoin F (Set.range base) = ⊤)
    (x : Geo) : x ∈ span AC (F : Set Geo) := by
  let S := Set.range base
  have eq : Algebra.adjoin F S = ⊤ := by
    apply (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (F := F) (S := S) ?_).mp
    · exact hg
    · rintro _ ⟨c,rfl⟩
      exact (algebraic_const c).tower_top F
  have hx : x ∈ (Algebra.adjoin F S).toSubmodule := by rw [eq]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  have sub : (Submonoid.closure S : Set Geo) ⊆ S :=
    show Submonoid.closure S ≤ base.range.toSubmonoid from Submonoid.closure_le.mpr
      (fun _ h => h)
  let W := span AC (F : Set Geo)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,rfl⟩ := sub hy
    simpa only [Algebra.smul_def,mul_one] using
      W.smul_mem c (subset_span (show (1 : Geo) ∈ (F : Set Geo) from F.one_mem))
  | zero => exact W.zero_mem
  | add a b _ _ ha hb => exact W.add_mem ha hb
  | smul a b hmem hb =>
    clear hmem
    change (a : Geo)*b ∈ W
    induction hb using Submodule.span_induction with
    | mem y hy => exact subset_span (F.mul_mem a.property hy)
    | zero => rw [mul_zero]; exact W.zero_mem
    | add y z _ _ ih ik => rw [mul_add]; exact W.add_mem ih ik
    | smul c y _ ih => rw [mul_smul_comm]; exact W.smul_mem _ ih

lemma finite_conjugates {v : Chart} (hv : full v) (x : Geo) :
    (Set.range (fun σ : GroupFor v => σ x)).Finite := by
  have hn := normal_constants _ (generated hv)
  apply (Polynomial.rootSet_finite (minpoly (coords v) x) Geo).subset
  rintro _ ⟨σ,rfl⟩
  exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (hn.isIntegral x),by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩

def Stable (v : Chart) (W : Submodule AC Geo) :=
  ∀ σ : GroupFor v, ∀ x ∈ W, σ x ∈ W

lemma average {v : Chart} (hv : full v) (W U : Submodule AC Geo)
    (hw : Stable v W) (hu : ∀ z ∈ W, z ∈ coords v → z ∈ U)
    (x : Geo) (hx : x ∈ W) (hd : ∀ σ : GroupFor v, σ x - x ∈ U) : x ∈ U := by
  classical
  let s := (finite_conjugates hv x).toFinset
  have mem (y : Geo) : y ∈ s ↔ ∃ σ : GroupFor v, σ x = y :=
    (finite_conjugates hv x).mem_toFinset
  have hsum : ∑ y ∈ s, y ∈ W := by
    refine W.sum_mem fun y hy => ?_
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hw σ x hx
  have fix : ∑ y ∈ s, y ∈ coords v := by
    apply (fixed_iff hv _).mpr
    intro σ
    rw [map_sum]
    refine Finset.sum_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      (fun _ _ => rfl)
    · intro y hy
      obtain ⟨τ,rfl⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨τ.trans σ,rfl⟩
    · intro y hy
      obtain ⟨τ,rfl⟩ := (mem y).mp hy
      exact ⟨σ.symm (τ x),(mem _).mpr ⟨τ.trans σ.symm,rfl⟩,σ.apply_symm_apply _⟩
  have hdiff : ∑ y ∈ s, (y - x) ∈ U := by
    refine U.sum_mem fun y hy => ?_
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hd σ
  rw [Finset.sum_sub_distrib,Finset.sum_const] at hdiff
  have hm : s.card • x ∈ U := by simpa using U.sub_mem (hu _ hsum fix) hdiff
  have hs : s.Nonempty := ⟨x,(mem x).mpr ⟨AlgEquiv.refl,rfl⟩⟩
  have hn : (s.card : AC) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [← Nat.cast_smul_eq_nsmul AC] at hm
  simpa [smul_smul,hn] using U.smul_mem (s.card : AC)⁻¹ hm

lemma stable_span {v : Chart} (hv : full v) {W U : Submodule AC Geo}
    (hw : Stable v W) (hu : ∀ z ∈ W, z ∈ coords v → z ∈ U) : W ≤ U := by
  classical
  have aux (s : Finset Geo) : (s : Set Geo) ⊆ coords v →
      ∀ x ∈ span AC (s : Set Geo), x ∈ W → x ∈ U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.coe_insert,Set.insert_subset_iff]
      rintro ⟨ha,hs⟩ x hx hW
      obtain ⟨c,z,hz,rfl⟩ := mem_span_insert.mp hx
      by_cases hc : c = 0
      · subst c
        simp only [zero_smul,zero_add] at hW ⊢
        exact ih hs z hz hW
      let y := c⁻¹ • z
      have hy : y ∈ span AC (s : Set Geo) := Submodule.smul_mem _ _ hz
      have hwy : a+y ∈ W := by
        simpa only [smul_add,inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hW
      have hmem : a+y ∈ U := by
        apply average hv W U hw hu _ hwy
        intro σ
        refine ih hs _ ?_ (W.sub_mem (hw σ _ hwy) hwy)
        rw [map_add,(fixed_iff hv _).mp ha σ,add_sub_add_left_eq_sub]
        apply Submodule.sub_mem _ _ hy
        have preserve (b : Geo) (hb : b ∈ span AC (s : Set Geo)) :
            σ b ∈ span AC (s : Set Geo) := by
          induction hb using Submodule.span_induction with
          | mem t ht => rw [(fixed_iff hv _).mp (hs ht) σ]; exact subset_span ht
          | zero => rw [map_zero]; exact zero_mem _
          | add t u _ _ ht' hu' => rw [map_add]; exact add_mem ht' hu'
          | smul r t _ ht' =>
            obtain ⟨d,hd⟩ := constant_image σ.toRingEquiv r
            rw [Algebra.smul_def,map_mul,show σ (algebraMap AC Geo r) = base d from hd]
            simpa only [Algebra.smul_def] using (span AC (s : Set Geo)).smul_mem d ht'
        exact preserve y hy
      simpa only [y,smul_add,smul_inv_smul₀ hc] using U.smul_mem c hmem
  intro x hx
  obtain ⟨s,hs,hm⟩ := mem_span_finite_of_mem_span (scalar_span _ (generated hv) x)
  exact aux s hs x hm hx

end PlaneG0
end

noncomputable section
namespace PlaneG0
open Submodule
open IntermediateField

lemma conj_span {v : Chart} (hv : full v) {s : Set Geo} (hs : s ⊆ coords v)
    (σ : GroupFor v) {y : Geo} (hy : y ∈ span AC s) : σ y ∈ span AC s := by
  induction hy using Submodule.span_induction with
  | mem t ht => rw [(fixed_iff hv _).mp (hs ht) σ]; exact subset_span ht
  | zero => rw [map_zero]; exact zero_mem _
  | add t u _ _ ht hu => rw [map_add]; exact add_mem ht hu
  | smul r t _ ht =>
    obtain ⟨d,hd⟩ := constant_image σ.toRingEquiv r
    rw [Algebra.smul_def,map_mul,show σ (algebraMap AC Geo r) = base d from hd]
    simpa only [Algebra.smul_def] using (span AC s).smul_mem d ht

lemma recover {v : Chart} (hv : full v) (hc : constants (coords v))
    (J : IntermediateField ℚ Geo) (hj : J ≤ coords v) (hg : adjoin J (Set.range base) = ⊤) :
    coords v = J := by
  classical
  have step (s : Finset Geo) : (s : Set Geo) ⊆ J →
      ∀ x ∈ span AC (s : Set Geo), x ∈ coords v → x ∈ J := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s _ ih =>
      simp only [Finset.coe_insert,Set.insert_subset_iff]
      rintro ⟨hy,hs⟩ x hx hF
      let W := span AC (s : Set Geo)
      obtain ⟨c,z,hz,he⟩ := mem_span_insert.mp hx
      rw [Algebra.smul_def] at he
      by_cases hm : y ∈ W
      · refine ih hs x ?_ hF
        rw [he,← Algebra.smul_def]
        exact W.add_mem (W.smul_mem c hm) hz
      have hfix : base c ∈ coords v := by
        apply (fixed_iff hv _).mpr
        intro σ
        have hconj := congrArg σ he
        rw [(fixed_iff hv _).mp hF σ,map_add,map_mul,(fixed_iff hv _).mp (hj hy) σ] at hconj
        obtain ⟨d,hd⟩ := constant_image σ.toRingEquiv c
        change σ (base c) = base d at hd
        change x = σ (base c)*y + σ z at hconj
        rw [hd] at hconj ⊢
        by_contra hn
        have hd' : d-c ≠ 0 := sub_ne_zero.mpr (fun e => hn (congrArg base e))
        have key : (d-c) • y ∈ W := by
          have hsub := W.sub_mem hz (conj_span hv (fun _ ht => hj (hs ht)) σ hz)
          rw [Algebra.smul_def,map_sub]
          change (base d - base c)*y ∈ W
          convert hsub using 1
          change x = base c*y + z at he
          linear_combination he - hconj
        exact hm (by simpa only [inv_smul_smul₀ hd'] using W.smul_mem (d-c)⁻¹ key)
      obtain ⟨q,hq⟩ := hc c hfix
      have hrat : algebraMap AC Geo c ∈ J := by
        rw [← hq]
        have heq : (algebraMap AC Geo).comp (algebraMap ℚ AC) = algebraMap ℚ Geo :=
          Subsingleton.elim _ _
        rw [← RingHom.comp_apply,heq]
        exact IntermediateField.algebraMap_mem _ _
      have hp := J.mul_mem hrat hy
      have hzF : z ∈ coords v := by
        rw [he] at hF
        exact (add_mem_cancel_left (hj hp)).mp hF
      exact he.symm ▸ J.add_mem hp (ih hs z hz hzF)
  refine le_antisymm (fun x hx => ?_) hj
  obtain ⟨s,hs,hx'⟩ := mem_span_finite_of_mem_span (scalar_span _ hg x)
  exact step s hs x hx' hx

lemma generator {v : Chart} (hv : full v) (hc : constants (coords v))
    (z : Geo) (hz : z ∈ coords v) (hg : adjoin AC {z} = ⊤) : splits (coords v) := by
  let J := adjoin ℚ ({z} : Set Geo)
  have hj : J ≤ coords v := adjoin_simple_le_iff.mpr hz
  have hgen : adjoin J (Set.range base) = ⊤ := by
    apply top_unique
    intro a _
    have ha : a ∈ adjoin AC {z} := by rw [hg]; trivial
    refine ((adjoin_subset_adjoin_iff AC).mpr ?_ : (adjoin AC {z} : Set Geo) ⊆
      adjoin J (Set.range base)) ha
    refine ⟨subset_adjoin _ _,Set.singleton_subset_iff.mpr ?_⟩
    exact IntermediateField.algebraMap_mem _ (⟨z,mem_adjoin_simple_self _ _⟩ : J)
  refine ⟨z,?_,recover hv hc J hj hgen⟩
  intro h
  have h' := change_field (RingHom.id Geo) h
  have tr : Transcendental AC z := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c,hz'⟩
    have hb := adjoin_simple_eq_bot_iff.mpr (show z ∈ (⊥ : IntermediateField AC Geo)
      from ⟨c,hz'.symm⟩)
    have hm : T ∈ (⊥ : IntermediateField AC Geo) := by rw [← hb,hg]; trivial
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hm
    exact RatFunc.transcendental_X (hr ▸ isAlgebraic_algebraMap r)
  exact tr h'
end PlaneG0
end

noncomputable section
namespace PlaneG0
open TrivSqZeroExt
abbrev Jet := TrivSqZeroExt Geo Geo
abbrev emb := algebraMap (Polynomial AC) Geo

def jetPoint : Jet := ⟨T,1⟩

def seed : Polynomial AC →+* Jet :=
  (Polynomial.aeval (R := AC) jetPoint).toRingHom

lemma seed_fst (p : Polynomial AC) : (seed p).fst = emb p := by
  let f : Jet →ₐ[AC] Geo := fstHom AC Geo Geo
  change f (Polynomial.aeval jetPoint p) = emb p
  rw [← Polynomial.aeval_algHom_apply]
  exact RatFunc.aeval_X_left_eq_algebraMap p

open scoped nonZeroDivisors
lemma seed_unit (p : (Polynomial AC)⁰) : IsUnit (seed p) := by
  rw [isUnit_iff_isUnit_fst,seed_fst,isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero p.property)

def jet : Geo →+* Jet := IsLocalization.lift seed_unit

lemma jet_poly (p : Polynomial AC) : jet (emb p) = seed p :=
  IsLocalization.lift_eq seed_unit p

lemma jet_fst (x : Geo) : (jet x).fst = x := by
  let f := (fstHom Geo Geo Geo).toRingHom.comp jet
  have h : f = RingHom.id Geo := by
    apply IsLocalization.ringHom_ext (Polynomial AC)⁰
    apply RingHom.ext
    intro p
    change (jet (emb p)).fst = emb p
    rw [jet_poly,seed_fst]
  exact DFunLike.congr_fun h x

def diff (x : Geo) := (jet x).snd

lemma diff_add (x y : Geo) : diff (x+y) = diff x + diff y := by
  rw [diff,map_add,snd_add]; rfl

lemma diff_mul (x y : Geo) : diff (x*y) = x*diff y + diff x*y := by
  rw [diff,map_mul,snd_mul,jet_fst,jet_fst]
  rfl

lemma diff_base (c : AC) : diff (base c) = 0 := by
  change (jet (emb (Polynomial.C c))).snd = 0
  rw [jet_poly]
  change (Polynomial.aeval (R := AC) jetPoint (Polynomial.C c)).snd = 0
  rw [Polynomial.aeval_C]
  rfl

lemma diff_T : diff T = 1 := by
  change (jet (emb Polynomial.X)).snd = 1
  rw [jet_poly]
  change (Polynomial.aeval (R := AC) jetPoint Polynomial.X).snd = 1
  rw [Polynomial.aeval_X]
  rfl

lemma diff_inv (x : Geo) : diff x⁻¹ = -(diff x) / x^2 := by
  by_cases hx : x = 0
  · simp [hx,diff]
  have h := diff_mul x x⁻¹
  rw [mul_inv_cancel₀ hx,show diff 1 = 0 by simp [diff]] at h
  rw [eq_div_iff (pow_ne_zero _ hx)]
  linear_combination -x * h + diff x * (mul_inv_cancel₀ hx).symm

lemma diff_some {v : Chart} (h : full v) : ∃ i, diff (v i) ≠ 0 := by
  by_contra! h0
  have vanish (x : Geo) (hx : x ∈ IntermediateField.adjoin AC (Set.range v)) : diff x = 0 := by
    induction hx using IntermediateField.adjoin_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact h0 i
    | algebraMap c => exact diff_base c
    | add a b _ _ ha hb => rw [diff_add,ha,hb,zero_add]
    | mul a b _ _ ha hb => rw [diff_mul,ha,hb,mul_zero,zero_mul,zero_add]
    | inv a _ ha => rw [diff_inv,ha,neg_zero,zero_div]
  exact one_ne_zero (diff_T.symm.trans (vanish T (by unfold full at h; rw [h]; trivial)))

lemma chain (σ : Geo ≃+* Geo) (x : Geo) : diff (σ x) = σ (diff x) * diff (σ T) := by
  have hx : x ∈ IntermediateField.adjoin AC {T} := by rw [RatFunc.adjoin_X]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => obtain rfl := Set.mem_singleton_iff.mp ha; rw [diff_T,map_one,one_mul]
  | algebraMap a =>
    obtain ⟨b,hb⟩ := constant_image σ a
    change diff (σ (base a)) = σ (diff (base a)) * _
    rw [hb,diff_base,diff_base,map_zero,zero_mul]
  | add a b _ _ ha hb => rw [map_add,diff_add,diff_add,ha,hb,map_add,add_mul]
  | mul a b _ _ ha hb =>
    rw [map_mul,diff_mul,diff_mul,ha,hb,map_add,map_mul,map_mul]
    ring
  | inv a _ ha =>
    rw [map_inv₀,diff_inv,ha,diff_inv,map_div₀,map_neg,map_pow]
    ring

lemma diff_fraction (a b c d : AC) (_hn : base c * T + base d ≠ 0) :
    diff ((base a * T + base b) / (base c * T + base d)) =
      (base a * base d - base b * base c) / (base c * T + base d)^2 := by
  rw [div_eq_mul_inv,diff_mul,diff_inv]
  simp only [diff_add,diff_mul,diff_base,diff_T]
  field_simp [_hn]
  ring
end PlaneG0
end

noncomputable section
namespace PlaneG0

abbrev Quad := AC × AC × AC

def value (p : Quad) := base p.1*T^2 + base p.2.1*T + base p.2.2
def polar (p q : Quad) := p.2.1*q.2.1 - 2*(p.1*q.2.2+p.2.2*q.1)
def disc (p : Quad) := polar p p
def wr (p q : Quad) : Quad :=
  (p.2.1*q.1-p.1*q.2.1,2*(p.2.2*q.1-p.1*q.2.2),p.2.2*q.2.1-p.2.1*q.2.2)

lemma value_add (p q : Quad) : value (p+q) = value p + value q := by
  simp only [value,Prod.fst_add,Prod.snd_add,map_add]
  ring

lemma value_scale (a : AC) (p : Quad) : value (a • p) = base a * value p := by
  simp only [value,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul]
  ring

lemma value_zero : value 0 = 0 := by simp [value]

lemma polar_symm (p q : Quad) : polar p q = polar q p := by unfold polar; ring

lemma polar_add (p q r : Quad) : polar (p+q) r = polar p r + polar q r := by
  simp only [polar,Prod.fst_add,Prod.snd_add]
  ring

lemma polar_scale (a : AC) (p q : Quad) : polar (a • p) q = a * polar p q := by
  simp only [polar,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma disc_add (p q : Quad) : disc (p+q) = disc p + 2*polar p q + disc q := by
  simp only [disc,polar,Prod.fst_add,Prod.snd_add]
  ring

lemma disc_scale (a : AC) (p : Quad) : disc (a • p) = a^2 * disc p := by
  simp only [disc,polar,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma wr_left (p q : Quad) : polar (wr p q) p = 0 := by
  unfold polar wr
  dsimp
  ring

lemma wr_right (p q : Quad) : polar (wr p q) q = 0 := by
  unfold polar wr
  dsimp
  ring

lemma disc_wr (p q : Quad) : disc (wr p q) = polar p q ^ 2 - disc p * disc q := by
  simp only [disc,polar,wr]
  ring

lemma value_wr (p q : Quad) :
    value (wr p q)^2 = base (disc p)*value q^2 - 2*base (polar p q)*value p*value q +
      base (disc q)*value p^2 := by
  simp only [disc,polar,value,wr,map_add,map_sub,map_mul,map_ofNat]
  ring

lemma diff_value (p : Quad) : diff (value p) = 2*base p.1*T + base p.2.1 := by
  simp only [value,pow_two,diff_add,diff_mul,diff_T,diff_base]
  ring

lemma value_inj : Function.Injective value := by
  intro p q he
  have he' := congrArg diff he
  rw [diff_value,diff_value] at he'
  have he'' := congrArg diff he'
  have htwo : diff 2 = 0 := by rw [show (2 : Geo) = base 2 from (map_ofNat base 2).symm,diff_base]
  simp only [diff_add,diff_mul,diff_base,diff_T,htwo,zero_mul,mul_zero,mul_one,add_zero] at he''
  have h1 : p.1 = q.1 := base.injective (mul_left_cancel₀ (by norm_num : (2 : Geo) ≠ 0) he'')
  rw [h1] at he'
  have h2 := base.injective (add_left_cancel he')
  rw [value,value,h1,h2] at he
  exact Prod.ext h1 (Prod.ext h2 (base.injective (add_left_cancel he)))

def space (h : Geo) : Submodule AC Geo := by
  refine { carrier := {x | ∃ p : Quad, x = h * value p}, add_mem' := ?_,
           zero_mem' := ⟨0,by rw [value_zero,mul_zero]⟩, smul_mem' := ?_ }
  ·
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,by rw [value_add,mul_add]⟩
  ·
    rintro c _ ⟨p,rfl⟩
    exact ⟨c • p,by rw [value_scale,Algebra.smul_def]; unfold base; ring⟩

def Defined (v : Chart) (h : Geo) (p : Quad) := h * value p ∈ coords v

lemma Defined.add {v : Chart} {h : Geo} {p q : Quad} (hp : Defined v h p) (hq : Defined v h q) :
    Defined v h (p+q) := by
  unfold Defined
  rw [value_add,mul_add]
  exact add_mem hp hq

lemma Defined.scale {v : Chart} {h : Geo} {p : Quad} (hp : Defined v h p) {a : AC}
    (ha : base a ∈ coords v) : Defined v h (a • p) := by
  unfold Defined
  rw [value_scale,mul_left_comm]
  exact mul_mem ha hp

lemma diff_ratio (σ : Geo ≃+* Geo) (x z : Geo) (hx : σ x = x) (hz : σ z = z)
    (h : diff x ≠ 0) : σ (diff z / diff x) = diff z / diff x := by
  have ex := chain σ x
  have ez := chain σ z
  rw [hx] at ex
  rw [hz] at ez
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff σ σ.injective).mpr h) h]
  calc
    _ = σ (diff z) * (σ (diff x) * diff (σ T)) := by rw [← ex]
    _ = _ := by rw [← mul_assoc,mul_right_comm,← ez]

lemma defined_wr {v : Chart} (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p q : Quad} (hp : Defined v (diff (v i)) p) (hq : Defined v (diff (v i)) q) :
    Defined v (diff (v i)) (wr p q) := by
  let h := diff (v i)
  have closed (z : Geo) (hz : z ∈ coords v) : diff z / h ∈ coords v := by
    apply (fixed_iff hv _).mpr
    intro σ
    exact diff_ratio σ.toRingEquiv _ _
      ((fixed_iff hv _).mp (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩) σ)
      ((fixed_iff hv _).mp hz σ) hi
  have he : h * value (wr p q) =
      h*value p*(diff (h*value q)/h) - h*value q*(diff (h*value p)/h) := by
    rw [diff_mul,diff_mul,diff_value,diff_value]
    have hn : h ≠ 0 := hi
    field_simp
    simp only [value,wr,map_sub,map_mul,map_ofNat]
    ring
  change h * value (wr p q) ∈ coords v
  rw [he]
  exact sub_mem (mul_mem hp (closed _ hq)) (mul_mem hq (closed _ hp))
end PlaneG0
end

noncomputable section
namespace PlaneG0

def pull (a b c d : AC) (p : Quad) : Quad :=
  (p.1*a^2+p.2.1*a*c+p.2.2*c^2,
   2*p.1*a*b+p.2.1*(a*d+b*c)+2*p.2.2*c*d,
   p.1*b^2+p.2.1*b*d+p.2.2*d^2)

lemma disc_pull (a b c d : AC) (p : Quad) :
    disc (pull a b c d p) = (a*d-b*c)^2*disc p := by
  simp only [pull,disc,polar]
  ring

lemma pull_value (a b c d : AC) (p : Quad) (hn : base c * T + base d ≠ 0) :
    value (pull a b c d p) = (base c*T+base d)^2 *
      (base p.1*((base a*T+base b)/(base c*T+base d))^2 +
        base p.2.1*((base a*T+base b)/(base c*T+base d)) + base p.2.2) := by
  simp only [value,pull,map_add,map_mul,map_pow,map_ofNat]
  field_simp [hn]
  ring

lemma conjugate_quad (σ : Geo ≃+* Geo) (x : Geo) (hx : σ x = x) (p : Quad) :
    ∃ q : Quad, σ (diff x * value p) = diff x * value q ∧
      σ (base (disc p)) = base (disc q) := by
  obtain ⟨a,b,c,d,hn,hd,he⟩ := linear_fraction (σ T) (aut_top σ)
  obtain ⟨r,hr⟩ := constant_image σ p.1
  obtain ⟨s,hs⟩ := constant_image σ p.2.1
  obtain ⟨t,ht⟩ := constant_image σ p.2.2
  let u : Quad := (r,s,t)
  let k := a*d-b*c
  have hd' : k ≠ 0 := hd
  have e := chain σ x
  rw [hx,he,diff_fraction _ _ _ _ hn] at e
  refine ⟨k⁻¹ • pull a b c d u,?_,?_⟩
  · have ev : σ (value p) =
        base r*((base a*T+base b)/(base c*T+base d))^2 +
        base s*((base a*T+base b)/(base c*T+base d)) + base t := by
      rw [value,map_add,map_add,map_mul,map_mul,map_pow,hr,hs,ht,he]
    rw [map_mul,ev,value_scale,pull_value _ _ _ _ _ hn,map_inv₀]
    have hn' : base k ≠ 0 := fun h => hd' (base.injective (h.trans (map_zero _).symm))
    have hk : base k = base a*base d-base b*base c := by unfold k; rw [map_sub,map_mul,map_mul]
    rw [← hk] at e
    dsimp only [u]
    conv_rhs => rw [e]
    have cancel (z : Geo) : σ (diff x) * z =
        σ (diff x) * (base k / (base c*T+base d)^2) *
          ((base k)⁻¹ * ((base c*T+base d)^2*z)) := by
      rw [div_eq_mul_inv]
      calc
        _ = σ (diff x) * z * (base k * (base k)⁻¹) *
              ((base c*T+base d)^2 * ((base c*T+base d)^2)⁻¹) := by
                rw [mul_inv_cancel₀ hn',mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one,mul_one]
        _ = _ := by ring
    exact cancel _
  · rw [disc_scale,disc_pull,show a*d-b*c = k from rfl,← mul_assoc,← mul_pow,
      inv_mul_cancel₀ hd',one_pow,one_mul]
    simp only [disc,polar,u,map_add,map_sub,map_mul,map_ofNat,hr,hs,ht]

lemma stable_space {v : Chart} (hv : full v) (i : Fin 2) :
    Stable v (space (diff (v i))) := by
  rintro σ _ ⟨p,rfl⟩
  have hi := (fixed_iff hv _).mp
    (show v i ∈ coords v from IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩) σ
  obtain ⟨q,hq,_⟩ := conjugate_quad σ.toRingEquiv _ hi p
  exact ⟨q,hq⟩

lemma defined_disc {v : Chart} (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p : Quad} (hp : Defined v (diff (v i)) p) : base (disc p) ∈ coords v := by
  apply (fixed_iff hv _).mpr
  intro σ
  have hv' := (fixed_iff hv _).mp
    (show v i ∈ coords v from IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩) σ
  obtain ⟨q,hq,hq'⟩ := conjugate_quad σ.toRingEquiv _ hv' p
  have he : p = q := value_inj (mul_left_cancel₀ hi (((fixed_iff hv _).mp hp σ).symm.trans hq))
  exact hq'.trans (congrArg (fun z => base (disc z)) he.symm)
end PlaneG0
end

noncomputable section
namespace PlaneG0
open Submodule

lemma other {v : Chart} (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0) (p : Quad) :
    ∃ q, Defined v (diff (v i)) q ∧ ∀ c : AC, q ≠ c • p := by
  let h := diff (v i)
  by_contra! he
  have le : space h ≤ span AC ({h*value p} : Set Geo) := by
    apply stable_span hv (stable_space hv i)
    rintro _ ⟨q,rfl⟩ hq
    obtain ⟨c,rfl⟩ := he q hq
    exact mem_span_singleton.mpr ⟨c,by rw [Algebra.smul_def,value_scale]; unfold base; ring⟩
  have allq (q : Quad) : ∃ c : AC, q = c • p := by
    obtain ⟨c,hc⟩ := mem_span_singleton.mp (le (show h*value q ∈ space h from ⟨q,rfl⟩))
    refine ⟨c,value_inj (mul_left_cancel₀ hi ?_)⟩
    rw [value_scale,mul_left_comm]
    rw [Algebra.smul_def] at hc
    exact hc.symm
  obtain ⟨a,ha⟩ := allq (1,0,0)
  obtain ⟨b,hb⟩ := allq (0,1,0)
  have heq : b • ((1,0,0) : Quad) = a • ((0,1,0) : Quad) := by
    rw [ha,hb,smul_comm]
  have hb0 : b = 0 := by simpa using congrArg Prod.fst heq
  simp [hb0] at hb

lemma value_ne {p : Quad} (hp : p ≠ 0) : value p ≠ 0 :=
  fun h => hp (value_inj (h.trans value_zero.symm))

lemma ratio_mem {v : Chart} {h : Geo} (hn : h ≠ 0) {p q : Quad}
    (hp : Defined v h p) (hq : Defined v h q) : value q / value p ∈ coords v := by
  have hm := (coords v).div_mem hq hp
  rwa [mul_div_mul_left _ _ hn] at hm

lemma null_generator {p q : Quad} (hp : p ≠ 0) (hn : disc p = 0)
    (ho : polar p q = 0) (hq : ∀ c : AC, q ≠ c • p) :
    IntermediateField.adjoin AC {value q / value p} = ⊤ := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  let p : Quad := (a,b,c)
  let q : Quad := (d,e,f)
  let z := value q / value p
  let J := IntermediateField.adjoin AC ({z} : Set Geo)
  have hz : z ∈ J := IntermediateField.mem_adjoin_simple_self _ _
  have hC (x : AC) : base x ∈ J := IntermediateField.algebraMap_mem _ x
  have hv : z * value p = value q := div_mul_cancel₀ _ (value_ne hp)
  have D : b^2-4*a*c = 0 := by
    simp only [disc,polar] at hn
    linear_combination hn
  have B : b*e-2*(a*f+c*d) = 0 := ho
  suffices hT : T ∈ J by
    apply top_unique
    rw [← RatFunc.adjoin_X (K := AC)]
    exact IntermediateField.adjoin_simple_le_iff.mpr hT
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using D
    subst b
    have hc : c ≠ 0 := by intro hc; subst c; exact hp rfl
    have hd : d = 0 := by
      simp only [zero_mul,zero_add,zero_sub,neg_eq_zero] at B
      exact (mul_eq_zero.mp ((mul_eq_zero.mp B).resolve_left two_ne_zero)).resolve_left hc
    subst d
    have he : e ≠ 0 := by
      intro he
      apply hq (f/c)
      subst e
      simp [div_mul_cancel₀ _ hc]
    have be : base e ≠ 0 := (map_ne_zero_iff base base.injective).mpr he
    have heq : T = (z*base c-base f)/base e := by
      rw [eq_div_iff be]
      simp only [value,p,q,map_zero,zero_mul,zero_add] at hv
      linear_combination -hv
    rw [heq]
    exact J.div_mem (J.sub_mem (J.mul_mem hz (hC _)) (hC _)) (hC _)
  · have hdet : a*e-b*d ≠ 0 := by
      intro hd
      have e1 : e = d/a*b := by field_simp; linear_combination hd
      have e2 : f = d/a*c := by
        field_simp
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : AC) ≠ 0) ha)
        linear_combination b*hd + d*D - a*B
      apply hq (d/a)
      exact Prod.ext (div_mul_cancel₀ _ ha).symm (Prod.ext e1 e2)
    have hnz : 2 * base (a*e-b*d) ≠ 0 :=
      mul_ne_zero two_ne_zero ((map_ne_zero_iff base base.injective).mpr hdet)
    have relation : (base a*z-base d)*(2*base a*T+base b) = 2*base (a*e-b*d) := by
      apply mul_right_cancel₀ (value_ne hp)
      have hD := congrArg base D
      have hB := congrArg base B
      simp only [value,p,q,map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] at hv hD hB ⊢
      linear_combination base a*(2*base a*T+base b)*hv +
        (base d*T+base e/2)*hD - (base a*T+base b/2)*hB
    have hu : base a*z-base d ≠ 0 := by
      intro h
      exact hnz (by rw [← relation,h,zero_mul])
    have hlin : 2*base a*T+base b ∈ J := by
      rw [show 2*base a*T+base b = 2*base (a*e-b*d)/(base a*z-base d) from
        (eq_div_iff hu).mpr ((mul_comm _ _).trans relation)]
      exact J.div_mem (J.mul_mem (by norm_num) (hC _)) (J.sub_mem (J.mul_mem (hC _) hz) (hC _))
    have hu' : 2*base a ≠ 0 :=
      mul_ne_zero two_ne_zero ((map_ne_zero_iff base base.injective).mpr ha)
    have H := J.div_mem (J.sub_mem hlin (hC b)) (J.mul_mem (show (2 : Geo) ∈ J by norm_num) (hC a))
    rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ hu'] at H
end PlaneG0
end

noncomputable section
namespace PlaneG0

variable {v : Chart}

lemma nonsplit_disc (hv : full v) (hc : constants (coords v)) (hs : ¬ splits (coords v))
    (i : Fin 2) (hi : diff (v i) ≠ 0) {p : Quad} (hp : Defined v (diff (v i)) p)
    (hp0 : p ≠ 0) : disc p ≠ 0 := by
  intro hn
  obtain ⟨q,hq,hq'⟩ := other hv i hi p
  by_cases he : polar p q = 0
  · exact hs (generator hv hc _ (ratio_mem hi hp hq) (null_generator hp0 hn he hq'))
  · have hu := defined_wr hv i hi hp hq
    apply hs
    refine generator hv hc _ (ratio_mem hi hp hu) (null_generator hp0 hn ?_ ?_)
    · rw [polar_symm,wr_left]
    · intro a h
      have k := disc_wr p q
      rw [h,disc_scale,hn,mul_zero,zero_mul,sub_zero] at k
      exact pow_ne_zero 2 he k.symm

lemma defined_polar (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p q : Quad} (hp : Defined v (diff (v i)) p) (hq : Defined v (diff (v i)) q) :
    base (polar p q) ∈ coords v := by
  have h := defined_disc hv i hi (hp.add hq)
  rw [disc_add,map_add,map_add,map_mul,map_ofNat] at h
  have h' := (coords v).sub_mem ((coords v).sub_mem h (defined_disc hv i hi hq))
    (defined_disc hv i hi hp)
  rw [add_sub_cancel_right,add_sub_cancel_left] at h'
  have hh := (coords v).div_mem h' (show (2 : Geo) ∈ coords v by norm_num)
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at hh

lemma frame (hv : full v) (hc : constants (coords v)) (hs : ¬ splits (coords v))
    (i : Fin 2) (hi : diff (v i) ≠ 0) :
    ∃ p q : Quad, Defined v (diff (v i)) p ∧ Defined v (diff (v i)) q ∧
      disc p ≠ 0 ∧ disc q ≠ 0 ∧ polar p q = 0 := by
  obtain ⟨p,hp,hp'⟩ := other hv i hi 0
  have hn := nonsplit_disc hv hc hs i hi hp (by simpa using hp' 0)
  obtain ⟨q,hq,hq'⟩ := other hv i hi p
  let a := -(polar p q / disc p)
  have ha : base a ∈ coords v := by
    unfold a
    rw [map_neg,map_div₀]
    exact neg_mem ((coords v).div_mem (defined_polar hv i hi hp hq) (defined_disc hv i hi hp))
  have hr := hq.add (hp.scale ha)
  refine ⟨p,q+a • p,hp,hr,hn,nonsplit_disc hv hc hs i hi hr ?_,?_⟩
  · intro h
    exact hq' (-a) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
  · rw [polar_symm,polar_add,polar_scale,polar_symm q p]
    change polar p q + -(polar p q / disc p)*disc p = 0
    rw [neg_mul,div_mul_cancel₀ _ hn,add_neg_cancel]

lemma disc_zero {p : Quad} (h : p = 0) : disc p = 0 := by simp [h,disc,polar]

lemma orthogonal {p q : Quad} (ho : polar p q = 0) (a b : AC) :
    disc (a • p + b • q) = a^2 * disc p + b^2 * disc q := by
  rw [disc_add,disc_scale,disc_scale,polar_scale,polar_symm p,polar_scale,
    polar_symm q p,ho,mul_zero,mul_zero,mul_zero,add_zero]

lemma perp {p q : Quad} (a b : AC) :
    polar (a • p + b • q) (wr p q) = 0 := by
  rw [polar_add,polar_scale,polar_scale,polar_symm p,polar_symm q,wr_left,wr_right]
  ring

lemma independent {p q : Quad} (hp : disc p ≠ 0) (hq : disc q ≠ 0)
    (ho : polar p q = 0) (a b c : AC)
    (he : a • p + b • q + c • wr p q = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have eq (r : Quad) : a*polar p r + b*polar q r + c*polar (wr p q) r = 0 := by
    rw [← polar_scale,← polar_scale,← polar_scale,← polar_add,← polar_add,he]
    simp [polar]
  have ep := eq p
  have eq' := eq q
  have eu := eq (wr p q)
  rw [polar_symm q p,ho,wr_left,mul_zero,mul_zero,add_zero,add_zero] at ep
  rw [ho,wr_right,mul_zero,mul_zero,zero_add,add_zero] at eq'
  rw [polar_symm p,polar_symm q,wr_left,wr_right,mul_zero,mul_zero,zero_add,zero_add] at eu
  have hu : disc (wr p q) ≠ 0 := by
    rw [disc_wr,ho,zero_pow (by decide : 2 ≠ 0),zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hp hq)
  exact ⟨(mul_eq_zero.mp ep).resolve_right hp,(mul_eq_zero.mp eq').resolve_right hq,
    (mul_eq_zero.mp eu).resolve_right hu⟩
end PlaneG0
end

noncomputable section
namespace PlaneG0

lemma common (r s : ℚ) : ∃ k m n : ℤ, (k : ℚ) ≠ 0 ∧
    (m : ℚ) = k*r ∧ (n : ℚ) = k*s := by
  refine ⟨r.den * (s.den : ℤ),r.num * (s.den : ℤ),s.num * (r.den : ℤ),?_,?_,?_⟩
  · push_cast
    exact mul_ne_zero (Nat.cast_ne_zero.mpr r.den_nz) (Nat.cast_ne_zero.mpr s.den_nz)
  · have hr := (div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz : (r.den : ℚ) ≠ 0)).mp
      (Rat.num_div_den r)
    push_cast
    rw [hr]
    ring
  · have hs := (div_eq_iff (Nat.cast_ne_zero.mpr s.den_nz : (s.den : ℚ) ≠ 0)).mp
      (Rat.num_div_den s)
    push_cast
    rw [hs]
    ring

lemma rat_mem (v : Chart) (x : ℚ) : base (algebraMap ℚ AC x) ∈ coords v := by
  have he : base.comp (algebraMap ℚ AC) = algebraMap ℚ Geo := Subsingleton.elim _ _
  rw [← RingHom.comp_apply,he]
  exact IntermediateField.algebraMap_mem _ _

lemma anisotropic {v : Chart} (hv : full v) (hc : constants (coords v))
    (hs : ¬ splits (coords v)) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p q : Quad} (hp : Defined v (diff (v i)) p) (hq : Defined v (diff (v i)) q)
    (dp : disc p ≠ 0) (dq : disc q ≠ 0) (ho : polar p q = 0)
    (x y z : ℚ) (he : -(algebraMap ℚ AC x)^2 + disc p*(algebraMap ℚ AC y)^2 +
      disc q*(algebraMap ℚ AC z)^2 = 0) : (x,y,z) = (0 : ℚ × ℚ × ℚ) := by
  let a := algebraMap ℚ AC z * disc q
  let b := algebraMap ℚ AC y * disc p
  let c := algebraMap ℚ AC x
  let r := a • p + b • q + c • wr p q
  have ha : base a ∈ coords v := by
    rw [show a = algebraMap ℚ AC z * disc q from rfl,map_mul]
    exact mul_mem (rat_mem v _) (defined_disc hv i hi hq)
  have hb : base b ∈ coords v := by
    unfold b
    rw [map_mul]
    exact mul_mem (rat_mem v _) (defined_disc hv i hi hp)
  have hr : Defined v (diff (v i)) r :=
    ((hp.scale ha).add (hq.scale hb)).add ((defined_wr hv i hi hp hq).scale (rat_mem v x))
  have dr : disc r = 0 := by
    unfold r
    rw [← one_smul AC (a • p + b • q),orthogonal (perp a b),orthogonal ho,disc_wr,ho]
    unfold a b c
    linear_combination disc p * disc q * he
  have hr0 : r = 0 := Classical.byContradiction fun hn => nonsplit_disc hv hc hs i hi hr hn dr
  obtain ⟨h1,h2,h3⟩ := independent dp dq ho a b c hr0
  have inj := (algebraMap ℚ AC).injective
  have hx : x = 0 := inj (h3.trans (map_zero _).symm)
  have hy : y = 0 := inj (((mul_eq_zero.mp h2).resolve_right dp).trans (map_zero _).symm)
  have hz : z = 0 := inj (((mul_eq_zero.mp h1).resolve_right dq).trans (map_zero _).symm)
  rw [hx,hy,hz]
  rfl

lemma obstruction {v : Chart} (hv : full v) (hc : constants (coords v))
    (hs : ¬ splits (coords v)) : obstructs (coords v) := by
  obtain ⟨i,hi⟩ := diff_some hv
  obtain ⟨p,q,hp,hq,dp,dq,ho⟩ := frame hv hc hs i hi
  obtain ⟨r,hr⟩ := hc _ (defined_disc hv i hi hp)
  obtain ⟨s,hs'⟩ := hc _ (defined_disc hv i hi hq)
  obtain ⟨k,m,n,hk,hm,hn⟩ := common r s
  refine ⟨(-k,m,n),value (wr p q)/value p,value q/value p,
    ratio_mem hi hp (defined_wr hv i hi hp hq),ratio_mem hi hp hq,?_,?_⟩
  · rintro ⟨⟨x,y,z⟩,hne,he⟩
    apply hne
    apply anisotropic hv hc hs i hi hp hq dp dq ho
    change ((-k : ℤ) : ℚ)*x^2 + (m : ℚ)*y^2 + (n : ℚ)*z^2 = 0 at he
    rw [Int.cast_neg,hm,hn] at he
    have e : -x^2 + r*y^2 + s*z^2 = 0 := by
      apply mul_left_cancel₀ hk
      linear_combination he
    have e' := congrArg (algebraMap ℚ AC) e
    rwa [map_add,map_add,map_neg,map_pow,map_mul,map_pow,map_mul,map_pow,hr,hs',map_zero] at e'
  · let g := base.comp (algebraMap ℚ AC)
    have mm : (m : Geo) = k * base (disc p) := by
      rw [← hr]
      simpa only [g,map_intCast,map_mul,RingHom.comp_apply] using congrArg g hm
    have nn : (n : Geo) = k * base (disc q) := by
      rw [← hs']
      simpa only [g,map_intCast,map_mul,RingHom.comp_apply] using congrArg g hn
    have eq := value_wr p q
    rw [ho,map_zero,mul_zero,zero_mul,zero_mul,sub_zero] at eq
    have nz := value_ne (show p ≠ 0 from fun h => dp (disc_zero h))
    simp only [form,Int.cast_neg,mm,nn,one_pow,mul_one,div_pow,eq]
    field_simp [nz]
    ring

theorem field_case : FieldCase := by
  intro v hv _ hc
  exact or_iff_not_imp_left.mpr (obstruction hv hc)

end PlaneG0
end

theorem Conjectures.CenterManuscripts.PlaneGenusZeroOpen : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∃ f : List (ℤ × ℕ × ℕ) →. Bool, Partrec f ∧ ∀ l, absq l → par l → ∃ b ∈ f l, (b = true ↔ ∃ u ∈ Z l, ¬ bad l u) ∧ (b = true ↔ (Z l).Infinite)) := by
  exact PlaneG0.assemble (PlaneG0.reduce_geometry PlaneG0.field_case)
