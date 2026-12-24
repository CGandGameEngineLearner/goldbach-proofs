import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneTest
import Conjectures.CenterManuscripts.PlaneRationalityDecision
import Conjectures.CenterManuscripts.PlaneActualDegree
import Conjectures.CenterManuscripts.SparseSingularEnumeration

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §6, v7.2, 6a1c1f1dbf. ModelCertificateVerifier.
   Sources: CGandGameEngineLearner/goldbach-proofs at
   9d8cc67246a21aa69909088d4da25cb956cf5f17, CenterManuscripts.
   PlaneGenusOneTest (@xc01), PlaneRationalityDecision (@h1tz1yang) and PlaneActualDegree (@lucifer-st)
   supply the total checks. @himdesb's SparseSingularEnumeration
   (sub_10045de687f2a374a36587680d0d9ba9) lists the rational singularities.
   The descent lemma is from our SingleAbscissaMask draft.
   We guard all three enumerations by the total checks. Filtering the
   exceptional table by nonmembership handles repetitions in the deletion list. -/

namespace ModelCheck

theorem rational (p : MvPolynomial (Fin 2) ℤ)
    (h : Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) p)) :
    Irreducible (MvPolynomial.map (Int.castRingHom ℚ) p) := by
  let j := algebraMap ℚ (AlgebraicClosure ℚ)
  have unit (q : MvPolynomial (Fin 2) ℚ) (hq : IsUnit (MvPolynomial.map j q)) : IsUnit q := by
    rw [MvPolynomial.isUnit_iff] at hq ⊢
    simp only [MvPolynomial.coeff_map] at hq
    refine ⟨isUnit_iff_ne_zero.mpr (fun e => hq.1.ne_zero (by rw [e, map_zero])), ?_⟩
    intro i hi
    obtain ⟨n, hn⟩ := hq.2 i hi
    exact ⟨n, j.injective (by rw [map_pow, hn, map_zero])⟩
  have hh : Irreducible (MvPolynomial.map j (MvPolynomial.map (Int.castRingHom ℚ) p)) := by
    rw [MvPolynomial.map_map, show j.comp (Int.castRingHom ℚ) =
      Int.castRingHom (AlgebraicClosure ℚ) from Subsingleton.elim _ _]
    exact h
  refine ⟨fun u => hh.not_isUnit (u.map _), ?_⟩
  intro a b e
  exact (hh.isUnit_or_isUnit (by rw [e, map_mul])).imp (unit a) (unit b)


abbrev PT := List (ℚ × ℚ)
abbrev Code := List (ℤ × ℕ × ℕ)
abbrev Maps := Code × Code × Code
abbrev Input := Code × PT × ℕ × Bool × Code × Maps × Maps
abbrev Tables := Bool × PT × PT × PT × PT
def test (a : Tables) : Bool := decide
  (a.2.2.1 = [] ∧ (a.1 ≠ true ∨
    ((∀ u ∈ a.2.1, u ∈ a.2.2.2.1) ∧
    (a.2.2.2.1.filter (fun u => decide (u ∉ a.2.1))).length = a.2.2.2.2.length)))

open Primrec in
theorem testP : Primrec test := by
  have mem : PrimrecRel (fun (u : ℚ × ℚ) (b : PT) => u ∈ b) :=
    (Primrec.eq.exists_mem_list.comp snd fst).of_eq (by simp)
  exact ((Primrec.eq.comp (fst.comp (snd.comp snd)) (const ([] : PT))).and
    ((Primrec.eq.comp fst (const true)).not.or
      ((mem.forall_mem_list.comp (fst.comp snd) (fst.comp (snd.comp (snd.comp snd)))).and
        (Primrec.eq.comp
          (list_length.comp (mem.not.listFilter.comp (fst.comp (snd.comp (snd.comp snd))) (fst.comp snd)))
          (list_length.comp (snd.comp (snd.comp (snd.comp snd)))))))).decide

theorem test_iff (e : Bool) (B s t v : PT) (X Y : Set (ℚ × ℚ)) (P : ℚ × ℚ → Prop)
    (hs : ∀ u, u ∈ s ↔ P u) (nt : t.Nodup) (ht : ∀ u, u ∈ t ↔ u ∈ X)
    (nv : v.Nodup) (hv : ∀ u, u ∈ v ↔ u ∈ Y) :
    test (e,B,s,t,v) = true ↔ (∀ u, ¬ P u) ∧
      (e = true → (∀ u ∈ B, u ∈ X) ∧ {u | u ∈ X ∧ u ∉ B}.ncard = Y.ncard) := by
  have es : s = [] ↔ ∀ u, ¬ P u := by
    simp [← hs,List.eq_nil_iff_forall_not_mem]
  have a : ((t.filter (fun u => decide (u ∉ B))).toFinset : Set (ℚ × ℚ)) =
      {u | u ∈ X ∧ u ∉ B} := by ext; simp [ht]
  have b : (v.toFinset : Set (ℚ × ℚ)) = Y := by ext; simp [hv]
  rw [← a,← b,Set.ncard_coe_finset,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (nt.filter _),List.toFinset_card_of_nodup nv]
  simp only [test,decide_eq_true_eq,es,ht,imp_iff_not_or]

end ModelCheck

open Conjectures.CenterManuscripts ModelCheck
open Computable in
theorem Conjectures.CenterManuscripts.ModelCertificateVerifier : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let ok := fun l (B : List (ℚ × ℚ)) (n : ℕ) (e : Bool) w p q => one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q ∧ (e = true → balanced l w p q B); (∃ f : List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × M × M → Bool, Computable f ∧ ∀ l w p q, (f (l,w,p,q) = true ↔ iso l w p q)) → (∃ f : List (ℤ × ℕ × ℕ) × M →. List (ℚ × ℚ), Partrec f ∧ ∀ l p, absq l → (U l p).Nonempty → ∃ t ∈ f (l,p), t.Nodup ∧ ∀ u, (u ∈ t ↔ u ∈ X l p)) → (∃ f : List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) × ℕ × Bool × List (ℤ × ℕ × ℕ) × M × M →. Bool, Partrec f ∧ ∀ l B n e w p q, one l → ∃ b ∈ f (l,B,n,e,w,p,q), (b = true ↔ ok l B n e w p q))) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso X balanced ok
  rintro ⟨check,cc,hc⟩ ⟨ex,ce,he⟩
  obtain ⟨gen,cg,hg⟩ := PlaneGenusOneTest PlaneRationalityDecision
  obtain ⟨sing,cs,hs⟩ := SparseSingularEnumeration
  have cd : Computable (fun l => (poly l).totalDegree) := PlaneActualDegree.to_comp
  let target := fun a : Input => a.2.2.2.2.1
  let maps := fun a : Input => a.2.2.2.2.2
  let guard := fun a : Input => gen (target a) &&
    decide ((poly (target a)).totalDegree = a.2.2.1) &&
    check (a.1,target a,maps a)
  have ct : Computable target := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have cm : Computable maps := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have gd : Computable guard := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (cg.comp ct)
      (Primrec.eq.decide.to_comp.comp (cd.comp ct) (fst.comp (snd.comp snd))))
    (cc.comp (fst.pair (ct.pair cm)))
  let run := fun a : Input => (sing (target a)).bind fun s =>
    (ex (a.1,(maps a).1)).bind fun t =>
      (ex (target a,(maps a).2)).map fun v => test (a.2.2.2.1,a.2.1,s,t,v)
  have cr : Partrec run := by
    have left : Partrec (fun a : Input => ex (a.1,(maps a).1)) :=
      ce.comp (fst.pair (fst.comp cm))
    have right : Partrec (fun a : Input => ex (target a,(maps a).2)) :=
      ce.comp (ct.pair (snd.comp cm))
    have cE : Computable (fun a : Input => a.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
    have cB : Computable (fun a : Input => a.2.1) := fst.comp snd
    exact (cs.comp ct).bind ((left.comp fst).bind
      ((right.comp (fst.comp fst)).map (testP.to_comp.comp
        ((cE.comp (fst.comp (fst.comp fst))).pair
        ((cB.comp (fst.comp (fst.comp fst))).pair
        ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))).to₂).to₂).to₂
  refine ⟨fun a => cond (guard a) (run a) (Part.some false),
    Partrec.cond gd cr (Partrec.const' _),?_⟩
  intro l B n e w p q hl
  have key : guard (l,B,n,e,w,p,q) = true ↔
      one w ∧ (poly w).totalDegree = n ∧ iso l w p q := by
    have eg : gen w = true ↔ one w := hg w
    simp only [guard,target,maps,Bool.and_eq_true,decide_eq_true_eq,eg,hc,and_assoc]
  cases h : guard (l,B,n,e,w,p,q) with
  | false =>
    refine ⟨false,by simp [h],iff_of_false Bool.false_ne_true ?_⟩
    intro yes
    exact Bool.false_ne_true (h.symm.trans (key.mpr ⟨yes.1,yes.2.2.1,yes.2.2.2.1⟩))
  | true =>
    obtain ⟨hw,hd,hi⟩ := key.mp h
    obtain ⟨s,ms,_,ss⟩ := hs w (ModelCheck.rational (poly w) hw.1)
    obtain ⟨t,mt,nt,st⟩ := he l p hl.1 hi.1
    obtain ⟨v,mv,nv,sv⟩ := he w q hw.1 hi.2.1
    refine ⟨test (e,B,s,t,v),?_,?_⟩
    · simp only [h,Bool.cond_true,run,target,maps]
      exact Part.mem_bind_iff.mpr ⟨s,ms,Part.mem_bind_iff.mpr
        ⟨t,mt,(Part.mem_map_iff _).mpr ⟨v,mv,rfl⟩⟩⟩
    rw [test_iff e B s t v (X l p) (X w q) (bad w) ss nt st nv sv]
    simp only [ok,balanced,hw,hd,hi,true_and]
