import Mathlib
import Conjectures.CenterManuscripts.SparsePlaneProduct
import Conjectures.CenterManuscripts.FieldPowerCanonical

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the
   Rationals, §5, v7.2 (6a1c1f1dbf).
   Verified modules on the goldbach.tech CenterManuscripts desk:
   SparsePlaneProduct.lean (sparse multiplication, SHA-256
   4098eb5357c39df72ba54e19e5bf8e8f574150a7a16c6b42bd57a9b4c31765ed).
   FieldPowerCanonical.lean (FieldPowerCanonicalAux rational encoding,
   integer operations, search and list combinators, SHA-256
   206afded3fb7327b113f1539a13fafb932600807d4b65eb4751bcdf83b34e1b7). -/

namespace DelFib

open MvPolynomial

abbrev Code := List (ℤ × ℕ × ℕ)

noncomputable def poly (l : Code) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

noncomputable def sub (c : ℤ) (v : List ℚ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![X 0, C c + (v.map (fun a => C (a.den : ℤ) * X 0 - C a.num)).prod * X 1]

section RationalFactors
open FieldPowerCanonicalAux

/-- Recover the canonical numerator and denominator from the rational encoding. -/
private theorem canonicalC : Computable (fun q : ℚ => (q.num, q.den)) := by
  classical
  have ok : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp .fst) .snd
  have test : PrimrecRel (fun q : ℚ => fun z : Raw => mkRatSafe z = q ∧ good z) :=
    (Primrec.eq.comp (primrec_mkRatSafe.comp .snd) .fst).and (ok.comp .snd)
  obtain ⟨s,cs,hs⟩ := search test.decide.to_comp
  refine cs.of_eq_tot ?_
  intro q
  obtain ⟨z,hz,ht⟩ := hs q ⟨(q.num, q.den),
    decide_eq_true ⟨mkRatSafe_rat q, q.pos, q.reduced⟩⟩
  obtain ⟨he,hg⟩ := of_decide_eq_true ht
  have hzq : (q.num, q.den) = z := by
    rw [← he, mkRatSafe_num hg, mkRatSafe_den hg]
  rw [hzq]
  exact hz

private def linearFactor (a : ℚ) : Code := [((a.den : ℤ),1,0),(-a.num,0,0)]

private theorem linearFactorC : Computable linearFactor := by
  have cden : Computable (fun q : ℚ => (q.den : ℤ)) :=
    primrec_int_ofNat.to_comp.comp (Computable.snd.comp canonicalC)
  have cnum : Computable (fun q : ℚ => -q.num) :=
    primrec_int_neg.to_comp.comp (Computable.fst.comp canonicalC)
  exact Computable.list_cons.comp (cden.pair (Computable.const (1,0)))
    (Computable.list_cons.comp (cnum.pair (Computable.const (0,0))) (Computable.const []))

end RationalFactors

private def maskCode (mul : Code → Code → Code) (v : List ℚ) : Code :=
  v.foldr (fun a r => mul (linearFactor a) r) [(1,0,0)]

private def verticalCode (mul : Code → Code → Code) (c : ℤ) (v : List ℚ) : Code :=
  (c,0,0) :: mul (maskCode mul v) [(1,0,1)]

private def powers (mul : Code → Code → Code) (y : Code) (k : ℕ) : Code :=
  Nat.rec (motive := fun _ => Code) [(1,0,0)] (fun _ t => mul t y) k

private def expandCode (mul : Code → Code → Code) (l y : Code) : Code :=
  l.foldr (fun t r => mul [(t.1,t.2.1,0)] (powers mul y t.2.2) ++ r) []

section Programs
open Primrec

private theorem verticalC {mul : Code → Code → Code} (cm : Primrec₂ mul) :
    Computable₂ (verticalCode mul) := by
  have mask : Computable (maskCode mul) :=
    FieldPowerCanonicalAux.foldC
      (b := fun (_ : List ℚ) (p : ℚ × Code) => mul (linearFactor p.1) p.2)
      Computable.id (Computable.const [(1,0,0)])
      (cm.to_comp.comp (linearFactorC.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).to₂
  exact (Computable.list_cons.comp (Computable.fst.pair (Computable.const (0,0)))
    (cm.to_comp.comp (mask.comp Computable.snd) (Computable.const [(1,0,1)]))).to₂

private theorem expandP {mul : Code → Code → Code} (cm : Primrec₂ mul) :
    Primrec₂ (expandCode mul) := by
  have cp : Primrec₂ (powers mul) :=
    Primrec.nat_rec (g := fun y (p : ℕ × Code) => mul p.2 y)
      (const [(1,0,0)]) (cm.comp (snd.comp snd) fst).to₂
  let base := fun t : ℤ × ℕ × ℕ => [(t.1, t.2.1, 0)]
  have cb : Primrec base :=
    list_cons.comp (fst.pair ((fst.comp snd).pair (const 0))) (const [])
  have term : Primrec₂ (fun (y : Code) (t : ℤ × ℕ × ℕ) =>
      mul (base t) (powers mul y t.2.2)) :=
    (cm.comp (cb.comp snd) (cp.comp fst (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.list_foldr fst (const [])
    (list_append.comp (term.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂).to₂

end Programs

private theorem add_poly (l r : Code) : poly (l ++ r) = poly l + poly r := by
  simp [poly]

private theorem mask_spec {mul : Code → Code → Code}
    (hm : ∀ l r, poly (mul l r) = poly l * poly r) (v : List ℚ) :
    poly (maskCode mul v) = (v.map (fun a => C (a.den : ℤ) * X 0 - C a.num)).prod := by
  induction v with
  | nil => simp [maskCode, poly]
  | cons a v ih =>
    change poly (mul (linearFactor a) (maskCode mul v)) = _
    rw [hm, ih, List.map_cons, List.prod_cons]
    have ha : poly (linearFactor a) = C (a.den : ℤ) * X 0 - C a.num := by
      simp [linearFactor, poly, sub_eq_add_neg]
    rw [ha]

private theorem vertical_spec {mul : Code → Code → Code}
    (hm : ∀ l r, poly (mul l r) = poly l * poly r) (c : ℤ) (v : List ℚ) :
    poly (verticalCode mul c v) = sub c v 1 := by
  change poly ([(c,0,0)] ++ mul (maskCode mul v) [(1,0,1)]) = _
  rw [add_poly, hm, mask_spec hm]
  simp [poly, sub]

private theorem powers_spec {mul : Code → Code → Code}
    (hm : ∀ l r, poly (mul l r) = poly l * poly r) (y : Code) (k : ℕ) :
    poly (powers mul y k) = poly y ^ k := by
  induction k with
  | zero => simp [powers, poly]
  | succ k ih =>
    change poly (mul (powers mul y k) y) = _
    rw [hm, ih, pow_succ]

theorem transform : ∃ f : Code × ℤ × List ℚ → Code, Computable f ∧
    ∀ l c v, poly (f (l,c,v)) = MvPolynomial.aeval (sub c v) (poly l) := by
  obtain ⟨mul,cm,hm⟩ := Conjectures.CenterManuscripts.SparsePlaneProduct
  change ∀ l r, poly (mul l r) = poly l * poly r at hm
  refine ⟨fun t => expandCode mul t.1 (verticalCode mul t.2.1 t.2.2),
    (expandP cm).to_comp.comp Computable.fst
      ((verticalC cm).comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)), ?_⟩
  intro l c v
  let y := verticalCode mul c v
  change poly (expandCode mul l y) = _
  induction l with
  | nil => simp [expandCode, poly]
  | cons t l ih =>
    change poly (mul [(t.1,t.2.1,0)] (powers mul y t.2.2) ++ expandCode mul l y) =
      aeval (sub c v) (poly ([t] ++ l))
    rw [add_poly, hm, powers_spec hm, ih, add_poly, map_add]
    have hy : poly y = sub c v 1 := vertical_spec hm c v
    rw [hy]
    congr 1
    have hx : sub c v 0 = X 0 := rfl
    simp [poly, hx]

end DelFib

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the
   Rationals, §5, v7.2 (6a1c1f1dbf), single effective deletion.
   Reference for the support bound: CGandGameEngineLearner/goldbach-proofs
   (Apache-2.0), lean/Conjectures/CenterManuscripts/PlaneSubstitutionDegree.lean,
   SHA-256 9b00de26d40f40fb2b1cea8a72429047949dce994b31330556b983e2ba39b2bb.
   Here we work over the integers and estimate the explicit cleared factors. -/

namespace DelFib

open MvPolynomial

private theorem mask_degree (v : List ℚ) :
    ((v.map (fun a => C (a.den : ℤ) * X 0 - C a.num)).prod :
      MvPolynomial (Fin 2) ℤ).totalDegree ≤ v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, totalDegree_X, zero_add]

private theorem images_degree (c : ℤ) (v : List ℚ) (i : Fin 2) :
    (sub c v i).totalDegree ≤ 1 + v.length := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · change (X 0 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ _
    simp
  · change (C c + (v.map (fun a => C (a.den : ℤ) * X 0 - C a.num)).prod * X 1 :
        MvPolynomial (Fin 2) ℤ).totalDegree ≤ _
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_C _).le.trans (Nat.zero_le _)) ?_)
    rw [Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (mask_degree v) (by simp))

theorem degreeSub (l : Code) (c : ℤ) (v : List ℚ) :
    (MvPolynomial.aeval (sub c v) (poly l)).totalDegree ≤
      (poly l).totalDegree * (1 + v.length) := by
  conv_lhs => rw [(poly l).as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (le_totalDegree hd))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (images_degree c v i))

end DelFib


namespace DelFib
open FieldPowerCanonicalAux Computable MvPolynomial
noncomputable section

private lemma intRat : Computable (fun z : ℤ => (z : ℚ)) := by
  apply (primrec_mkRatSafe.to_comp.comp (Computable.id.pair (Computable.const (1:ℕ)))).of_eq
  intro z
  simp only [id_eq]
  rw [mkRatSafe_eq_div (by simp : 0 < ((z,(1:ℕ)) : ℤ × ℕ).2 ∧ z.natAbs.Coprime 1)]
  simp

private lemma qpow : Computable₂ (fun q : ℚ => fun i : ℕ => q ^ i) := by
  have st : Computable₂ (fun x : ℚ × ℕ => fun y : ℕ × ℚ => y.2 * x.1) :=
    (qmul.comp (snd.comp snd) (fst.comp fst)).to₂
  apply (Computable.nat_rec snd (const (1:ℚ)) st).of_eq
  rintro ⟨q,n⟩
  change Nat.rec (motive := fun _ => ℚ) 1 (fun _ r => r * q) n = q ^ n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← ih]

private def ev (l : Code) (x c : ℚ) := aeval ![x,c] (poly l)

private lemma evalC : Computable (fun t : Code × ℚ × ℚ => ev t.1 t.2.1 t.2.2) := by
  let b := fun t : Code × ℚ × ℚ => fun m : (ℤ × ℕ × ℕ) × ℚ =>
    (m.1.1:ℚ) * t.2.1 ^ m.1.2.1 * t.2.2 ^ m.1.2.2 + m.2
  have cb : Computable₂ b :=
    (qadd.comp (qmul.comp (qmul.comp (intRat.comp (fst.comp (fst.comp snd)))
      (qpow.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp (fst.comp snd)))))
      (qpow.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp (fst.comp snd)))))
      (snd.comp snd)).to₂
  apply (foldC fst (const (0:ℚ)) cb).of_eq
  rintro ⟨l,x,c⟩
  change l.foldr (fun m r => (m.1:ℚ)*x^m.2.1*c^m.2.2+r) 0 = ev l x c
  induction l with
  | nil => simp [ev,poly]
  | cons a l ih => simp only [List.foldr_cons,ih]; simp [ev,poly]

def passes (t : Code × List ℚ) (c : ℤ) : Bool :=
  (t.2.foldr (fun x r => ev t.1 x c * r) 1 != (0:ℚ))

theorem passesC : Computable₂ passes := by
  let b := fun t : (Code × List ℚ) × ℤ => fun u : ℚ × ℚ => ev t.1.1 u.1 t.2 * u.2
  have cb : Computable₂ b :=
    (qmul.comp (evalC.comp ((fst.comp fst |>.comp fst).pair
      ((fst.comp snd).pair (intRat.comp (snd.comp fst))))) (snd.comp snd)).to₂
  have ce := foldC (snd.comp fst) (const (1:ℚ)) cb
  exact ((Primrec.not.to_comp).comp (Primrec.beq.to_comp.comp ce (const (0:ℚ)))).to₂

theorem pass_spec (l : Code) (v : List ℚ) (c : ℤ) :
    passes (l,v) c = true ↔ ∀ x ∈ v, aeval ![x,(c:ℚ)] (poly l) ≠ 0 := by
  simp only [passes,bne_iff_ne]
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.foldr_cons,mul_ne_zero_iff,ih,List.forall_mem_cons]
    rfl

end
end DelFib



/- Our SingleGenusOneBranch proof also uses this elementary specialisation
   argument. The absence of a rational parametrisation over the algebraic
   closure rules out any vertical component. -/
namespace DelFib


open MvPolynomial

private noncomputable def fibre (p : MvPolynomial (Fin 2) ℤ) (x : ℚ) : Polynomial ℚ :=
  aeval ![Polynomial.C x, Polynomial.X] p

private lemma fibre_eval {L : Type} [Field L] [Algebra ℚ L]
    (p : MvPolynomial (Fin 2) ℤ) (x : ℚ) (y : L) :
    Polynomial.aeval y (fibre p x) = aeval ![algebraMap ℚ L x,y] p := by
  let e := (Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] L).restrictScalars ℤ
  have he : (fun i => e (![Polynomial.C x, Polynomial.X] i)) = ![algebraMap ℚ L x,y] := by
    funext i
    fin_cases i <;> simp [e]
  change e (aeval ![Polynomial.C x, Polynomial.X] p) = _
  rw [MvPolynomial.comp_aeval_apply, he]

private lemma deleted (p : MvPolynomial (Fin 2) ℤ) (v : List ℚ)
    (np : ¬ ∃ x y : RatFunc (AlgebraicClosure ℚ), aeval ![x,y] p = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y)) :
    {u : ℚ × ℚ | aeval ![u.1,u.2] p = 0 ∧ u.1 ∈ v}.Finite := by
  let L := RatFunc (AlgebraicClosure ℚ)
  have nonzero (x : ℚ) : fibre p x ≠ 0 := by
    intro h
    refine np ⟨algebraMap ℚ L x, RatFunc.X, ?_, fun ht => RatFunc.transcendental_X ht.2⟩
    rw [show RatFunc.instAlgebraOfPolynomial (AlgebraicClosure ℚ) ℤ =
        Ring.toIntAlgebra (RatFunc (AlgebraicClosure ℚ)) from Subsingleton.elim _ _]
    exact (fibre_eval p x (RatFunc.X : L)).symm.trans (by rw [h, map_zero])
  have hf : (⋃ x ∈ (v.toFinset : Set ℚ), Prod.mk x '' (fibre p x).rootSet ℚ).Finite :=
    v.toFinset.finite_toSet.biUnion fun x _ =>
      ((fibre p x).rootSet_finite ℚ).image (Prod.mk x)
  refine hf.subset ?_
  rintro ⟨x,y⟩ ⟨hxy,hx⟩
  refine Set.mem_iUnion₂.mpr ⟨x,List.mem_toFinset.mpr hx,y,
    Polynomial.mem_rootSet.mpr ⟨nonzero x, ?_⟩,rfl⟩
  rw [fibre_eval]
  simpa using hxy


theorem safe (l : Code) (v : List ℚ)
    (np : ¬ ∃ x y : RatFunc (AlgebraicClosure ℚ), aeval ![x,y] (poly l) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y)) :
    ∃ c : ℤ, ∀ x ∈ v, aeval ![x,(c:ℚ)] (poly l) ≠ 0 := by
  by_contra! h
  apply (Set.infinite_range_of_injective (Int.cast_injective (α := ℚ)))
  apply ((deleted (poly l) v np).image Prod.snd).subset
  rintro _ ⟨c,rfl⟩
  obtain ⟨x,hx,e⟩ := h c
  exact ⟨(x,c),⟨e,hx⟩,rfl⟩

private def maskV (v : List ℚ) (x : ℚ) : ℚ :=
  (v.map (fun a => (a.den : ℚ) * x - a.num)).prod

private lemma maskZero (v : List ℚ) (x : ℚ) : maskV v x = 0 ↔ x ∈ v := by
  induction v with
  | nil => simp [maskV]
  | cons a v ih =>
    have h : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
    have eq : (a.den : ℚ) * x - a.num = 0 ↔ x = a := by
      rw [sub_eq_zero,mul_comm,← eq_div_iff h,Rat.num_div_den]
    change ((a.den : ℚ) * x - a.num) * maskV v x = 0 ↔ _
    rw [mul_eq_zero,eq,ih,List.mem_cons]

private lemma evalStep (l : Code) (c : ℤ) (v : List ℚ) (x y : ℚ) :
    aeval ![x,y] (aeval (sub c v) (poly l)) =
      aeval ![x,(c:ℚ) + maskV v x * y] (poly l) := by
  rw [comp_aeval_apply]
  have eq : (fun i => aeval ![x,y] (sub c v i)) = ![x,(c:ℚ) + maskV v x * y] := by
    funext i
    fin_cases i <;> simp [sub,maskV,map_list_prod,List.map_map,Function.comp_def]
  rw [eq]

theorem bij (l w : Code) (c : ℤ) (v : List ℚ)
    (eq : poly w = aeval (sub c v) (poly l))
    (hc : ∀ x ∈ v, aeval ![x,(c:ℚ)] (poly l) ≠ 0) :
    Nonempty ({u : ℚ × ℚ | aeval ![u.1,u.2] (poly w) = 0} ≃
       {u : ℚ × ℚ | aeval ![u.1,u.2] (poly l) = 0 ∧ u.1 ∉ v}) := by
  let Y := {u : ℚ × ℚ | aeval ![u.1,u.2] (poly w) = 0}
  let Z := {u : ℚ × ℚ | aeval ![u.1,u.2] (poly l) = 0 ∧ u.1 ∉ v}
  have mem (x y : ℚ) : (x,y) ∈ Y ↔ aeval ![x,(c:ℚ) + maskV v x * y] (poly l) = 0 := by
    change aeval ![x,y] (poly w) = 0 ↔ _
    rw [eq,evalStep]
  have avoid (x y : ℚ) (h : (x,y) ∈ Y) : x ∉ v := by
    intro hx
    have h' := (mem x y).mp h
    rw [(maskZero v x).mpr hx,zero_mul,add_zero] at h'
    exact hc x hx h'
  let go : Y → Z := fun u => ⟨(u.val.1,c + maskV v u.val.1 * u.val.2),
    (mem _ _).mp u.property, avoid _ _ u.property⟩
  let back : Z → Y := fun u => ⟨(u.val.1,(u.val.2-c)/maskV v u.val.1),by
    apply (mem _ _).mpr
    have h := mt (maskZero v u.val.1).mp u.property.2
    rw [mul_div_cancel₀ _ h,add_sub_cancel]
    exact u.property.1⟩
  refine ⟨⟨go,back,?_,?_⟩⟩
  · rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    have nz := mt (maskZero v x).mp (avoid x y h)
    simp [go,back,nz]
  · rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    have nz := mt (maskZero v x).mp h.2
    simp [go,back,mul_div_cancel₀ _ nz]
end DelFib

set_option maxHeartbeats 1500000 in

theorem Conjectures.CenterManuscripts.SingleEffectiveDeletion : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∃ g : List (ℤ × ℕ × ℕ) × List ℚ →. List (ℤ × ℕ × ℕ), Partrec g ∧ ∀ l, one l → ∀ v : List ℚ, v.Nodup → ∃ w ∈ g (l,v), (poly w).totalDegree ≤ (poly l).totalDegree * (1 + v.length) ∧ Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u.1 ∉ v})) := by
  classical
  intro poly Z absq high K par one bad
  obtain ⟨shift,hs,ok⟩ := FieldPowerCanonicalAux.search DelFib.passesC
  obtain ⟨f,hf,eq⟩ := DelFib.transform
  let alg := fun u : DelFib.Code × List ℚ => (shift u).map fun c => f (u.1,c,u.2)
  have cp : Partrec alg :=
    hs.map (hf.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp Computable.fst)))).to₂
  refine ⟨alg,cp,?_⟩
  intro l hl v _
  obtain ⟨c,hc⟩ := DelFib.safe l v hl.2.2
  obtain ⟨d,hd,test⟩ := ok (l,v) ⟨c,(DelFib.pass_spec l v c).mpr hc⟩
  refine ⟨f (l,d,v),Part.mem_map (fun n => f (l,n,v)) hd,?_,
    DelFib.bij l _ d v (eq l d v) ((DelFib.pass_spec l v d).mp test)⟩
  change (DelFib.poly (f (l,d,v))).totalDegree ≤ _
  rw [eq]
  exact DelFib.degreeSub l d v
