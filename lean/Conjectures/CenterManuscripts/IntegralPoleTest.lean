import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification
import Conjectures.CenterManuscripts.ReducedRingSplit

/- We enumerate one finite extension with all the required roots, checking
   the common embedding of the input field and each factorization by
   interpolation. The root lists then give exact orders of vanishing. -/

noncomputable section
namespace IP
open FieldSysCommon

def substA (x v : A) : A :=
  v.foldr (fun q r => addA [q] (mulA r x)) []

open Computable in
theorem substAC : Computable₂ substA := by
  have ch : Computable₂ (fun (xv : A × A) (p : ℚ × A) =>
      addA [p.1] (mulA p.2 xv.1)) :=
    (addAC.comp (list_cons.comp (fst.comp snd) (const []))
      (mulAC.comp (snd.comp snd) (fst.comp fst))).to₂
  exact (foldC snd (const []) ch).to₂

theorem subst_ok {K : Type} [Field K] [NumberField K] (a : K) (x v : A) :
    val a (substA x v) = val (val a x) v := by
  induction v with
  | nil => simp [substA, val, pol]
  | cons q v ih =>
    change val a (addA [q] (mulA (substA x v) x)) = _
    rw [val_addA, val_mulA, ih, val_cons, val_cons]
    simp [val, pol]

theorem pol_surj (p : Polynomial ℚ) : ∃ v : A, pol v = p := by
  refine ⟨List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i.val), ?_⟩
  ext i
  rw [pol_coeff]
  by_cases hi : i < p.natDegree + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using le_of_not_gt hi),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem val_mem {K : Type} [Field K] [NumberField K] (a : K) (v : A) :
    val a v ∈ Algebra.adjoin ℚ ({a} : Set K) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨pol v, rfl⟩

theorem val_surj {K : Type} [Field K] [NumberField K] (a y : K)
    (hy : y ∈ Algebra.adjoin ℚ ({a} : Set K)) : ∃ v : A, val a v = y := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p,hp⟩ := hy
  obtain ⟨v,hv⟩ := pol_surj p
  exact ⟨v, by rw [val,hv]; exact hp⟩

end IP
end
noncomputable section
namespace IP
open FieldSysCommon Polynomial
open scoped Classical

abbrev Input := A × P × List P
abbrev Pack := A × List A
abbrev Row := P × Pack
abbrev Trial := A × A × Pack × List Row
abbrev Zed := Bool × A

def weight (p : P) := p.foldr (fun t n => t.2.1 + n) 0
def num (n : ℕ) : A := Nat.rec [] (fun _ v => addA v [1]) n
def convertP (s : A) (p : P) : P := p.map fun t => (substA s t.1,t.2)
def factors (x : A) (z : Pack) : A :=
  z.2.foldr (fun y v => mulA (addA x (mulA [-1] y)) v) z.1
def splitTest (m s : A) (p : P) (z : Pack) :=
  (List.range (weight p + z.2.length + 1)).all fun n =>
    eqA m (evalPolyA (convertP s p) (num n) []) (factors (num n) z)
def verify (legal : A → Bool) (u : Input) (t : Trial) :=
  legal t.1 && isZeroA t.1 (substA t.2.1 u.1) &&
  splitTest t.1 t.2.1 u.2.1 t.2.2.1 &&
  decide (t.2.2.2.map Prod.fst = u.2.2) &&
  t.2.2.2.all (fun w => splitTest t.1 t.2.1 w.1 w.2)
def occ (m x : A) (ys : List A) :=
  ys.foldr (fun y c => if eqA m x y then c+1 else c) (0:ℕ)
def atPole (m : A) (q p : Pack) (z : Zed) :=
  !(isZeroA m p.1) && (if z.1 then decide (q.2.length < p.2.length)
    else decide (occ m z.2 p.2 < occ m z.2 q.2))
def same (m : A) (x y : Zed) :=
  (x.1 && y.1) || ((!x.1 && !y.1) && eqA m x.2 y.2)
def pool (q : Pack) : List Zed := (true,[]) :: q.2.map (fun y => (false,y))
def hit (m : A) (q : Pack) (l : List Row) (x : Zed) :=
  l.any fun w => atPole m q w.2 x
def three (m : A) (q : Pack) (l : List Row) :=
  (pool q).any fun x => (pool q).any fun y => (pool q).any fun z =>
    hit m q l x && hit m q l y && hit m q l z &&
      !(same m x y) && !(same m x z) && !(same m y z)
def answer (t : Trial) :=
  !(isZeroA t.1 t.2.2.1.1) && three t.1 t.2.2.1 t.2.2.2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
def uni (a : K) (p : P) : Polynomial (AlgebraicClosure K) :=
  (p.map (fun t => C (algebraMap K (AlgebraicClosure K) (val a t.1 * (0:K)^t.2.2)) *
    (X : Polynomial (AlgebraicClosure K))^t.2.1)).sum

def splitPoly {Ω : Type} [Field Ω] (v : A → Ω) (z : Pack) : Polynomial Ω :=
  C (v z.1) * (((z.2.map v : List Ω) : Multiset Ω).map (fun x => X - C x)).prod
def readZ {Ω : Type} (v : A → Ω) (z : Zed) : Option Ω :=
  if z.1 then none else some (v z.2)
def decode (b : L) (e : L →ₐ[ℚ] AlgebraicClosure K) (x : A) := e (val b x)
lemma num_ok (b : L) (n : ℕ) : val b (num n) = n := by
  induction n with
  | zero => simp [num,val,pol]
  | succ n ih =>
    change val b (addA (num n) [1]) = _
    rw [val_addA,ih,val_cons]
    simp [val,pol]

lemma uni_bound (a : K) (p : P) : (uni a p).natDegree ≤ weight p := by
  induction p with
  | nil => simp [uni,weight]
  | cons t p ih =>
    simp only [uni,weight,List.map_cons,List.sum_cons,List.foldr_cons] at *
    apply natDegree_add_le _ _ |>.trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_add_right _ _))
    · exact ih.trans (Nat.le_add_left _ _)

end IP
end

noncomputable section
namespace IP
open FieldSysCommon Polynomial
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (b : L) (e : L →ₐ[ℚ] AlgebraicClosure K) {m : A}
lemma decode_eq (hm : minpoly ℚ b = pol m) (x y : A) :
    eqA m x y = true ↔ decode b e x = decode b e y := by
  rw [eqA_iff b hm, decode, decode]
  exact ⟨congrArg e,fun h => e.injective h⟩
lemma decode_zero (hm : minpoly ℚ b = pol m) (x : A) :
    isZeroA m x = true ↔ decode b e x = 0 := by
  rw [isZeroA_iff b hm,decode,map_eq_zero]
lemma split_bound {Ω : Type} [Field Ω] (v : A → Ω) (z : Pack) :
    (splitPoly v z).natDegree ≤ z.2.length := by
  unfold splitPoly
  apply le_trans (natDegree_C_mul_le _ _)
  rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card, List.length_map]

lemma factEval (x : A) (z : Pack) :
    decode b e (factors x z) = eval (decode b e x) (splitPoly (decode b e) z) := by
  obtain ⟨d,ys⟩ := z
  induction ys with
  | nil => simp [factors,splitPoly]
  | cons y ys ih =>
    change decode b e (mulA (addA x (mulA [-1] y)) (factors x (d,ys))) = _
    have hn : val b [-1] = -1 := by rw [val_cons]; simp [val,pol]
    unfold decode at *
    rw [val_mulA,val_addA,val_mulA,hn,map_mul,map_add,map_mul,map_neg,map_one,ih]
    simp [splitPoly]
    ring

lemma algEval {a : K} {s : A} (ha : decode b e s = algebraMap K (AlgebraicClosure K) a)
    (v : A) : decode b e (substA s v) = algebraMap K (AlgebraicClosure K) (val a v) := by
  unfold decode at *
  rw [subst_ok, val,← aeval_algHom_apply,ha]
  exact aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)) a (pol v)

lemma inputEval {a : K} {s : A} (ha : decode b e s = algebraMap K (AlgebraicClosure K) a)
    (p : P) (n : ℕ) :
    decode b e (evalPolyA (convertP s p) (num n) []) =
      eval (n : AlgebraicClosure K) (uni a p) := by
  have hz : val b [] = 0 := by simp [val,pol]
  unfold decode
  rw [val_evalPolyA, num_ok,hz]
  simp only [convertP,uni,List.map_map,Function.comp_def]
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [List.map_cons,List.sum_cons,map_add,eval_add,eval_mul,eval_C,eval_pow,eval_X,
      ih]
    congr 1
    simp only [map_mul,map_pow,map_zero,map_natCast,eval_zero]
    have he := algEval b e ha t.1
    unfold decode at he
    rw [he]
    ring

lemma split_iff {a : K} {s : A} (hm : minpoly ℚ b = pol m)
    (ha : decode b e s = algebraMap K (AlgebraicClosure K) a) (p : P) (z : Pack) :
    splitTest m s p z = true ↔ uni a p = splitPoly (decode b e) z := by
  have ev (n : ℕ) : decode b e (num n) = n := by rw [decode,num_ok,map_natCast]
  simp only [splitTest,List.all_eq_true,List.mem_range,decode_eq b e hm,inputEval b e ha,
    factEval,ev]
  constructor
  · intro H
    apply eq_of_natDegree_lt_card_of_eval_eq (ι := Fin (weight p + z.2.length + 1))
      _ _ (f := fun i => (i.val : AlgebraicClosure K))
    · exact fun i j h => Fin.ext (Nat.cast_injective h)
    · exact fun i => H i i.isLt
    · rw [Fintype.card_fin]
      have := uni_bound a p
      have := split_bound (decode b e) z
      omega
  · intro he n _;rw [he]

end IP
end

noncomputable section
namespace IP
open FieldSysCommon
open scoped Classical
/- The three private root transport lemmas are adapted from
  Conjectures.CenterManuscripts.FieldGeometricFactorTest by jaan1025. -/
private lemma lift_alg_hom_two {L Ω1 Ω2 : Type} [Field L] [Field Ω1] [Field Ω2]
    [IsAlgClosed Ω2] [Algebra L Ω1] [Algebra L Ω2] [Algebra.IsAlgebraic L Ω1] :
    ∃ σ : Ω1 →+* Ω2, ∀ x : L, σ (algebraMap L Ω1 x) = algebraMap L Ω2 x := by
  let f : Ω1 →ₐ[L] Ω2 := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

private lemma lift_alg_hom_aux {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra ℚ L] [Algebra ℚ Ω] [Algebra L Ω] [IsScalarTower ℚ L Ω]
    [Algebra.IsAlgebraic L Ω] (φ : L →ₐ[ℚ] Ω) :
    ∃ σ : Ω →+* Ω,
      (∀ q : ℚ, σ (algebraMap ℚ Ω q) = algebraMap ℚ Ω q) ∧
      (∀ x : L, σ (algebraMap L Ω x) = φ x) := by
  obtain ⟨σ, hσ⟩ := @lift_alg_hom_two L Ω Ω _ _ _ _ ‹Algebra L Ω› φ.toRingHom.toAlgebra ‹Algebra.IsAlgebraic L Ω›
  refine ⟨σ, fun q => ?_, fun x => ?_⟩
  · conv_lhs => rw [IsScalarTower.algebraMap_apply ℚ L Ω q]
    rw [hσ (algebraMap ℚ L q)]
    exact φ.commutes q
  · exact hσ x

private lemma exists_root_transport {K : Type} [Field K] [NumberField K]
    (a : K) (l : A) (hmin : minpoly ℚ a = pol l)
    (α' : AlgebraicClosure K) (hroot : Polynomial.aeval α' (pol l) = 0) :
    ∃ σ : AlgebraicClosure K →+* AlgebraicClosure K,
      (∀ q : ℚ, σ (algebraMap ℚ (AlgebraicClosure K) q) = algebraMap ℚ (AlgebraicClosure K) q) ∧
      σ α' = algebraMap K (AlgebraicClosure K) a := by
  let Ω := AlgebraicClosure K
  let α : Ω := algebraMap K Ω a
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K Ω := AlgebraicClosure.isAlgebraic K
  have halg_Ω_Q : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have hint_a : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hint_α' : IsIntegral ℚ α' := (halg_Ω_Q.isAlgebraic α').isIntegral
  have hmin_irred : Irreducible (pol l) := hmin ▸ minpoly.irreducible hint_a
  have hmin_monic : (pol l).Monic := hmin ▸ minpoly.monic hint_a
  have hmin_α' : minpoly ℚ α' = pol l :=
    (minpoly.eq_of_irreducible_of_monic hmin_irred hroot hmin_monic).symm
  have hroot_α : Polynomial.aeval α (pol l) = 0 := by
    have h1 : Polynomial.aeval α (pol l) = algebraMap K Ω (Polynomial.aeval a (pol l)) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K Ω) a (pol l)
    rw [h1, ← hmin, minpoly.aeval, map_zero]
  let L := IntermediateField.adjoin ℚ ({α'} : Set Ω)
  let pb : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis hint_α'
  have hgen_min : minpoly ℚ pb.gen = pol l := by
    have hval_gen : (algebraMap L Ω) pb.gen = α' := by
      change (IntermediateField.val L) pb.gen = α'
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    have hsub : minpoly ℚ pb.gen = minpoly ℚ α' := by
      rw [← minpoly.algebraMap_eq (B' := Ω) (FaithfulSMul.algebraMap_injective L Ω) pb.gen, hval_gen]
    rw [hsub, hmin_α']
  let φ : L →ₐ[ℚ] Ω := pb.lift α (by rw [hgen_min]; exact hroot_α)
  have hφ_gen : φ pb.gen = α := pb.lift_gen α (by rw [hgen_min]; exact hroot_α)
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := L) (A := Ω)
  obtain ⟨σ, hσQ, hσL⟩ := lift_alg_hom_aux φ
  refine ⟨σ, hσQ, ?_⟩
  have hα' : α' = algebraMap L Ω pb.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  rw [hα', hσL, hφ_gen]


open Polynomial
variable {K : Type} [Field K] [NumberField K]

lemma realize {legal : A → Bool}
    (le : ∀ m, legal m = true ↔ ReducedJointSplit.ValidityAux.Legal m)
    {a : K} {l : A} (hl : minpoly ℚ a = pol l) {m s : A} (h : legal m = true)
    (hs : isZeroA m (substA s l) = true) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (b : L) (e : L →ₐ[ℚ] AlgebraicClosure K),
       minpoly ℚ b = pol m ∧ decode b e s = algebraMap K (AlgebraicClosure K) a := by
  obtain ⟨L,fl,nl,b,hb⟩ := ReducedJointSplit.ValidityAux.realization m ((le m).mp h)
  have hm : minpoly ℚ b = pol m := hb.1
  rw [isZeroA_iff b hm,subst_ok] at hs
  let f : L →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  have hr : aeval (f (val b s)) (pol l) = 0 := by
    rw [aeval_algHom_apply,show aeval (val b s) (pol l) = 0 from hs,map_zero]
  obtain ⟨σ,hσ,he⟩ := exists_root_transport a l hl _ hr
  let r : AlgebraicClosure K →ₐ[ℚ] AlgebraicClosure K := {σ with commutes' := hσ}
  exact ⟨L,fl,nl,b,r.comp f,hm,he⟩
end IP
end

noncomputable section
namespace IP
open FieldSysCommon Polynomial
open scoped Classical
variable {Ω K L : Type} [Field Ω] [Field K] [NumberField K] [Field L] [NumberField L]
    (b : L) (e : L →ₐ[ℚ] AlgebraicClosure K) {m : A}
lemma prod_ne (s : Multiset Ω) : (s.map (fun x => X - C x)).prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (X_sub_C_ne_zero x) ih
lemma split_ne (v : A → Ω) (z : Pack) : splitPoly v z ≠ 0 ↔ v z.1 ≠ 0 := by
  rw [splitPoly,mul_ne_zero_iff]
  exact ⟨fun h => fun h0 => h.1 (by rw [h0,map_zero]),fun h => ⟨C_ne_zero.mpr h,prod_ne _⟩⟩
lemma split_degree {v : A → Ω} {z : Pack} (h : v z.1 ≠ 0) :
    (splitPoly v z).natDegree = z.2.length := by
  rw [splitPoly,natDegree_C_mul h,natDegree_multiset_prod_X_sub_C_eq_card,
    Multiset.coe_card,List.length_map]
lemma split_roots {v : A → Ω} {z : Pack} (h : v z.1 ≠ 0) :
    (splitPoly v z).roots = (z.2.map v : Multiset Ω) := by
  rw [splitPoly,roots_C_mul _ h,roots_multiset_prod_X_sub_C]
lemma occ_ok (hm : minpoly ℚ b = pol m) (x : A) (ys : List A) :
    occ m x ys = (ys.map (decode b e) : Multiset (AlgebraicClosure K)).count (decode b e x) := by
  induction ys with
  | nil => simp [occ]
  | cons y ys ih =>
    change (if eqA m x y then occ m x ys + 1 else occ m x ys) = _
    rw [List.map_cons,← Multiset.cons_coe,Multiset.count_cons,ih]
    simp only [decode_eq b e hm]
    split <;> simp_all
lemma same_ok (hm : minpoly ℚ b = pol m) (x y : Zed) :
    same m x y = true ↔ readZ (decode b e) x = readZ (decode b e) y := by
  rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩ <;>
    simp [readZ,same,decode_eq b e hm]
lemma negB (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide

def checkPole (Q P' : Polynomial Ω) (z : Option Ω) : Prop :=
  P' ≠ 0 ∧ match z with
    | none => Q.natDegree < P'.natDegree
    | some x => P'.rootMultiplicity x < Q.rootMultiplicity x
def poles (a : K) (q : P) (F : List P) : Set (Option (AlgebraicClosure K)) :=
  {z | ∃ p ∈ F, checkPole (uni a q) (uni a p) z}

lemma atPole_ok (hm : minpoly ℚ b = pol m) {q p : Pack}
    (hq : decode b e q.1 ≠ 0) (x : Zed) :
    atPole m q p x = true ↔
    checkPole (splitPoly (decode b e) q) (splitPoly (decode b e) p) (readZ (decode b e) x) := by
  simp only [atPole,Bool.and_eq_true,negB,decode_zero b e hm,checkPole,split_ne]
  apply and_congr_right
  intro hp
  rcases x with ⟨_|_,x⟩
  · simp only [readZ,Bool.false_eq_true,ite_false,decide_eq_true_eq,occ_ok b e hm,
      ← count_roots,split_roots (z:=q) hq,split_roots (z:=p) hp]
  · simp only [readZ,ite_true,decide_eq_true_eq,split_degree (z:=q) hq,split_degree (z:=p) hp]

lemma hit_ok (hm : minpoly ℚ b = pol m) {a : K} {q : P} {F : List P}
    {z : Pack} {rows : List Row} (hne : decode b e z.1 ≠ 0)
    (hq : uni a q = splitPoly (decode b e) z) (hr : rows.map Prod.fst = F)
    (hf : ∀ w ∈ rows, uni a w.1 = splitPoly (decode b e) w.2) (x : Zed) :
    hit m z rows x = true ↔ readZ (decode b e) x ∈ poles a q F := by
  rw [hit,List.any_eq_true,← hr]
  constructor
  · rintro ⟨w,hw,ha⟩
    refine ⟨w.1,List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
    rw [hq,hf w hw]
    exact (atPole_ok b e hm hne x).mp ha
  · rintro ⟨p,hp,ha⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    rw [hq,hf w hw] at ha
    exact ⟨w,hw,(atPole_ok b e hm hne x).mpr ha⟩
end IP
end

noncomputable section
namespace IP
open FieldSysCommon Polynomial
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (b : L) (e : L →ₐ[ℚ] AlgebraicClosure K) {m : A}

lemma in_pool {a : K} {q : P} {F : List P} {z : Pack}
    (hne : decode b e z.1 ≠ 0) (hq : uni a q = splitPoly (decode b e) z)
    {w : Option (AlgebraicClosure K)} (hw : w ∈ poles a q F) :
    ∃ x ∈ pool z, readZ (decode b e) x = w := by
  obtain ⟨p,_,_,hp⟩ := hw
  cases w with
  | none => exact ⟨(true,[]),List.mem_cons_self,rfl⟩
  | some w =>
    change (uni a p).rootMultiplicity w < (uni a q).rootMultiplicity w at hp
    have h : 0 < (uni a q).rootMultiplicity w := Nat.zero_lt_of_lt hp
    rw [← count_roots,hq,split_roots (z:=z) hne,Multiset.count_pos, Multiset.mem_coe] at h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨(false,x),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩),rfl⟩

lemma three_ok (hm : minpoly ℚ b = pol m) {a : K} {q : P} {F : List P}
    {z : Pack} {rows : List Row} (hne : decode b e z.1 ≠ 0)
    (hq : uni a q = splitPoly (decode b e) z) (hr : rows.map Prod.fst = F)
    (hf : ∀ w ∈ rows, uni a w.1 = splitPoly (decode b e) w.2) :
    three m z rows = true ↔ 3 ≤ (poles a q F).ncard := by
  have fin : (poles a q F).Finite := by
    apply ((pool z).map (readZ (decode b e))).toFinset.finite_toSet.subset
    intro w hw
    exact List.mem_toFinset.mpr (List.mem_map.mpr (in_pool b e hne hq hw))
  change _ ↔ 2 < (poles a q F).ncard
  rw [Set.two_lt_ncard_iff fin]
  simp only [three,List.any_eq_true,Bool.and_eq_true,negB,same_ok b e hm,
    hit_ok b e hm hne hq hr hf]
  constructor
  · rintro ⟨x,_,y,_,u,_,⟨⟨⟨⟨hx,hy⟩,hu⟩,hxy⟩,hxu⟩,hyu⟩
    exact ⟨_,_,_,hx,hy,hu,hxy,hxu,hyu⟩
  · rintro ⟨x,y,u,hx,hy,hu,hxy,hxu,hyu⟩
    obtain ⟨x',hx',rfl⟩ := in_pool b e hne hq hx
    obtain ⟨y',hy',rfl⟩ := in_pool b e hne hq hy
    obtain ⟨u',hu',rfl⟩ := in_pool b e hne hq hu
    exact ⟨_,hx',_,hy',_,hu',⟨⟨⟨⟨hx,hy⟩,hu⟩,hxy⟩,hxu⟩,hyu⟩
end IP
end

noncomputable section
namespace IP
open FieldSysCommon Polynomial
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

lemma code_field (W : Finset (AlgebraicClosure K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (b : L) (e : L →ₐ[ℚ] AlgebraicClosure K)
      (g : AlgebraicClosure K → A), ∀ y ∈ W, decode b e (g y) = y := by
  let Ω := AlgebraicClosure K
  letI : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  let L := IntermediateField.adjoin ℚ (W : Set Ω)
  haveI : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).isIntegral)
  letI : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨b,hb⟩ := Field.exists_primitive_element ℚ L
  have gen : Algebra.adjoin ℚ ({b} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra,hb,IntermediateField.top_toSubalgebra]
  have ex (y : Ω) : ∃ v : A, y ∈ W → decode b L.val v = y := by
    by_cases hy : y ∈ W
    · let t : L := ⟨y,IntermediateField.subset_adjoin ℚ _ hy⟩
      obtain ⟨v,hv⟩ := val_surj b t (by rw [gen];trivial)
      exact ⟨v,fun _ => by rw [decode,hv]; rfl⟩
    · exact ⟨[],fun h => (hy h).elim⟩
  choose g hg using ex
  exact ⟨L,inferInstance,inferInstance,b,L.val,g,hg⟩

lemma findCert {legal : A → Bool}
    (le : ∀ m, legal m = true ↔ ReducedJointSplit.ValidityAux.Legal m)
    (a : K) (l : A) (hl : minpoly ℚ a = pol l) (q : P) (F : List P) :
    ∃ t, verify legal (l,q,F) t = true := by
  let Ω := AlgebraicClosure K
  let α := algebraMap K Ω a
  let W : Finset Ω := insert α ((q::F).toFinset.biUnion fun p =>
    insert (uni a p).leadingCoeff (uni a p).roots.toFinset)
  obtain ⟨L,fl,nl,b,e,g,hg⟩ := code_field W
  let s := g α
  have ha : decode b e s = algebraMap K Ω a := hg α (Finset.mem_insert_self _ _)
  obtain ⟨m,hmp⟩ := pol_surj (minpoly ℚ b)
  have hm := hmp.symm
  have hleg : legal m = true := by
    apply (le m).mpr
    change (pol m).Monic ∧ Irreducible (pol m)
    rw [hmp]
    exact ⟨minpoly.monic (Algebra.IsIntegral.isIntegral b),
      minpoly.irreducible (Algebra.IsIntegral.isIntegral b)⟩
  have hs : isZeroA m (substA s l) = true := by
    rw [decode_zero b e hm,algEval b e ha,val,← hl,minpoly.aeval,map_zero]
  let pack : P → Pack := fun p => (g (uni a p).leadingCoeff,(uni a p).roots.toList.map g)
  have ok (p : P) (hp : p ∈ q::F) : splitTest m s p (pack p) = true := by
    have mem : insert (uni a p).leadingCoeff (uni a p).roots.toFinset ⊆ W :=
      fun _ h => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨p,List.mem_toFinset.mpr hp,h⟩)
    apply (split_iff b e hm ha p _).mpr
    have hc := hg _ (mem (Finset.mem_insert_self _ _))
    have hr : (uni a p).roots.toList.map (decode b e ∘ g) = (uni a p).roots.toList := by
      refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
      intro y hy
      exact hg y (mem (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
        (Multiset.mem_toList.mp hy))))
    simp only [splitPoly,pack,List.map_map,hc,hr,Multiset.coe_toList]
    exact (IsAlgClosed.splits _).eq_prod_roots
  let rows : List Row := F.map (fun p => (p,pack p))
  refine ⟨(m,s,pack q,rows),?_⟩
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨hleg,hs⟩,ok q List.mem_cons_self⟩,by simp [rows,Function.comp_def]⟩,?_⟩
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  exact ok p (List.mem_cons_of_mem _ hp)
end IP
end

noncomputable section
namespace IP
open FieldSysCommon Computable

variable {U : Type} [Primcodable U]

lemma ifC {R : Type} [Primcodable R] {c : U → Bool} {f g : U → R}
    (hc : Computable c) (hf : Computable f) (hg : Computable g) :
    Computable fun u => if c u then f u else g u := by
  apply (Computable.cond hc hf hg).of_eq
  intro u
  cases c u <;> rfl

lemma weightC : Computable weight := by
  have h : Computable₂ (fun (_ : P) (p : (A × ℕ × ℕ) × ℕ) => p.1.2.1 + p.2) :=
    (Primrec.nat_add.to_comp.comp (fst.comp (snd.comp (fst.comp snd))) (snd.comp snd)).to₂
  exact foldC Computable.id (const 0) h
lemma numC : Computable num := by
  have h : Computable₂ (fun (_ : ℕ) (p : ℕ × A) => addA p.2 [1]) :=
    (addAC.comp (snd.comp snd) (const [1])).to₂
  exact Computable.nat_rec Computable.id (const []) h
lemma convertC : Computable₂ convertP := by
  have h : Computable₂ (fun (u : A × P) (p : A × ℕ × ℕ) => (substA u.1 p.1,p.2)) :=
    ((substAC.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂
  exact (mapC snd h).to₂
lemma factorsC : Computable₂ factors := by
  have h : Computable₂ (fun (u : A × Pack) (p : A × A) =>
      mulA (addA u.1 (mulA [-1] p.1)) p.2) :=
    (mulAC.comp (addAC.comp (fst.comp fst) (mulAC.comp (const [-1]) (fst.comp snd)))
      (snd.comp snd)).to₂
  exact (foldC (snd.comp snd) (fst.comp snd) h).to₂

lemma splitC {m s : U → A} {p : U → P} {z : U → Pack}
    (cm : Computable m) (cs : Computable s) (cp : Computable p) (cz : Computable z) :
    Computable fun u => splitTest (m u) (s u) (p u) (z u) := by
  have h : Computable₂ (fun (u : U) (n : ℕ) =>
      eqA (m u) (evalPolyA (convertP (s u) (p u)) (num n) []) (factors (num n) (z u))) :=
    (eqAC.comp ((cm.comp fst).pair
      ((evalPolyAC.comp ((numC.comp snd).pair (const []))
        ((convertC.comp cs cp).comp fst)).pair
        (factorsC.comp (numC.comp snd) (cz.comp fst))))).to₂
  exact allC (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
    (Primrec.nat_add.to_comp.comp (weightC.comp cp) (list_length.comp (snd.comp cz))))) h

lemma verifyC {legal : A → Bool} (cl : Computable legal) : Computable₂ (verify legal) := by
  have cm : Computable (fun u : Input × Trial => u.2.1) := fst.comp snd
  have cs : Computable (fun u : Input × Trial => u.2.2.1) := fst.comp (snd.comp snd)
  have cr : Computable (fun u : Input × Trial => u.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have cfirst : Computable (fun u : Input × Trial => u.2.2.2.2.map Prod.fst) :=
    mapC (g := fun _ w => w.1) cr (fst.comp snd).to₂
  have h : Computable₂ (fun (u : Input × Trial) (w : Row) =>
      splitTest u.2.1 u.2.2.1 w.1 w.2) :=
    (splitC (cm.comp fst) (cs.comp fst) (fst.comp snd) (snd.comp snd)).to₂
  have clq := splitC cm cs (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp snd)))
  exact (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp (cl.comp cm)
          (isZeroAC.comp cm (substAC.comp cs (fst.comp fst)))) clq)
      (Primrec.eq.decide.to_comp.comp cfirst (snd.comp (snd.comp fst))))
    (allC cr h)).to₂

lemma occC {m x : U → A} {l : U → List A}
    (cm : Computable m) (cx : Computable x) (cl : Computable l) :
    Computable fun u => occ (m u) (x u) (l u) := by
  have h : Computable₂ (fun (u : U) (p : A × ℕ) =>
      if eqA (m u) (x u) p.1 then p.2 + 1 else p.2) :=
    (ifC (eqAC.comp ((cm.comp fst).pair ((cx.comp fst).pair (fst.comp snd))))
      (Primrec.succ.to_comp.comp (snd.comp snd)) (snd.comp snd)).to₂
  exact foldC cl (const 0) h

lemma atPoleC {m : U → A} {q p : U → Pack} {x : U → Zed}
    (cm : Computable m) (cq : Computable q) (cp : Computable p) (cx : Computable x) :
    Computable fun u => atPole (m u) (q u) (p u) (x u) :=
  Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (isZeroAC.comp cm (fst.comp cp)))
    (ifC (fst.comp cx)
      (Primrec.nat_lt.decide.to_comp.comp (list_length.comp (snd.comp cq))
        (list_length.comp (snd.comp cp)))
      (Primrec.nat_lt.decide.to_comp.comp (occC cm (snd.comp cx) (snd.comp cp))
        (occC cm (snd.comp cx) (snd.comp cq))))

lemma andC {f g : U → Bool} (cf : Computable f) (cg : Computable g) :
    Computable fun u => f u && g u := Primrec.and.to_comp.comp cf cg
lemma notC {f : U → Bool} (cf : Computable f) :
    Computable fun u => !(f u) := Primrec.not.to_comp.comp cf

lemma orC {f g : U → Bool} (cf : Computable f) (cg : Computable g) :
    Computable fun u => f u || g u := Primrec.or.to_comp.comp cf cg
lemma equalC {m a b : U → A} (cm : Computable m) (ca : Computable a) (cb : Computable b) :
    Computable fun u => eqA (m u) (a u) (b u) :=
  (eqAC.comp (cm.pair (ca.pair cb))).of_eq fun _ => rfl
lemma sameC {m : U → A} {x y : U → Zed} (cm : Computable m)
    (cx : Computable x) (cy : Computable y) :
    Computable fun u => same (m u) (x u) (y u) := by
  unfold same
  have h1 : Computable (fun u => (x u).1) := fst.comp cx
  have h2 : Computable (fun u => (y u).1) := fst.comp cy
  have h3 : Computable (fun u => eqA (m u) (x u).2 (y u).2) :=
    equalC cm (snd.comp cx) (snd.comp cy)
  exact orC (andC h1 h2) (andC (andC (notC h1) (notC h2)) h3)

lemma poolC : Computable pool := by
  have h : Computable₂ (fun (_ : Pack) (x : A) => (false,x)) := ((const false).pair snd).to₂
  exact list_cons.comp (const (true,[])) (mapC snd h)
lemma hitC {m : U → A} {q : U → Pack} {l : U → List Row} {x : U → Zed}
    (cm : Computable m) (cq : Computable q) (cl : Computable l) (cx : Computable x) :
    Computable fun u => hit (m u) (q u) (l u) (x u) := by
  have h : Computable₂ (fun (u : U) (w : Row) => atPole (m u) (q u) w.2 (x u)) :=
    (atPoleC (cm.comp fst) (cq.comp fst) (snd.comp snd) (cx.comp fst)).to₂
  exact anyC cl h
end IP
end

noncomputable section
namespace IP
open FieldSysCommon Computable
variable {U : Type} [Primcodable U]

lemma tripleC {m : U → A} {q : U → Pack} {l : U → List Row} {x y z : U → Zed}
    (cm : Computable m) (cq : Computable q) (cl : Computable l) (cx : Computable x)
    (cy : Computable y) (cz : Computable z) :
    Computable fun u => hit (m u) (q u) (l u) (x u) && hit (m u) (q u) (l u) (y u) &&
      hit (m u) (q u) (l u) (z u) && !(same (m u) (x u) (y u)) &&
      !(same (m u) (x u) (z u)) && !(same (m u) (y u) (z u)) :=
  andC (andC (andC (andC (andC (hitC cm cq cl cx) (hitC cm cq cl cy))
    (hitC cm cq cl cz)) (notC (sameC cm cx cy))) (notC (sameC cm cx cz)))
    (notC (sameC cm cy cz))

lemma anyPair {f : U → List Zed} {g : U → Zed → Bool}
    (cf : Computable f) (cg : Computable (fun t : U × Zed => g t.1 t.2)) :
    Computable fun u => (f u).any (g u) :=
  anyC cf cg.to₂

lemma threeC {m : U → A} {q : U → Pack} {l : U → List Row}
    (cm : Computable m) (cq : Computable q) (cl : Computable l) :
    Computable fun u => three (m u) (q u) (l u) := by
  unfold three
  refine anyPair (poolC.comp cq) ?_
  refine anyPair (poolC.comp (cq.comp fst)) ?_
  refine anyPair (poolC.comp (cq.comp (fst.comp fst))) ?_
  exact tripleC (cm.comp (fst.comp (fst.comp fst))) (cq.comp (fst.comp (fst.comp fst)))
    (cl.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd
lemma answerC : Computable answer :=
  andC (notC (isZeroAC.comp fst (fst.comp (fst.comp (snd.comp snd)))))
    (threeC fst (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
end IP
end

noncomputable section
namespace IP
open FieldSysCommon Polynomial
open scoped Classical

lemma correct {legal : A → Bool}
    (le : ∀ m, legal m = true ↔ ReducedJointSplit.ValidityAux.Legal m)
    {K : Type} [Field K] [NumberField K] {a : K} {l : A} (hl : minpoly ℚ a = pol l)
    {q : P} {F : List P} {t : Trial} (ht : verify legal (l,q,F) t = true) :
    answer t = true ↔ uni a q ≠ 0 ∧ 3 ≤ (poles a q F).ncard := by
  rcases t with ⟨m,s,z,rows⟩
  simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := ht
  obtain ⟨L,fl,nl,b,e,hm,ha⟩ := realize le hl h1 h2
  have hq := (split_iff b e hm ha q z).mp h3
  have hf : ∀ w ∈ rows, uni a w.1 = splitPoly (decode b e) w.2 :=
    fun w hw => (split_iff b e hm ha _ _).mp (h5 w hw)
  have ne : uni a q ≠ 0 ↔ decode b e z.1 ≠ 0 := by rw [hq,split_ne]
  simp only [answer,Bool.and_eq_true,negB,decode_zero b e hm,ne]
  exact and_congr_right fun h => three_ok b e hm h hq h4 hf
end IP
end

theorem Conjectures.CenterManuscripts.IntegralPoleTest : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); let uni := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => (p.map (fun t => Polynomial.C (algebraMap K (AlgebraicClosure K) (val a t.1 * (0 : K)^t.2.2)) * (Polynomial.X : Polynomial (AlgebraicClosure K))^t.2.1)).sum; let many := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; let poles : Set (Option (AlgebraicClosure K)) := {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with | none => Q.natDegree < (uni a p).natDegree | some x => (uni a p).rootMultiplicity x < Q.rootMultiplicity x}; Q ≠ 0 ∧ 3 ≤ poles.ncard; (∃ g : A × P × List P →. Bool, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (q : P) (F : List P), ∃ b ∈ g (l,q,F), (b = true ↔ many a q F))) := by
  classical
  intro A P pol valid val Z B T S R O ev answer uni many
  obtain ⟨legal,hc,le⟩ := ReducedJointSplit.ValidityAux.legal_algorithm
  obtain ⟨f,cf,hf⟩ := FieldSysCommon.search (IP.verifyC hc)
  refine ⟨fun p => (f p).map IP.answer,cf.map (IP.answerC.comp Computable.snd).to₂,?_⟩
  intro K _ _ a l hl q F
  obtain ⟨t,ht,he⟩ := hf (l,q,F) (IP.findCert le a l hl.1 q F)
  refine ⟨_,Part.mem_map _ ht,(IP.correct le hl.1 he).trans ?_⟩
  dsimp only [many]
  refine Iff.of_eq (congrArg (fun s : Set (Option (AlgebraicClosure K)) => IP.uni a q ≠ 0 ∧ 3 ≤ s.ncard) ?_)
  ext x
  cases x <;> rfl
