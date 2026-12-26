import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildField

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Polynomial Computable
namespace Build
variable {F : Type} [Field F] [CharZero F] {T : Ops} {l : A} {v : A → F}

def numA (i : ℕ) : A := [i]
lemma numAC : Computable numA := by
  have hc : Primrec (fun i : ℕ => (i:ℚ)) :=
    (RankPlane.int_rat.comp primrec_int_ofNat).of_eq fun i => by simp
  exact list_cons.comp hc.to_comp (const [])

omit [CharZero F] in
lemma numVal (h : T.Models l v) (i : ℕ) : v (numA i) = (i:F) := by
  simp [numA,h.lit]

lemma substitute (h : T.Models l v) (x u : A) : v (subA x u) = aeval (v x) (pol u) := by
  induction u with
  | nil => simp [subA,h.nil,pol]
  | cons q u ih =>
    change v (addA [q] (mulA (subA x u) x)) = _
    rw [h.add,h.mul,h.lit,ih,pol_cons,map_add,map_mul,aeval_X,aeval_C];simp

def prodDiff (x : A) (xs : List A) : A :=
  xs.foldr (fun y t => mulA (DoubleCoset.minus x y) t) [1]

lemma prodDiffC : Computable₂ prodDiff := by
  have h : Computable (fun t : (A × List A) × A × A =>
      mulA (DoubleCoset.minus t.1.1 t.2.1) t.2.2) :=
    mulAC.comp (DoubleCoset.minusC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)
  refine (foldC snd (const [1]) h.to₂).of_eq ?_
  intro; simp only [prodDiff]

omit [CharZero F] in
lemma prodDiff_val (h : T.Models l v) (x : A) (xs : List A) :
    v (prodDiff x xs) = (xs.map fun y => v x - v y).prod := by
  induction xs with
  | nil => simp [prodDiff,h.lit]
  | cons y ys ih =>
    change v (mulA _ (prodDiff x ys)) = _
    rw [h.mul,h.sub,ih,List.map_cons,List.prod_cons]

/-- Check a full splitting, including multiplicity, by polynomial interpolation. -/
def table (T : Ops) (l u : A) (xs : List A) :=
  decide (xs.length = T.deg u) &&
    (List.range (xs.length+1)).all fun i =>
      eqA l (subA (numA i) u) (prodDiff (numA i) xs)

lemma tableC {X : Type} [Primcodable X] (T : Ops)
    {l u : X → A} {xs : X → List A} (hl : Computable l) (hu : Computable u) (hx : Computable xs) :
    Computable fun x => table T (l x) (u x) (xs x) := by
  have len := list_length.comp hx
  have h1 := (Primrec.eq.comp (Primrec.fst (α:=ℕ) (β:=ℕ)) Primrec.snd).decide.to_comp.comp
    (len.pair (T.degC.comp hu))
  have h2 := Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp len)
  have t : Computable (fun p : X × ℕ => numA p.2) := numAC.comp snd
  have h3 := eqAC.comp ((hl.comp fst).pair ((subAC.comp t (hu.comp fst)).pair
    (prodDiffC.comp t (hx.comp fst))))
  refine (Primrec.and.to_comp.comp h1 (allC h2 h3.to₂)).of_eq ?_
  intro; simp only [table]

lemma table_spec [IsAlgClosed F] (h : T.Models l v) {u : A} (hu : (pol u).Monic)
    (xs : List A) :
    table T l u xs = true ↔ (↑(xs.map v) : Multiset F) = (pol u).aroots F := by
  let p := (pol u).map (algebraMap ℚ F)
  let roots : Multiset F := xs.map v
  let q := (roots.map fun y => X - Polynomial.C y).prod
  have hp : p.natDegree = (pol u).natDegree := hu.natDegree_map _
  have hq : q.natDegree = xs.length := by
    rw [show q = _ from rfl,natDegree_multiset_prod_X_sub_C_eq_card]
    simp [roots]
  have hv (i : ℕ) : v (prodDiff (numA i) xs) = q.eval (i:F) := by
    rw [prodDiff_val h,numVal h]
    unfold q
    rw [eval_multiset_prod,Multiset.map_map]
    simp [roots,Function.comp_def]
  have he (i : ℕ) : v (subA (numA i) u) = p.eval (i:F) := by
    rw [substitute h,numVal h,eval_map_algebraMap]
  simp only [table,Bool.and_eq_true,decide_eq_true_eq,T.deg_eq,List.all_eq_true,
    List.mem_range,h.eq,hv,he]
  change _ ↔ roots = p.roots
  constructor
  · rintro ⟨hd,hg⟩
    have he : p = q := eq_of_natDegree_lt_card_of_eval_eq p q
      (f:=fun i : Fin (xs.length+1) => (i.val:F))
      (fun _ _ he => Fin.ext (Nat.cast_injective he))
      (fun i => hg _ i.isLt) (by simp [hp,hq,hd])
    rw [he]
    exact (roots_multiset_prod_X_sub_C _).symm
  intro hs
  have hh := IsAlgClosed.splits p
  have hcard := hh.natDegree_eq_card_roots
  rw [← hs] at hcard
  have he : p = q := by
    unfold q
    rw [hs]
    exact hh.eq_prod_roots_of_monic (hu.map _)
  exact ⟨by simpa [hp,roots] using hcard.symm,fun _ _ => by rw [he]⟩

end Build

end
end PRank
