import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildTable

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Polynomial Computable
namespace Build

def gen : A := [0,1]
lemma pol_gen : pol gen = X := by
  simp only [gen,pol_cons,show pol [] = 0 by simp [pol]]
  simp
lemma val_gen {F : Type} [Field F] [NumberField F] (b : F) : val b gen = b := by
  simp [val,pol_gen]
lemma pol_sub (x u : A) : pol (subA x u) = (pol u).comp (pol x) := by
  induction u with
  | nil => simp [subA,pol]
  | cons q u ih =>
    change pol (addA [q] (mulA (subA x u) x)) = _
    rw [pol_addA,pol_mulA,ih,pol_cons,pol_cons]
    simp [show pol [] = 0 by simp [pol]]
lemma pol_power (u : A) (n : ℕ) : pol (powA u n) = (pol u)^n := by
  induction n with
  | zero => simp [powA,pol]
  | succ n ih =>
    change pol (mulA (powA u n) u) = _
    rw [pol_mulA,ih,pow_succ]

def unity (m : ℕ) : A := DoubleCoset.minus (powA gen m) [1]
lemma unityC : Computable unity :=
  DoubleCoset.minusC.comp (powAC.comp (const gen) Computable.id) (const [1])

lemma pol_unity (m : ℕ) : pol (unity m) = X^m - Polynomial.C 1 := by
  rw [unity,DoubleCoset.minus,pol_addA,pol_mulA,pol_power,pol_gen,pol_cons,pol_cons]
  simp [show pol [] = 0 by simp [pol],sub_eq_add_neg,pol_gen]

def powerWord (m : ℕ) (u : List ℤ) : A :=
  subA (powA gen m) ((u++[1]).map fun z : ℤ => (z:ℚ))

lemma powerWordC : Computable₂ powerWord := by
  have hi : Computable fun t : ℕ × List ℤ => t.2 ++ [1] := list_append.comp snd (const [1])
  exact (subAC.comp (powAC.comp (const gen) fst)
    (mapC hi (RankPlane.int_rat.to_comp.comp snd).to₂)).to₂

lemma poly_int (u : List ℤ) :
    pol (u.map fun z : ℤ => (z:ℚ)) = (IntegralTest.zp u).map (algebraMap ℤ ℚ) := by
  induction u with
  | nil => simp [pol,IntegralTest.zp]
  | cons z u ih =>
    rw [List.map_cons,pol_cons,ih]
    simp [IntegralTest.zp]

lemma pol_powerWord (m : ℕ) (u : List ℤ) : pol (powerWord m u) =
    ((RankPlane.wordPoly u).map (algebraMap ℤ ℚ)).comp (X^m) := by
  rw [powerWord,pol_sub,pol_power,pol_gen,poly_int];rfl

lemma monic_word (u : List ℤ) : (RankPlane.wordPoly u).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one u.length
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [RankPlane.wordPoly,IntegralTest.coeffZ,List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp;omega)]
    rfl
  simp [RankPlane.wordPoly,IntegralTest.coeffZ,List.getD_eq_getElem?_getD]

def box (m n B : ℕ) : List A :=
  (RankPlane.tuples (RankPlane.alphabet B) n).map (powerWord m)

lemma boxC {X : Type} [Primcodable X] {m n b : X → ℕ}
    (hm : Computable m) (hn : Computable n) (hb : Computable b) :
    Computable fun x => box (m x) (n x) (b x) :=
  mapC (RankPlane.tuplesP.to_comp.comp (RankPlane.alphabetP.to_comp.comp hb) hn)
    (powerWordC.comp (hm.comp fst) snd).to₂

lemma monic_box {m : ℕ} (hm : 0 < m) (n B : ℕ) (u : A) (hu : u ∈ box m n B) :
    (pol u).Monic := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
  rw [pol_powerWord]
  exact ((monic_word w).map _).comp (monic_X.pow _) (by simp [hm.ne'])

lemma expC : Computable₂ (fun a n : ℕ => a^n) :=
  (RankPlane.expNat RankPlane.Pr.arg.left RankPlane.Pr.arg.right).alg.to₂

lemma boundC {X : Type} [Primcodable X] {m n s d : X → ℕ}
    (hm : Computable m) (hn : Computable n) (hs : Computable s) (hd : Computable d) :
    Computable fun x => coeffBound (n x) (m x) (s x) (d x) := by
  have hm2 := expC.comp (const 2) hn
  have mul := Primrec.nat_mul.to_comp
  have mid := mul.comp (mul.comp hm2 (Primrec.succ.to_comp.comp hd)) (expC.comp hs hn)
  exact mul.comp (expC.comp (Primrec.succ.to_comp.comp (expC.comp mid hm)) hn) hm2

end Build

end
end PRank
