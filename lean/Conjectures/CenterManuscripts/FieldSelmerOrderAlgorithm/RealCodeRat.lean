import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealCodeSpec

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

open Conjectures.CenterManuscripts FieldSysCommon Computable PRank.Build

variable {X : Type} [Primcodable X]

private theorem raw_num : Computable Rat.num := by
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp .fst) .snd
  have ct : PrimrecRel fun q : ℚ => fun p : Raw => mkRatSafe p = q ∧ good p :=
    (Primrec.eq.comp (primrec_mkRatSafe.comp .snd) .fst).and (cg.comp .snd)
  obtain ⟨f,hf,e⟩ := search ct.decide.to_comp
  refine (hf.map (fst.comp snd).to₂).of_eq_tot ?_
  intro q
  obtain ⟨p,hp,h⟩ := e q ⟨(q.num,q.den),decide_eq_true ⟨mkRatSafe_rat q,q.pos,q.reduced⟩⟩
  obtain ⟨he,hg⟩ := of_decide_eq_true h
  change q.num ∈ (f q).map Prod.fst
  rw [show q.num = p.1 by rw [← he]; exact mkRatSafe_num hg]
  exact Part.mem_map _ hp

private theorem ilt : PrimrecPred (fun x : ℤ => x < 0) := by
  apply primrec_int_isNeg.of_eq
  intro x
  cases x with
  | ofNat n => rw [int_encode_ofNat,Int.ofNat_eq_natCast];omega
  | negSucc n => rw [int_encode_negSucc];omega

theorem neg_rat : Computable (fun q : ℚ => decide (q < 0)) :=
  (ilt.decide.to_comp.comp raw_num).of_eq fun q => by simp [Rat.num_neg]

theorem pos_rat : Computable (fun q : ℚ => decide (0 < q)) :=
  (ilt.decide.to_comp.comp (primrec_int_neg.to_comp.comp raw_num)).of_eq fun q =>
    by simp [Rat.num_pos]

theorem eval_rat : Computable₂ (fun q : ℚ => fun l : A => Polynomial.eval q (pol l)) := by
  let f (q : ℚ) (l : A) : ℚ := l.foldr (fun a b => a+b*q) 0
  have hf : Computable₂ f :=
    foldC snd (const 0) (qadd.comp (fst.comp snd) (qmul.comp (snd.comp snd) (fst.comp fst))).to₂
  apply (show Computable (fun x : ℚ × A => f x.1 x.2) from hf).of_eq
  rintro ⟨q,l⟩
  change f q l = Polynomial.eval q (pol l)
  induction l with
  | nil => simp [f,pol]
  | cons a l ih =>
    change a + f q l * q = _
    rw [ih, pol_cons]
    simp

end RealSel
end
