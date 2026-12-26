import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealCodeRat

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

open Conjectures.CenterManuscripts FieldSysCommon Computable PRank.Build

variable {X : Type} [Primcodable X]

variable {K : Type} [Field K] [NumberField K] {H : IntermediateField K (L K)}
  [NumberField H] {β : H} {l x : A} {σ : GalH K H}

abbrev PosData := A × A × ℚ × ℚ

def minCheck (T : Ops) (l y p : A) : Bool :=
  T.legal p && isZeroA l (subA y p)

def checkPos (T : Ops) (l x : A) (t : PosData) : Bool :=
  eqA l (subA x t.1) t.1 &&
    minCheck T l t.1 t.2.1 &&
    decide (2 * T.deg t.2.1 = T.deg l) &&
    !eqA l x [0,1] &&
    decide (Polynomial.eval t.2.2.1 (pol t.2.1) < 0) &&
    decide (0 < Polynomial.eval t.2.2.2 (pol t.2.1))

theorem minCheckC (T : Ops) {l y p : X → A}
    (hl : Computable l) (hy : Computable y) (hp : Computable p) :
    Computable (fun a => minCheck T (l a) (y a) (p a)) :=
  Primrec.and.to_comp.comp (T.legalC.comp hp) (isZeroAC.comp hl (subAC.comp hy hp))

theorem minCheck_iff (T : Ops) (hl : valid β l) (y p : A) :
    minCheck T l y p = true ↔ pol p = minpoly ℚ (val β y) := by
  rw [minCheck,Bool.and_eq_true,T.legal_iff,isZeroA_iff β hl.1,val_subA]
  constructor
  · rintro ⟨hp,hv⟩
    exact minpoly.eq_of_irreducible_of_monic (p:=pol p) hp.2 hv hp.1
  intro h
  have hi := Algebra.IsIntegral.isIntegral (R:=ℚ) (val β y)
  change ((pol p).Monic ∧ Irreducible (pol p)) ∧ Polynomial.aeval (val β y) (pol p) = 0
  rw [h]
  exact ⟨⟨minpoly.monic hi,minpoly.irreducible hi⟩,minpoly.aeval _ _⟩

theorem checkPosC (T : Ops) {l x : X → A} {t : X → PosData}
    (hl : Computable l) (hx : Computable x) (ht : Computable t) :
    Computable (fun a => checkPos T (l a) (x a) (t a)) := by
  have y := fst.comp ht
  have p := fst.comp (snd.comp ht)
  have r := snd.comp (snd.comp ht)
  have he := eqAC.comp (hl.pair ((subAC.comp hx y).pair y))
  have h1 := Primrec.and.to_comp.comp he (minCheckC T hl y p)
  have h2 := Primrec.and.to_comp.comp h1
    (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (const 2) (T.degC.comp p)) (T.degC.comp hl))
  have h3 := Primrec.and.to_comp.comp h2
    (Primrec.not.to_comp.comp (eqAC.comp (hl.pair (hx.pair (const [0,1])))))
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp h3 (neg_rat.comp (eval_rat.comp (fst.comp r) p)))
    (pos_rat.comp (eval_rat.comp (snd.comp r) p))

lemma var_val (β : H) : val β [0,1] = β := by
  rw [val_cons,val_single]
  simp

lemma id_key (hl : valid β l) (hx : Code.Key β x σ) :
    eqA l x [0,1] = true ↔ σ = 1 := by
  rw [eqA_iff β hl.1,var_val]
  exact ⟨fun h => Code.key_unique hl hx h,fun h => by simpa [h] using (show val β x = σ β from hx)⟩

theorem checkPos_iff (T : Ops) (hl : valid β l) (hx : Code.Key β x σ) :
    (∃ t, checkPos T l x t = true) ↔ Pos σ := by
  have hd : T.deg l = Module.finrank ℚ H := (T.deg_eq _).trans (RankPlane.dim_eq hl).symm
  have spec (y p : A) (a b : ℚ) : checkPos T l x (y,p,a,b) = true ↔
      ((((σ (val β y) = val β y ∧ pol p = minpoly ℚ (val β y)) ∧
      2 * (pol p).natDegree = Module.finrank ℚ H) ∧ σ ≠ 1) ∧
      Polynomial.eval a (pol p) < 0) ∧ 0 < Polynomial.eval b (pol p) := by
    simp only [checkPos,Bool.and_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,Ne,id_key hl hx,minCheck_iff T hl,
      hd,T.deg_eq,decide_eq_true_eq]
    rw [eqA_iff β hl.1,Code.transform hx]
  constructor
  · rintro ⟨⟨y,p,a,b⟩,hc⟩
    obtain ⟨⟨⟨⟨⟨he,hm⟩,hdeg⟩,hn⟩,ha⟩,hb⟩ := (spec _ _ _ _).mp hc
    rw [hm] at hdeg ha hb
    exact ⟨_,he,hdeg,hn,a,b,ha,hb⟩
  · rintro ⟨u,hu,hd',hn,a,b,ha,hb⟩
    obtain ⟨y,rfl⟩ := (show Function.Surjective (val β) from FieldRect.val_onto β hl.2) u
    obtain ⟨p,hp⟩ := FieldRect.pol_onto (minpoly ℚ (val β y))
    change pol p = _ at hp
    refine ⟨(y,p,a,b),(spec _ _ _ _).mpr ?_⟩
    rw [hp]
    exact ⟨⟨⟨⟨⟨hu,rfl⟩,hd'⟩,hn⟩,ha⟩,hb⟩

variable {E : WeierstrassCurve K} {s : Input} {q : ℕ} {gs : List A} {ps : List PtCode}
  {w : Code.Word} {c : Cand E H q}

open PRank.Witness.Code

def quick (T : Ops) (s : Input) (gs : List A) (ps : List PtCode) (w : Word) (x : A) : Bool :=
  !eqA s.1 (subA x x) [0,1] ||
    ps.any fun p => eqPt s.1 (subPt T s (recode x p) p) (fetch s gs w x)

theorem quickC (T : Ops) {s : X → Input} {gs : X → List A} {ps : X → List PtCode}
    {w : X → Word} {x : X → A} (hs : Computable s) (hg : Computable gs)
    (hp : Computable ps) (hw : Computable w) (hx : Computable x) :
    Computable (fun a => quick T (s a) (gs a) (ps a) (w a) (x a)) := by
  unfold quick
  have h1 := Primrec.not.to_comp.comp
    (eqAC.comp ((fst.comp hs).pair ((subAC.comp hx hx).pair (const ([0,1] : A)))))
  refine Primrec.or.to_comp.comp h1 ?_
  apply anyC hp
  unfold Computable₂
  dsimp only
  exact eqC (hs.comp fst)
    (subPtC T (hs.comp fst) (recodeC.comp (hx.comp fst) snd) snd)
    ((fetchC hs hg hw hx).comp fst)

theorem quick_iff (T : Ops) (h : Setup β E q s gs ps)
    (hw : read β s gs w c) (hx : Key β x σ) :
    quick T s gs ps w x = true ↔ σ*σ ≠ 1 ∨
      ∃ t : Tors E H q, Action E σ t.val - t.val = (c σ).val := by
  have hk : Key β (subA x x) (σ*σ) := (transform hx x).trans (congrArg σ hx)
  rw [quick,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,id_key h.pres hk]
  apply or_congr Iff.rfl
  apply h.pts.any
  intro p t ht
  exact dec_eq h (dec_sub T h (dec_acted hx ht) ht) (hw _ _ hx)

end RealSel
end
