import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.FamilySpec

namespace SelOrder.Places
noncomputable section
open scoped Classical Pointwise
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {H J : IntermediateField K (L K)} [NumberField J]
  [Normal K H] [Normal K J] {q D : ℕ} {c : Cand E H q}

private def coords (P : B E) : L K × L K := match P with
  | .zero => (0,0)
  | .some x y _ => (x,y)

omit [NumberField K] [NumberField J] [Normal K J] in
private theorem lift_pt (P : B E) (hx : (coords P).1 ∈ J) (hy : (coords P).2 ∈ J) :
    ∃ Q : Pts E J, embed E J.val Q = P := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    have h' := (Affine.baseChange_nonsingular E.toAffine J.val.injective
      ⟨x,hx⟩ ⟨y,hy⟩).mp h
    exact ⟨.some _ _ h',rfl⟩

theorem extend_pts (H : IntermediateField K (L K)) [NumberField H]
    {I : Type} [Finite I] (Q : I → B E) :
    ∃ J : IntermediateField K (L K), ∃ (_ : NumberField J) (_ : Normal K J) (_ : Normal ℚ J),
      H ≤ J ∧ ∀ i, ∃ P : Pts E J, embed E J.val P = Q i := by
  obtain ⟨a,l,ha,_⟩ := Build.presentation H
  let x := fun i => (coords (Q i)).1
  let y := fun i => (coords (Q i)).2
  let s : Set (L K) := insert (a : L K) (Set.range x ∪ Set.range y)
  have hs : s.Finite := ((Set.finite_range x).union (Set.finite_range y)).insert _
  obtain ⟨J,hJ,hn,h⟩ := Build.finiteCover s hs
  refine ⟨J,hJ,Normal.tower_top_of_normal ℚ K J,hn,?_,fun i => lift_pt _ ?_ ?_⟩
  · let b : J := ⟨a,h _ (Set.mem_insert _ _)⟩
    intro z hz
    obtain ⟨u,rfl⟩ := Build.read_surj ha z hz
    have t : readH a u = readH b u := by rw [Build.read_eq,Build.read_eq]
    rw [t]
    exact Build.read_mem _
  · exact h _ (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
  · exact h _ (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))

def twistPt (c : Cand E H q) (σ : G K) (P : B E) := act E σ P - rise E c σ

lemma twistPt_mul [NumberField H] (hc : coc E c) (σ τ : G K) (P : B E) :
    twistPt c (σ * τ) P = twistPt c σ (twistPt c τ P) := by
  have t : act E (σ * τ) P = act E σ (act E τ P) := by cases P <;> rfl
  unfold twistPt
  rw [rise_coc E hc,t,map_sub]
  abel

lemma twistPt_in (h : H ≤ J) (c : Cand E H q) (σ : G K) (P : Pts E J) :
    ∃ Q : Pts E J, embed E J.val Q = twistPt c σ (embed E J.val P) := by
  let i := IntermediateField.inclusion h
  refine ⟨Action E (res J σ) P - embed E i (c (res H σ)).val,?_⟩
  rw [twistPt,act_embed,map_sub,rise]
  congr 1
  unfold embed
  rw [Affine.Point.map_map]
  rfl

lemma twistPt_same (h : H ≤ J) (c : Cand E H q) (σ τ : G K) (e : res J σ = res J τ)
    (P : Pts E J) :
    twistPt c σ (embed E J.val P) = twistPt c τ (embed E J.val P) := by
  have t : res H σ = res H τ := by
    apply AlgEquiv.ext
    intro x
    let y : J := ⟨x,h x.property⟩
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply H σ x).trans
      (((AlgEquiv.restrictNormalHom_apply J σ y).symm.trans
        (congrArg J.val (congrFun (congrArg DFunLike.coe e) y))).trans
        ((AlgEquiv.restrictNormalHom_apply J τ y).trans
          (AlgEquiv.restrictNormalHom_apply H τ x).symm))
  rw [twistPt,twistPt,act_embed,act_embed,e,rise,rise,t]

end
end SelOrder.Places
