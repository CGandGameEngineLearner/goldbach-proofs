import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildSmall

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open IntegralOrbit

variable {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    {M : IntermediateField K (L K)} [NumberField M] {μ : M} {T : Ops} {m : ℕ}

lemma small_exists (T : Ops) (ha : valid a l) (b c d e f : A)
    [(elliptic a b c d e f).IsElliptic] (hm : 2 ≤ m) :
    ∃ w : Data, small T (l,b,c,d,e,f) m w = true ∧
      ∃ M : IntermediateField K (L K), ∃ (_ : NumberField M) (μ : M), valid μ w.g := by
  let E := elliptic a b c d e f
  let U := tors E m
  have : Finite U := (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  obtain ⟨R,hR⟩ := auxiliary E m hm
  obtain ⟨M,hM,he,hR',hf⟩ := split_field (m:=m) U.subtype R (by omega)
  have : NumberField M := NumberField.of_module_finite K M
  have : IsAlgClosure M (L K) := closure M
  obtain ⟨μ,g,hg,hi⟩ := presentation M
  obtain ⟨x,hx⟩ := (show Function.Surjective (val μ) from FieldRect.val_onto μ hg.2)
    (algebraMap K M a)
  obtain ⟨D,hD⟩ := disc_exists T hg
  obtain ⟨xs,hxs⟩ := table_exists T hg (monic_unity hm) ((holds_unity hm).mpr (by
    intro y hy
    obtain ⟨z,hz⟩ := fixed_scalar (fun σ => hf σ y hy)
    exact hz ▸ z.property))
  let t := translate g x (l,b,c,d,e,f)
  have hw : curve (readH μ) t = E.toAffine.baseChange (L K) := read_curve hx g b c d e f
  have h : T.Models t.1 (readH μ) := (T.models μ hg).map M.val.toRingHom
  obtain ⟨ps,hps⟩ := points_exist h hw hm (fun Q => lift_point hg (he Q))
  obtain ⟨r,hr⟩ := lift_point hg hR'
  obtain ⟨s,hs⟩ := denom_exists T hg (needed T t r ps)
  refine ⟨((g,x),(D,s),r,ps,xs),?_,M,inferInstance,μ,hg⟩
  simp only [small,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨base_complete T ha hg hi hx,hD⟩,hxs⟩,
    (auxiliary_iff h hw).mpr ⟨R,hr,hR⟩⟩,hps⟩,hs⟩

def target (T : Ops) (w : Data) (m : ℕ) :=
  coeffBound (T.deg w.g) m w.s (w.d ^ T.deg w.g)

variable {H : IntermediateField K (L K)} {w : Data}

lemma small_base {t : Input} (hs : small T t m w = true) :
    baseCheck T t.1 w.g w.a = true := by
  simp only [small,Bool.and_eq_true] at hs
  exact hs.1.1.1.1.1

lemma small_sound {b c d e f : A} [(elliptic a b c d e f).IsElliptic] (hm : 2 ≤ m)
    (hs : small T (l,b,c,d,e,f) m w = true) (hg : valid μ w.g)
    (hx : val μ w.a = algebraMap K M a) (hMH : M ≤ H)
    (hroot : Roots H m (T.deg w.g) (target T w m)) :
    Nonempty (SplitData (elliptic a b c d e f) m M H) ∧
    covered (elliptic a b c d e f) m (readH μ) w.ps := by
  let t := translate w.g w.a (l,b,c,d,e,f)
  let E := elliptic a b c d e f
  have hw : curve (readH μ) t = E.toAffine.baseChange (L K) := read_curve hx _ b c d e f
  have hw' : curve (val μ) t = E.toAffine.baseChange M := val_curve hx _ b c d e f
  have h : T.Models t.1 (readH μ) := (T.models μ hg).map M.val.toRingHom
  simp only [small,Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨hbase,hD⟩,hxs⟩,hr⟩,hps⟩,hs⟩ := hs
  obtain ⟨R,hr,hR⟩ := (auxiliary_iff h hw).mp hr
  have hpt := cover_points h hw hm hps
  refine ⟨⟨⟨hm,hMH,R,T.deg w.g,w.d ^ T.deg w.g,w.s,((denom_iff hg).mp hs).1,?_,
    discr_bound hg (base_sound hg hbase).1 hD,?_,fix_point hr,
    (holds_unity hm).mp (holds_of_table hg (monic_unity hm) hxs),
    regular hg hw' hw hpt hr hR hs,hroot⟩⟩,hpt⟩
  · rw [T.deg_eq]; exact (RankPlane.dim_eq hg).le
  intro Q hQ
  obtain ⟨P,_,hP⟩ := hpt.code hQ
  exact fix_point hP

end Build

end
end PRank
