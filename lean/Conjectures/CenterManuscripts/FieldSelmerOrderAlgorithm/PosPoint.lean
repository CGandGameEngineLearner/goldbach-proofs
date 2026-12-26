import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosSpec

namespace SelOrder.Pos
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness PRank.Build NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
  {m q D : ℕ} {β : H}

variable {J : IntermediateField K (L K)} [NumberField J]
  {a : K} {x : Input} {t j : Cert} {w : Code.Word} {u : A} {δ : J}
  {i : H →ₐ[K] J} {c : Cand E H q} {T : Ops}

abbrev tr (x : Input) (t : Cert) := translate t.h t.a0 x
abbrev baseSetup (β : H) (E : WeierstrassCurve K) (q : ℕ) (x : Input) (t : Cert) :=
  Code.Setup β E q (tr x t) (Code.autos t) t.points
abbrev extSetup (δ : J) (E : WeierstrassCurve K) (x : Input) (j : Cert) :=
  Code.Setup δ E 1 (tr x j) (Code.autos j) [none]

lemma ext_setup [Normal ℚ J] (ha : valid a x.1)
    (he : E = elliptic a x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (hd : valid δ j.h) (h0 : val δ j.a0 = algebraMap K J a)
    (hh : table T j.h j.h j.conj = true) : extSetup δ E x j := by
  have hm : (pol j.h).Monic := (RankPlane.legal_of hd).1
  have hv : T.Models j.h (readH δ) := (T.models δ hd).map J.val.toRingHom
  have hg := Code.keys_total ha hd h0 ((table_spec hv hm _).mp hh)
  refine ⟨hd,?_,hg,?_,?_⟩
  · subst E;exact val_curve (l:=x.1) h0 _ _ _ _ _ _
  · intro p hp;rw [List.mem_singleton] at hp;subst p
    exact ⟨⟨0,by change (1:ℕ) • (0 : Pts E J) = 0;rw [one_nsmul]⟩,rfl⟩
  · intro t
    have ht : (1:ℕ) • t.val = 0 := t.property
    rw [one_nsmul] at ht
    exact ⟨none,List.mem_singleton_self _,by unfold Code.TDec Code.Dec;rw [ht];rfl⟩

lemma recode_dec (h : val δ u = i β) {p : PtCode} {P : Pts E H} (hp : Code.Dec β p P) :
    Code.Dec δ (recode u p) (embed E i P) := by
  have hv (z : A) : val δ (subA u z) = i (val β z) := by
    rw [val_subA,h];exact (Code.val_map i.toRingHom β z).symm
  cases p <;> cases P <;> simp [Code.Dec,coords,decodePt] at hp
  · exact (congrArg coords (map_zero (embed E i))).symm
  · obtain ⟨rfl,rfl⟩ := hp
    simp [Code.Dec,recode,decodePt,coords,embed,Affine.Point.map_some,hv]

lemma encode_dec (hd : valid δ j.h) (P : Pts E J) : ∃ p : PtCode, Code.Dec δ p P := by
  have hv : Function.Surjective (val δ) := FieldRect.val_onto δ hd.2
  cases P with
  | zero => exact ⟨none,rfl⟩
  | some x y _ =>
    obtain ⟨u,rfl⟩ := hv x
    obtain ⟨v,rfl⟩ := hv y
    exact ⟨some (u,v),rfl⟩

lemma curve_pt [E.IsElliptic] (h : extSetup δ E x j) (p : PtCode) :
    Ops.onCurve (tr x j) p = true ↔ ∃ P : Pts E J, Code.Dec δ p P := by
  have : (E.toAffine.baseChange J).IsElliptic := by
    change (E.map (algebraMap K J)).IsElliptic;infer_instance
  exact ((Classical.choice ops).models δ h.pres).on_curve h.curve_eq p

end
end SelOrder.Pos
