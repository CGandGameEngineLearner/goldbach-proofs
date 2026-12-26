import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Encoding
import Conjectures.CenterManuscripts.FieldPrimaryRank.Build

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X : Type} [Primcodable X]

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
variable {H : IntermediateField K (L K)} [NumberField H] {β : H}
variable {s : Input} {q m : ℕ} {gs : List A} {ps : List PtCode}

open Polynomial

def autos (t : Cert) : List A := listYes t.conj fun u => eqA t.h (subA u t.a0) t.a0
lemma autosC : Computable autos :=
  filterC (fst.comp (snd.comp snd)) (eqAC.comp ((fst.comp fst).pair
    ((subAC.comp snd (fst.comp (snd.comp fst))).pair (fst.comp (snd.comp fst))))).to₂

lemma keys_total [Normal ℚ H] {a : K} {l : A} (ha : valid a l) {t : Cert}
    (h : valid β t.h) (he : val β t.a0 = algebraMap K H a)
    (hc : (↑(t.conj.map (readH β)) : Multiset (L K)) = (pol t.h).aroots (L K)) :
    total (autos t) (Key β) := by
  have hs (u : A) : u ∈ autos t ↔ u ∈ t.conj ∧ val (val β u) t.a0 = val β t.a0 := by
    simp only [autos,listYes,List.mem_filter,eqA_iff β h.1,val_subA]
  constructor
  · intro u hu
    obtain ⟨hu,hfix⟩ := (hs u).mp hu
    have hz : readH β u ∈ (pol t.h).aroots (L K) := by
      rw [← hc,Multiset.mem_coe];exact List.mem_map_of_mem hu
    have hroot := (mem_aroots.mp hz).2
    rw [← h.1] at hroot
    have ee : aeval (val β u) (minpoly ℚ β) = 0 := by
      apply H.val.injective
      rw [h.1,map_zero]
      exact (via H.val.toRingHom _ _).trans (h.1 ▸ hroot)
    obtain ⟨φ,hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun x => ⟨IsIntegral.of_finite ℚ x,Normal.splits (inferInstance : Normal ℚ H) x⟩) ee
    have hv : φ (algebraMap K H a) = algebraMap K H a := by
      rw [← he]
      exact (val_map φ.toRingHom β t.a0).trans (by change val (φ β) _ = _;rw [hφ,hfix])
    have hK (k : K) : φ (algebraMap K H k) = algebraMap K H k := by
      obtain ⟨v,rfl⟩ := (show Function.Surjective (val a) from FieldRect.val_onto a ha.2) k
      rw [val_map]
      exact (val_map φ.toRingHom _ v).trans (congrArg (fun y => val y v) hv)
    let ψ : H →ₐ[K] H := { φ.toRingHom with commutes' := hK }
    exact ⟨AlgEquiv.ofBijective ψ φ.bijective,hφ.symm⟩
  intro σ
  have hz : H.val (σ β) ∈ (pol t.h).aroots (L K) := by
    rw [mem_aroots,← h.1]
    refine ⟨minpoly.ne_zero (IsIntegral.of_finite ℚ β),?_⟩
    let f := (H.val.comp σ.toAlgHom).toRingHom.toRatAlgHom
    change aeval (f β) _ = _
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  rw [← hc,Multiset.mem_coe,List.mem_map] at hz
  obtain ⟨u,hu,hee⟩ := hz
  have hu' : Key β u σ := H.val.injective hee
  refine ⟨u,(hs u).mpr ⟨hu,?_⟩,hu'⟩
  rw [← val_subA,transform hu',he,σ.commutes]

lemma ext_dec (p : PtCode) (P : Pts E H) :
    Dec β p P ↔ decodePt (readH β) p = coords (embed E H.val P) := by
  cases P with
  | zero =>
    change Dec β p 0 ↔ decodePt (readH β) p = coords (embed E H.val 0)
    rw [map_zero]
    cases p <;> simp [Dec,decodePt,show coords (0 : Pts E H) = none from rfl,
      show coords (0 : B E) = none from rfl]
  | some x y h =>
    cases p <;> simp [Dec,decodePt,coords,readH,embed,Affine.Point.map_some]

lemma pts_total [E.IsElliptic] {M : IntermediateField K (L K)} [NumberField M]
    (d : SplitData E q M H) (hp : covered E q (readH β) ps) :
    total ps (TDec (E:=E) (q:=q) β) := by
  obtain ⟨ts,_,ht,hp⟩ := hp
  constructor
  · intro p hp'
    have he : decodePt (readH β) p ∈ ts.map coords := by rw [← hp];exact List.mem_map_of_mem hp'
    obtain ⟨x,hx,e⟩ := List.mem_map.mp he
    have hz := (ht x).mp hx
    obtain ⟨y,hy⟩ := d.lift_division x ⟨0,by rw [hz,map_zero]⟩
    have hh : q • y = 0 := by
      apply Affine.Point.map_injective (W':=E.toAffine) H.val
      rw [map_nsmul,hy,hz,map_zero]
    exact ⟨⟨y,hh⟩,(ext_dec p y).mpr (by rw [embed,hy,e])⟩
  intro t
  have hz : embed E H.val t.val ∈ ts := by
    rw [ht,← map_nsmul,show q • t.val = 0 from t.property,map_zero]
  have he : coords (embed E H.val t.val) ∈ ps.map (decodePt (readH β)) := by
    rw [hp];exact List.mem_map_of_mem hz
  obtain ⟨p,hp',e⟩ := List.mem_map.mp he
  exact ⟨p,hp',(ext_dec p t.val).mpr e⟩
end Code
end Witness
end
end PRank
