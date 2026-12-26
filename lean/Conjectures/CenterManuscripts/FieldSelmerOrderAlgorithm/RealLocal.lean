import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealHalf
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealPlace

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

open InfinitePlace Completion

variable {v : InfinitePlace K}

abbrev locAct (E : WeierstrassCurve K) (s : G v.Completion) :
    Pts E (L v.Completion) →+ Pts E (L v.Completion) :=
  Affine.Point.map (W':=E.toAffine) s.toAlgHom

theorem loc_inv (E : WeierstrassCurve K) {s : G v.Completion} (hs : s ≠ 1)
    (P : Pts E (L v.Completion)) : locAct E s (locAct E s P) = P := by
  change embed E (s.toAlgHom.restrictScalars K)
    (embed E (s.toAlgHom.restrictScalars K) P) = P
  have he : (s.toAlgHom.restrictScalars K).comp (s.toAlgHom.restrictScalars K) =
      AlgHom.id K (L v.Completion) := AlgHom.ext fun x => DFunLike.congr_fun (res_sq hs) x
  rw [embed,Affine.Point.map_map,he]
  cases P <;> rfl

theorem loc_half (E : WeierstrassCurve K) [E.IsElliptic] {s : G v.Completion} (hs : s ≠ 1)
    (P : Pts E (L v.Completion)) (hp : locAct E s P = P) (n : ℕ) :
    ∃ Q, locAct E s Q = Q ∧ (2^n : ℕ) • Q = 2 • P := by
  let e := ringEquivRealOfIsReal (real_only hs)
  letI := (e.toRingHom.comp (algebraMap K v.Completion)).toAlgebra
  let j : ℝ →ₐ[K] L v.Completion :=
    { (algebraMap v.Completion (L v.Completion)).comp e.symm.toRingHom with
      commutes' := fun a => by
        change algebraMap _ _ (e.symm (e (algebraMap K v.Completion a))) = _
        rw [e.symm_apply_apply]
        exact (IsScalarTower.algebraMap_apply K v.Completion _ a).symm }
  have hfix (x) : s (j x) = j x := s.commutes _
  have hdesc (x) (hx : s x = x) : ∃ a, j a = x := by
    obtain ⟨u,hu⟩ := fixed_scalar hs hx
    refine ⟨e u,?_⟩
    change algebraMap v.Completion (L v.Completion) (e.symm (e u)) = x
    rwa [e.symm_apply_apply]
  have hP : ∃ R, embed E j R = P := by
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      have hh : s x = x ∧ s y = y := Affine.Point.some.inj hp
      obtain ⟨a,rfl⟩ := hdesc x hh.1
      obtain ⟨b,rfl⟩ := hdesc y hh.2
      have he := (E.toAffine.baseChange_nonsingular j.injective a b).mp h
      exact ⟨Affine.Point.some a b he,rfl⟩
  obtain ⟨R,rfl⟩ := hP
  haveI : (E.baseChange ℝ).IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
      E.isUnit_Δ.map (algebraMap K ℝ)⟩
  obtain ⟨Q,hQ⟩ := real_div (E.baseChange ℝ) R n
  refine ⟨embed E j Q,?_,?_⟩
  · change embed E (s.toAlgHom.restrictScalars K) (embed E j Q) = _
    have he : (s.toAlgHom.restrictScalars K).comp j = j := AlgHom.ext hfix
    rw [embed,embed,Affine.Point.map_map,he]
  · change (2^n : ℕ) • Q = 2 • R at hQ
    rw [← map_nsmul,hQ,map_nsmul]

end RealSel
end
