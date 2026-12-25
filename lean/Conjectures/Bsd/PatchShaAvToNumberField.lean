import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.PatchShaAvToNumberField.M01Cohomology
import Conjectures.Bsd.PatchShaAvToNumberField.M02ShortWeierstrass
import Conjectures.Bsd.PatchShaAvToNumberField.M03EllipticProj
import Conjectures.Bsd.PatchShaAvToNumberField.M04PointExt
import Conjectures.Bsd.PatchShaAvToNumberField.M05BosmaLenstra
import Conjectures.Bsd.PatchShaAvToNumberField.M06EllipticGroup

/-!
Faithful bridge proving `Conjectures.Bsd.PatchShaFaithful.ShaAVToNumberFieldBridge`:
from `SAV.ShaFinite` (`SAV.afterBaseChange`), we deduce:
  1. `Conjectures.Bsd.BridgeShaMega.ShaAVAfterBaseChangeGap`,
  2. `Conjectures.Bsd.BridgeShaMega.FrozenShaNumberField.{0}`,
  3. `SAV.FiniteTateShafarevich`.

Attribution:
Module `M01Cohomology` adapts the degree-one continuous Galois cohomology comparison from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaCohomology.lean,
  OAI/NumberTheory/ShaAV/Comparator.lean, and
  OAI/NumberTheory/ShaAV/Statement/Restrict.lean.
Copyright 2026 The Formal Conjectures Authors; copied Mathlib portions
copyright (c) 2026 Edison Xie (Authors: Edison Xie, David Kurniadi Angdinata).
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Modified: adapted to toolchain 4.36.0 and extended across modules M02-M06 with an explicit
projective-closure abelian variety construction for elliptic curves over number fields via
the Bosma-Lenstra complete system of two bidegree-(2,2) addition laws.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaAvToNumberFieldProof

open CategoryTheory
open Conjectures.Bsd.PatchShaFaithful
open Conjectures.Bsd.BridgeShaMega

private lemma finite_geo_sha (hFin : SAV.FiniteTateShafarevich)
    (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Finite (nfSha (geoRep K E)) := by
  let E' : WeierstrassCurve.Affine K := (E.toShortNF • E).toAffine
  have hshort : E'.IsShortNF := E.toShortNF_spec
  have hEq : E' = shortCurve K E'.a₄ E'.a₆ := by
    ext
    · exact hshort.a₁
    · exact hshort.a₂
    · exact hshort.a₃
    · rfl
    · rfl
  have hΔ : 4 * E'.a₄ ^ 3 + 27 * E'.a₆ ^ 2 ≠ 0 := by
    have hE' : E'.IsElliptic := by
      change (E.toShortNF • E).IsElliptic
      infer_instance
    have hne : E'.Δ ≠ 0 := hE'.isUnit.ne_zero
    rw [hEq] at hne
    intro h0
    apply hne
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -16 * h0
  let iso1 : geoRep K E ≅ geoRep K E' := geoRepShortIso K E
  let iso2 : geoRep K E' ≅ geoRep K (shortCurve K E'.a₄ E'.a₆) :=
    eqToIso (congrArg (geoRep K) hEq)
  let iso3 : geoRep K (shortCurve K E'.a₄ E'.a₆) ≅
      (shortAbVar K E'.a₄ E'.a₆ hΔ).galoisRepresentation :=
    geoRep_iso_shortAbVar K E'.a₄ E'.a₆ hΔ
  have : Finite (nfSha (shortAbVar K E'.a₄ E'.a₆ hΔ).galoisRepresentation) :=
    hFin K (shortAbVar K E'.a₄ E'.a₆ hΔ)
  exact finite_nfSha_of_iso (iso1 ≪≫ iso2 ≪≫ iso3)

end Conjectures.Bsd.PatchShaAvToNumberFieldProof

theorem Conjectures.Bsd.PatchShaAvToNumberField : (Conjectures.Bsd.PatchShaFaithful.ShaAVToNumberFieldBridge) := by
  intro hSha
  have hFin : Conjectures.Bsd.PatchShaFaithful.SAV.FiniteTateShafarevich :=
    Conjectures.Bsd.PatchShaAvToNumberFieldProof.finiteTateShafarevich_of_shaFinite hSha
  refine ⟨?_, ?_, hFin⟩
  · refine ⟨fun _ K _ _ _ E _ _ => ?_⟩
    have hbase : E.baseChange K = E := WeierstrassCurve.map_id E
    refine ⟨K, inferInstance, inferInstance, inferInstance, Algebra.id K,
      Module.Finite.self K, IsGalois.self K, ?_, ?_, ?_⟩
    · rw [hbase]; infer_instance
    · rw [hbase]; infer_instance
    · change Finite (Conjectures.Bsd.PatchShaAvToNumberFieldProof.nfSha
        (Conjectures.Bsd.PatchShaAvToNumberFieldProof.geoRep K (E.baseChange K)))
      have : (E.baseChange K).IsElliptic := by rw [hbase]; infer_instance
      exact Conjectures.Bsd.PatchShaAvToNumberFieldProof.finite_geo_sha hFin K (E.baseChange K)
  · unfold Conjectures.Bsd.BridgeShaMega.FrozenShaNumberField
    intro K _ _ _ E _ _
    exact Conjectures.Bsd.PatchShaAvToNumberFieldProof.finite_geo_sha hFin K E
