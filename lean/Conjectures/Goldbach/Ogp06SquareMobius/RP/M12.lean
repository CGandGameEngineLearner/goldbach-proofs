import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ClassGroup.Basic
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M11

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M12.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
open WeierstrassCurve TauCeti TauCeti.Isogeny
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Compare
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
section Geo
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
theorem exists_intertwiner_of_stableW {p : ℕ} [Fact p.Prime] [ExpChar F p] (W W' : WeierstrassCurve F)
    [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ)
    (α : EndFW W) (hα : ∀ P ∈ geomKer φ, act α P ∈ geomKer φ) :
    ∃ β : EndFW W', β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  set Φ : Hom W.toAffine W'.toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom W'.toAffine W.toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id W.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id W'.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hΩ : ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := by
    intro h
    haveI : CharP F p := (TauCeti.CompatE.expChar_prime_iff F (Fact.out : p.Prime)).1 ‹_›
    have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F _).injective p
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm
  have hker : ∀ P : EPts W', ℓ • P = 0 →
      endAct W' (Φ.comp (α.comp Ψ)) P = 0 := by
    intro P hP
    rw [endAct_apply, ← Hom.pointMapHom_apply]
    change act (Φ.comp (α.comp Ψ)) P = 0
    rw [RamanujanPetersson.act_comp, RamanujanPetersson.act_comp]
    have h1 : act Ψ P ∈ geomKer φ := by
      show act (Hom.ofIsogeny φ) (act Ψ P) = 0
      rw [← hΦ, ← RamanujanPetersson.act_comp, hΦΨ, RamanujanPetersson.act_nsmul, RamanujanPetersson.act_id, hP]
    have h2 := hα _ h1
    exact h2
  obtain ⟨β, hβ⟩ := exists_eq_nsmul_of_torsion_pointMap_eq_zero W' ℓ hΩ
    (Φ.comp (α.comp Ψ)) hker
  refine ⟨β, ?_⟩
  have h1 : ℓ • (β.comp Φ) = ℓ • (Φ.comp α) := by
    rw [← Hom.nsmul_comp, ← hβ, Hom.comp_assoc, Hom.comp_assoc α Ψ Φ, hΨΦ, Hom.comp_nsmul,
      Hom.comp_id, Hom.comp_nsmul]
  have h2 : ℓ • (β.comp Φ - Φ.comp α) = 0 := by rw [smul_sub, h1, sub_self]
  exact sub_eq_zero.1 (RamanujanPetersson.eq_zero_of_nsmul_eq_zero hℓ.ne_zero h2)
end Geo
section GF
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
  [DecidableEq (AlgebraicClosure (GaloisField p n))] [ExpChar (GaloisField p n) p]
include hn in
theorem compare_dataW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p) (hWy : W'.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) :
    ∃ (ω ω' : FractionRing (OrdinaryEnd hW)) (a c a' c' u1 v1 u2 v2 : ℤ),
      c.natAbs = endIndexW W ∧ c'.natAbs = endIndexW W' ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω = 0 → A = 0 ∧ B = 0) ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω' = 0 → A = 0 ∧ B = 0) ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω' ∧
      (a : FractionRing (OrdinaryEnd hW)) + c * ω = a' + c' * ω' ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω' = u1 + v1 * ω ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω = u2 + v2 * ω' ∧
      (EndStableW W (geomKer φ) ↔ ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') := by
  classical
  obtain ⟨ι, hιinj, hιf, hιfrob⟩ := exists_endEmbedding_volc W W' hW φ
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endDataW p n hn W hW
  obtain ⟨a', c', s', m', ω0', hb', hω0', hπ0', hc'⟩ := exists_endDataW p n hn W' hWy
  set K := FractionRing (OrdinaryEnd hW) with hK
  set e : OrdinaryEnd hW →+* K := algebraMap (OrdinaryEnd hW) K with he
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set εy := OrdinaryEnd.ringEquiv hWy with hεy
  have heinj : Function.Injective e := IsFractionRing.injective (OrdinaryEnd hW) K
  set J : OrdinaryEnd hWy →+* K := ι.comp εy.toRingHom with hJ
  have hJinj : Function.Injective J := hιinj.comp εy.injective
  have hcX : ∀ u v : ℤ, e (coordMap ω0 (u, v)) = (u : K) + v * e ω0 := by
    intro u v; simp [coordMap]
  have hcY : ∀ u v : ℤ, J (coordMap ω0' (u, v)) = (u : K) + v * J ω0' := by
    intro u v; simp [coordMap]
  have hindX : ∀ A B : ℤ, (A : K) + B * e ω0 = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0 (A, B) = coordMap ω0 (0, 0) := by
      apply heinj
      rw [hcX, hcX]; simpa using h
    have := hb.1 this
    simpa using this
  have hindY : ∀ A B : ℤ, (A : K) + B * J ω0' = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0' (A, B) = coordMap ω0' (0, 0) := by
      apply hJinj
      rw [hcY, hcY]; simpa using h
    have := hb'.1 this
    simpa using this
  have hπ : (a : K) + c * e ω0 = a' + c' * J ω0' := by
    have h1 : e (εx.symm (frobEnd_volc W)) = (a : K) + c * e ω0 := by
      rw [hπ0]; simp only [map_add, map_mul, map_intCast]
    have h2 : ι (frobEnd_volc W') = (a' : K) + c' * J ω0' := by
      have : ι (frobEnd_volc W') = J (εy.symm (frobEnd_volc W')) := by
        show ι (frobEnd_volc W') = ι (εy (εy.symm (frobEnd_volc W')))
        rw [εy.apply_symm_apply]
      rw [this, hπ0']; simp only [map_add, map_mul, map_intCast]
    have hfr : ι (frobEnd_volc W') = e (εx.symm (frobEnd_volc W)) := hιfrob
    rw [← h1, ← hfr, h2]
  set Φ : Hom W.toAffine W'.toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom W'.toAffine W.toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id W.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id W'.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hℓ0 : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hιf' : ∀ β, e (εx.symm (Ψ.comp (β.comp Φ))) = (ℓ : K) * ι β := by
    intro β; rw [hιf β, hφ]
  have hcoY : ∀ β : EndFW W', ∃ u v : ℤ, ι β = (u : K) + v * J ω0' := by
    intro β
    obtain ⟨⟨u, v⟩, hz⟩ := hb'.2 (εy.symm β)
    refine ⟨u, v, ?_⟩
    have : ι β = J (εy.symm β) := by
      show ι β = ι (εy (εy.symm β))
      rw [εy.apply_symm_apply]
    rw [this, ← hz, hcY]
  have hcoX : ∀ z : OrdinaryEnd hW, ∃ u v : ℤ, e z = (u : K) + v * e ω0 := by
    intro z
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 z
    exact ⟨u, v, by rw [← hz, hcX]⟩
  obtain ⟨u1, v1, h1⟩ : ∃ u1 v1 : ℤ, (ℓ : K) * J ω0' = u1 + v1 * e ω0 := by
    obtain ⟨u, v, h⟩ := hcoX (εx.symm (Ψ.comp ((εy ω0').comp Φ)))
    refine ⟨u, v, ?_⟩
    rw [← h, hιf']
    rfl
  have hα0 : εx.symm (εx ω0) = ω0 := by simp
  obtain ⟨u2, v2, h2⟩ : ∃ u2 v2 : ℤ, (ℓ : K) * e ω0 = u2 + v2 * J ω0' := by
    set β1 : EndFW W' := Φ.comp ((εx ω0).comp Ψ) with hβ1
    have hT : Ψ.comp (β1.comp Φ) = (ℓ * ℓ) • (εx ω0) := by
      simp only [hβ1, Hom.comp_assoc]
      rw [← Hom.comp_assoc Ψ Φ, hΨΦ, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id,
        smul_smul]
    have h3 : (ℓ : K) * ι β1 = (ℓ : K) * ((ℓ : K) * e ω0) := by
      rw [← hιf' β1, hT]
      rw [map_nsmul, map_nsmul, hα0, nsmul_eq_mul]
      push_cast; ring
    obtain ⟨u, v, h⟩ := hcoY β1
    refine ⟨u, v, ?_⟩
    rw [← h]
    exact (mul_left_cancel₀ hℓ0 h3).symm
  have hintX : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (e ω0) := by
    letI : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hW)).isIntegral ω0).map e.toIntAlgHom
  have hintY : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (J ω0') := by
    letI : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hWy)).isIntegral ω0').map J.toIntAlgHom
  refine ⟨e ω0, J ω0', a, c, a', c', u1, v1, u2, v2, hc, hc', hindX, hindY, hintX, hintY, hπ, h1, h2,
    ?_, ?_⟩
  · intro hst
    obtain ⟨β2, hβ2⟩ := exists_intertwiner_of_stableW (p := p) W W' φ ℓ hℓ hℓp hφ (εx ω0)
      (fun P hP => hst _ P hP)
    have hT : Ψ.comp (β2.comp Φ) = ℓ • (εx ω0) := by
      rw [hβ2, ← Hom.comp_assoc, hΨΦ, Hom.nsmul_comp, Hom.id_comp]
    have h3 : (ℓ : K) * ι β2 = (ℓ : K) * e ω0 := by
      rw [← hιf' β2, hT, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    obtain ⟨u, v, h⟩ := hcoY β2
    exact ⟨u, v, by rw [← h]; exact (mul_left_cancel₀ hℓ0 h3).symm⟩
  · rintro ⟨u3, v3, h3⟩ α P hP
    set β3 : EndFW W' := εy (coordMap ω0' (u3, v3)) with hβ3
    have hιβ3 : ι β3 = e ω0 := by
      have : ι β3 = J (coordMap ω0' (u3, v3)) := rfl
      rw [this, hcY, h3]
    have hT : Ψ.comp (β3.comp Φ) = ℓ • (εx ω0) := by
      apply εx.symm.injective
      apply heinj
      rw [hιf' β3, hιβ3, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    have hX : β3.comp Φ = Φ.comp (εx ω0) := by
      have h4 : Φ.comp (Ψ.comp (β3.comp Φ)) = Φ.comp (ℓ • (εx ω0)) := by rw [hT]
      rw [← Hom.comp_assoc, hΦΨ, Hom.nsmul_comp, Hom.id_comp, Hom.comp_nsmul] at h4
      have h5 : ℓ • (β3.comp Φ - Φ.comp (εx ω0)) = 0 := by
        rw [smul_sub, h4, sub_self]
      exact sub_eq_zero.1 (RamanujanPetersson.eq_zero_of_nsmul_eq_zero hℓ.ne_zero h5)
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    have hid : εx.symm (Hom.id W.toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    have hα : α = u • Hom.id W.toAffine + v • εx ω0 := by
      apply εx.symm.injective
      rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
      simp [coordMap]
    have hcomm : Φ.comp α = (u • Hom.id W'.toAffine + v • β3).comp Φ := by
      rw [hα, Hom.comp_add, Hom.comp_zsmul, Hom.comp_zsmul, Hom.comp_id, Hom.add_comp,
        Hom.zsmul_comp, Hom.zsmul_comp, Hom.id_comp, hX]
    have hPker : act Φ P = 0 := by
      have := hP
      simpa [geomKer, hΦ] using this
    show act α P ∈ geomKer φ
    have : act Φ (act α P) = 0 := by
      rw [← RamanujanPetersson.act_comp, hcomm, RamanujanPetersson.act_comp, hPker, map_zero]
    simpa [geomKer, hΦ] using this
theorem isOrdinary_of_isogenyW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) :
    W'.IsOrdinary p := by
  rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace] at hW ⊢
  rw [← traceFrob_eq_frobeniusTrace] at hW ⊢
  rwa [traceFrob_eq_of_isogeny_volc W W' φ]
include hn in
theorem endIndex_dvd_of_stableW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hstab : EndStableW W (geomKer φ)) :
    endIndexW W ∣ endIndexW W' ∧ endIndexW W' ∣ ℓ * endIndexW W := by
  have hWy := isOrdinary_of_isogenyW p n W W' hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2, hiff⟩ :=
    compare_dataW p n hn W W' hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_mem hℓ hind hind' hπ h1 h2 (hiff.1 hstab)
include hn in
theorem endIndex_eq_of_unstableW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hns : ¬ EndStableW W (geomKer φ)) :
    ℓ * endIndexW W' = endIndexW W := by
  have hWy := isOrdinary_of_isogenyW p n W W' hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2, hiff⟩ :=
    compare_dataW p n hn W W' hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_not_mem hℓ hint hint' hind hind' hπ h1 h2 (fun h => hns (hiff.2 h))
end GF
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.UpGeom
section
noncomputable section
namespace RamanujanPeterssonGeneral.Up
open RamanujanPetersson RamanujanPetersson.Up
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
theorem intCombW {G : Type*} [AddCommGroup G] (x y : G) (u v r : ℤ) :
    u • x + v • y = (u+v*r) • x + v • (y-r • x) := by
  simp [add_smul, smul_sub, mul_smul]
theorem absZeroW (T : Type*) [AddCommGroup T] (a : ℤ) : a • (0:T) = 0 := by simp
theorem scaleZeroW (W : WeierstrassCurve F) [W.IsElliptic] (a : ℤ) :
    a • (0 : GeomPt W) = 0 := absZeroW (GeomPt W) a
theorem intCombTwoW (W : WeierstrassCurve F) [W.IsElliptic] (Q : GeomPt W) (u v : ℤ) :
    u • Q + v • Q = (u+v) • Q := (add_smul u v Q).symm
theorem torsion_genW {p : ℕ} [Fact p.Prime] [ExpChar F p] (W : WeierstrassCurve F)
    [W.IsElliptic] (hW : W.IsOrdinary p) (N : ℕ) (hN0 : 0 < N)
    (hNp : N.Coprime p) (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω)) (r : ℤ) :
    ∃ P : GeomPt W, (N : ℤ) • P = 0 ∧
      ∀ z : GeomPt W, (N : ℤ) • z = 0 →
        ∃ a b : ℤ, z = a • P +
          b • (actEnd W ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) P := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion_volc W hW N hN0 hNp
  refine ⟨P, by simpa using hP, fun z hz => ?_⟩
  obtain ⟨α, hα⟩ := hgen z (by simpa using hz)
  obtain ⟨⟨u, v⟩, huv⟩ := hb.2 ((OrdinaryEnd.ringEquiv hW).symm α)
  set ε := OrdinaryEnd.ringEquiv hW with hε
  have hαe : α = (u : Hom W.toAffine W.toAffine) +
      (v : Hom W.toAffine W.toAffine) * ε ω := by
    have : α = ε (ε.symm α) := (ε.apply_symm_apply α).symm
    rw [this, ← huv]
    simp [coordMap]
  have hz : z = actEnd W α P := by
    rw [← hα]; exact (Hom.pointMapHom_apply _ _).symm
  refine ⟨u + v * r, v, ?_⟩
  rw [hz, hαe, map_add, map_mul, map_intCast, map_intCast, map_sub, map_intCast]
  rw [end_comb_apply, end_sub_apply]
  exact intCombW P _ u v r
set_option maxHeartbeats 900000 in
theorem gamma_sqW {p : ℕ} [Fact p.Prime] [ExpChar F p] (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ω : OrdinaryEnd hW) (s m r : ℤ)
    (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW)) (z : GeomPt W) :
    (actEnd W ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _)))
        ((actEnd W ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) z) =
      (s - 2 * r) • (actEnd W ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) z -
        (r ^ 2 - s * r + m) • z := by
  set ε := OrdinaryEnd.ringEquiv hW with hε
  have hrel0 : (ω - (r : OrdinaryEnd hW)) * (ω - (r : OrdinaryEnd hW)) =
      ((s - 2 * r : ℤ) : OrdinaryEnd hW) * (ω - (r : OrdinaryEnd hW)) -
        ((r ^ 2 - s * r + m : ℤ) : OrdinaryEnd hW) := by
    push_cast
    linear_combination hω
  have hrel := congrArg ε hrel0
  simp only [map_mul, map_sub, map_intCast] at hrel
  have hact := congrArg (fun T => actEnd W T z) hrel
  simp only [map_mul, map_sub, map_intCast] at hact
  rw [map_sub, map_intCast]
  set G := actEnd W (ε ω) - (r : AddMonoid.End (GeomPt W)) with hG
  have h1 : (G * G) z = G (G z) := rfl
  have h2 : (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt W)) * G) z =
      (s - 2 * r) • G z := by
    show ((s - 2 * r : ℤ) : AddMonoid.End (GeomPt W)) (G z) = _
    rw [AddMonoid.End.intCast_apply]
  have h3 : (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt W)) * G -
      ((r ^ 2 - s * r + m : ℤ) : AddMonoid.End (GeomPt W))) z =
      (s - 2 * r) • G z - (r ^ 2 - s * r + m) • z := by
    show (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt W)) * G) z -
      ((r ^ 2 - s * r + m : ℤ) : AddMonoid.End (GeomPt W)) z = _
    rw [h2, AddMonoid.End.intCast_apply]
  rw [← h1, hact, h3]
theorem exists_stable_line_coreW {p : ℕ} [Fact p.Prime] [CharP F p] [ExpChar F p]
    (W : WeierstrassCurve F) [W.IsElliptic] (hW : W.IsOrdinary p) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω))
    (s m r c d : ℤ) (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW))
    (hc : s - 2 * r = ℓ * c) (hd : r ^ 2 - s * r + m = (ℓ : ℤ) ^ 2 * d) :
    ∃ G : AddSubgroup (GeomPt W), Nat.card G = ℓ ∧ EndStableW W G := by
  classical
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨P, hP, hgen⟩ := torsion_genW W hW ℓ hℓ.pos hcop ω hb r
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = actEnd W ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom W.toAffine W.toAffine)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = γ P := ⟨_, rfl⟩
  have hℓQ : (ℓ : ℤ) • Q = 0 := by
    rw [hQ, ← map_zsmul, hP, map_zero]
  have hγQ : γ Q = 0 := by
    have h := gamma_sqW W hW ω s m r hω P
    rw [← hγ, ← hQ, hc, hd] at h
    rw [h, mul_comm (ℓ : ℤ) c, mul_smul, hℓQ]
    have : ((ℓ : ℤ) ^ 2 * d) • P = 0 := by
      rw [show ((ℓ : ℤ) ^ 2 * d) = ((ℓ : ℤ) * d) * ℓ by ring, mul_smul, hP, scaleZeroW W]
    rw [this, scaleZeroW W, sub_zero]
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hsub : tors W ℓ ≤ AddSubgroup.zmultiples P := by
      intro z hz
      obtain ⟨a, b, rfl⟩ := hgen z (mem_tors.1 hz)
      rw [← hγ, ← hQ, hQ0, scaleZeroW W, add_zero]
      exact AddSubgroup.zsmul_mem_zmultiples P a
    have h4 : Nat.card (tors W ℓ) = ℓ ^ 2 :=
      card_tors W ℓ (fun h => hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm)
    haveI : Finite (tors W ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [h4]; exact pow_ne_zero 2 hℓ.ne_zero)
    have hfin : IsOfFinAddOrder P := by
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      exact ⟨ℓ, hℓ.pos, by simpa using hP⟩
    haveI : Finite (AddSubgroup.zmultiples P) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples]; exact (hfin.addOrderOf_pos).ne')
    have h1 : Nat.card (tors W ℓ) ≤ Nat.card (AddSubgroup.zmultiples P) :=
      Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub) (AddSubgroup.inclusion_injective hsub)
    have h2 : Nat.card (AddSubgroup.zmultiples P) = addOrderOf P := Nat.card_zmultiples P
    have h3 : addOrderOf P ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using hP)
    have := Nat.le_of_dvd hℓ.pos h3
    rw [h4, h2] at h1
    nlinarith [hℓ.two_le]
  refine ⟨AddSubgroup.zmultiples Q, ?_, ?_⟩
  · rw [Nat.card_zmultiples]
    exact addOrderOf_eq_prime (by simpa using hℓQ) hQne
  · intro α P' hP'
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hP'
    obtain ⟨⟨u, v⟩, huv⟩ := hb.2 ((OrdinaryEnd.ringEquiv hW).symm α)
    have hαe : α = (u : Hom W.toAffine W.toAffine) +
        (v : Hom W.toAffine W.toAffine) *
          OrdinaryEnd.ringEquiv hW ω := by
      have : α = OrdinaryEnd.ringEquiv hW ((OrdinaryEnd.ringEquiv hW).symm α) :=
        ((OrdinaryEnd.ringEquiv hW).apply_symm_apply α).symm
      rw [this, ← huv]
      simp [coordMap]
    have hωQ : actEnd W (OrdinaryEnd.ringEquiv hW ω) Q = r • Q := by
      have : actEnd W (OrdinaryEnd.ringEquiv hW ω) =
          γ + (r : AddMonoid.End (GeomPt W)) := by
        rw [hγ, map_sub, map_intCast]; abel
      rw [this]
      show γ Q + (r : AddMonoid.End (GeomPt W)) Q = _
      rw [hγQ, zero_add, AddMonoid.End.intCast_apply]
    show act α (k • Q) ∈ AddSubgroup.zmultiples Q
    have hactQ : act α Q = actEnd W α Q := rfl
    rw [map_zsmul (act α) k Q, hactQ, hαe, map_add, map_mul, map_intCast, map_intCast]
    rw [end_comb_apply, hωQ, smul_smul]
    rw [intCombTwoW W, smul_smul]
    exact AddSubgroup.zsmul_mem_zmultiples Q _
end RamanujanPeterssonGeneral.Up
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.UpMain
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
theorem pointOutsideOgp {T : Type*} [AddCommGroup T] (A B : AddSubgroup T)
    {l : ℕ} (hl : l.Prime) (ha : Nat.card A = l^2) (hb : Nat.card B = l) :
    ∃ x ∈ A, x ∉ B := by
  have : Finite B := Nat.finite_of_card_ne_zero (hb ▸ hl.ne_zero)
  by_contra h
  have r : A ≤ B := fun x e => by by_contra m; exact h ⟨x,e,m⟩
  have c := Nat.card_le_card_of_injective (AddSubgroup.inclusion r)
      (AddSubgroup.inclusion_injective r)
  rw [ha,hb] at c
  nlinarith [hl.two_le]
set_option maxHeartbeats 1200000 in
theorem endIndex_eq_mul_coreW (hn : 1 ≤ n) (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (φ : Isogeny W.toAffine W'.toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStableW W (geomKer φ))
    (hdiv : endIndexW W ∣ endIndexW W' ∧ endIndexW W' ∣ ℓ * endIndexW W)
    (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω)) (s m r c d : ℤ)
    (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW))
    (hdisc : (endIndexW W : ℤ) ^ 2 * (4 * m - s ^ 2) =
      4 * (p : ℤ) ^ n - traceFrob W ^ 2)
    (hc : s - 2 * r = ℓ * c) (hd : r ^ 2 - s * r + m = (ℓ : ℤ) ^ 2 * d) :
    endIndexW W' = ℓ * endIndexW W := by
  classical
  by_contra hne
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hWy := isOrdinary_of_isogenyW p n W W' hW φ
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndexW_spec p n hn W hpt
  have heq : endIndexW W' = endIndexW W := by
    obtain ⟨j, hj⟩ := hdiv.1
    obtain ⟨k, hk⟩ := hdiv.2
    have hj' : j ∣ ℓ := by
      have : endIndexW W * j ∣ endIndexW W * ℓ := by rw [← hj, mul_comm]; exact hdiv.2
      exact (Nat.mul_dvd_mul_iff_left hpos).1 this
    rcases (Nat.dvd_prime hℓ).1 hj' with h1 | h1
    · rw [hj, h1, mul_one]
    · exfalso; apply hne; rw [hj, h1, mul_comm]
  obtain ⟨ω', s', m', huniq', hω', hdisc'⟩ := exists_basis_endW p n hn W' hWy
  have htr : traceFrob W' = traceFrob W :=
    traceFrob_eq_of_isogeny_volc W W' φ
  have hΔ : 4 * m - s ^ 2 = 4 * m' - s' ^ 2 := by
    have h1 : (endIndexW W : ℤ) ^ 2 * (4 * m' - s' ^ 2) =
        4 * (p : ℤ) ^ n - traceFrob W ^ 2 := by
      rw [← heq, ← htr]; exact hdisc'
    have hne : (endIndexW W : ℤ) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (hdisc.trans h1.symm)
  set Φ : Hom W.toAffine W'.toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom W'.toAffine W.toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id W.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id W'.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  obtain ⟨β0, hβ0⟩ := exists_intertwiner_of_stableW (p := p) W W' φ ℓ hℓ hℓp hφ
    (OrdinaryEnd.ringEquiv hW ω) (fun P hP => hstab _ P hP)
  have hωrel : (OrdinaryEnd.ringEquiv hW ω).comp (OrdinaryEnd.ringEquiv hW ω) =
      s • OrdinaryEnd.ringEquiv hW ω - m • Hom.id W.toAffine := by
    have h1 := congrArg (OrdinaryEnd.ringEquiv hW) hω
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    rw [pow_two, Hom.mul_def, ← zsmul_eq_mul] at h1
    have e2 : ((m : ℤ) : Hom W.toAffine W.toAffine) =
        m • Hom.id W.toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2] at h1
    exact h1
  obtain ⟨hΨβ, hββ⟩ := Up.hom_relations ℓ hℓ.ne_zero Φ Ψ hΨΦ hΦΨ _ β0 hβ0 s m hωrel
  obtain ⟨B0, hB0def⟩ : ∃ B0, B0 = (OrdinaryEnd.ringEquiv hWy).symm β0 := ⟨_, rfl⟩
  have hεB0 : OrdinaryEnd.ringEquiv hWy B0 = β0 := by rw [hB0def]; simp
  have hB0sq : B0 ^ 2 = (s : OrdinaryEnd hWy) * B0 - (m : OrdinaryEnd hWy) := by
    apply (OrdinaryEnd.ringEquiv hWy).injective
    simp only [map_pow, map_sub, map_mul, map_intCast, hεB0]
    rw [pow_two, Hom.mul_def, hββ, ← zsmul_eq_mul]
    have e2 : ((m : ℤ) : Hom W'.toAffine W'.toAffine) =
        m • Hom.id W'.toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2]
  obtain ⟨⟨u3, v3⟩, hB0u⟩ := (huniq' B0).exists
  have hbB0 : Function.Bijective (coordMap B0) :=
    Up.coordMap_bijective_of_disc ω' B0 s' m' s m hω' hB0sq hΔ huniq' u3 v3 hB0u
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  have hcop2 : (ℓ ^ 2).Coprime p := Nat.Coprime.pow_left 2 hcop
  obtain ⟨P, hP, hgenP⟩ := Up.torsion_genW W hW (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 ω hb r
  obtain ⟨Q, hQ, hgenQ⟩ := Up.torsion_genW W' hWy (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 B0 hbB0 r
  have hnp : ¬ p ∣ ℓ ^ 2 := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop2.symm
  have hcardX : Nat.card (Up.tors W (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  have hcardY : Nat.card (Up.tors W' (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  haveI hfinX : Finite (Up.tors W (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardX]; exact pow_ne_zero 4 hℓ.ne_zero)
  haveI hfinY : Finite (Up.tors W' (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardY]; exact pow_ne_zero 4 hℓ.ne_zero)
  have hkX : ∀ z : Up.tors W (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  have hkY : ∀ z : Up.tors W' (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  obtain ⟨gx, hgx⟩ : ∃ g, g = actEnd W ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom W.toAffine W.toAffine)) := ⟨_, rfl⟩
  obtain ⟨gy, hgy⟩ : ∃ g, g = actEnd W' ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom W'.toAffine W'.toAffine)) := ⟨_, rfl⟩
  have hγx : ∀ z : Up.tors W (ℓ ^ 2),
      Up.restrictTors gx (ℓ ^ 2) (Up.restrictTors gx (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gx (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sqW W hW ω s m r hω z.1
    rw [← hgx, hc, hd] at this
    exact this
  have hγy : ∀ z : Up.tors W' (ℓ ^ 2),
      Up.restrictTors gy (ℓ ^ 2) (Up.restrictTors gy (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gy (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sqW W' hWy B0 s m r hB0sq z.1
    rw [← hgy, hc, hd] at this
    exact this
  have hPmem : P ∈ Up.tors W (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hP)
  have hQmem : Q ∈ Up.tors W' (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hQ)
  have hPc : ∀ z : Up.tors W (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨P, hPmem⟩ : Up.tors W (ℓ ^ 2)) +
        b • Up.restrictTors gx (ℓ ^ 2) ⟨P, hPmem⟩ := by
    intro z
    obtain ⟨a, b, hab⟩ := hgenP z.1 (by simpa using Up.mem_tors.1 z.2)
    refine ⟨a, b, Subtype.ext ?_⟩
    show z.1 = a • P + b • gx P
    rw [hgx]; exact hab
  have hQc : ∀ z : Up.tors W' (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨Q, hQmem⟩ : Up.tors W' (ℓ ^ 2)) +
        b • Up.restrictTors gy (ℓ ^ 2) ⟨Q, hQmem⟩ := by
    intro z
    obtain ⟨a, b, hab⟩ := hgenQ z.1 (by simpa using Up.mem_tors.1 z.2)
    refine ⟨a, b, Subtype.ext ?_⟩
    show z.1 = a • Q + b • gy Q
    rw [hgy]; exact hab
  have hcastd : ∀ {W : WeierstrassCurve (GaloisField p n)} [W.IsElliptic] (k : ℤ),
      (k : Hom W.toAffine W.toAffine) = k • Hom.id W.toAffine := fun k => by
    rw [← Hom.one_def, zsmul_one]
  have hcommΦ : Φ.comp ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom W.toAffine W.toAffine)) =
      ((OrdinaryEnd.ringEquiv hWy B0) -
        (r : Hom W'.toAffine W'.toAffine)).comp Φ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hβ0, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hcommΨ : Ψ.comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom W'.toAffine W'.toAffine)) =
      ((OrdinaryEnd.ringEquiv hW ω) -
        (r : Hom W.toAffine W.toAffine)).comp Ψ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hΨβ, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hΦpt : ∀ z : GeomPt W, act Φ (gx z) = gy (act Φ z) := by
    intro z
    have h1 := RamanujanPetersson.act_comp Φ (OrdinaryEnd.ringEquiv hW ω -
      (r : Hom W.toAffine W.toAffine)) z
    have h2 := RamanujanPetersson.act_comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom W'.toAffine W'.toAffine)) Φ z
    rw [hcommΦ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨpt : ∀ z : GeomPt W', act Ψ (gy z) = gx (act Ψ z) := by
    intro z
    have h1 := RamanujanPetersson.act_comp Ψ (OrdinaryEnd.ringEquiv hWy B0 -
      (r : Hom W'.toAffine W'.toAffine)) z
    have h2 := RamanujanPetersson.act_comp ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom W.toAffine W.toAffine)) Ψ z
    rw [hcommΨ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨΦpt : ∀ z : GeomPt W, act Ψ (act Φ z) = (ℓ : ℤ) • z := by
    intro z
    rw [← RamanujanPetersson.act_comp, hΨΦ]
    show (actEnd W (ℓ • Hom.id W.toAffine)) z = _
    rw [← Hom.one_def, map_nsmul, map_one]
    exact (AddMonoidHom.smul_apply ℓ (1 : AddMonoid.End (GeomPt W)) z).trans
      (Nat.cast_smul_eq_nsmul ℤ ℓ z).symm
  have hΦtors : ∀ z ∈ Up.tors W (ℓ ^ 2), act Φ z ∈ Up.tors W' (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hΨtors : ∀ z ∈ Up.tors W' (ℓ ^ 2), act Ψ z ∈ Up.tors W (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hGfin : Finite (geomKer φ) := Nat.finite_of_card_ne_zero (by rw [hker]; exact hℓ.ne_zero)
  have hGmem : ∀ g, g ∈ geomKer φ ↔ act Φ g = 0 := fun g => by
    simp [geomKer, hΦ]
  have hGtors : ∀ g ∈ geomKer φ, (ℓ : ℤ) • g = 0 := by
    intro g hg
    rw [← hΨΦpt, (hGmem g).1 hg, map_zero]
  have hGtors2 : ∀ g ∈ geomKer φ, g ∈ Up.tors W (ℓ ^ 2) := by
    intro g hg
    rw [Up.mem_tors]
    push_cast
    rw [pow_two, mul_smul, hGtors g hg, Up.scaleZeroW W]
  have hg : ∃ g : Up.tors W (ℓ ^ 2), g ≠ 0 ∧
      Up.restrictTors (act Φ) (ℓ ^ 2) g = 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : geomKer φ = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      by_contra hne
      have h0 : Up.restrictTors (act Φ) (ℓ ^ 2) ⟨g, hGtors2 g hg⟩ = 0 :=
        Subtype.ext ((hGmem g).1 hg)
      have hne' : (⟨g, hGtors2 g hg⟩ : Up.tors W (ℓ ^ 2)) ≠ 0 := by
        intro h; apply hne; have := congrArg Subtype.val h; simpa using this
      exact hcon _ hne' h0
    rw [hbot] at hker
    simp at hker
    exact hℓ.one_lt.ne' hker.symm
  have hh : ∃ h : Up.tors W' (ℓ ^ 2), h ≠ 0 ∧
      Up.restrictTors (act Ψ) (ℓ ^ 2) h = 0 := by
    have hcardℓ : Nat.card (Up.tors W ℓ) = ℓ ^ 2 :=
      Up.card_tors _ _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop.symm)
    haveI : Finite (Up.tors W ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [hcardℓ]; exact pow_ne_zero 2 hℓ.ne_zero)
    obtain ⟨e, he, heG⟩ := pointOutsideOgp (Up.tors W ℓ) (geomKer φ) hℓ hcardℓ hker
    have heℓ : (ℓ : ℤ) • e = 0 := Up.mem_tors.1 he
    have hΦe : act Φ e ≠ 0 := fun h => heG ((hGmem e).2 h)
    have hmem : act Φ e ∈ Up.tors W' (ℓ ^ 2) := by
      rw [Up.mem_tors, ← map_zsmul]
      push_cast
      rw [pow_two, mul_smul, heℓ, Up.scaleZeroW W, map_zero]
    refine ⟨⟨act Φ e, hmem⟩, fun h => hΦe (by simpa using congrArg Subtype.val h), ?_⟩
    apply Subtype.ext
    show act Ψ (act Φ e) = 0
    rw [hΨΦpt, heℓ]
  exact Up.up_contradiction ℓ hℓ c d hcardX hcardY hkX hkY
    (Up.restrictTors gx (ℓ ^ 2)) (Up.restrictTors gy (ℓ ^ 2)) hγx hγy
    ⟨P, hPmem⟩ ⟨Q, hQmem⟩ hPc hQc (Up.restrictTors (act Φ) (ℓ ^ 2))
    (Up.restrictTors (act Ψ) (ℓ ^ 2))
    (fun z => Subtype.ext (hΦpt z.1)) (fun z => Subtype.ext (hΨpt z.1))
    (fun z => Subtype.ext (hΨΦpt z.1)) hg hh
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Lines
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
def UpCondW (W : WeierstrassCurve (GaloisField p n)) (ℓ : ℕ) : Prop :=
  ((ℓ * endIndexW W : ℕ) : ℤ) ^ 2 ∣ 4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob W ^ 2 ∧
    IsDiscMod ((4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob W ^ 2) /
      ((ℓ * endIndexW W : ℕ) : ℤ) ^ 2)
theorem exists_endStable_lineW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCondW W ℓ) :
    ∃ G : AddSubgroup (GeomPt W), Nat.card G = ℓ ∧ EndStableW W G := by
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endW p n hn W hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndexW_spec p n hn W hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndexW W) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact Up.exists_stable_line_coreW W hW ℓ hℓ hℓp ω hb s m r c d hω hc hd
theorem endIndex_eq_mul_of_endStableW (hn : 1 ≤ n) (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCondW W ℓ)
    (φ : Isogeny W.toAffine W'.toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStableW W (geomKer φ)) :
    endIndexW W' = ℓ * endIndexW W := by
  have hdiv := endIndex_dvd_of_stableW p n hn W W' hW φ ℓ hℓ hℓp hφ hstab
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endW p n hn W hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndexW_spec p n hn W hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndexW W) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact endIndex_eq_mul_coreW hn W W' hW ℓ hℓ hℓp φ hφ hker hstab hdiv ω hb s m r c d hω hdisc hc hd
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Unstable
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
open scoped WeierstrassCurve
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
theorem exists_unstable_lineW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndexW W) :
    ∃ G : AddSubgroup (GeomPt W), Nat.card G = ℓ ∧
      (∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny W.toAffine)) P ∈ G) ∧ ¬ EndStableW W G := by
  classical
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion_volc W hW ℓ hℓ.pos hcop
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endDataW p n hn W hW
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set α0 : EndFW W := εx ω0 with hα0def
  have hα0 : εx.symm α0 = ω0 := by simp [hα0def]
  have hℓc : (ℓ : ℤ) ∣ c := by
    have : ℓ ∣ c.natAbs := hc ▸ hdvd
    exact Int.natCast_dvd.2 this
  let S : Set (GeomPt W) := {Q | (ℓ : ℤ) • Q = 0}
  have hΩ : (((ℓ : ℤ)) : AlgebraicClosure (GaloisField p n)) ≠ 0 := by
    intro h
    haveI : CharP (GaloisField p n) p := (TauCeti.CompatE.expChar_prime_iff _ (Fact.out : p.Prime)).1 ‹_›
    haveI : CharP (AlgebraicClosure (GaloisField p n)) p :=
      charP_of_injective_algebraMap (algebraMap (GaloisField p n) _).injective p
    have h' : ((ℓ : ℕ) : AlgebraicClosure (GaloisField p n)) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure (GaloisField p n)) p] at h'
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h').symm
  have hScard : Nat.card S = ℓ ^ 2 := by
    have h := WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero
      (W⁄(AlgebraicClosure (GaloisField p n))).toAffine (n := (ℓ : ℤ)) hΩ
    rw [Int.natAbs_natCast] at h
    exact h
  have hSle : ∀ H : AddSubgroup (GeomPt W), Finite H →
      (∀ Q ∈ S, Q ∈ H) → ℓ ^ 2 ≤ Nat.card H := by
    intro H hH hSH
    rw [← hScard]
    haveI := hH
    exact Nat.card_le_card_of_injective (fun Q : S => (⟨Q.1, hSH Q.1 Q.2⟩ : H))
      (fun Q Q' h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h')
  have hα : ∀ α : EndFW W, ∃ u v : ℤ, α = u • Hom.id W.toAffine + v • α0 := by
    intro α
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    refine ⟨u, v, ?_⟩
    have hid : εx.symm (Hom.id W.toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    apply εx.symm.injective
    rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
    simp [coordMap]
  have hSgen : ∀ Q ∈ S, ∃ α : EndFW W, act α P = Q := by
    intro Q hQ
    have hQ' : ℓ • Q = 0 := by rw [← natCast_zsmul]; exact hQ
    obtain ⟨α, hα'⟩ := hgen Q hQ'
    exact ⟨α, by rw [act, Hom.pointMapHom_apply]; exact hα'⟩
  have hP0 : P ≠ 0 := by
    intro h0
    have := hSle ⊥ inferInstance (fun Q hQ => by
      obtain ⟨α, hα'⟩ := hSgen Q hQ
      rw [← hα', h0]
      simpa using (map_zero (act α)))
    have h1 : Nat.card (⊥ : AddSubgroup (GeomPt W)) = 1 := by simp
    rw [h1] at this
    have : 1 < ℓ ^ 2 := by nlinarith [hℓ.two_le]
    omega
  have hord : addOrderOf P = ℓ := addOrderOf_eq_prime hP hP0
  set G : AddSubgroup (GeomPt W) := AddSubgroup.zmultiples P with hG
  have hGcard : Nat.card G = ℓ := by
    rw [hG, Nat.card_zmultiples, hord]
  haveI hGfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  refine ⟨G, hGcard, ?_, ?_⟩
  · have hfrob : Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W.toAffine) =
        a • Hom.id W.toAffine + c • α0 := by
      have hid : εx.symm (Hom.id W.toAffine) = 1 := by
        rw [← Hom.one_def]; exact map_one _
      apply εx.symm.injective
      show εx.symm (frobEnd_volc W) = _
      rw [hπ0, map_add, map_zsmul, map_zsmul, hid, hα0]
      simp
    have hfP : act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny W.toAffine)) P = a • P := by
      rw [hfrob, RamanujanPetersson.act_add, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_id]
      obtain ⟨c1, hc1⟩ := hℓc
      have : c • act α0 P = 0 := by
        rw [hc1, mul_comm, mul_smul]
        have : (ℓ : ℤ) • act α0 P = 0 := by
          have h := (map_nsmul (act α0) ℓ P).symm
          rw [hP, map_zero] at h
          simpa using h
        rw [this, Up.scaleZeroW W]
      rw [this, add_zero]
    intro Q hQ
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hQ
    rw [map_zsmul, hfP, smul_comm]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) _) _
  · intro hst
    have := hSle G hGfin (fun Q hQ => by
      obtain ⟨α, hα'⟩ := hSgen Q hQ
      obtain ⟨u, v, hαuv⟩ := hα α
      rw [← hα', hαuv, RamanujanPetersson.act_add, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_zsmul, RamanujanPetersson.act_id]
      refine AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) _)
        (AddSubgroup.zsmul_mem _ (hst α0 P (AddSubgroup.mem_zmultiples P)) _))
    rw [hGcard] at this
    nlinarith [hℓ.two_le]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Ops
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti TauCeti.Isogeny Waterhouse
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
theorem exists_step_downW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndexW W) :
    ∃ (W' : WeierstrassCurve (GaloisField p n)) (_ : W'.IsElliptic),
      traceFrob W' = traceFrob W ∧ ℓ * endIndexW W' = endIndexW W := by
  obtain ⟨G, hGcard, hGfrob, hns⟩ := exists_unstable_lineW hn W hW ℓ hℓ hℓp hdvd
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨W', hW', φ, hker, hdeg⟩ := exists_quotientW W G inferInstance hcop hGfrob
  refine ⟨W', hW', traceFrob_eq_of_isogeny_volc W W' φ, ?_⟩
  exact endIndex_eq_of_unstableW p n hn W W' hW φ ℓ hℓ hℓp (by rw [hdeg, hGcard])
    (by rw [hker]; exact hns)
theorem exists_step_upW (hn : 1 ≤ n) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCondW W ℓ) :
    ∃ (W' : WeierstrassCurve (GaloisField p n)) (_ : W'.IsElliptic),
      traceFrob W' = traceFrob W ∧ endIndexW W' = ℓ * endIndexW W := by
  obtain ⟨G, hGcard, hst⟩ := exists_endStable_lineW hn W hW ℓ hℓ hℓp hup
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨W', hW', φ, hker, hdeg⟩ :=
    exists_quotientW W G inferInstance hcop (frob_mem_of_endStableW W G hst)
  refine ⟨W', hW', traceFrob_eq_of_isogeny_volc W W' φ, ?_⟩
  exact endIndex_eq_mul_of_endStableW hn W W' hW ℓ hℓ hℓp hup φ (by rw [hdeg, hGcard])
    (by rw [hker]; exact hGcard) (by rw [hker]; exact hst)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset WeierstrassCurve
theorem exists_endIndexW_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hpt : ¬ (p : ℤ) ∣ traceFrob W)
    (f : ℕ) (hf : 0 < f) (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - traceFrob W ^ 2)
    (hdisc : ((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (f : ℤ) ^ 2) % 4 = 0 ∨
      ((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (f : ℤ) ^ 2) % 4 = 3) :
    ∃ W' : WeierstrassCurve (GaloisField p n), W'.IsElliptic ∧ traceFrob W' = traceFrob W ∧
      endIndexW W' = f := by
  classical
  set t := traceFrob W with ht
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have hord : ∀ W' : WeierstrassCurve (GaloisField p n), W'.IsElliptic → traceFrob W' = t →
      W'.IsOrdinary p := by
    intro W' hW' hty
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace, hty]
    exact hpt
  have hNp : ∀ ℓ : ℕ, ℓ.Prime → ∀ g : ℕ, ℓ ∣ g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 → ℓ ≠ p := by
    rintro ℓ hℓ g hg hgN rfl
    have h1 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n - t ^ 2 :=
      (Dvd.dvd.pow (Int.natCast_dvd_natCast.2 hg) two_ne_zero).trans hgN
    have h3 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    have h4 : (ℓ : ℤ) ∣ t ^ 2 := by simpa using dvd_sub h3 h1
    exact hpt (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hℓ) h4)
  have hdown : ∀ m : ℕ, ∀ V : WeierstrassCurve (GaloisField p n), V.IsElliptic →
      traceFrob V = t → endIndexW V = m →
      ∃ Z : WeierstrassCurve (GaloisField p n), Z.IsElliptic ∧ traceFrob Z = t ∧ endIndexW Z = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro V hV hty hm
      have hVO := hord V hV hty
      obtain ⟨hpos, hdv, -⟩ := endIndexW_spec p n hn V (by rw [hty]; exact hpt)
      rw [hty] at hdv
      by_cases hm1 : m = 1
      · exact ⟨V, hV, hty, by rw [hm, hm1]⟩
      obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd hm1
      have hℓp : ℓ ≠ p := hNp ℓ hℓ m hℓm (by rw [← hm]; exact hdv)
      obtain ⟨Z, hZ, htz, hzi⟩ := exists_step_downW hn V hVO ℓ hℓ hℓp (by rw [hm]; exact hℓm)
      have hlt : endIndexW Z < m := by
        have : ℓ * endIndexW Z = m := by rw [hzi, hm]
        have hz0 : 0 < endIndexW Z := by
          rcases Nat.eq_zero_or_pos (endIndexW Z) with h0 | h0
          · rw [h0, mul_zero] at this; omega
          · exact h0
        nlinarith [hℓ.two_le]
      exact ih _ hlt Z hZ (htz.trans hty) rfl
  have hup : ∀ g : ℕ, 0 < g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 →
      IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (g : ℤ) ^ 2) →
      ∀ V : WeierstrassCurve (GaloisField p n), V.IsElliptic →
      traceFrob V = t → endIndexW V = 1 →
      ∃ Z : WeierstrassCurve (GaloisField p n), Z.IsElliptic ∧ traceFrob Z = t ∧ endIndexW Z = g := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro hgpos hgd hgD V hV hty hy1
      by_cases hg1 : g = 1
      · exact ⟨V, hV, hty, by rw [hy1, hg1]⟩
      obtain ⟨ℓ, hℓ, hℓg⟩ := Nat.exists_prime_and_dvd hg1
      obtain ⟨h, rfl⟩ := hℓg
      have hgd0 := hgd
      have hgD0 := hgD
      have hℓp : ℓ ≠ p := hNp ℓ hℓ (ℓ * h) (dvd_mul_right _ _) hgd
      have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hgpos)
      obtain ⟨k, hk⟩ := hgd
      have hk' : (4 * (p : ℤ) ^ n - t ^ 2) = (h : ℤ) ^ 2 * ((ℓ : ℤ) ^ 2 * k) := by
        rw [hk]; push_cast; ring
      have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      have hh0' : (h : ℤ) ≠ 0 := by exact_mod_cast hh0.ne'
      have hq1 : (4 * (p : ℤ) ^ n - t ^ 2) / ((ℓ * h : ℕ) : ℤ) ^ 2 = k := by
        rw [hk]; push_cast
        exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (mul_ne_zero hℓ0 hh0'))
      have hq2 : (4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2 = (ℓ : ℤ) ^ 2 * k := by
        rw [hk']; exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hh0')
      have hhD : IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2) := by
        rw [hq2, mul_comm]
        rw [hk, ← hk] at hgD0
        rw [hq1] at hgD
        exact isDiscMod_mul_sq _ hgD
      obtain ⟨Z, hZ, htz, hzi⟩ := ih h (by nlinarith [hℓ.two_le]) hh0 ⟨_, hk'⟩ hhD V hV hty hy1
      have hZO := hord Z hZ htz
      obtain ⟨U, hU, htw, hwi⟩ := exists_step_upW hn Z hZO ℓ hℓ hℓp (by
        unfold UpCondW
        rw [hzi, htz, hcard]
        push_cast
        exact ⟨hgd0, hgD0⟩)
      exact ⟨U, hU, htw.trans htz, by rw [hwi, hzi]⟩
  obtain ⟨Z, hZ, htz, hz1⟩ := hdown _ W inferInstance rfl rfl
  exact hup f hf hdvd hdisc Z hZ htz hz1
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DefsW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
def frobEndW {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine :=
  Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
def actOW (W : WeierstrassCurve F) [W.IsElliptic] (hW : (W).IsOrdinary p)
    (α : OrdinaryEnd hW) : AddMonoid.End (GeomPt (W)) :=
  actEnd (W) (OrdinaryEnd.ringEquiv hW α)
def torsionIdealW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW)) :
    AddSubgroup (GeomPt (W)) :=
  { carrier := {P | ∀ α ∈ 𝔞, actOW W hW α P = 0}
    zero_mem' := fun α _ => map_zero _, add_mem' := fun {P Q} hP hQ α hα => by rw [map_add, hP α hα, hQ α hα, add_zero]
    neg_mem' := fun {P} hP α hα => by rw [map_neg, hP α hα, neg_zero] }
def annOfW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (G : AddSubgroup (GeomPt (W))) :
    Ideal (OrdinaryEnd hW) :=
  { carrier := {α | ∀ P ∈ G, actOW W hW α P = 0}
    zero_mem' := fun P _ => by simp [actOW], add_mem' := fun {α β} hα hβ P hP => by
      have h1 := hα P hP
      have h2 := hβ P hP
      have e : actOW W hW (α + β) P = actOW W hW α P + actOW W hW β P := by
        simp only [actOW, map_add]; rfl
      show actOW W hW (α + β) P = 0
      rw [e, h1, h2, add_zero]
    smul_mem' := fun c {α} hα P hP => by
      have h1 := hα P hP
      have e : actOW W hW (c • α) P = actOW W hW c (actOW W hW α P) := by
        simp only [actOW, smul_eq_mul, map_mul]; rfl
      show actOW W hW (c • α) P = 0
      rw [e, h1, map_zero] }
set_option maxHeartbeats 1000000 in
theorem act_mem_torsionIdealW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (α : Isogeny.Hom (W).toAffine (W).toAffine)
    {P : GeomPt (W)} (hP : P ∈ torsionIdealW W hW 𝔞) :
    act α P ∈ torsionIdealW W hW 𝔞 := by
  intro γ hγ
  set α' : OrdinaryEnd hW := (OrdinaryEnd.ringEquiv hW).symm α with hα'
  have e1 : act α = actOW W hW α' := by
    simp only [actOW, hα', RingEquiv.apply_symm_apply]; rfl
  have hm : ∀ a b : OrdinaryEnd hW, actOW W hW (a * b) = actOW W hW a * actOW W hW b :=
    fun a b => by simp only [actOW, map_mul]
  have e2 : (actOW W hW γ * actOW W hW α') P = (actOW W hW α' * actOW W hW γ) P := by
    rw [← hm, ← hm, mul_comm]
  show actOW W hW γ (act α P) = 0
  rw [e1]
  have e3 : actOW W hW γ (actOW W hW α' P) = (actOW W hW γ * actOW W hW α') P := rfl
  have e4 : (actOW W hW α' * actOW W hW γ) P = actOW W hW α' (actOW W hW γ P) := rfl
  exact e3.trans (e2.trans (e4.trans (by rw [hP γ hγ]; exact (actOW W hW α').map_zero)))
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.RepsW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem exists_rep_coprimeW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (c : ClassGroup (OrdinaryEnd hW)) :
    ∃ (𝔞 : Ideal (OrdinaryEnd hW))
      (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW)))),
      invClass 𝔞 h = c ∧ (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p := by
  obtain ⟨Q⟩ := qord_ordinaryEnd (W) hW
  obtain ⟨I, hI, hcls, hcop⟩ := Q.exists_invt_coprime p (Fact.out : p.Prime).pos c
  exact ⟨I, hI.isUnit, hcls, hcop⟩
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.TorsionGeomW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem exists_generator_torsionW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) (N : ℕ) (hN0 : 0 < N) (hN : N.Coprime p) :
    ∃ P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • P = 0 ∧
      ∀ Q : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • Q = 0 →
        ∃ α : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
          (α.map (algebraMap F (AlgebraicClosure F))).pointMap P = Q := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_prime_pow (endAct W) N hN0 (fun ℓ hℓ hℓN => by
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hne : ℓ ≠ p := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).1 hN.symm hℓN |>.elim
    exact exists_generator_prime_pow W (by
      rw [← Nat.card_eq_fintype_card]; exact sq_lt_four_card_of_isOrdinary W hW) ℓ hne
      (N.factorization ℓ))
  exact ⟨P, hP, fun Q hQ => by
    obtain ⟨r, hr⟩ := hgen Q hQ
    exact ⟨r, by rw [← endAct_apply]; exact hr⟩⟩
theorem exists_torsion_equivW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (Q : QBasis (OrdinaryEnd hW)) (N : ℕ) [NeZero N]
    (hN : N.Coprime p) :
    ∃ e : QuotN N (O := OrdinaryEnd hW) ≃ {R : GeomPt (W) // N • R = 0},
      ∀ (a : OrdinaryEnd hW) (z : QuotN N (O := OrdinaryEnd hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z) : GeomPt (W)) =
          actOW W hW a (e z) := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨P, hPN, hPgen⟩ := exists_generator_torsionW (W) hW N hN0 hN
  have hadd : ∀ (a b : OrdinaryEnd hW) (R : GeomPt (W)),
      actOW W hW (a + b) R = actOW W hW a R + actOW W hW b R := fun a b R => by
    simp only [actOW, map_add]; rfl
  have hmul : ∀ (a b : OrdinaryEnd hW) (R : GeomPt (W)),
      actOW W hW (a * b) R = actOW W hW a (actOW W hW b R) := fun a b R => by
    simp only [actOW, map_mul]; rfl
  have hnat : ∀ (n : ℕ) (R : GeomPt (W)), actOW W hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actOW, map_natCast]; rfl
  have hzero : ∀ R : GeomPt (W), actOW W hW (0 : OrdinaryEnd hW) R = 0 := fun R => by
    simp only [actOW, map_zero]; rfl
  let f : OrdinaryEnd hW → GeomPt (W) := fun α => actOW W hW α P
  have hfJ : ∀ r : OrdinaryEnd hW, f (r * (N : OrdinaryEnd hW)) = 0 := fun r => by
    show actOW W hW (r * (N : OrdinaryEnd hW)) P = 0
    rw [hmul, hnat, hPN]
    exact (actOW W hW r).map_zero
  let ev : QuotN N (O := OrdinaryEnd hW) → GeomPt (W) :=
    fun a => f (Ideal.Quotient.mk_surjective a).choose
  have ev_mk : ∀ z : OrdinaryEnd hW, ev (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z) = f z := by
    intro z
    show f (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z)).choose = f z
    set w := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z)).choose
    have hw : Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) w =
        Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z :=
      (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z)).choose_spec
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hw
    obtain ⟨r, hr⟩ := hw
    have : w = z + r * (N : OrdinaryEnd hW) := by rw [hr]; ring
    show f w = f z
    rw [this]
    show actOW W hW (z + r * (N : OrdinaryEnd hW)) P = actOW W hW z P
    rw [hadd]
    have := hfJ r
    change actOW W hW (r * (N : OrdinaryEnd hW)) P = 0 at this
    rw [this, add_zero]
  have hev_mem : ∀ z, N • ev z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [ev_mk]
    show N • actOW W hW w P = 0
    rw [← hnat, ← hmul, mul_comm, hmul, hnat, hPN]
    exact (actOW W hW w).map_zero
  have hev_act : ∀ (a : OrdinaryEnd hW) (z : QuotN N (O := OrdinaryEnd hW)),
      ev (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z) = actOW W hW a (ev z) := by
    intro a z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ev_mk, ev_mk]
    exact hmul a w P
  haveI : Finite (QuotN N (O := OrdinaryEnd hW)) := finite_quotN Q N
  let g : QuotN N (O := OrdinaryEnd hW) → {R : GeomPt (W) // N • R = 0} :=
    fun z => ⟨ev z, hev_mem z⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨R, hR⟩
    obtain ⟨α, hα⟩ := hPgen R hR
    refine ⟨Ideal.Quotient.mk _ ((OrdinaryEnd.ringEquiv hW).symm α), Subtype.ext ?_⟩
    show ev _ = R
    rw [ev_mk]
    show actOW W hW ((OrdinaryEnd.ringEquiv hW).symm α) P = R
    simp only [actOW, RingEquiv.apply_symm_apply]
    exact (Hom.pointMapHom_apply (α.map (algebraMap F (AlgebraicClosure F))) P).trans hα
  have hK : (N : AlgebraicClosure F) ≠ 0 := by
    haveI : ExpChar (AlgebraicClosure F) p :=
      expChar_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
    haveI : CharP (AlgebraicClosure F) p :=
      (TauCeti.CompatE.expChar_prime_iff (R := AlgebraicClosure F) Fact.out).1 ‹_›
    intro h0
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hN.symm.eq_one_of_dvd h0)
  have hcardE : Nat.card {R : GeomPt (W) // N • R = 0} = N ^ 2 := by
    have := (W).toAffine.map (algebraMap F (AlgebraicClosure F)) |>.natCard_setOf_zsmul_eq_zero
      (n := (N : ℤ)) (by simpa using hK)
    simp only [Int.natAbs_natCast] at this
    rw [← this]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun R => ?_)
    rw [Set.mem_ofPred_eq, natCast_zsmul]
  have hbij : Function.Bijective g :=
    hsurj.bijective_of_nat_card_le (by
      rw [hcardE, card_quotN Q N])
  exact ⟨Equiv.ofBijective g hbij, hev_act⟩
theorem mem_torsionIdeal_iffW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (N : ℕ)
    (e : QuotN N (O := OrdinaryEnd hW) ≃ {R : GeomPt (W) // N • R = 0})
    (he : ∀ (a : OrdinaryEnd hW) (z : QuotN N (O := OrdinaryEnd hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z) : GeomPt (W)) =
          actOW W hW a (e z))
    (𝔞 : Ideal (OrdinaryEnd hW)) (hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞) (R : GeomPt (W)) :
    R ∈ torsionIdealW W hW 𝔞 ↔ ∃ z : QuotN N (O := OrdinaryEnd hW),
      (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0) ∧
        (e z : GeomPt (W)) = R := by
  have hnat : ∀ (n : ℕ) (R : GeomPt (W)), actOW W hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actOW, map_natCast]; rfl
  have e0 : (e 0 : GeomPt (W)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actOW, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (W)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  constructor
  · intro hR
    have hRN : N • R = 0 := by
      rw [← hnat]; exact hR _ hN𝔞
    refine ⟨e.symm ⟨R, hRN⟩, fun a ha => einj _ ?_, by simp⟩
    rw [he]
    simpa using hR a ha
  · rintro ⟨z, hz, rfl⟩ a ha
    rw [← he, hz a ha]
    exact e0
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.TorsionW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem natCard_cast_quot_eq_zero {R : Type*} [CommRing R] (I : Ideal R) [Finite (R ⧸ I)] :
    (Nat.card (R ⧸ I) : R ⧸ I) = 0 := by
  haveI := Fintype.ofFinite (R ⧸ I)
  have h := card_nsmul_eq_zero (G := R ⧸ I) (x := 1)
  rw [← Nat.card_eq_fintype_card, nsmul_one] at h
  exact h
theorem card_torsionIdealW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hcop : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p) :
    Nat.card (torsionIdealW W hW 𝔞) = Nat.card (OrdinaryEnd hW ⧸ 𝔞) := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ordinaryEnd (W) hW
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  haveI : NeZero (Nat.card (OrdinaryEnd hW ⧸ 𝔞)) := ⟨hN0⟩
  haveI : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equivW W hW Q N hcop
  have hmem := mem_torsionIdeal_iffW W hW N e he 𝔞 hN𝔞
  refine Eq.trans ?_ (card_ann Q N 𝔞 hN𝔞)
  let g : {z : QuotN N (O := OrdinaryEnd hW) // ∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0} →
      torsionIdealW W hW 𝔞 := fun z => ⟨(e z.1).1, (hmem _).2 ⟨z.1, z.2, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun z z' hzz => ?_, fun R => ?_⟩
    · have h1 : (e z.1).1 = (e z'.1).1 := congrArg (fun r : torsionIdealW W hW 𝔞 => r.1) hzz
      exact Subtype.ext (e.injective (Subtype.ext h1))
    · obtain ⟨z, hz, hzR⟩ := (hmem R.1).1 R.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzR⟩
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm
theorem annOf_torsionIdealW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hcop : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p) :
    annOfW W hW (torsionIdealW W hW 𝔞) = 𝔞 := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ordinaryEnd (W) hW
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  haveI : NeZero (Nat.card (OrdinaryEnd hW ⧸ 𝔞)) := ⟨hN0⟩
  haveI : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equivW W hW Q N hcop
  have hmem := mem_torsionIdeal_iffW W hW N e he 𝔞 hN𝔞
  have e0 : (e 0 : GeomPt (W)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actOW, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (W)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  ext α
  have key : α ∈ annOfW W hW (torsionIdealW W hW 𝔞) ↔
      ∀ z : QuotN N (O := OrdinaryEnd hW),
        (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0) →
          Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) α * z = 0 := by
    constructor
    · intro hα z hz
      apply einj
      rw [he]
      exact hα _ ((hmem _).2 ⟨z, hz, rfl⟩)
    · intro hα R hR
      obtain ⟨z, hz, rfl⟩ := (hmem R).1 hR
      rw [← he, hα z hz]
      exact e0
  rw [key, ann_ann Q N 𝔞 (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) α)]
  have hle : (nIdeal N : Ideal (OrdinaryEnd hW)) ≤ 𝔞 := by
    rw [Ideal.span_le]; simpa using hN𝔞
  constructor
  · intro h
    obtain ⟨a, ha, haα⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
    rw [Ideal.Quotient.eq] at haα
    have := hle (Ideal.neg_mem_iff _ |>.2 haα)
    have h2 : α = a - (a - α) := by ring
    rw [h2]
    exact 𝔞.sub_mem ha (hle haα)
  · intro h
    exact Ideal.mem_map_of_mem _ h
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.EndEmbW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
section Aux
variable {W W' : WeierstrassCurve.Affine F} [W.IsElliptic] [W'.IsElliptic]
  (φ : Isogeny W W')
def sandwichW (β : Hom W' W') : Hom W W :=
  (Hom.ofIsogeny φ).dual.comp (β.comp (Hom.ofIsogeny φ))
theorem sandwich_addW (β β' : Hom W' W') : sandwichW φ (β + β') = sandwichW φ β + sandwichW φ β' := by
  unfold sandwichW
  rw [Hom.add_comp, Hom.comp_add]
theorem sandwich_oneW : sandwichW φ 1 = (φ.degree : ℤ) • (1 : Hom W W) := by
  unfold sandwichW
  rw [Hom.one_def, Hom.id_comp, Hom.dual_comp_self, Hom.degree_ofIsogeny, Hom.one_def,
    natCast_zsmul]
theorem sandwich_mulW (β β' : Hom W' W') :
    sandwichW φ β * sandwichW φ β' = (φ.degree : ℤ) • sandwichW φ (β * β') := by
  unfold sandwichW
  have hc : (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual = (φ.degree : ℤ) • Hom.id W' := by
    rw [Hom.comp_dual_self, Hom.degree_ofIsogeny, natCast_zsmul]
  rw [Hom.mul_def, Hom.mul_def, Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc (Hom.ofIsogeny φ),
    hc, Hom.zsmul_comp, Hom.id_comp, Hom.comp_zsmul, Hom.comp_zsmul, ← Hom.comp_assoc β]
theorem sandwich_eq_zeroW (β : Hom W' W') : sandwichW φ β = 0 ↔ β = 0 := by
  unfold sandwichW
  rw [Hom.comp_eq_zero_iff, Hom.comp_eq_zero_iff]
  have h1 : (Hom.ofIsogeny φ).dual ≠ 0 := by
    rw [Ne, Hom.dual_eq_zero_iff]; exact Hom.ofIsogeny_ne_zero φ
  simp [h1, Hom.ofIsogeny_ne_zero φ]
end Aux
theorem exists_endEmbeddingW (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic] (hW : (W).IsOrdinary p)
    (φ : Isogeny (W).toAffine (W').toAffine) :
    ∃ ι : Isogeny.Hom (W').toAffine (W').toAffine →+*
        FractionRing (OrdinaryEnd hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (OrdinaryEnd hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (W').toAffine)) =
        algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm (frobEndW W)) := by
  classical
  set e := OrdinaryEnd.ringEquiv hW with he
  set K := FractionRing (OrdinaryEnd hW) with hK
  let T : Hom (W').toAffine (W').toAffine →+ K :=
    { toFun := fun β => algebraMap (OrdinaryEnd hW) K (e.symm (sandwichW φ β))
      map_zero' := by
        have : sandwichW φ 0 = 0 := (sandwich_eq_zeroW φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_addW] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    show algebraMap _ K (e.symm (sandwichW φ β)) * algebraMap _ K (e.symm (sandwichW φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwichW φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mulW, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    show algebraMap _ K (e.symm (sandwichW φ 1)) = _
    rw [sandwich_oneW, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom (W').toAffine (W').toAffine →+* K :=
    { toFun := fun β => T β / (φ.degree : K)
      map_one' := by rw [hT1, div_self hN]
      map_mul' := fun β β' => by
        show T (β * β') / (φ.degree : K) = T β / (φ.degree : K) * (T β' / (φ.degree : K))
        rw [div_mul_div_comm, hTmul]
        exact (mul_div_mul_left _ _ hN).symm
      map_zero' := by simp
      map_add' := fun β β' => by simp [add_div] }
  refine ⟨ι, ?_, ?_, ?_⟩
  · intro β β' h
    have h1 : T β = T β' := by
      have := congrArg (fun z => z * (φ.degree : K)) h
      simpa [ι, hN] using this
    have h2 : T (β - β') = 0 := by rw [map_sub, h1, sub_self]
    have h3 : sandwichW φ (β - β') = 0 := by
      have : algebraMap (OrdinaryEnd hW) K (e.symm (sandwichW φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zeroW φ _).1 h3)
  · intro β
    show algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    show T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwichW φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny (W').toAffine)) =
        (φ.degree : ℤ) • frobEndW W := by
      unfold sandwichW frobEndW
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    show T _ / (φ.degree : K) = _
    show algebraMap _ K (e.symm (sandwichW φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DegPolyW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] [DecidableEq F]
theorem polar_one_frobEndW (W : WeierstrassCurve F) [W.IsElliptic] :
    QuadraticMap.polar (Hom.degreeForm W.toAffine W.toAffine) 1 (frobEndW W) =
      W.frobeniusTrace := by
  set Q := Hom.degreeForm W.toAffine W.toAffine with hQ
  have hfun : ∀ h, Q h = (h.degree : ℤ) := fun h => Hom.degreeForm_apply h
  have h3 : QuadraticMap.polar Q 1 (-frobEndW W) = - QuadraticMap.polar Q 1 (frobEndW W) :=
    QuadraticMap.polar_neg_right _ _ _
  have h2 := QuadraticMap.map_neg Q (frobEndW W)
  have h4 : ((1 + -frobEndW W : Hom W.toAffine W.toAffine).degree : ℤ) = W.pointCount := by
    have := congrArg (fun n : ℕ => (n : ℤ))
      (degree_oneSubFrobeniusIsogeny_eq_pointCount W.toAffine)
    simp only [← Hom.degree_ofIsogeny, ofIsogeny_oneSubFrobeniusIsogeny] at this
    rw [← sub_eq_add_neg]; exact this
  have h5 : ((1 : Hom W.toAffine W.toAffine).degree : ℤ) = 1 := by
    rw [Hom.one_def, Hom.degree_id]; rfl
  have h6 : ((frobEndW W).degree : ℤ) = Nat.card F := by
    simp [frobEndW, Hom.degree_ofIsogeny, degree_frobeniusIsogeny]
  have h7 : QuadraticMap.polar Q 1 (-frobEndW W) =
      Q (1 + -frobEndW W) - Q 1 - Q (-frobEndW W) := rfl
  rw [h7, h2, hfun, hfun, hfun, h4, h5, h6] at h3
  rw [WeierstrassCurve.frobeniusTrace_def]
  linarith
theorem exists_degree_translateW {p : ℕ} [Fact p.Prime] [ExpChar F p] (W : WeierstrassCurve F)
    [W.IsElliptic] (hW : W.IsOrdinary p) (f : Hom W.toAffine W.toAffine) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) :
    ∃ k l : ℕ, k ≤ 1 ∧ l ≤ 1 ∧
      ¬ (p : ℤ) ∣ ((f + ((k : ℤ) * c) • (1 : Hom W.toAffine W.toAffine) +
        ((l : ℤ) * c) • frobEndW W).degree : ℤ) := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have ht : ¬ (p : ℤ) ∣ W.frobeniusTrace :=
    (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p W).1 hW
  set Q := Hom.degreeForm W.toAffine W.toAffine with hQ
  set e₁ : Hom W.toAffine W.toAffine := 1
  set e₂ := frobEndW W
  have hfun : ∀ h, Q h = (h.degree : ℤ) := fun h => Hom.degreeForm_apply h
  have key : Q (f + c • e₁ + c • e₂) - Q (f + c • e₁) - Q (f + c • e₂) + Q f =
      c * c * QuadraticMap.polar Q e₁ e₂ := by
    have a1 := QuadraticMap.map_add Q (f + c • e₁) (c • e₂)
    have a2 := QuadraticMap.map_add Q f (c • e₂)
    have a3 := QuadraticMap.polar_add_left Q f (c • e₁) (c • e₂)
    have a4 : QuadraticMap.polar Q (c • e₁) (c • e₂) = c * c * QuadraticMap.polar Q e₁ e₂ := by
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]; simp [smul_eq_mul]; ring
    rw [a1, a2, a3, a4]
    ring
  by_contra hcon
  push Not at hcon
  have d00 : (p : ℤ) ∣ Q f := by
    have := hcon 0 0 (by norm_num) (by norm_num)
    simpa [hfun] using this
  have d10 : (p : ℤ) ∣ Q (f + c • e₁) := by
    have := hcon 1 0 (by norm_num) (by norm_num)
    simpa [hfun] using this
  have d01 : (p : ℤ) ∣ Q (f + c • e₂) := by
    have := hcon 0 1 (by norm_num) (by norm_num)
    simpa [hfun, e₂] using this
  have d11 : (p : ℤ) ∣ Q (f + c • e₁ + c • e₂) := by
    have := hcon 1 1 (by norm_num) (by norm_num)
    simpa [hfun, e₂] using this
  have hd : (p : ℤ) ∣ c * c * QuadraticMap.polar Q e₁ e₂ := by
    rw [← key]
    exact dvd_add (dvd_sub (dvd_sub d11 d10) d01) d00
  rw [polar_one_frobEndW] at hd
  rcases hp.dvd_or_dvd hd with h | h
  · rcases hp.dvd_or_dvd h with h | h <;> exact hc h
  · exact ht h
end RamanujanPeterssonGeneral
end
end
