import New.Derivatives.Vacuum.CommutatorConjugate
import New.Derivatives.Vacuum.PullSectionIso

/-!
# The conjugate of the kernel of a polarisation is the dual lattice of the conjugate form

Let `Y` be a complex abelian variety with a line bundle `N` satisfying the parallelogram law,
`D` its conjugate by an automorphism `σ` of `ℂ`, and `lam : Y ⟶ Y'` a morphism with conjugate
`lamD : D ⟶ D'`. Let `u`, `v` be uniformisations of `Y`, `D` with Appell–Humbert forms `B_Y` for
`N` and `B_D` for the conjugate line bundle. If the kernel of `lam` on points is the image of the
dual lattice of `B_Y`, then the kernel of `lamD` on points is the image of the dual lattice of
`B_D` (`kernel_eq_dualLattice_conj`). The proof transports division points through the bijection
`pullSection` between the sections of `Y` and of `D` and uses `power_riemannPhase_conj`. This is
step 4 of the chain for duality at every embedding
(`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §21).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- The morphism of spectra of a ring isomorphism is an isomorphism. -/
theorem isIso_specMap_ringEquiv {R B : Type} [CommRing R] [CommRing B] (σ : R ≃+* B) :
    IsIso (specMap σ.toRingHom) :=
  inferInstanceAs (IsIso (Spec.map σ.toCommRingCatIso.hom))

section Sections

variable {S S' : Scheme} {b : S' ⟶ S} {O : Type} [Ring O] {A' : Over S'}
  {A : Over S} [AddObj (S := S') A'] [AddObj (S := S) A] [ModuleObj O A'] [ModuleObj O A]
  {p : (Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange (A := A) (B := A') b p)

/-- Along an isomorphism of the bases, pulling sections back is injective. -/
theorem pullSection_injective [IsIso b] : Function.Injective h.pullSection := by
  intro z w hzw
  apply Over.OverMorphism.ext
  have h1 := h.pullSection_comp z
  rw [hzw, h.pullSection_comp w] at h1
  exact ((cancel_epi b).mp h1).symm

/-- Pulling sections back commutes with a morphism and its base change. -/
theorem pullSection_comp_hom {B' : Over S'} {B : Over S} [AddObj (S := S') B']
    [AddObj (S := S) B] [ModuleObj O B'] [ModuleObj O B] {q : (Over.map b).obj B' ⟶ B}
    (h' : IsGroupBaseChange (A := B) (B := B') b q) (lam : A ⟶ B) (lam' : A' ⟶ B')
    (hcompat : lam'.left ≫ q.left = p.left ≫ lam.left) (x : 𝟙_ (Over S) ⟶ A) :
    h'.pullSection (x ≫ lam) = h.pullSection x ≫ lam' := by
  apply Over.OverMorphism.ext
  refine h'.isPullback.hom_ext ?_ ?_
  · rw [h'.pullSection_comp, Over.comp_left, Over.comp_left, Category.assoc, hcompat,
      h.pullSection_comp_assoc]
  · exact (Over.w (h'.pullSection (x ≫ lam))).trans (Over.w (h.pullSection x ≫ lam')).symm

end Sections

section Phase

variable {V : Type} [FinComplexSpace V]

/-- The Riemann phase of `n • B` is trivial exactly when `n` times the Riemann form is an
integer. -/
theorem nsmul_riemannPhase_eq_one_iff (B : RealComplexForm V) (n : ℕ) (a b : V) :
    (n • B).riemannPhase a b = 1 ↔ ∃ k : ℤ, (n : ℝ) * B.riemannForm a b = k := by
  have hform : (n • B).riemannForm a b = (n : ℝ) * B.riemannForm a b := by
    rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul]
  unfold RealComplexForm.riemannPhase
  rw [hform, ← New.fourierChar_eq_one_iff, ← Circle.coe_one, Circle.coe_inj]

/-- A real multiple `l / n` of a period is an `n`-division point. -/
theorem nsmul_expMap_inv_smul {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    (u : Uniformisation A V) {n : ℕ} (hn : n ≠ 0) {x : V}
    (hx : x ∈ u.lattice) : n • u.expMap ((n : ℝ)⁻¹ • x) = 0 := by
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simpa [Nat.cast_ne_zero.mpr hn] using (u.eq_zero_iff x).mp hx

end Phase

variable {Y D : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y] [AddObj D]
    [ModuleObj ℤ Y] [ModuleObj ℤ D] {I : Type} {N : LineBundle Y.left I}
    {V W : Type} [FinComplexSpace V] [FinComplexSpace W]

/-- **The kernel of the conjugate polarisation is the dual lattice of the conjugate form.** -/
theorem kernel_eq_dualLattice_conj {Y' D' : Over (Spec (CommRingCat.of ℂ))} [AddObj Y']
    [AddObj D'] [ModuleObj ℤ Y'] [ModuleObj ℤ D']
    (par : N.picClass.ParallelogramLaw) (σ : ℂ ≃+* ℂ)
    {fD : (Over.map (specMap σ.toRingHom)).obj D ⟶ Y}
    (HD : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) fD)
    {fD' : (Over.map (specMap σ.toRingHom)).obj D' ⟶ Y'}
    (HD' : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) fD')
    (lam : Y ⟶ Y') (lamD : D ⟶ D') (hcompat : lamD.left ≫ fD'.left = fD.left ≫ lam.left)
    (u : Uniformisation Y V) (v : Uniformisation D W)
    (FY : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    {BY : RealComplexForm V} {χY : V → ℂ} (dataY : IsAppellHumbert (L := u.lattice) BY χY)
    (shiftY : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (N.opens i) →
      FY.value (z + l) i = χY l * exp (BY l z + BY l l / 2) * FY.value z i)
    {ND : LineBundle D.left I} (hND : ND = N.pull fD.left)
    (FD : AnalyticPowerFrame ND (atGeneric (O := ℂ) v.expMap) 1)
    {BD : RealComplexForm W} {χD : W → ℂ} (dataD : IsAppellHumbert (L := v.lattice) BD χD)
    (shiftD : ∀ l ∈ v.lattice, ∀ z i,
      LandsIn (atGeneric (O := ℂ) v.expMap z) (ND.opens i) →
      FD.value (z + l) i = χD l * exp (BD l z + BD l l / 2) * FD.value z i)
    {n n' : ℕ} (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hn : ∀ a ∈ RealComplexForm.dualLattice (L := u.lattice) BY, n • a ∈ u.lattice)
    (hn' : ∀ a' ∈ RealComplexForm.dualLattice (L := v.lattice) BD, n' • a' ∈ v.lattice)
    (hKY : ∀ a : V, u.expMap a ≫ lam = 0 ↔ a ∈ RealComplexForm.dualLattice (L := u.lattice) BY)
    (a' : W) :
    v.expMap a' ≫ lamD = 0 ↔ a' ∈ RealComplexForm.dualLattice (L := v.lattice) BD := by
  have hiso : IsIso (specMap σ.toRingHom) := isIso_specMap_ringEquiv σ
  have hinj := pullSection_injective HD
  have hinj' := pullSection_injective HD'
  have hcomp := pullSection_comp_hom HD HD' lam lamD hcompat
  obtain ⟨x, hx⟩ := HD.pullSection_surjective (v.expMap a')
  obtain ⟨a, rfl⟩ := u.surjective x
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hnR' : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0'
  constructor
  · intro hx'
    have hlam : u.expMap a ≫ lam = 0 := hinj' (by rw [hcomp, hx, hx', map_zero])
    have ha_dual := (hKY a).mp hlam
    have ha : n • u.expMap a = 0 := by
      rw [← map_nsmul]
      exact (u.eq_zero_iff _).mp (hn a ha_dual)
    intro l' hl'
    have hb'0 := nsmul_expMap_inv_smul v hn0 hl'
    obtain ⟨y, hy⟩ := HD.pullSection_surjective (v.expMap ((n : ℝ)⁻¹ • l'))
    obtain ⟨bY, rfl⟩ := u.surjective y
    have hb : n • u.expMap bY = 0 := hinj (by rw [map_nsmul, hy, hb'0, map_zero])
    have hblat : n • bY ∈ u.lattice := by
      rw [u.eq_zero_iff, map_nsmul]
      exact hb
    have key := power_riemannPhase_conj par σ.toRingHom HD u v FY dataY shiftY hND FD dataD
      shiftD ha hb hx.symm hy.symm
    have hone : (n • BY).riemannPhase a bY = 1 := by
      rw [nsmul_riemannPhase_eq_one_iff]
      obtain ⟨k, hk⟩ := ha_dual (n • bY) hblat
      exact ⟨k, by rw [← hk, map_nsmul, nsmul_eq_mul]⟩
    rw [hone, map_one, nsmul_riemannPhase_eq_one_iff] at key
    obtain ⟨k, hk⟩ := key
    refine ⟨k, ?_⟩
    rw [← hk, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hnR]
  · intro ha'
    have ha'0 : n' • v.expMap a' = 0 := by
      rw [← map_nsmul]
      exact (v.eq_zero_iff _).mp (hn' a' ha')
    have ha0 : n' • u.expMap a = 0 := hinj (by rw [map_nsmul, hx, ha'0, map_zero])
    suffices hdual : a ∈ RealComplexForm.dualLattice (L := u.lattice) BY by
      rw [← hx, ← hcomp, (hKY a).mpr hdual, map_zero]
    intro l hl
    have hb := nsmul_expMap_inv_smul u hn0' hl
    obtain ⟨b', hb'⟩ := v.surjective (HD.pullSection (u.expMap ((n' : ℝ)⁻¹ • l)))
    have hb'0 : n' • v.expMap b' = 0 := by rw [hb', ← map_nsmul, hb, map_zero]
    have hb'lat : n' • b' ∈ v.lattice := by
      rw [v.eq_zero_iff, map_nsmul]
      exact hb'0
    have key := power_riemannPhase_conj par σ.toRingHom HD u v FY dataY shiftY hND FD dataD
      shiftD ha0 hb hx.symm hb'
    have hone : (n' • BD).riemannPhase a' b' = 1 := by
      rw [nsmul_riemannPhase_eq_one_iff]
      obtain ⟨k, hk⟩ := ha' (n' • b') hb'lat
      exact ⟨k, by rw [← hk, map_nsmul, nsmul_eq_mul]⟩
    rw [hone] at key
    have hone' : (n' • BY).riemannPhase a ((n' : ℝ)⁻¹ • l) = 1 :=
      σ.toRingHom.injective ((map_one σ.toRingHom).trans key).symm
    rw [nsmul_riemannPhase_eq_one_iff] at hone'
    obtain ⟨k, hk⟩ := hone'
    refine ⟨k, ?_⟩
    rw [← hk, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hnR']

end ERH.VacuumDescent.CubicalFibreModel
