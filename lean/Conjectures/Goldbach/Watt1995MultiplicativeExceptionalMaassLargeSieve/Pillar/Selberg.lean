import Conjectures.Goldbach.BlueHeckeSmallModulusSignPrefixes
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Bounds
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Coordinates
-- SPDX-License-Identifier: Apache-2.0

/-! ### ApexEigen -/

/-! A positive eigenvalue below one quarter gives a classical Maass eigenform. -/

noncomputable section
namespace WattSum.Cusps.Apex
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory Filter CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ComplexConjugate ContDiff Laplacian

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}

open FiniteCoverTheory.Statement

theorem classical_form (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (hu : u ≠ 0) (hg : (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    ∃ (f : ℍ → ℂ) (a : ℕ → ℂ), IsMaassEigenform (1 : DirichletCharacter ℂ N) lam f a := by
  obtain ⟨χ,v,hv,hv',hc⟩ := good_system hN h0 hlt hu hg
  let r := Real.sqrt (1/4-lam)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hr' : r ≤ 1/4 := by
    have hs := ClassicalDI.Selberg.surface_eigengraph_selberg hN h0 v hv hv'
    unfold r
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  let w : (surfaceLaplacian hN).domain := ⟨v,LinearPMap.mem_domain_of_mem_graph hv'⟩
  have heq : 1/4-r^2 = lam := by unfold r; rw [Real.sq_sqrt (by linarith)]; ring
  have he : surfaceLaplacian hN w = ((1/4-r^2:ℝ):ℂ) • w.val := by
    rw [heq]
    exact ((LinearPMap.image_iff w.property).mpr hv').symm
  have h1 : r ≤ 1 := by linarith
  let F := originalEigenvectorSmoothRepresentative hN w hr.le h1 he
  have hF : smoothL2Embedding N F = v :=
    originalEigenvectorSmoothRepresentative_embedding hN w hr.le h1 he
  have hcu := smooth_cuspidal hN h0 hlt hv' hF
  refine ⟨F.val,fun p => χ p,⟨⟨chart_smooth F,?_,chart_modular F,
    chart_growth hN F (chart_decay hN w hr.le hr' he hF hcu),
    chart_cuspidal hN hcu⟩,?_,?_⟩⟩
  · intro z
    rw [chart_lap,←heq]
    exact originalEigenfunction_laplacian hN w hr.le h1 he z
  · intro h
    exact hv (hF.symm.trans (by rw [show F = 0 from Subtype.ext h,map_zero]))
  · intro p hp hpN z
    apply chart_hecke hN F hp hpN
    rw [hF]
    exact hc p hp (hp.coprime_iff_not_dvd.mpr hpN)

def NoSmall : Prop :=
  ∀ {N : ℕ}, 0 < N → ∀ (r : ℝ), 0 < r → r < 1/2 →
    ∀ (f : ℍ → ℂ) (a : ℕ → ℂ),
    IsMaassEigenform (1 : DirichletCharacter ℂ N) (1/4 - (r:ℂ)^2) f a → False

theorem gap (h : NoSmall) : SurfaceGap 0 := by
  intro N hN lam h0 u hu hg
  simp only [sq,zero_mul,sub_zero]
  by_contra! hlt
  obtain ⟨f,a,hfa⟩ := classical_form hN h0 hlt hu hg
  let r := Real.sqrt (1/4-lam)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hs : r^2 = 1/4-lam := Real.sq_sqrt (by linarith)
  apply h hN r hr (by nlinarith) f a
  have eq := congrArg Complex.ofReal (show 1/4-r^2=lam by linarith)
  push_cast at eq
  rwa [eq]

theorem sufficient (h : NoSmall) : WattSum.Issued := surface_tempered (gap h)

end WattSum.Cusps.Apex
end

/-! ### ApexPeriod -/

/-! The two archimedean characters cannot descend to the multiplicative group in the complementary interval. -/

noncomputable section
namespace WattSum.Cusps.Apex
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory Filter CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ComplexConjugate ContDiff Laplacian

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}


open scoped Real

def arch (p z : ℂ) : ℂ := Complex.exp (p*z - conj (p*z))

def Period (r : ℝ) : Prop :=
  ∀ z w : ℂ, Complex.exp z = Complex.exp w →
    arch (-r) z + arch r z = arch (-r) w + arch r w

lemma two_terms {x : ℂ} (h : Complex.exp (-x) + Complex.exp x = 1+1) :
    Complex.exp x = 1 := by
  have e := congrArg (fun z : ℂ => z * Complex.exp x) h
  rw [add_mul,←Complex.exp_add,neg_add_cancel,Complex.exp_zero] at e
  refine sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  linear_combination e

theorem exclude (hr : 0 < r) (hr' : r < 1/2) (h : Period r) : False := by
  let z : ℂ := 2 * π * Complex.I
  have hz : z ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have eq := h z 0 (Complex.exp_two_pi_mul_I.trans Complex.exp_zero.symm)
  have cj : conj z = -z := by
    unfold z
    rw [show (2:ℂ) = 1+1 by norm_num,map_mul,map_mul,map_add,map_one,Complex.conj_ofReal,
      Complex.conj_I,mul_neg]
  have eh : Complex.exp (-(2*r*z)) + Complex.exp (2*r*z) = 1+1 := by
    simpa only [arch, map_mul,map_neg,Complex.conj_ofReal,cj,mul_zero,map_zero,
      sub_zero,Complex.exp_zero,show -(r:ℂ)*z - -(r:ℂ)* -z = -(2*r*z) by ring,
      show (r:ℂ)*z - (r:ℂ)* -z = 2*r*z by ring] using eq
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (two_terms eh)
  have hc : (2:ℂ)*r = n := mul_right_cancel₀ hz hn
  have he : (2:ℝ)*r = n := by exact_mod_cast hc
  have hp : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hl : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega

end WattSum.Cusps.Apex
end

/-! ### ApexAdelic -/

/-! Transfer to rank two over the rational numbers with the infinitesimal parameter recorded. -/

noncomputable section
namespace WattSum.Cusps.Apex
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory Filter CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ComplexConjugate ContDiff Laplacian

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}

open FiniteCoverTheory.Statement

def Periods : Prop :=
  ∀ (r : ℝ) (f : RankTwoForms.Statement.Eigenform ℚ),
    (∀ σ, HasExponents f.φ σ r (-r)) → Period r

theorem nonsmall (h : Periods) : NoSmall := by
  intro N hN r hr hr' f a hfa
  have eq : (1:ℂ)/4+(Complex.I*(r:ℂ))^2 = 1/4-(r:ℂ)^2 := by
    rw [mul_pow,Complex.I_sq]
    ring
  have ha := FiniteCoverTheory.Rational.dictionary.maass N hN 1
    (Complex.I*r) f a (by rwa [eq])
  rw [←mul_assoc,Complex.I_mul_I,neg_one_mul] at ha
  obtain ⟨g,he,-⟩ := ha
  have hp := h (-r) g (by simpa using he)
  apply exclude hr hr'
  intro z w e
  simpa only [Complex.ofReal_neg,neg_neg,add_comm] using hp z w e

theorem of_periods (h : Periods) : WattSum.Issued :=
  sufficient (nonsmall h)

end WattSum.Cusps.Apex
end

/-! ### ApexGlobal -/

/-! The archimedean trace descends via the unit exponential.  We use the
rank-two correspondence from the Goldbach gln port. The choice of stage and
the infinite map follow GeneralLinearForms.ClassicalNewforms.BaseData in
that port of constantterm/gln. -/

noncomputable section
namespace WattSum.Cusps.Apex
open GaussianFoundations LanglandsGroupTheory
open FiniteCoverTheory.Forms (unitExp unitaryExpCharacter)

private theorem infinite_at_stage {L : Lin} [World L] [Sheaves L] [Places L]
    {Z : Flow} (S : FiniteCoverTheory.Stage L Z) :
    ∃ ι, FiniteCoverTheory.IsInfinite S.E.toCover ι := by
  have := S.ground.large
  obtain ⟨K, _, α, φ, h⟩ := QuaternionForms.exists_presentsCover S.Θ.cover
  have := h.integral
  have H := h.hypothesis S.ground.mainTheorems
  obtain ⟨X, ψ, k⟩ := h.exists_extension S.E.toCover
  obtain ⟨I⟩ := FiniteCoverTheory.Infinity.nonempty_atInfinity H X
  exact ⟨I.ι, FiniteCoverTheory.Infinity.isInfinite_of_isLocalMap k H I.isLocalMap⟩

theorem periods : Periods := by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.exists_equipped
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  have := NumberField.of_ringEquiv _ _
    (IntermediateField.botEquiv ℚ GaussianFoundations.Motives.Qbar).symm.toRingEquiv
  obtain ⟨Λ, -⟩ := nm ℚ ⊥ (IntermediateField.botEquiv ℚ _).toRingEquiv
  obtain ⟨ι,hi⟩ := infinite_at_stage S
  obtain ⟨label, e⟩ := FiniteCoverTheory.Forms.parameters Λ hi fun χ =>
    ((FiniteCoverTheory.Join.represents_character hE S.Θ χ).absolute S.absolute).2 Λ
  intro r f hf
  obtain ⟨d,ρ,hρ⟩ := ((FiniteCoverTheory.Join.represents_form hE S.Θ f).absolute S.absolute).2 Λ
  have eq := e f (fun _ => (r : ℂ)) (fun _ => -(r : ℂ)) hf ρ hρ (1 : Z)
  intro z w h
  have huv : unitExp z = unitExp w := Units.ext h
  have hz := eq z
  rw [huv,eq w] at hz
  simpa only [neg_neg,arch,unitaryExpCharacter] using hz.symm

theorem selberg : SurfaceGap 0 := gap (nonsmall periods)

theorem watt : WattSum.Issued := of_periods periods

end WattSum.Cusps.Apex
end
