import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Roots
import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Tate
import GaussianModel.Foundations.SlidingFunctions.Consequences.EulerProducts
-- SPDX-License-Identifier: Apache-2.0

/-
The integral-to-rational transition and trace computation are adapted from
constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451, anonymous,
Apache-2.0, via Conjectures.Bsd.PortErStripZeroFree.L106. We use only the
first symmetric power. Its characteristic roots, normalized to weight zero,
are independent of the choice of a Frobenius above a good place.
-/
-- SlidingFunctions/EllipticCurves/Curves.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic.Encyclopedia
open NumberField IsDedekindDomain Filter Topology Polynomial EllipticCurves
open Systems (Calculus)

section
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

def rational (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℚ_[ℓ] :=
  ⟨PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp ρ.1, ρ.2.matrix_map continuous_subtype_val⟩

theorem hasTrace {ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} {𝔭} {a : ℤ}
    (h : ∀ σ, (InInertiaAt 𝔭 σ → ρ σ = 1) ∧ (IsFrobAt 𝔭 σ → (ρ σ).trace = a ∧ (ρ σ).det = (normOf 𝔭 : ℤ))) : HasTrace (rational ρ) 𝔭 a :=
  ⟨fun σ i => (congrArg PadicInt.Coe.ringHom.mapMatrix ((h σ).1 i)).trans (map_one _),
    fun {σ} f => (AddMonoidHom.map_trace PadicInt.Coe.ringHom (ρ σ)).symm.trans (by rw [((h σ).2 f).1, map_intCast]),
    fun {σ} f => (PadicInt.Coe.ringHom.map_det (ρ σ)).symm.trans (by rw [((h σ).2 f).2, map_intCast]; rfl)⟩

variable (k ℓ) in
theorem eventually_notMem : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in cofinite, (ℓ : 𝓞 k) ∉ 𝔭.asIdeal := by
  simpa using Consequences.finite_over (k := k) .univ hℓ.out

end

end GaussianFoundations.SlidingFunctions.Elliptic.Encyclopedia
end
end

noncomputable section
namespace HWContinuation
open GaussianFoundations GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives (Qbar GalQ)
open NumberField IsDedekindDomain Filter EllipticCurves Elliptic Systems
open Elliptic.Encyclopedia

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]
  {K : Type*} [Field K] [NumberField K]

/-- Normalized reciprocal roots at a good prime of norm q. -/
def normalized (χ : GalQ → ℂ) (q : ℕ) (σ : GalQ) : Multiset ℂ :=
  (eigen χ σ).map (fun z => z / (√q : ℝ))

/-- The weight-one condition will also determine the weight of every constituent. -/
abbrev PureFamily (k : IntermediateField ℚ Qbar) [NumberField k] (ι : ℚ_[ℓ] →+* ℂ) :=
  { S // IsPure (k := k) ι S 1 }

theorem arithmetic (E : WeierstrassCurve K) [E.IsElliptic]
    (e : K ≃+* k) (ι : ℚ_[ℓ] →+* ℂ) :
    ∃ (t : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 k)) (S : PureFamily k ι),
      (∀ v, normOf (t v) = v.asIdeal.absNorm) ∧
      ∀ᶠ v in cofinite, ∀ σ, IsFrobAt v σ →
        normalized (S.val.char ι) (normOf v) σ.1 = symAngles 1 (angle E (t.symm v)) := by
  classical
  obtain ⟨t, ht⟩ := exists_transport E e
  choose norm mem good tr using ht
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₜ* Matrix _ _ ℚ_[ℓ], ∀ {𝔭}, EllipticCurves.IsGood E 𝔭 →
      (ℓ : 𝓞 K) ∉ 𝔭.asIdeal → HasTrace ρ (t 𝔭) (trace E 𝔭) := by
    obtain ⟨-, ρ, -, h⟩ := exists_tate (E.map e.toRingHom) ℓ
    exact ⟨_, fun {𝔭} g n => tr 𝔭 g ▸ hasTrace (h _ · ((good 𝔭).2 g) ((mem ..).not.2 n))⟩
  have A : HasAngles ρ fun 𝔭 => angle E (t.symm 𝔭) := by
    filter_upwards [eventually_good (E.map e.toRingHom), eventually_notMem k ℓ] with 𝔭
    obtain ⟨𝔭, rfl⟩ := t.surjective 𝔭
    rw [good, mem, normOf, norm, t.symm_apply_apply]
    exact fun g n => ⟨_, hρ g n, trace_eq_cos g⟩
  obtain ⟨S, -, -, a⟩ := A.exists_system ι 1
  have pure : IsPure ι S 1 := by
    filter_upwards [a] with v h
    rw [h.1]
    refine Multiset.forall_mem_map_iff.2 fun z m => ?_
    simp [norm_symAngles _ _ z m, Real.sqrt_eq_rpow]; positivity
  refine ⟨t, ⟨S, pure⟩, norm, ?_⟩
  filter_upwards [a, S.eventually_goodAt] with v h g σ f
  obtain ⟨p, u, m⟩ := g
  have good := u.isGood ι
  have eq : primeOf v = p := (Ideals.natCast_mem (k := k) u.1).1 m
  rw [← eq] at good
  have eσ : eigen (S.char ι) σ.1 = eigen (S.char ι) (frobAt v).1 :=
    eigen_congr (good.frobAt_pow
      (S.isChar ι).mem_classes f (Ideals.isFrobAt_frobAt v))
  have hq : (√(normOf v) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2
    (Nat.cast_pos.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos)
  rw [normalized, eσ, S.eigen_char, h.1, Multiset.map_map]
  simp [hq]

theorem weight {ι : ℚ_[ℓ] →+* ℂ} (S : PureFamily k ι)
    {U : Motive S.val ι} {w : ℤ} (hw : U.HasWeight w) : w = 1 :=
  S.property.weight_eq U.char_mem <| S.val.eventually_goodAt.mono fun v g => by
    change ∀ z ∈ eigen (char U.ρ) (frobAt v).1, _
    rw [eigen_char]
    exact hw v _ g (Ideals.isFrobAt_frobAt v)

end HWContinuation
