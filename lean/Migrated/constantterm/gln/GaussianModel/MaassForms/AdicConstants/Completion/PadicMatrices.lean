-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.AdicConstants.Completion.GeneralPlace
import GaussianModel.MaassForms.AdicConstants.Completion.RationalApproximation
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.Basic

noncomputable section
namespace Maass.Adic
open Filter GaussianFoundations GaussianFoundations.Galois Matrix
open scoped Kronecker

section
variable {σ : Scale} {ι κ : σ → Type} {E : Type} [NormedField E] {a b : ∀ i, Matrix (ι i) (ι i) E} {C D : ℝ}

def BoundedBy (a : ∀ i, Matrix (ι i) (ι i) E) (C : ℝ) : Prop := ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ Real.exp (C * σ.N i)

theorem BoundedBy.congr (h : BoundedBy a C) (e : ∀ i, a i = b i) (e' : C = D := by ring) : BoundedBy b D := e' ▸ funext e ▸ h

theorem BoundedBy.kronecker {b : ∀ i, Matrix (κ i) (κ i) E} (h : BoundedBy a C) (h' : BoundedBy b D) : BoundedBy (fun i => a i ⊗ₖ b i) (C + D) := by
  filter_upwards [h, h'] with i h h' u v
  grw [kroneckerMap_apply, norm_mul, h, h', add_mul, Real.exp_add]

variable [IsUltrametricDist E]

theorem BoundedBy.add (h : BoundedBy a C) (h' : BoundedBy b D) (e : C = D := by ring) : BoundedBy (fun i => a i + b i) C := by
  filter_upwards [h, e ▸ h'] with i h h' u v using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h u v) (h' u v))

theorem BoundedBy.sub (h : BoundedBy a C) (h' : BoundedBy b C) : BoundedBy (fun i => a i - b i) C := by
  simpa only [sub_eq_add_neg] using h.add (b := fun i => -b i) (D := C) (by simpa [BoundedBy] using h')

theorem BoundedBy.mul [∀ i, Fintype (ι i)] (h : BoundedBy a C) (h' : BoundedBy b D) : BoundedBy (fun i => a i * b i) (C + D) := by
  filter_upwards [h, h'] with i h h' u v
  rw [add_mul, Real.exp_add]; exact norm_dotProduct_le (Real.exp_nonneg _) (Real.exp_nonneg _) (h u) (h' · v)

end

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {ι κ : τ.outer 𝒱 → Type} {L k : Lin} [World L] [Tensor k] {F : Type} [Field F] [NumberField F]
  (ℓ : ℕ) [Fact ℓ.Prime] (𝓦 : Wide τ ℚ L)

def spot : Spot ℚ := (exists_spot ℓ).choose

theorem Admissible.bounded {ι : τ → Type} {a : ∀ i, Matrix (ι i) (ι i) ℚ} : Admissible a → Bounded fun i => (a i).map (algebraMap ℚ ℚ_[ℓ])
  | ⟨D, h⟩ => let ⟨c, p, e⟩ := (exists_spot ℓ).choose_spec
    ⟨D (spot ℓ) / c, h.mono fun _ h u v => (e ..).1 ((h (spot ℓ) u v).trans_eq (by field_simp))⟩

variable {ℓ 𝓦} {hat : Point (FieldUltrapower 𝒱 L) k} (deep : IsDeep 𝓦 (spot ℓ) hat) (free : (𝒱 : Filter ℕ) ≤ atTop)

private def Near (b : ∀ i, Matrix (ι i) (ι i) ℚ) (a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]) : Prop := ∀ C, BoundedBy (fun i => (b i).map (algebraMap ℚ _) - a i) C

private theorem Near.bounded {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]} {b} (n : Near b a) (h : Bounded a) : ∃ C, BoundedBy (fun i => (b i).map (algebraMap ℚ ℚ_[ℓ])) C :=
  h.imp fun C h => ((n C).add h).congr (by simp)

include deep free

end Maass.Adic
