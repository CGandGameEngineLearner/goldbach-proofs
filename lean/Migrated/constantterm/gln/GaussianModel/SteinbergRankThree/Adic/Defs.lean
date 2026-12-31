-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import GaussianModel.MaassForms.AdicConstants.BlockConditions
import GaussianModel.MaassForms.AdicConstants.FieldExtension
import GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import GaussianModel.RankTwo.Foundations.ValuedLimits.Saturation

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter

variable [Datum] {σ : Scale} {ι κ : σ → Type}

structure Ordinary (a : ∀ i, Matrix (ι i) (κ i) Cl) : Prop where
  bounded : Adic.Bounded a
  coef : ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ 𝕜

def ordRank [∀ i, Fintype (κ i)] (a : ∀ i, Matrix (ι i) (κ i) Cl) : ℝ := 1 - Adic.share (Adic.Kills a)

class AdicAction (σ : outParam Scale) (K : Lin) [Sited K] where
  matrices : Matrices σ Cl Ordinary K
  act_null {ι : σ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) Cl} :
    Ordinary a → (Adic.Null fun i (p : ι i × ι i) => a i p.1 p.2) → matrices.act (R.kernel a) = 0

open Classical in
def ordMap (K : Lin) [Sited K] [AdicAction σ K] (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) Cl) : K.Map Unit Unit :=
  if Ordinary a then AdicAction.matrices.act (R.kernel a) else 0

class AdicField (σ : outParam Scale) (K : Lin) [Tensor K] [ValuedField K] extends AdicAction σ K, SaturatedField K where
  dvd (n : ℕ+) : ∀ᶠ i in σ.𝒰, (n : ℕ) ∣ σ.N i
  act_le {ι : σ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) Cl} {t : ℝ} :
    Ordinary a → (∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ (ℓ : ℝ) ^ (-t * σ.N i)) → (matrices.act (R.kernel a)).act (ball 0) ≤ ball t

end SteinbergRankThree
