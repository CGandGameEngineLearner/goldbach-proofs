-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Reduction.Valuation.Excess
import GaussianModel.Foundations.Integers.Basic

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Sheaf Filter Topology MeasureTheory Remote
open Set (Ioi Iic Ioc univ)
open scoped ENNReal
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {a b : ℝ}

theorem exists_continuous_between (F : L.Sheaf ι) (p : 0 ≤ a) (l : a < b) :
    ∃ u : L.Place → ℝ, Continuous u ∧ ∀ v, tail F v b ≤ u v ∧ u v ≤ tail F v a := by
  obtain ⟨g, z, o, m⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := ENNReal.ofReal a)) (isClosed_Ici (a := .ofReal b))
    (Set.Iic_disjoint_Ici.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 l).not_ge)
  refine ⟨_, continuous_law F g.continuous, fun v => ?_⟩
  have i : Integrable g (law F v) := g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [tail, ← integral_indicator_one measurableSet_Ioi]
  refine ⟨integral_mono ((integrable_const 1).indicator measurableSet_Ioi) i fun e => ?_,
    integral_mono i ((integrable_const 1).indicator measurableSet_Ioi) fun e => ?_⟩ <;> simp only [Set.indicator] <;> split_ifs with h
  exacts [(o (Set.Ioi_subset_Ici_self h)).ge, (m e).1, (m e).2, (z (x := e) (by simpa using h)).le]

def below (v : L.Place) (f : Mat ι Unit) (g : Mat κ Unit) (Y : L.Sub ι) (B : L.Sub κ) : ℝ :=
  rk Y - rk ((val v (Y.prod B ⊓ ker (f.comp .fst - g.comp .snd))).map .fst) - rk ((val v Y).map f) * (1 - rk ((val v B).map g))

variable (f : Mat ι Unit) (g : Mat κ Unit) {Y : L.Sub ι} {B : L.Sub κ} (y : Bdl Y) (hB : Bdl B) (i : Indep B Y)
include y hB i

omit y hB i

variable {Z : Flow} {N : SubField L} (σ : Acts Z N) {v : L.Place} {z : Z}

end
end Maass.Reduction.Valuation
