import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimeNeZeroCondition_10
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ]

theorem eqvLoc {x y : (MixedSampleSpace → Γ) → W.M.F} (h : ∀ E, IsUniformLocal E → x E = y E) (hy : IsCenteredEquivariant y) : IsCenteredEquivariant x where
  eqv g E hE := by rw [h E hE, h _ (hE.locInProof g), hy.eqv g E hE]
  isCentered E hE := h E hE ▸ hy.isCentered E hE

theorem actInProof_8 [AddCommGroup Γ] {x y z : (MixedSampleSpace → Γ) → W.M.F} (h : ∀ E, IsUniformLocal E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show IsUniformLocal fun ω => E ω + E' ω from (hE.addGt id).computableGt), h E hE.computableGt, hy E E' hE]

theorem eqvSmulGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (c : ℝ≥0) : IsCenteredEquivariant fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  isCentered E hE := (hx.isCentered E hE).smul c

theorem preIdentity_4 {j : ℕ} (x : PrimePowerFiltrationRule W j) : pre 1 x = lowDigitExtension x :=
  funext fun L => by simp only [pre, lowDigitExtension, one_smul]

theorem preIdentity {j : ℕ} (c : ℝ≥0) (x : PrimePowerFiltrationRule W j) : pre c (fun E => c • x E) = fun E => c • lowDigitExtension x E :=
  funext fun L => by simp only [pre, lowDigitExtension, RadialMetricAction.boxIdentity]

theorem addIdentity_600 {D : PrimeDigitModel W} {η l : ℝ} (L : GoodRuleTower D η l) (i j : ℕ) :
    logHeightLeFinrank_3 L (i + 1) (j + 1) = lowDigitExtension (logHeightLeFinrank_3 L i j) := by
  simp only [logHeightLeFinrank_3]

theorem goodEqvRefl [NeZero p] [W.IsDense] (preInProof_5 : PrimeNeZeroCondition_8) {D : PrimeDigitModel W} {η l : ℝ} (hparImpl : ResidueGeometry.IsAdmissibleWindow p η l)
    (L : GoodRuleTower D η l) : ∀ i j, IsCenteredEquivariant (logHeightLeFinrank_3 L i j) ∧ Le (logHeightLeFinrank_3 L i j) (entropyFiltration W)
  | 0, j => ⟨(L.good j).isCenteredEquivariant, (L.good j).succHG hparImpl⟩
  | i + 1, 0 => ⟨(L.good 0).isCenteredEquivariant, (L.good 0).succHG hparImpl⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := goodEqvRefl preInProof_5 hparImpl L i j
    have h := preInProof_5 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [preIdentity_4, one_smul] at h
    rw [addIdentity_600]
    exact ⟨h.1, h.2.1⟩

end PrimeNeZeroCondition_10

open PrimeNeZeroCondition_10 in
theorem succPre (preInProof_8 : PrimeNeZeroCondition_49) (preInProof_5 : PrimeNeZeroCondition_8)
    (preInProof_9 : PrimeNeZeroCondition_53) (preInProof_7 : PrimeNeZeroCondition_52) : PrimeNeZeroCondition_10 := by
  intro p _ _ W _ n i j l ρ t J η D L hN hparImpl hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, preInProof_8 L hN hparImpl hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (hiN η l) q, preInProof_9 hN.idealLeOne hN.sum hq, ?_⟩
    have eq := preInProof_7 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.eqvRefl.2.2
    have hu := goodEqvRefl preInProof_5 hparImpl L i (j + 1)
    have h := preInProof_5 hm (liftLeCard (hq.eqvRefl.2.2.eqv.smul ρ) l)
    refine ⟨eqvLoc eq h.1, actInProof_8 eq ?_⟩
    have := h.2.2 _ (eqvSmulGt hu.1 l) hle
    rwa [preIdentity] at this

end Arithmetic.E.DenseGeometryEstimates
