import Conjectures.Bsd.ClosureP15RSlotDegreeRigidity
import Conjectures.Bsd.ClosureP15RBalancedSub

/-! Private source-derived rate existence under real KD and SlotAffine.
Original C04/Exact/Proof/Rates.lean blob 0784c38f2deea1953e4cdfaa454414e073115320
at Hengbote/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Actual providers RSlotDegreeRigidity f914d0703db82c62ac44fac9ef4203a1437cea93
and BalancedSub fcc8bf84b6a257b1238f8aec250fe8728b39375d (BSub.slot_zero).
No assumed tape rank, pack or vacuous BookKeep. NEED-PC1 strict verification. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04

theorem existsVertexRatesR497 {W : Coh} [W.Here] {P : GoodSet}
    [W.KD P] [SlotAffine] :
    ∃ σ : SlotV → ℝ, (∀ w : ℝ, σ (.tape w) = 0) ∧
      (∀ {F : W.C.RF}, F.IsRF P → ∀ i, W.d (F.obj i) = F.ρ * σ i) := by
  classical
  by_cases ex : ∃ G : W.C.RF, G.IsRF P ∧ G.ρ ≠ 0
  · obtain ⟨G,hg,p⟩ := ex
    refine ⟨fun i => W.d (G.obj i) / G.ρ, ?_, ?_⟩
    · intro w
      change W.d (G.obj (.tape w)) / G.ρ = 0
      have z : W.d (G.obj (.tape w)) = 0 := (hg.tape.neutral w).eq
      calc
        W.d (G.obj (.tape w)) / G.ρ = (0 : ℝ) / G.ρ :=
          congrArg (fun t : ℝ => t / G.ρ) z
        _ = 0 := zero_div _
    · intro F hf i
      change W.d (F.obj i) = F.ρ * (W.d (G.obj i) / G.ρ)
      calc
        W.d (F.obj i) = (F.ρ * W.d (G.obj i)) / G.ρ :=
          (eq_div_iff p).2 ((Conjectures.Bsd.ClosureP15RSlotDegreeRigidity hf hg i).trans (mul_comm _ _))
        _ = F.ρ * (W.d (G.obj i) / G.ρ) := mul_div_assoc _ _ _
  · refine ⟨fun _ => 0, fun _ => rfl, ?_⟩
    intro F hf i
    have hz : F.ρ = 0 := by_contra fun h => ex ⟨F,hf,h⟩
    change W.d (F.obj i) = F.ρ * (0 : ℝ)
    simp only [mul_zero]
    cases i with
    | tape w => exact (hf.tape.neutral w).eq
    | slot B w => exact BSub.slot_zero hf.toWeakRF.toSharpRF hz B w
end Dot3Private
