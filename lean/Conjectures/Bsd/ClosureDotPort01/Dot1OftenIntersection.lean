import Conjectures.Bsd.ClosureShaOftenEmbeddingCoverStage

/- Private source candidate: simultaneous good embedding cover for two requested
   predicates, using actual accepted upward transport and finite-set counting. -/
noncomputable section
namespace Dot1ShaOften
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits

def Covered (K : Amb) [NumberField K] (p : Nat.Primes)
    (r : ℝ) (f : Pad p → Prop) : Prop :=
  ∃ s : Finset (FinEmb K p), r * (Module.finrank ℚ K : ℝ) ≤ (s.card : ℝ) ∧
    ∀ e : Pad p, padRes K e ∈ s → f e

theorem both {K : Amb} [NumberField K] (p : Nat.Primes) (r s : ℝ)
    (f g : Pad p → Prop) (hf : Covered K p r f) (hg : Covered K p s g) :
    Covered K p (r+s-1) (fun e => f e ∧ g e) := by
  classical
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  have hbound : (A ∪ B).card ≤ Module.finrank ℚ K := by
    rw [← NumberField.Embeddings.card K (Cp p)]
    exact Finset.card_le_univ _
  have hcardR : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) =
      (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard
  have hboundR : ((A ∪ B).card : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hbound
  refine ⟨A ∩ B, ?_, fun e h => ⟨hf e (Finset.mem_inter.mp h).1, hg e (Finset.mem_inter.mp h).2⟩⟩
  nlinarith only [hcardR, hboundR, hA, hB]

theorem both_in_compositum (K L : Amb) [NumberField K] [NumberField L]
    (p : Nat.Primes) [Fact p.val.Prime] (r s : ℝ) (f g : Pad p → Prop)
    (hf : Covered K p r f) (hg : Covered L p s g) :
    Covered (K ⊔ L) p (r+s-1) (fun e => f e ∧ g e) := by
  have h1 : Covered (K ⊔ L) p r f :=
    (Conjectures.Bsd.ClosureShaOftenEmbeddingCoverStage.{0} K p f r).2.2.1 (K ⊔ L) le_sup_left hf
  have h2 : Covered (K ⊔ L) p s g :=
    (Conjectures.Bsd.ClosureShaOftenEmbeddingCoverStage.{0} L p g s).2.2.1 (K ⊔ L) le_sup_right hg
  exact both p r s f g h1 h2

end Dot1ShaOften
