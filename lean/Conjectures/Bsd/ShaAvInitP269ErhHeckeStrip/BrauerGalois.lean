import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.BrauerParity
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.GaloisAPI

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.BrauerGalois
in goldbach-proofs at a0ed1e273b, based on OpenAI/math at 0a7d702ba7.
Uses the BSD algebraic closure definition. Unneeded results omitted.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith
namespace Artin.TwoOfThree

variable {F : IntermediateField ℚ ℂ} [NumberField F]
  {P : Artin qbar (GK F) → Prop} (h : TwoOfThree P)
  (A : Artin qbar (GK F))

private def preSpan {Q : Type} (P : Artin qbar (GK F) → Prop) (q : GK F → Q) :=
  (charSpan P).comap (show (Q → qbar) →+ (GK F → qbar) from
    ⟨⟨fun a g => a (q g), rfl⟩, fun _ _ => rfl⟩)

include h

theorem brauer
    (ht : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (e : F ≤ L) (χ : CFT.GalChar L),
      P (χ.toArtin.ind e)) :
    P A := by
  refine induction_on A h.base ?_ (fun _ _ => h.prod) (fun _ _ e => (h.congr e.character).mp)
  intro A ha
  let K := A.kernel.toSubgroup
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  have qc : Continuous q := QuotientGroup.continuous_mk
  let B := A.quotient K le_rfl
  have he : B.comp q qc = A := quotient_comp ..
  have hb : B.Irred := (B.irred_comp q qc hq).mp (he.symm ▸ ha)
  by_cases hk : ⊤ ≤ B.ρ.ker
  · obtain ⟨χ,hχ⟩ := A.exists_toArtin (by
      rw [← he]
      exact hb.dim_of_commutator_le (le_top.trans hk))
    exact (h.congr (hχ.trans χ.toArtin.character_ind_refl.symm)).mpr (ht F _ χ)
  rw [← he, ← h.mem_span]
  refine Brauer.span ⊤ le_top (preSpan P q) ?_ B hb hk
  intro H _ ψ _
  obtain ⟨L,_,e,hL⟩ := exists_GKrel_eq (H.comap q)
    ((isOpen_discrete (H : Set (GK F ⧸ K))).preimage qc)
  obtain ⟨χ,_,hc⟩ := Brauer.inflate q qc hq H ψ (inclusion_GK e)
    (continuous_inclusion_GK e) (isOpenMap_inclusion_GK e)
    ((range_inclusion_GK e).trans hL)
  exact mem_charSpan ((h.congr hc).mp (ht L e χ))

end Artin.TwoOfThree

end OAI.NumberTheory.Transcendence
