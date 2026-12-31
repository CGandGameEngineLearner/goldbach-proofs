-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.LanglandsGroup.Transfer
import GaussianModel.LanglandsGroup.Constants.Main
import GaussianModel.LanglandsGroup.CountableCovers.Main
import GaussianModel.LanglandsGroup.AmbientFields.Main
import GaussianModel.LanglandsGroup.PrimeDivisors.Main
import GaussianModel.LanglandsGroup.SplitPrimes.Main
import GaussianModel.LanglandsGroup.SlopeSteps.Main
import GaussianModel.LanglandsGroup.Tangent.Main
import GaussianModel.LanglandsGroup.Models.Transfer
import GaussianModel.LanglandsGroup.Models.MatrixModel
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.Induction
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.RationalLabels
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Main
import GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main

namespace FormsAsCovers.Close.Converse

open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm)
open Automorphic (IsChar Weil Hecke)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {L : Lin} [World L] [large : Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  {α : Place E → Multiset ℂ}

theorem exists_sameGroup_hasMotives (h : Equipped L) (Θ : Integers.Theta L) : ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (Θ' : Integers.Theta L'),
    SameGroup Θ Θ' ∧ ∃ (_ : Sheaves L') (_ : Places L'), RayClassTheory.HasNumberFields Θ' ∧ SteinbergRankThree.Full.HasMotives Θ' := by
  obtain ⟨O, copy⟩ := h.exists_origin large.swaps
  obtain ⟨L', _, _, _, φ, _, keeps, motives⟩ := SteinbergRankThree.Full.exists_hasMotives O.codes.hasNumberFields
  exact ((copy.trans (hasCopy_ext φ)).inherits.reaches (reaches_self
    (P := fun L _ Θ => ∃ (_ : Sheaves L) (_ : Places L), RayClassTheory.HasNumberFields Θ ∧ SteinbergRankThree.Full.HasMotives Θ)
    ⟨_, _, SteinbergRankThree.Full.hasNumberFields_map keeps O.codes.hasNumberFields, motives⟩)).sameGroup h.hard Θ

variable [Sheaves L] [Places L] {𝒢 : SlidingFunctions.Consequences.Lift Z} (c : SteinbergRankThree.Full.Carries N 𝒢)
include c

theorem eventually_frobenius {d} {f : Z → ℂ} (h : IsChar d f) : ∀ᶠ p : Nat.Primes in cofinite, ∃ θ, IsFrobenius N p θ ∧ ∀ j : ℕ, f (𝒢.frob p ^ j) = f (θ ^ j) := by
  obtain ⟨σ, k, u, e⟩ := id h
  let ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨σ.codRestrict _ u, k.subtype_mk _⟩
  obtain ⟨_, _, q, τ, lie, -, factor⟩ := LanglandsGroupTheory.exists_factor N ρ Motives.Local.noSmall_unitary
  filter_upwards [Integers.exists_of_likely ((likely_isFrobenius N).and (c.isConj q lie))] with p ⟨v, ⟨⟨z, per, pos⟩, frob⟩, conj⟩
  have : IsConj (ρ (𝒢.frob p)) (ρ z) := factor z ▸ factor _ ▸ τ.toMonoidHom.map_isConj (conj z per pos)
  refine ⟨z, frob z per pos, fun j => ?_⟩
  have trace := Automorphic.isChar_trace (Matrix.unitaryGroup (Fin d) ℂ).subtype continuous_subtype_val fun g => g.2
  have := trace.eq_of_isConj (this.pow j)
  rw [← map_pow ρ, ← map_pow ρ] at this
  exact (e _).symm.trans (this.trans (e _))

variable (a : IsAbsolute N)
include a

theorem carries_rational {α : Place ℚ → Multiset ℂ} (W : SteinbergRankThree.Full.Motivic Z) (same : W.frob = 𝒢.frob) (r : Represents Θ α) :
    ∃ (d : ℕ) (φ : Z → ℂ), IsChar d φ ∧ ∀ᶠ v in cofinite, ∀ j : ℕ,
      φ (W.toWeil.Fr v ^ j) = ((α v).map (· ^ j)).sum := by
  obtain ⟨_, ⟨d, f, char, sums⟩, h⟩ := Forms.represents_iff.1 ((r.absolute a).2 (Forms.rationalLabels N))
  have i : IsChar d fun z => f ⟨z, trivial⟩ := char.comp Subgroup.topEquiv.symm.toMonoidHom (continuous_id.subtype_mk _)
  refine ⟨d, _, i, eventually_primesAbove.1 ?_⟩
  filter_upwards [eventually_primesAbove.2 h, eventually_frobenius c i] with p h ⟨θ, fr, e⟩ v m j
  rw [W.Fr_eq, same, Forms.pnorm_of_mem m, e,
    ← h v m ⟨θ, trivial⟩ ⟨.trans (by rw [← fr.pos]; rfl) (Forms.real_eq_primeClass m), p, θ, m, fr, by simp [Forms.primeDegree_rat]⟩]
  exact sums ⟨θ, trivial⟩ j

end FormsAsCovers.Close.Converse
