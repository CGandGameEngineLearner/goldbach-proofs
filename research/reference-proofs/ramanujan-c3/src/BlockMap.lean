import UniqueLocalOperator
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
open Module
noncomputable section
open scoped Classical
variable {P V : Type} [Group P] (H : Subgroup P) [AddCommGroup V] [Module ℂ V]
  (ρ : H →* End ℂ V)

variable {W : Type} [AddCommGroup W] [Module ℂ W] (σ : H →* End ℂ W)

def blockMap (T : V →ₗ[ℂ] W) : (P ⧸ H → V) →ₗ[ℂ] (P ⧸ H → W) where
  toFun f q := T (f q)
  map_add' f g := by funext q;exact map_add T _ _
  map_smul' a f := by funext q;exact map_smul T _ _

theorem block_intertwines (T : V →ₗ[ℂ] W) (he : ∀ a x, T (ρ a x) = σ a (T x))
    (g : P) (f : P ⧸ H → V) :
    blockMap H T (outerAction H ρ g f) = outerAction H σ g (blockMap H T f) :=
  funext fun q => he (transporter H g q) _

theorem block_base (T : V →ₗ[ℂ] W) (v : V) :
    blockMap H T (baseIn H v) = baseIn H (T v) := by
  funext q
  by_cases e : q = baseCoset H
  · subst q
    exact (congrArg T (base_retract H v)).trans (base_retract H (T v)).symm
  · change T ((Pi.single (baseCoset H) v : P ⧸ H → V) q) =
      (Pi.single (baseCoset H) (T v) : P ⧸ H → W) q
    rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero]
