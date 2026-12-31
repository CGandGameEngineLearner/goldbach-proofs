import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.Jacquet
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.ParabolicInduction

/-!
# First adjointness

The right-translation convention gives evaluation at the identity. The Jacquet
projection then removes the radical, with the inverse twist on the source.
The formulas on representatives prove naturality in both variables.
-/

noncomputable section

namespace LFInfra.RepAuto.Parabolic

open Representation

variable {G R V V' W W' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  {P M : Subgroup G} (D : Parabolic P M) (η : P →* Rˣ)
  (ρ : Representation R G V) (σ : Representation R M W) (hk : HasCompactOpen G)

/-- Normalized smooth parabolic induction. -/
abbrev parabolicInduction : Representation R G (indSpace P (D.inflate η σ) hk) :=
  induced P (D.inflate η σ) hk

/-- Covariance for normalized sections. -/
theorem section_covariance (f : indSpace P (D.inflate η σ) hk) (p : P) (g : G) :
    f.val ((p : G) * g) = (η p : R) • σ (D.proj p) (f.val g) :=
  f.property.1 p g

/-- Even for an arbitrary inducing module, the compact open level condition
gives a smooth representation. -/
theorem smooth_parabolicInduction : Smooth (D.parabolicInduction η σ hk) :=
  smooth_induced _ _ _

section Maps

variable {σ} {σ' : Representation R M W'}

/-- The functorial action of normalized induction on morphisms. -/
def parabolicMap (b : IntertwiningMap σ σ') :
    IntertwiningMap (D.parabolicInduction η σ hk) (D.parabolicInduction η σ' hk) :=
  indMap P hk (D.inflateMap η b)

@[simp]
theorem parabolicMap_apply (b : IntertwiningMap σ σ')
    (f : indSpace P (D.inflate η σ) hk) (g : G) :
    (D.parabolicMap η hk b f).val g = b (f.val g) := rfl

@[simp]
theorem parabolicMap_id (σ : Representation R M W) :
    D.parabolicMap η hk (IntertwiningMap.id σ) =
      IntertwiningMap.id (D.parabolicInduction η σ hk) := rfl

theorem parabolicMap_comp {W'' : Type*} [AddCommGroup W''] [Module R W'']
    {σ'' : Representation R M W''} (b : IntertwiningMap σ σ') (c : IntertwiningMap σ' σ'') :
    D.parabolicMap η hk (c.comp b) = (D.parabolicMap η hk c).comp (D.parabolicMap η hk b) := rfl

end Maps

variable (hη : D.proj.ker ≤ η.ker) (hρ : Smooth ρ)

/-- First adjointness for smooth source representations, over any commutative
coefficient ring. Smoothness of the target Levi representation is unnecessary.
The level for the zero section is obtained from the source at zero. -/
def firstAdjointness (hη : D.proj.ker ≤ η.ker) (hρ : Smooth ρ) :
    IntertwiningMap ρ (D.parabolicInduction η σ hρ.hasCompactOpen) ≃ₗ[R]
      IntertwiningMap (D.jacquet η ρ) σ :=
  (frobenius P (D.inflate η σ) hρ.hasCompactOpen ρ hρ).trans (D.jacquetHom η ρ σ hη).symm

@[simp]
theorem firstAdjointness_project
    (F : IntertwiningMap ρ (D.parabolicInduction η σ hρ.hasCompactOpen)) (v : V) :
    D.firstAdjointness η ρ σ hη hρ F (D.project ρ v) = (F v).val 1 := rfl

@[simp]
theorem firstAdjointness_symm_apply
    (l : IntertwiningMap (D.jacquet η ρ) σ) (v : V) (g : G) :
    ((D.firstAdjointness η ρ σ hη hρ).symm l v).val g =
      l (D.project ρ (ρ g v)) := rfl

/-- Contravariant naturality in the G-representation. -/
theorem firstAdjointness_natural_left {ρ' : Representation R G V'} (hρ' : Smooth ρ')
    (a : IntertwiningMap ρ' ρ)
    (F : IntertwiningMap ρ (D.parabolicInduction η σ hρ.hasCompactOpen)) :
    D.firstAdjointness η ρ' σ hη hρ' (F.comp a) =
      (D.firstAdjointness η ρ σ hη hρ F).comp (D.jacquetMap η a) :=
  IntertwiningMap.ext <| Coinvariants.hom_ext rfl

/-- Covariant naturality in the Levi representation. -/
theorem firstAdjointness_natural_right {σ' : Representation R M W'}
    (b : IntertwiningMap σ σ')
    (F : IntertwiningMap ρ (D.parabolicInduction η σ hρ.hasCompactOpen)) :
    D.firstAdjointness η ρ σ' hη hρ ((D.parabolicMap η hρ.hasCompactOpen b).comp F) =
      b.comp (D.firstAdjointness η ρ σ hη hρ F) :=
  IntertwiningMap.ext <| Coinvariants.hom_ext rfl

/-- The inverse correspondence commutes with simultaneous precomposition
and postcomposition. -/
theorem firstAdjointness_symm_natural {ρ' : Representation R G V'}
    {σ' : Representation R M W'} (hρ' : Smooth ρ') (a : IntertwiningMap ρ' ρ)
    (b : IntertwiningMap σ σ') (l : IntertwiningMap (D.jacquet η ρ) σ) :
    (D.firstAdjointness η ρ' σ' hη hρ').symm (b.comp (l.comp (D.jacquetMap η a))) =
      (D.parabolicMap η hρ.hasCompactOpen b).comp
        (((D.firstAdjointness η ρ σ hη hρ).symm l).comp a) := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext g
  change b (l (D.project ρ (a (ρ' g v)))) = b (l (D.project ρ (ρ g (a v))))
  rw [a.isIntertwining]

end LFInfra.RepAuto.Parabolic
