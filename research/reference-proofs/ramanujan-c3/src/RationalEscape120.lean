import FiniteRational120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

open Filter
variable (Λ : CenterLattice G.group k)
def RationalEscape : Prop :=
  ∀ g : ℕ → G.group.adelic, (∀ i j, i < j → ¬ repeats k P Λ K (g i) (g j)) →
    ∃ (R U : GroupModel F n) (h : U.geom ≤ P.model.geom),
      R.geom < P.model.geom ∧ (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
      IsUnipotentRadicalOf U.geom R.geom ∧ SplitModel U ∧
      ∀ T : Set (U.points F), T.Finite →
        ∃ (s : ℕ → ℕ) (_ : StrictMono s) (γ : ℕ → P.rational k),
          ∀ r ∈ T, EntryLimit G.group (fun m =>
            translated P h ((γ m).val * g (s m)) (U.diagonal k r))

theorem rational_point (he : RationalEscape (G := G) P k K Λ) :
    PointEscape k P Λ K := by
  intro g hg
  obtain ⟨R,U,j,hr,hb,hu,hs,h⟩ := he g hg
  have : Infinite (RatFunc k) := Infinite.of_injective
    (algebraMap (Polynomial k) (RatFunc k)) (IsFractionRing.injective _ _)
  have : Infinite F := Infinite.of_injective (algebraMap (RatFunc k) F) (algebraMap (RatFunc k) F).injective
  obtain ⟨T,ht,hl⟩ := finite_rational_test k P j hs
  obtain ⟨s,hm,γ,hγ⟩ := h T ht
  exact ⟨s,hm,γ,R,U,j,hr,hb,hu,hs,hl (fun m => (γ m).val * g (s m)) hγ K⟩

theorem rational_compact (he : RationalEscape (G := G) P k K Λ) :
    ReducedOutsideCompact (G := G) k P K Λ :=
  axis_compact P k K Λ (point_axis P k K Λ (rational_point P k K Λ he))

#print axioms rational_compact

def RationalLevels : Prop :=
  ∀ K : BundleLevel G.group.adelic, ∃ L : BundleLevel G.group.adelic,
    L.group ≤ K.group ∧ RationalEscape (G := G) P k L Λ

theorem rational_axes (h : RationalLevels (G := G) P k Λ) : AxisLevels (G := G) P k Λ := by
  intro K
  obtain ⟨L,hl,he⟩ := h K
  exact ⟨L,hl,point_axis P k L Λ (rational_point P k L Λ he)⟩

variable (I : PureInnerIndex G.group)
    (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
def RationalBundle : Prop :=
  RationalLevels (G := G) (InnerPresentation.identity G.group) k Λ ∧
  ∀ i (hi : i ≠ I.neutral), RationalLevels (G := G) (J i hi) k Λ

theorem rational_bundle_axes (h : RationalBundle (G := G) k Λ I J) :
    AxisBundle (G := G) k Λ I J :=
  ⟨rational_axes _ k Λ h.1, fun i hi => rational_axes _ k Λ (h.2 i hi)⟩

#print axioms rational_bundle_axes
