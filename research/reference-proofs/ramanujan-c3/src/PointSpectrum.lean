import ContractionSpectrum
import SplitCusp
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)

open GRPoint GRTrace WordComparison
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)
    (red : GeomReductive (neutral B))
    (hf : EscapeAll (G := G) k I J Λ)
    (r : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include red hf r ha hi hπ hne hℓ in
theorem point_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz (fun K => wordOperator (L K)) E} =
    GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s} :=
  full_spectrum k I J Λ hr hc hu hz _ (GRHull.neutral_split red) (reduce_groups (frame_closed B) (GRMirror.complete _) (GRHull.neutral_parabolic red)) (finite_by_points k I J Λ hf) r
    (fun K => component_leg B _ (r K) (ha K))
    (fun K => inertia_leg B _ (hi K)) hπ hne hℓ

include red hf r ha hi hπ hne hℓ in
theorem point_spectrum_nonempty (hg : GloballyGeneric G k π e) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz (fun K => wordOperator (L K)) (finite_by_points k I J Λ hf) r hπ hg (base_level G.group k)
  obtain ⟨s,hs,_⟩ := Set.ext_iff.mp (leg_spectrum k I J Λ hr hc hu hz L (GRHull.neutral_split red) (GRMirror.complete _) (GRHull.neutral_parabolic red) (finite_by_points k I J Λ hf) r ha hi hπ hne hℓ) E |>.mp hE
  exact ⟨s,hs⟩

include red hf r ha hi hπ hne hℓ in
theorem point_spectrum_finite (hg : GloballyGeneric G k π e)
    (compat : BundleCompatible k I J Λ (fun K => wordOperator (L K)))
    (hecke : BundleHecke k I J Λ (fun K => wordOperator (L K))) :
    let S := GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s}
    S.Finite ∧ S.Nonempty := by
  have h := generic_finite_nonempty k I J Λ hr hc hu hz (fun K => wordOperator (L K))
    (finite_by_points k I J Λ hf) r hπ hg (base_level G.group k) compat hecke
  dsimp only at h
  rw [point_spectrum k I J Λ hr hc hu hz L red hf r ha hi hπ hne hℓ] at h
  exact h

end
end ResearchSupport.Defs.Ramanujan.C3
