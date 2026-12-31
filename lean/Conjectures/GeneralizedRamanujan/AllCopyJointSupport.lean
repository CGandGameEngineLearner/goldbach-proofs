import Mathlib
import Conjectures.GeneralizedRamanujan.FullJointSupport

open ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.GroupModel

private theorem finiteActiveMaps {U A : Type} [AddCommGroup U] [Module ℂ U]
    [Module.Finite ℂ U] (Q : A → Module.End ℂ U)
    (h : ∀ y, Set.Finite {v | Q v y ≠ 0}) : Set.Finite {v | Q v ≠ 0} := by
  let b := Module.finBasis ℂ U
  apply (Set.finite_iUnion (fun i => h (b i))).subset
  intro v hv
  apply Set.mem_iUnion.mpr
  by_contra hn
  apply hv
  apply b.ext
  intro i
  exact Classical.byContradiction fun hi => hn ⟨i, hi⟩

theorem Conjectures.GeneralizedRamanujan.AllCopyJointSupport : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n m : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) [IsTopologicalGroup G.group.adelic] (I : ResearchSupport.Defs.Ramanujan.C3.PureInnerIndex G.group) (J : ∀ i : I.I, i ≠ I.neutral → ResearchSupport.Defs.Ramanujan.C3.InnerPresentation (I.rep i)) (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V) (hz : Λ.subgroup ≤ π.ker),
 ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π →
 (∃ e : V →ₗ[ℂ] ℂ, e ≠ 0 ∧ ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k π e ∧
   ResearchSupport.Defs.Ramanujan.C3.CompactModuloCenter G k π e ∧ ResearchSupport.Defs.Ramanujan.C3.Cuspidal G k π e) →
 ∀ (_K : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic) (T : ResearchSupport.Defs.Ramanujan.C3.BundleOperators k I J Λ B), ResearchSupport.Defs.Ramanujan.C3.BundleFinite k I J Λ → (∀ D i j, Commute (T D i) (T D j)) → ResearchSupport.Defs.Ramanujan.C3.BundleCompatible k I J Λ T → ResearchSupport.Defs.Ramanujan.C3.BundleHecke k I J Λ T → ∃! S : Set (ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → ℂ), S.Finite ∧ S.Nonempty ∧ ∀ (D : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic) (x : ResearchSupport.Defs.Ramanujan.C3.GroupModel.fixedSpace π D.group), x ≠ 0 → ∀ (v : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → ℂ) (P : Module.End ℂ (ResearchSupport.Defs.Ramanujan.C3.CuspidalBundle k I J Λ D.group)), ResearchSupport.Defs.Ramanujan.C3.JointProjection (T D) v P → (v ∈ S ↔ (∃ e : V →ₗ[ℂ] ℂ, e ≠ 0 ∧
       ∃ (hr : ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k π e)
         (hc : ResearchSupport.Defs.Ramanujan.C3.CompactModuloCenter G k π e) (hu : ResearchSupport.Defs.Ramanujan.C3.Cuspidal G k π e),
       P (ResearchSupport.Defs.Ramanujan.C3.embedCusp k I J Λ D.group hr hc hu hz D.op x) ≠ 0))) := by
  classical
  intro k F _ _ _ _ _ n m G _ I J Λ B V _ _ π hz hπ hex K T hf comm compat hecke
  obtain ⟨e,he,hr,hc,hu⟩ := hex
  obtain ⟨w,hw⟩ := Function.ne_iff.mp (show (⇑e) ≠ (fun _ => (0 : ℂ)) from
    fun h => he (LinearMap.ext fun y => congrFun h y))
  obtain ⟨D,_,hd⟩ := smooth_level K w hπ
  let x : fixedSpace π D.group := ⟨w,hd⟩
  have hx : x ≠ 0 := by
    intro h
    have hw0 : w = 0 := congrArg Subtype.val h
    apply hw
    change e w = 0
    rw [hw0, map_zero]
  let _ := hf D
  choose Q hQ using fun v => (jointProject (T D) (comm D) v).exists
  let S : Set (ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → ℂ) :=
    {v | ∃ f : V →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∃ (r : RationalEval k π f)
      (c : CompactModuloCenter G k π f) (u : Cuspidal G k π f),
      ∃ L, InBundleSpectrum k I J Λ r c u hz T v L}
  have test (L : BundleLevel G.group.adelic) (y : fixedSpace π L.group) (hy : y ≠ 0)
      (v) (P) (hp : JointProjection (T L) v P) :
      v ∈ S ↔ ∃ f : V →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∃ (r : RationalEval k π f)
        (c : CompactModuloCenter G k π f) (u : Cuspidal G k π f),
        P (embedCusp k I J Λ L.group r c u hz L.op y) ≠ 0 := by
    constructor
    · rintro ⟨f,hf',r,c,u,h⟩
      exact ⟨f,hf',r,c,u,(spectrum_test k I J Λ r c u hz T v hf hπ comm compat hecke L y hy P hp).mp h⟩
    · rintro ⟨f,hf',r,c,u,h⟩
      exact ⟨f,hf',r,c,u,L,P,hp,y,h⟩
  refine ⟨S,⟨?_,?_,test⟩,?_⟩
  · apply (finiteActiveMaps Q (finite_spectrum (T D) Q hQ (jointSpan _ (comm D)))).subset
    intro v hv
    obtain ⟨f,_,r,c,u,h⟩ := (test D x hx v _ (hQ v)).mp hv
    change Q v ≠ 0
    intro z
    exact h (congrArg (fun p : Module.End ℂ (CuspidalBundle k I J Λ D.group) =>
      p (embedCusp k I J Λ D.group r c u hz D.op x)) z)
  · let j := embedCusp k I J Λ D.group hr hc hu hz D.op
    have inj := embedCusp_injective k I J Λ D.group hr hc hu hz D.op hπ.1 he
    have hj : j x ≠ 0 := fun h => hx (inj (h.trans (map_zero j).symm))
    obtain ⟨v,hv⟩ := spectrum_exists (T D) Q hQ (jointSpan _ (comm D)) (j x) hj
    exact ⟨v,e,he,hr,hc,hu,D,Q v,hQ v,x,hv⟩
  · rintro A ⟨_,_,ha⟩
    apply Set.ext
    intro v
    exact (ha D x hx v _ (hQ v)).trans (test D x hx v _ (hQ v)).symm
