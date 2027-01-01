import Conjectures.LanglandsBridges.Assembly.TwistOrbit
import Conjectures.LanglandsBridges.CuspidalUnramifiedTwistRealization
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ Δ J : Subgroup G} {f y : G → ℂ}
set_option maxHeartbeats 3000000

theorem degreeTwist (D : Constituent Δ J f y)
    (jo : IsOpen (J : Set G)) (jc : IsCompact (J : Set G)) (inc : Γ ≤ Δ)
    {L : Type} [CommGroup L] [TopologicalSpace L] [DiscreteTopology L] [IsMulTorsionFree L]
    (d : G →* L) (b : L →* ℂˣ) (hd : Continuous d) (rat : Γ ≤ d.ker)
    {P : Type} (Y : P → Type) [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) (u : ∀ i, Y i → G)
    (hu : ∀ i z, d (u i z) = 1) (zero : ∀ i, ZeroPeriod y (Y i) (μ i) (u i))
    {I : Type} (n : I → ℕ) (a : ∀ i, Fin (n i) → G) (m : I → L) (s : I → ℂ)
    (ha : ∀ i j, d (a i j) = m i)
    (eig : ∀ i x, ∑ j, y (x*a i j) = s i * y x) :
    ∃ h : G → ℂ, Realized J h ∧
      (∀ K : Subgroup G, IsOpen (K : Set G) → FiniteDimensional ℂ (Invariants (orbit h) K)) ∧
      (∀ z ∈ orbit h, (∀ γ ∈ Γ, ∀ x, z (γ*x) = z x) ∧ SupportMod Δ z ∧
        ∀ i, ZeroPeriod z (Y i) (μ i) (u i)) ∧
      (∃ e : orbit y ≃ₗ[ℂ] orbit h, ∀ z x, (e z).val x = (b (d x) : ℂ) * z.val x) ∧
      ∀ i x, ∑ j, h (x*a i j) = (b (m i) : ℂ) * s i * h x := by
  classical
  have hy : y ∈ orbit y := Submodule.subset_span ⟨1,by simp⟩
  obtain ⟨W,e,formula,cusp,simple,h,hh,nh,fix,he⟩ :=
    CuspidalUnramifiedTwistRealization G L P I Γ d b (orbit y) J Y μ u n a m s
      hd rat jc hu ha (fun z hz => ⟨⟨fun γ hg => (D.2.2.2.2.2.2.1 z hz).2.1 γ (inc hg),
        fun i => orbitPeriods hz (μ i) (u i) (zero i)⟩,D.2.2.2.1 z hz⟩)
      D.2.2.2.2.1 y hy D.1 (fun j hj => funext (D.2.1 j hj))
      (fun i => by funext x; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]; exact eig i x)
  have eq : W = orbit h := (simple h hh nh).symm
  subst W
  refine ⟨h,orbitRealization nh jo (fun j hj => congrFun (fix j hj)) (fun z hz => (cusp z hz).2)
    simple,?_,?_,⟨e,formula⟩,?_⟩
  · intro K ko
    let U := K ⊓ d.ker
    have ou : IsOpen (U : Set G) := ko.inter ((isOpen_discrete ({1} : Set L)).preimage hd)
    let := D.2.2.2.2.2.1 U ou
    let A : Invariants (orbit h) K →ₗ[ℂ] orbit h :=
      Submodule.inclusion (show Invariants (orbit h) K ≤ orbit h from fun _ hz => hz.1)
    let B := (orbit y).subtype.comp (e.symm.toLinearMap.comp A)
    have mem (z) : B z ∈ Invariants (orbit y) U := by
      refine ⟨(e.symm (A z)).property,?_⟩
      intro g hg x
      have aux (t : G) : z.val t = (b (d t) : ℂ) * B z t := by
        have ht := formula (e.symm (A z)) t
        rw [e.apply_symm_apply] at ht
        exact ht
      have E := z.property.2 g hg.1 x
      rw [aux,aux x,map_mul,show d g = 1 from hg.2,mul_one] at E
      exact mul_left_cancel₀ (b (d x)).ne_zero E
    apply FiniteDimensional.of_injective (B.codRestrict _ mem)
    intro x z eq
    have heq : B x = B z := congrArg (fun t : Invariants (orbit y) U => t.val) eq
    exact Subtype.ext (congrArg (fun t : orbit h => t.val) (e.symm.injective (Subtype.ext heq : e.symm (A x) = e.symm (A z))))
  · intro z hz
    refine ⟨(cusp z hz).1.1,?_,(cusp z hz).1.2⟩
    obtain ⟨w,hw⟩ := e.surjective ⟨z,hz⟩
    obtain ⟨C,cc,sup⟩ := (D.2.2.2.2.2.2.1 _ w.property).2.2
    refine ⟨C,cc,fun x hx => sup x ?_⟩
    intro bad
    have hx' := formula w x
    rw [hw,bad,mul_zero] at hx'
    exact hx hx'
  intro i x
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (he i) x
#print axioms degreeTwist
end V1Assembly.TraceRoute
