
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.PoissonSummation
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.LocallyConstant.Algebra


/-!
A compact fundamental domain constructed from a small compact open subgroup.
This removes all fundamental-domain assumptions from Poisson summation, in particular
for a restricted product of totally disconnected locally compact additive groups.
-/

noncomputable section
open MeasureTheory Set Topology
open scoped Pointwise
namespace LFInfra.TateFourier.Poisson

section Group
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [T2Space G] [TotallyDisconnectedSpace G] [WeaklyLocallyCompactSpace G]
  (Γ : AddSubgroup G) [DiscreteTopology Γ]

/-- Choose a compact clopen test set meeting the lattice only at zero. Its
indicator's period group is a compact open subgroup with the same property. -/
theorem separating_test :
    ∃ f : G → ℂ, IsLocallyConstant f ∧ HasCompactSupport f ∧
      IsCompact (periods f : Set G) ∧ ∀ x ∈ Γ, x ∈ periods f → x = 0 := by
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp (isOpen_discrete ({0} : Set Γ))
  have hu (x : Γ) : (x : G) ∈ U ↔ x = 0 := Set.ext_iff.mp he x
  obtain ⟨K, hc, hk⟩ := exists_compact_mem_nhds (0 : G)
  have hn := Filter.inter_mem hk (hU.mem_nhds ((hu 0).mpr rfl))
  obtain ⟨W, ⟨hw, hw0⟩, hwk⟩ := (nhds_basis_isClopen (0 : G)).mem_iff.mp hn
  have hcompact : IsCompact W := hc.of_isClosed_subset hw.isClosed fun _ h ↦ (hwk h).1
  let f := LocallyConstant.charFn ℂ hw
  have hf : HasCompactSupport (f : G → ℂ) := HasCompactSupport.intro hcompact
    fun x hx ↦ (LocallyConstant.charFn_eq_zero ℂ x hw).mpr hx
  have hsub : (periods f : Set G) ⊆ W := by
    intro x hx
    apply (LocallyConstant.charFn_eq_one ℂ x hw).mp
    have h : f (0 + x) = f 0 := (show Function.Periodic f x from hx) 0
    rw [zero_add] at h
    exact h.trans ((LocallyConstant.charFn_eq_one ℂ _ hw).mpr hw0)
  refine ⟨f, f.isLocallyConstant, hf, hcompact.of_isClosed_subset
    ((periods f).isClosed_of_isOpen (periods_open f.isLocallyConstant hf)) hsub, ?_⟩
  intro x hx hp
  exact congrArg Subtype.val ((hu ⟨x, hx⟩).mp (hwk (hsub hp)).2)

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace (G ⧸ Γ)] (μ : Measure G)

/-- A finite union of translates of the separating subgroup gives a fundamental
domain with exact (not just almost everywhere) uniqueness of representatives. -/
theorem compact_domain :
    ∃ F : Set G, IsCompact F ∧ IsAddFundamentalDomain Γ F μ := by
  obtain ⟨f, hf, hc, hp, hsep⟩ := separating_test Γ
  let B := periods f
  let D := level Γ f
  let π := QuotientAddGroup.mk' D
  let r := Function.surjInv (QuotientAddGroup.mk'_surjective D)
  have hr (q : G ⧸ D) : π (r q) = q := Function.surjInv_eq _ _
  let F := ⋃ q : G ⧸ D, r q +ᵥ (B : Set G)
  let : Finite (G ⧸ D) := finite_level Γ hf hc
  have hF : IsCompact F := isCompact_iUnion fun q ↦ hp.vadd (r q)
  refine ⟨F, hF, IsAddFundamentalDomain.mk' hF.measurableSet.nullMeasurableSet ?_⟩
  intro x
  have he : x - r (π x) ∈ D := QuotientAddGroup.eq_iff_sub_mem.mp (hr (π x)).symm
  obtain ⟨g, hg, b, hb, heq⟩ := AddSubgroup.mem_sup.mp he
  refine ⟨⟨-g, Γ.neg_mem hg⟩, mem_iUnion.mpr ⟨π x, ?_⟩, ?_⟩
  · exact ⟨b, hb, show r (π x) + b = -g + x by
      linear_combination (norm := abel) heq⟩
  · intro γ hγ
    obtain ⟨q, hq⟩ := mem_iUnion.mp hγ
    obtain ⟨z, hz, hez⟩ := hq
    change r q + z = (γ : G) + x at hez
    have hγ0 : π γ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
      (lattice_le_level Γ γ.property)
    have hz0 : π z = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
      ((show B ≤ D from le_sup_right) hz)
    have hqπ := congrArg π hez
    rw [map_add, map_add, hr, hz0, hγ0, add_zero, zero_add] at hqπ
    subst q
    have hz' : (γ : G) + g = z - b := by
      linear_combination (norm := abel) heq - hez
    have hzero := hsep (γ + g) (Γ.add_mem γ.property hg)
      (hz'.symm ▸ B.sub_mem hz hb)
    exact Subtype.ext (eq_neg_of_add_eq_zero_left hzero)

variable [Countable Γ] [μ.IsAddHaarMeasure]

/-- Poisson summation with Mathlib's intrinsic covolume, no chosen domain. -/
theorem cocompact {f : G → ℂ} (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    addCovolume Γ G μ ≠ 0 ∧ addCovolume Γ G μ ≠ ⊤ ∧
    (∑' γ : Γ, f γ) = ((addCovolume Γ G μ).toReal : ℂ)⁻¹ *
      ∑' χ : Dual Γ, (∫ x, f x * χ.val x ∂μ) := by
  obtain ⟨F, hcF, hF⟩ := compact_domain Γ μ
  rw [hF.covolume_eq_volume μ]
  exact ⟨hF.measure_ne_zero (NeZero.ne μ), hcF.measure_ne_top,
    (lattice hF hcF.measure_ne_top hf hc).2.2⟩

end Group

section Product

variable {ι : Type*} {R : ι → Type*} [∀ i, AddCommGroup (R i)]
  [∀ i, TopologicalSpace (R i)] [∀ i, IsTopologicalAddGroup (R i)]
  [∀ i, T2Space (R i)] [∀ i, TotallyDisconnectedSpace (R i)]
  [∀ i, LocallyCompactSpace (R i)]
  (B : ∀ i, AddSubgroup (R i)) [Fact (∀ i, IsOpen (B i : Set (R i)))]


/-- Restricted-product version. The diagonal subgroup must be a genuine lattice.
The distinguished subgroups need be compact only away from finitely many places. -/
theorem restricted_product (hB : ∀ᶠ i in Filter.cofinite, IsCompact (B i : Set (R i)))
    [MeasurableSpace (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite)] [BorelSpace (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite)] (Γ : AddSubgroup (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite))
    [DiscreteTopology Γ] [Countable Γ] [CompactSpace ((RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite) ⧸ Γ)]
    (μ : Measure (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite)) [μ.IsAddHaarMeasure]
    {f : (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite) → ℂ} (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    addCovolume Γ (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite) μ ≠ 0 ∧ addCovolume Γ (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite) μ ≠ ⊤ ∧
    (∑' γ : Γ, f γ) = ((addCovolume Γ (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite) μ).toReal : ℂ)⁻¹ *
      ∑' χ : Dual Γ, (∫ x, f x * χ.val x ∂μ) := by
  let : LocallyCompactSpace (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite) :=
    RestrictedProduct.locallyCompactSpace_of_addGroup R (B := B) hB
  let : TotallyDisconnectedSpace (RestrictedProduct R (fun i ↦ (B i : Set (R i))) Filter.cofinite) := (totallyDisconnectedSpace_iff _).mpr <|
    isTotallyDisconnected_of_image RestrictedProduct.continuous_coe.continuousOn
      DFunLike.coe_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact cocompact Γ μ hf hc

end Product

end LFInfra.TateFourier.Poisson
