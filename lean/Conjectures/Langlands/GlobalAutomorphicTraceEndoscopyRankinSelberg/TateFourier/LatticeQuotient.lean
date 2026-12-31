
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.FinitePoisson
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup


/-!
The open group of periods of a test function supplies its own finite Fourier cutoff
on a compact lattice quotient. Neither the cutoff nor uniform local constancy
is a hypothesis.
-/

noncomputable section
open MeasureTheory Set Topology
open scoped Pointwise
namespace LFInfra.TateFourier.Poisson

variable {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) {f : G → ℂ}

/-- All periods, including those that may move a compact open partition. -/
def periods (f : G → ℂ) : AddSubgroup G :=
  { carrier := {p | Function.Periodic f p}, zero_mem' := fun x ↦ by rw [add_zero], add_mem' := fun ha hb ↦ Function.Periodic.add_period ha hb,
    neg_mem' := fun ha ↦ Function.Periodic.neg ha }

/-- The quotient by this subgroup is the finite level needed after periodization. -/
def level (f : G → ℂ) : AddSubgroup G := Γ ⊔ periods f

theorem lattice_le_level : Γ ≤ level Γ f := le_sup_left

theorem shift_sum (x : G) (hx : x ∈ level Γ f) :
    ∑' γ : Γ, f (γ + x) = ∑' γ : Γ, f γ := by
  obtain ⟨a, ha, p, hp, rfl⟩ := AddSubgroup.mem_sup.mp hx
  have ht : Function.Periodic f p := hp
  simp_rw [← add_assoc, ht _]
  exact (Equiv.addRight (⟨a, ha⟩ : Γ)).tsum_eq (fun γ : Γ ↦ f γ)

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- The tube lemma around the compact support gives a uniform neighborhood of zero.
Using its negative as well handles points starting outside the support. -/
theorem periods_open (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    IsOpen (periods f : Set G) := by
  have hs : IsOpen {p : G × G | f (p.1 + p.2) = f p.1} :=
    ((hf.comp_continuous continuous_add).prodMk
      (hf.comp_continuous continuous_fst)) {p : ℂ × ℂ | p.1 = p.2}
  obtain ⟨u, v, _, hv, hsu, hsv, huv⟩ :=
    generalized_tube_lemma hc.isCompact (isCompact_singleton (x := (0 : G))) hs (by
      rintro ⟨x,y⟩ ⟨_, hy⟩
      change y = 0 at hy
      simp [hy])
  have hv0 : (0 : G) ∈ v := hsv rfl
  apply AddSubgroup.isOpen_of_mem_nhds (g := (0 : G))
  refine Filter.mem_of_superset ((hv.inter hv.neg).mem_nhds ⟨hv0, by simpa using hv0⟩) ?_
  intro p hp x
  by_cases hx : f x = 0
  · by_cases hy : f (x + p) = 0
    · exact hy.trans hx.symm
    have h : f (x + p + -p) = f (x + p) :=
      huv (show (x + p, -p) ∈ u ×ˢ v from ⟨hsu (subset_tsupport f hy), hp.2⟩)
    simpa using h.symm
  exact huv (show (x, p) ∈ u ×ˢ v from ⟨hsu (subset_tsupport f hx), hp.1⟩)

theorem level_open (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    IsOpen (level Γ f : Set G) :=
  AddSubgroup.isOpen_of_mem_nhds _ <| Filter.mem_of_superset
    ((periods_open hf hc).mem_nhds (periods f).zero_mem)
    (show periods f ≤ level Γ f from le_sup_right)

theorem finite_level [CompactSpace (G ⧸ Γ)] (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) : Finite (G ⧸ level Γ f) := by
  let D := level Γ f
  let π := QuotientAddGroup.mk' D
  have hk : Γ ≤ π.ker := fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mpr (lattice_le_level Γ hx)
  let ρ := QuotientAddGroup.lift Γ π hk
  have hρ : Continuous ρ :=
    (QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr QuotientAddGroup.continuous_mk
  have hsur : Function.Surjective ρ := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective D y
    exact ⟨x, rfl⟩
  let : CompactSpace (G ⧸ D) := hsur.compactSpace hρ
  let : DiscreteTopology (G ⧸ D) := QuotientAddGroup.discreteTopology (level_open Γ hf hc)
  exact finite_of_compact_of_discrete

/-- Compact support and discreteness rule out a divergent lattice sum. -/
theorem lattice_support [T1Space G] [DiscreteTopology Γ] (hc : HasCompactSupport f) :
    Function.HasFiniteSupport (fun γ : Γ ↦ f γ) := by
  have he : IsClosedEmbedding (fun γ : Γ ↦ (γ : G)) :=
    AddSubgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal
  exact (he.isCompact_preimage hc.isCompact).finite_of_discrete.subset fun _ h ↦ subset_tsupport f h

/-- Continuous complex characters of the additive quotient, viewed on the cover. -/
def Dual := {χ : AddChar G ℂ // Continuous χ ∧ ∀ x ∈ Γ, χ x = 1}

/-- Lift a finite-level frequency to the annihilator of the lattice. -/
def inflate (D : AddSubgroup G) (hle : Γ ≤ D) (ho : IsOpen (D : Set G))
    (χ : AddChar (G ⧸ D) ℂ) : Dual Γ := by
  letI : DiscreteTopology (G ⧸ D) := QuotientAddGroup.discreteTopology ho
  refine ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' D),
    (show Continuous χ from continuous_of_discreteTopology).comp QuotientAddGroup.continuous_mk, ?_⟩
  intro x hx
  change χ (x : G ⧸ D) = 1
  rw [(QuotientAddGroup.eq_zero_iff x).mpr (hle hx), AddChar.map_zero_eq_one]

theorem inflate_injective (D : AddSubgroup G) (hle : Γ ≤ D) (ho : IsOpen (D : Set G)) :
    Function.Injective (inflate Γ D hle ho) := by
  intro χ ψ h
  apply AddChar.compAddMonoidHom_injective_left (QuotientAddGroup.mk' D)
    (QuotientAddGroup.mk'_surjective D)
  exact congrArg Subtype.val h

theorem mem_range_inflate (D : AddSubgroup G) (hle : Γ ≤ D) (ho : IsOpen (D : Set G))
    (χ : Dual Γ) (h : ∀ x ∈ D, χ.val x = 1) :
    χ ∈ range (inflate Γ D hle ho) := by
  have hk : D ≤ χ.val.toAddMonoidHom.ker := fun x hx ↦ h x hx
  refine ⟨AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift D _ hk), ?_⟩
  apply Subtype.ext
  exact DFunLike.ext _ _ fun _ ↦ rfl

end LFInfra.TateFourier.Poisson
