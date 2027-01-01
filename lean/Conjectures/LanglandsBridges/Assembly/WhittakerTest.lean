import Conjectures.LanglandsBridges.Assembly.AdelicOccurrence
import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Period

namespace LiuCuspLink
open MeasureTheory AdjointSatake
open scoped Classical
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ K : Subgroup G)

theorem doubleLocallyConstant (ho : IsOpen (K : Set G)) :
    IsLocallyConstant (DoubleCoset.mk Γ K) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have nb : ∀ᶠ y in nhds x, x⁻¹ * y ∈ K :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (show x⁻¹*x ∈ K by simp))
  filter_upwards [nb] with y hy
  exact DoubleCoset.eq.mpr ⟨1,Γ.one_mem,_,K.inv_mem hy,by simp⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- v4 Proposition 6.6 Step 4. A single finitely supported test represents
Whittaker integration on the entire fixed level, including functions of
unbounded support. The weight may include a Haar normalization and ψ⁻¹. -/
theorem finiteTest (X : Type) [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (q : X → Orbit Γ K) (lc : IsLocallyConstant q)
    (w : X → ℂ) (hw : Integrable w μ) :
    ∃ b : Orbit Γ K →₀ ℂ, (↑b.support : Set (Orbit Γ K)) ⊆ Set.range q ∧
      ∀ f : Orbit Γ K → ℂ, (∫ x, w x * f (q x) ∂μ) =
        b.sum (fun y z => z * f y) := by
  have fr : (Set.range q).Finite := by
    let : TopologicalSpace (Orbit Γ K) := ⊥
    let : DiscreteTopology (Orbit Γ K) := ⟨rfl⟩
    exact (isCompact_range lc.continuous).finite_of_discrete
  let part := fun y => {x | q x = y}.indicator w
  have hint (y) : Integrable (part y) μ := hw.indicator (lc.isOpen_fiber y).measurableSet
  let c := fun y => ∫ x, part y x ∂μ
  have sub : Function.support c ⊆ Set.range q := by
    intro y hy
    by_contra h
    have he : part y = 0 := by
      funext x
      exact Set.indicator_of_notMem (show x ∉ {a | q a = y} from fun e => h ⟨x,e⟩) w
    exact hy (by simp [c,he])
  let b := Finsupp.ofSupportFinite c (fr.subset sub)
  have bs : (↑b.support : Set (Orbit Γ K)) ⊆ Set.range q := fun y hy => sub (Finsupp.mem_support_iff.mp hy)
  refine ⟨b,bs,?_⟩
  intro f
  have eq (x) : w x * f (q x) = ∑ y ∈ fr.toFinset, part y x * f y := by
    rw [Finset.sum_eq_single_of_mem (q x) (fr.mem_toFinset.mpr ⟨x,rfl⟩)]
    · simp [part]
    · intro y _ ne; simp [part,Ne.symm ne]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun y _ => (hint y).mul_const (f y))]
  simp_rw [integral_mul_const]
  symm
  apply Finset.sum_subset (s₁ := b.support) (s₂ := fr.toFinset) (f := fun y => b y * f y)
    (fun _ hy => fr.mem_toFinset.mpr (bs hy))
  intro y _ hy
  rw [Finsupp.notMem_support_iff.mp hy,zero_mul]

open LiuAssembly
local instance periodMeasurable (N : Subgroup G) : MeasurableSpace (PeriodDomain Γ N) := borel _
local instance periodBorel (N : Subgroup G) : BorelSpace (PeriodDomain Γ N) := ⟨rfl⟩

def periodClass (N : Subgroup G) (g : G) (x : PeriodDomain Γ N) : Orbit Γ K :=
  DoubleCoset.mk Γ K (x.out.val⁻¹ * g)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem periodClass_mk (N : Subgroup G) (g : G) (n : N) :
    periodClass Γ K N g (QuotientGroup.mk n) = DoubleCoset.mk Γ K (n.val⁻¹ * g) := by
  obtain ⟨a,ha⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf N) n
  unfold periodClass
  rw [ha,Subgroup.coe_mul,mul_inv_rev,mul_assoc]
  exact DoubleCoset.mk_mem_mul (H := Γ) (K := K) ⟨_,Γ.inv_mem (show a.val.val ∈ Γ from a.property)⟩ _

/-- No continuous choice of representatives of the arithmetic quotient is needed. -/
theorem whittakerTest (ho : IsOpen (K : Set G)) (d : Period Γ) (g : G)
    (w : PeriodDomain Γ d.N → ℂ) (hw : Integrable w d.μ) :
    ∃ b : Orbit Γ K →₀ ℂ,
      (↑b.support : Set (Orbit Γ K)) ⊆ Set.range (periodClass Γ K d.N g) ∧
      ∀ f : Orbit Γ K → ℂ, (∫ x, w x * f (periodClass Γ K d.N g x) ∂d.μ) =
        b.sum (fun y z => z * f y) := by
  have := d.compact
  apply finiteTest Γ K _ d.μ _ _ w hw
  let : TopologicalSpace (Orbit Γ K) := ⊥
  let : DiscreteTopology (Orbit Γ K) := ⟨rfl⟩
  apply (IsLocallyConstant.iff_continuous _).mpr
  apply (QuotientGroup.isQuotientMap_mk (Γ.subgroupOf d.N)).continuous_iff.mpr
  have eq : periodClass Γ K d.N g ∘ QuotientGroup.mk =
      fun n : d.N => DoubleCoset.mk Γ K (n.val⁻¹ * g) := funext (periodClass_mk Γ K d.N g)
  rw [eq]
  exact (doubleLocallyConstant Γ K ho).continuous.comp (continuous_subtype_val.inv.mul continuous_const)

#print axioms whittakerTest
end
end LiuCuspLink
