import Conjectures.LanglandsBridges.Assembly.Canonical

noncomputable section
namespace DanusWeil.Places

variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
variable {P : Type} (v : P → ValuationSubring (AlgebraicClosure F))
  (b : P → ValuationSubring F) (U : Set P)
  (hv : ∀ i (x : F), algebraMap F (AlgebraicClosure F) x ∈ v i ↔ x ∈ b i)
local notation "T" => (b '' U)
local notation "ν" => (fun i => ValuationSubring.valuation (v i))
local notation "J" => inertiaSet k F ν U

include hv full in
theorem projection_kernel : (project k F T).ker = NW k F J := by
  obtain ⟨e,he⟩ := intrinsic_comparison k F full v b U hv
  ext w
  rw [MonoidHom.mem_ker,← he,← map_one e,e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff _

include hv full in
theorem unramified_iff (H : Type) [Group H] [TopologicalSpace H] [T2Space H]
    (a : W k F →* H) (ha : Continuous a) :
    (∀ i ∈ U, inertia k F ν i ≤ a.ker) ↔
      ∃! c : WeilOver k F T →* H, Continuous c ∧ c.comp (project k F T) = a := by
  constructor
  · intro h
    have hn : NW k F J ≤ a.ker := by
      apply Subgroup.topologicalClosure_minimal
      · apply Subgroup.normalClosure_le_normal
        rintro w ⟨i,hi,hw⟩
        exact h i hi hw
      · exact isClosed_eq ha continuous_const
    let d := QuotientGroup.lift (NW k F J) a hn
    have hd : Continuous d := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ha
    obtain ⟨e,he⟩ := intrinsic_comparison k F full v b U hv
    let c := d.comp e.symm.toMulEquiv.toMonoidHom
    have hc : c.comp (project k F T) = a := by
      ext w
      change d (e.symm (project k F T w)) = _
      rw [← he,e.symm_apply_apply];rfl
    refine ⟨c,⟨hd.comp e.symm.continuous,hc⟩,?_⟩
    intro y hy
    ext x
    obtain ⟨w,rfl⟩ := project_surjective k F T x
    exact DFunLike.congr_fun (hy.2.trans hc.symm) w
  · rintro ⟨c,⟨_,hc⟩,_⟩ i hi w hw
    have h : w ∈ (project k F T).ker := by
      rw [projection_kernel k F full v b U hv]
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i,hi,hw⟩)
    rw [← hc,MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp h,map_one]

#print axioms projection_kernel
#print axioms unramified_iff
end DanusWeil.Places
