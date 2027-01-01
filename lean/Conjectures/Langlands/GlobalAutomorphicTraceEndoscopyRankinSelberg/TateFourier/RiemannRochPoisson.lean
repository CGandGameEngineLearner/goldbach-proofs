
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.RestrictedPoisson


/-!
The counting identity behind adelic Riemann–Roch: apply Poisson summation to
the characteristic function of a compact open additive subgroup. Both cardinalities
are proved finite before replacing any sum by a natural number.
-/

noncomputable section
open MeasureTheory Set
namespace LFInfra.TateFourier.Poisson

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] (Γ B : AddSubgroup G)

/-- Lattice points in the test subgroup. -/
def points : Set Γ := {γ | (γ : G) ∈ B}

/-- Lattice-quotient frequencies annihilating the test subgroup. -/
def orthogonal : Set (Dual Γ) := {χ | ∀ b ∈ B, χ.val b = 1}

theorem sum_on_support {X : Type*} {g : X → ℂ} {S : Set X}
    (hf : Function.HasFiniteSupport g) (c : ℂ) (hc : c ≠ 0)
    (hin : ∀ x ∈ S, g x = c) (hout : ∀ x ∉ S, g x = 0) :
    S.Finite ∧ (∑' x, g x) = S.ncard * c := by
  have h : S.Finite := Set.Finite.subset hf fun x hx ↦ (hin x hx).trans_ne hc
  refine ⟨h, ?_⟩
  rw [tsum_eq_sum (s := h.toFinset) (fun x hx ↦ hout x (mt h.mem_toFinset.mpr hx)),
    ncard_eq_toFinset_card S h]
  exact (Finset.sum_congr rfl (fun x hx ↦ hin x (h.mem_toFinset.mp hx))).trans
    (by rw [Finset.sum_const, nsmul_eq_mul])

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

theorem subgroup_coefficient (hB : IsClopen (B : Set G))
    (χ : Dual Γ) (hχ : χ ∈ orthogonal Γ B) :
    coefficient μ (LocallyConstant.charFn ℂ hB) χ = (μ.real (B : Set G) : ℂ) := by
  unfold coefficient
  rw [LocallyConstant.coe_charFn]
  simp_rw [← Set.indicator_mul_left]
  rw [integral_indicator hB.isOpen.measurableSet]
  calc
    _ = ∫ _x in (B : Set G), (1 : ℂ) ∂μ :=
      setIntegral_congr_fun hB.isOpen.measurableSet (fun x hx ↦ by simp [hχ x hx])
    _ = _ := by simp

variable [IsTopologicalAddGroup G] [μ.IsAddHaarMeasure]

theorem subgroup_zero (hB : IsClopen (B : Set G))
    (χ : Dual Γ) (hχ : χ ∉ orthogonal Γ B) :
    coefficient μ (LocallyConstant.charFn ℂ hB) χ = 0 := by
  change ¬ ∀ b ∈ B, χ.val b = 1 at hχ
  push Not at hχ
  obtain ⟨b, hb, hn⟩ := hχ
  refine coefficient_zero χ (p := b) ?_ hn
  intro x
  by_cases hx : x ∈ B
  · rw [(LocallyConstant.charFn_eq_one ℂ _ hB).mpr (B.add_mem hx hb),
      (LocallyConstant.charFn_eq_one ℂ _ hB).mpr hx]
  · rw [(LocallyConstant.charFn_eq_zero ℂ _ hB).mpr (mt (B.add_mem_cancel_right hb).mp hx),
      (LocallyConstant.charFn_eq_zero ℂ _ hB).mpr hx]

variable [T2Space G] [TotallyDisconnectedSpace G] [WeaklyLocallyCompactSpace G]
  [DiscreteTopology Γ] [Countable Γ] [CompactSpace (G ⧸ Γ)]

/-- For a divisor subgroup, the two counts become the sizes of the spaces of
sections of the divisor and its canonical complement after identifying the dual. -/
theorem riemann_roch_counting (ho : IsOpen (B : Set G)) (hk : IsCompact (B : Set G)) :
    (points Γ B).Finite ∧ (orthogonal Γ B).Finite ∧
    (points Γ B).ncard * (addCovolume Γ G μ).toReal =
      (orthogonal Γ B).ncard * μ.real (B : Set G) := by
  have hB : IsClopen (B : Set G) := ⟨hk.isClosed, ho⟩
  let f := LocallyConstant.charFn ℂ hB
  have hf : HasCompactSupport (f : G → ℂ) := HasCompactSupport.intro hk
    fun x hx ↦ (LocallyConstant.charFn_eq_zero ℂ x hB).mpr hx
  have hn : (μ.real (B : Set G) : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_ne_zero_iff hk.measure_ne_top).mpr
      (ho.measure_ne_zero μ ⟨0, B.zero_mem⟩)
  obtain ⟨hp, he⟩ := sum_on_support (S := points Γ B) (lattice_support Γ hf)
    1 one_ne_zero (fun γ h ↦ (LocallyConstant.charFn_eq_one ℂ (γ : G) hB).mpr h)
    (fun γ h ↦ (LocallyConstant.charFn_eq_zero ℂ (γ : G) hB).mpr h)
  obtain ⟨hd, he'⟩ := sum_on_support (spectral_support f.isLocallyConstant hf) _ hn
    (subgroup_coefficient Γ B μ hB) (subgroup_zero Γ B μ hB)
  refine ⟨hp, hd, ?_⟩
  obtain ⟨h₀, htop, heq⟩ := cocompact Γ μ f.isLocallyConstant hf
  have hc : ((addCovolume Γ G μ).toReal : ℂ) ≠ 0 := by
    exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨h₀, htop⟩
  change (∑' γ : Γ, f γ) = _ * (∑' χ : Dual Γ, coefficient μ f.toFun χ) at heq
  rw [he, he', mul_one] at heq
  have h := congrArg (fun z : ℂ ↦ ((addCovolume Γ G μ).toReal : ℂ) * z) heq
  rw [mul_inv_cancel_left₀ hc, mul_comm _ ((points Γ B).ncard : ℂ)] at h
  exact_mod_cast h

end LFInfra.TateFourier.Poisson
