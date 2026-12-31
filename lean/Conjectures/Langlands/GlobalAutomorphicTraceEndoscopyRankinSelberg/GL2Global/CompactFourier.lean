
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.LocallyConstant.Basic

/-! Fourier inversion on a compact additive group, with normalized Haar measure.
The frequency set may be infinite. Local constancy supplies the finite quotient. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open MeasureTheory Filter Topology Function

variable {Q : Type*} [AddCommGroup Q]

def periods (f : Q → ℂ) : AddSubgroup Q :=
  { carrier := {a | ∀ x, f (a + x) = f x}, zero_mem' := by simp, add_mem' := by
      intro a b ha hb x
      rw [add_assoc, ha, hb],
    neg_mem' := by
      intro a ha x
      exact (by simpa using ha (-a + x) : f x = f (-a + x)).symm }

variable [TopologicalSpace Q] [IsTopologicalAddGroup Q] [CompactSpace Q]

theorem open_periods {f : Q → ℂ} (hf : IsLocallyConstant f) :
    IsOpen (periods f : Set Q) := by
  have ho : IsOpen {p : Q × Q | f (p.1 + p.2) = f p.2} := by
    exact ((hf.comp_continuous (continuous_fst.add continuous_snd)).prodMk
      (hf.comp_continuous continuous_snd)) {p : ℂ × ℂ | p.1 = p.2}
  obtain ⟨u, v, hu, _, hu₀, hv, h⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : Q))) isCompact_univ ho
      (by rintro ⟨a, x⟩ ⟨ha, _⟩; simp [show a = 0 from ha])
  exact (periods f).isOpen_of_mem_nhds
    (mem_of_superset (hu.mem_nhds (hu₀ (Set.mem_singleton 0)))
      fun a ha x => h (show (a, x) ∈ u ×ˢ v from ⟨ha, hv (Set.mem_univ _)⟩))

/-- The quotient and the descent are constructed separately at each argument of a form. -/
theorem descent {f : Q → ℂ} (hf : IsLocallyConstant f) :
    ∃ H : AddSubgroup Q, IsOpen (H : Set Q) ∧
      ∃ u : (Q ⧸ H) → ℂ, ∀ x, u (QuotientAddGroup.mk' H x) = f x := by
  let H := periods f
  let p := QuotientAddGroup.mk' H
  let r := surjInv (QuotientAddGroup.mk'_surjective H)
  refine ⟨H, open_periods hf, f ∘ r, fun x => ?_⟩
  have h : p (r (p x)) = p x := surjInv_eq (QuotientAddGroup.mk'_surjective H) _
  have hp : r (p x) - x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp h
  simpa [Function.comp_apply, p] using hp x

variable {F : Type*}

/-- A parametrization of the locally constant dual. -/
structure Dual (F Q : Type*) [AddCommGroup Q] [TopologicalSpace Q] where
  char : F → AddChar Q ℂ
  lc : ∀ a, IsLocallyConstant (char a)
  inj : Injective char
  onto : ∀ χ : AddChar Q ℂ, IsLocallyConstant χ → ∃ a, char a = χ

theorem finite_spectrum (D : Dual F Q) (f : Q → ℂ) (hf : IsLocallyConstant f) :
    ∃ (s : Finset F) (c : F → ℂ), ∀ x, f x = ∑ a ∈ s, c a * D.char a x := by
  classical
  obtain ⟨H, ho, u, hu⟩ := descent hf
  let := QuotientAddGroup.discreteTopology ho
  let : Finite (Q ⧸ H) := finite_of_compact_of_discrete
  let p := QuotientAddGroup.mk' H
  have hp : Continuous p := QuotientAddGroup.continuous_mk
  let I := AddChar (Q ⧸ H) ℂ
  let : Fintype I := Fintype.ofFinite _
  have e (χ : I) : ∃ a, D.char a = AddChar.compAddMonoidHom χ p :=
    D.onto _ ((IsLocallyConstant.of_discrete (χ : (Q ⧸ H) → ℂ)).comp_continuous hp)
  choose j hj using e
  have hi : Injective j := by
    intro χ η h
    apply AddChar.compAddMonoidHom_injective_left p (QuotientAddGroup.mk'_surjective H)
    dsimp only
    rw [← hj, ← hj, h]
  let B := AddChar.complexBasis (Q ⧸ H)
  refine ⟨Finset.univ.image j, fun a => (B.repr u) (invFun j a), fun x => ?_⟩
  rw [Finset.sum_image hi.injOn, ← hu x]
  simpa only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddChar.complexBasis_apply,
    leftInverse_invFun hi _, hj, AddChar.compAddMonoidHom_apply, p] using
    (congrFun (B.sum_repr u) (p x)).symm

section Integral
variable [MeasurableSpace Q] [BorelSpace Q] [MeasurableAdd Q]
variable (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

omit [TopologicalSpace Q] [IsTopologicalAddGroup Q] [CompactSpace Q] [BorelSpace Q]
  [IsProbabilityMeasure μ] in
theorem character_mean_zero (χ : AddChar Q ℂ) (h : χ ≠ 0) :
    (∫ x, χ x ∂μ) = 0 := by
  obtain ⟨a, ha⟩ := AddChar.ne_zero_iff.mp h
  have he := integral_add_left_eq_self (μ := μ) (χ : Q → ℂ) a
  simp only [AddChar.map_add_eq_mul, integral_const_mul] at he
  exact (mul_eq_zero.mp (show (χ a - 1) * (∫ x, χ x ∂μ) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr ha)

omit [IsTopologicalAddGroup Q] [CompactSpace Q] [BorelSpace Q] in
theorem orthogonality (D : Dual F Q) [DecidableEq F] (a b : F) :
    (∫ x, D.char a x * D.char b (-x) ∂μ) = if a = b then 1 else 0 := by
  change (∫ x, (D.char a - D.char b) x ∂μ) = _
  split_ifs with h
  · simp [h]
  · exact character_mean_zero μ _ (sub_ne_zero.mpr (D.inj.ne h))

def fourierCoeff (D : Dual F Q) (f : Q → ℂ) (a : F) : ℂ :=
  ∫ x, f x * D.char a (-x) ∂μ

theorem recover_coeff (D : Dual F Q) (f : Q → ℂ) (s : Finset F) (c : F → ℂ)
    (e : ∀ x, f x = ∑ a ∈ s, c a * D.char a x) [DecidableEq F] (b : F) :
    fourierCoeff μ D f b = if b ∈ s then c b else 0 := by
  unfold fourierCoeff
  simp only [e, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp [integral_const_mul, orthogonality]
  · intro a _
    exact (continuous_const.mul ((D.lc a).continuous.mul
      ((D.lc b).continuous.comp continuous_neg))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem compact_inversion (D : Dual F Q) (f : Q → ℂ) (hf : IsLocallyConstant f) :
    (support (fourierCoeff μ D f)).Finite ∧ HasSum (fourierCoeff μ D f) (f 0) := by
  classical
  obtain ⟨s, c, e⟩ := finite_spectrum D f hf
  have hz (b : F) (hb : b ∉ s) : fourierCoeff μ D f b = 0 := by
    simp [recover_coeff μ D f s c e, hb]
  refine ⟨s.finite_toSet.subset (fun b hb => Classical.byContradiction fun h => hb (hz b h)), ?_⟩
  have he : (∑ b ∈ s, fourierCoeff μ D f b) = f 0 := by
    rw [e 0]
    exact Finset.sum_congr rfl fun b hb => by simp [recover_coeff μ D f s c e, hb]
  exact he ▸ hasSum_sum_of_ne_finset_zero hz

end Integral
end LanglandsAutomorphic.GL2Global
