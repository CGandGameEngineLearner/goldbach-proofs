import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Comparison
import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Motives
-- SPDX-License-Identifier: Apache-2.0

/-! Reassemble the individual motivic factors with their multiplicities. -/
noncomputable section
namespace HWContinuation
open Filter GaussianFoundations GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives (Qbar GalQ)
open Systems LanglandsGroupTheory FiniteCoverTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
  {D : Stage L Z} {k : IntermediateField ℚ Qbar} [NumberField k]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : PureFamily k ι}

theorem of_sum (s : Multiset (GalQ → ℂ))
    (h : ∀ χ ∈ s, Continues (packet (localRoots k χ))) :
    Continues (packet fun v => s.bind fun χ => localRoots k χ v) := by
  induction s using Multiset.induction_on with
  | empty => simpa [packet_zero] using (Continues.one)
  | cons χ s ih =>
    simp only [Multiset.cons_bind, packet_add]
    exact (h χ (Multiset.mem_cons_self ..)).mul
      (ih fun ξ m => h ξ (Multiset.mem_cons_of_mem m))

theorem of_system [Integers.Large L] (A : OverRationals (frob D.E.toCover))
    (names : D.StageCoverCondition) (S : PureFamily k ι) :
    Continues (packet (localRoots k (S.val.char ι))) := by
  obtain ⟨Λ, b⟩ := names k k (RingEquiv.refl k)
  have eq : localRoots k (S.val.char ι) = fun v =>
      (pieces k.fixingSubgroup (S.val.char ι)).bind fun χ => localRoots k χ v := by
    funext v
    simp only [localRoots, normalized, (S.val.isChar ι).eigen_eq_bind (frobAt v).2,
      Multiset.map_bind]
  rw [eq]
  refine of_sum _ fun χ m => ?_
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  exact of_motive A b S U

def Reduction : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K], ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

theorem of_stage [Integers.Large L] (D : Stage L Z) (names : D.StageCoverCondition)
    (A : OverRationals (frob D.E.toCover)) : Reduction := by
  intro K _ _ E _
  let e := (IsAlgClosed.lift : K →ₐ[ℚ] Qbar).equivFieldRange.toRingEquiv
  have := NumberField.of_ringEquiv _ _ e
  obtain ⟨ι⟩ : Nonempty (ℚ_[2] →+* ℂ) := inferInstance
  obtain ⟨t, S, norm, m⟩ := arithmetic E e ι
  refine compare_series E t norm (packet_congr (of_system A names S) ?_)
  exact m.mono fun v h => h _ (Ideals.isFrobAt_frobAt v)

end HWContinuation
