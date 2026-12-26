import Mathlib
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part08DupJumpAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part12EndJoinPairs
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part27ParInterior
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part30ParSeamsStaticEven
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part33ParSliceDry

/-
The first width is arbitrary throughout. Recession along rays removes the
biases. Looking along the two diagonal rays then gives either one common
shallow representation or a pair of representations with two shared gates.
On the kernel of their odd parts, opposite winners determine the geometry
of the remaining coordinates. The rank of the two gate displacements splits
the proof into independent, parallel, and zero displacements. Comparisons of
one-sided derivatives use exact identities on sufficiently short rays.
-/
theorem Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f : ¬ (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    let Rep : (N p q : ℕ) → Prop :=
      fun N p q => ∃ W a U b v c, IsMax N (F N p q W a U b v c)
    ∃ p : ℕ, Rep 5 p 4) := by
  rintro ⟨p,W,a,U,b,v,c,h⟩
  rcases MaxFive.Reduction.reduce W a U b v c h with hs | hd
  · exact hs.elim MaxFive.Single.impossible
  apply hd.elim
  intro d
  refine d.twin.cases_of_twin MaxFive.Single.impossible (fun _ h => h.impossible)
    (fun _ h => h.no_endpoint) (fun _ _ h => h.impossible) ?_
    (fun _ _ h => h.impossible) (fun _ _ _ h => h.impossible)
  intro n l t i
  rcases i.lo.eq_or_lt with e|e
  · subst l
    exact i.static_impossible
  exact i.positive_impossible e
