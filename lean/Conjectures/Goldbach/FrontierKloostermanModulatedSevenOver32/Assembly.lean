import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Interface
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Regular
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Support

/-!
In the bounded-scale regime the community half-power estimate suffices.
At large scales the diagonal argument eliminates exceptional spectrum.
-/

namespace WattDS

open MeasureTheory
open BlueMod BlueMod.Exc

/-- Transfer the support theorem to the two measures in spectral Cauchy–Schwarz. -/
theorem full_support (h : DiagonalBound) : FullSupport := by
  have aux : ∀ (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℕ), 0 < R → (∀ n ∈ I, n ≠ 0) →
      ∀ᵐ r ∂FI.repoMu R I a (U : ℝ), (1 : ℝ) / 4 ≤ r := by
    intro R I a U hR hn0
    unfold FI.repoMu
    rw [dite_eq_left ⟨hR, hn0⟩]
    exact (band_support h hR (U : ℝ) I a hn0).mono fun _ hr => hr.1
  refine ⟨fun R n U hR hn => ?_, fun R s J β U hR _ hs => ?_⟩
  · exact aux R {n} FI.one U hR (fun m hm => (Finset.mem_singleton.mp hm) ▸ hn)
  · exact aux R (jIdx s J) _ U hR (jIdx_ne_zero hs J)

open BlueMod.FI in
/-- Assemble the bounds proved in the BlueMod library for the five regions. -/
private theorem half_bound : BlueMod.Target (1/2) := by
  have fixed : RegionBound RegST4 (1/2) :=
    chain_main (oppPost_of specModel kuzOpp_cs) (samePost_of_cs specModel fiInverse_cs)
  refine ((((leaf_weil' (1/2) (by norm_num)).or (leaf_largeSieve' (1/2) (by norm_num))).or
    (leaf_tau' (1/2) (by norm_num))).or (leaf_spectral_main'.or fixed)).mono ?_
  intro R m H J τ _
  by_cases hw : RegW R m H J τ
  · exact .inl (.inl (.inl hw))
  by_cases hl : RegLS R m H J τ
  · exact .inl (.inl (.inr hl))
  by_cases ht : RegTau R m H J τ
  · exact .inl (.inr ht)
  have hard : RegHard R m H J τ := ⟨hw, hl, ht⟩
  exact .inr ((le_or_gt ((m : ℝ) * J) (H ^ 2 * R)).imp (And.intro hard) (And.intro hard))

theorem published_of_diagonal (h : DiagonalBound) : Goldbach.DS7.PublishedKloostermanBoundWith 0 :=
  published_of_target (remove_loss half_bound (WattDS.kls (full_support h)) anorm_le_two)

end WattDS
