import Lib.CM.Colmez.HodgeDualPair
import Lib.Weil.Construction.ThetaDictionary

/-!
# The period lattice of the Weil dictionary is self-dual for the Hodge pairing

The Hodge pairing `(w, z) ↦ (∑ Im (w i * conj (z i))) / π` on `ι → ℂ`
(`ERH.Colmez.hodgePeriodPairing`, erh-1) is minus the Riemann form of the Fock form
(`New.fockForm`), so the two have the same dual lattices. The period lattice
`New.realLattice E N` of a CM field with a Weil datum is its own dual for the Riemann form of the
Fock form (Team C: `New.dualLattice_fockForm_le_realLattice`, `New.IsAppellHumbert.le_dualLattice`;
erh-5 uses the same two facts in `CMPrincipalRiemannForm.lean`). Hence

> `(hodgePeriodPairing (InfinitePlace E × N)).dualSubmodule (realLattice E N) = realLattice E N`:

a model uniformised by the Weil dictionary is, with itself, a Hodge dual pair — the principal
polarisation in the language of `HodgeDualPair.lean` — and Lemma 2.1 (`kappa_mul_kappa_eq_one`)
gives `κ = 1` for its period data, in agreement with `New.covolume_realLattice`.
-/

noncomputable section

namespace New.Arakelov

open Complex NumberField
open scoped ComplexConjugate

/-- The Hodge pairing is minus the Riemann form of the Fock form. -/
lemma hodgePeriodPairing_eq_neg_riemannForm (ι : Type) [Fintype ι] (w z : ι → ℂ) :
    ERH.Colmez.hodgePeriodPairing ι w z = -(New.fockForm ι).riemannForm w z := by
  have h1 : (star w ⬝ᵥ z).im = -∑ i, (w i * conj (z i)).im := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (star z ⬝ᵥ w).im = ∑ i, (w i * conj (z i)).im := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change (∑ i, (w i * conj (z i)).im) / Real.pi = _
  rw [New.riemannForm_def, New.fockForm_apply, New.fockForm_apply, Complex.sub_im, h1, h2]
  field_simp
  ring

/-- The Hodge pairing and the Riemann form of the Fock form have the same dual lattices. -/
lemma dualSubmodule_hodgePeriodPairing (ι : Type) [Fintype ι] (L : Submodule ℤ (ι → ℂ)) :
    (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule L =
      (New.fockForm ι).riemannForm.dualSubmodule L := by
  ext x
  simp only [LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro h y hy
    have h1 := h y hy
    rw [hodgePeriodPairing_eq_neg_riemannForm] at h1
    exact neg_mem_iff.1 h1
  · intro h y hy
    rw [hodgePeriodPairing_eq_neg_riemannForm]
    exact neg_mem_iff.2 (h y hy)

/-- **The period lattice of the Weil dictionary is self-dual for the Hodge pairing.** -/
theorem dualSubmodule_hodgePeriodPairing_realLattice (E N : Type) [Field E] [New.CMType E]
    [New.WeilData E] [Fintype N] [DecidableEq N] :
    (ERH.Colmez.hodgePeriodPairing (InfinitePlace E × N)).dualSubmodule (New.realLattice E N) =
      New.realLattice E N := by
  rw [dualSubmodule_hodgePeriodPairing]
  let b : (InfinitePlace E × N → ℂ) →L[ℂ] (InfinitePlace E × N → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      conj (New.Φ i.1 (New.WeilData.traceOne : E)) • ContinuousLinearMap.proj i
  have H := New.isAppellHumbert_realLattice (b := b) (fun _ _ ↦ rfl)
  change (New.fockForm (InfinitePlace E × N)).riemannForm.dualSubmodule (New.realLattice E N) = _
  simpa only [New.RealComplexForm.dualLattice, Submodule.copy_eq] using
    (New.dualLattice_fockForm_le_realLattice H).antisymm H.le_dualLattice

end New.Arakelov
