import New.Colmez.LocalHaar
import Lib.Adelic.Adeles.IdeleModulus

/-!
# The modulus of `K_w^×` is the normalised absolute value

`haarMod_eq_norm`: for a finite place `w` of a number field `K` and `c ∈ K_w^×`, the factor
`haarMod K w c` by which multiplication by `c` scales the Haar measure of `K_w` is the norm `‖c‖`
of the completion (the normalised absolute value `N(w)^{-ord_w(c)}`). This is Team C's
`New.genIndex_eq_inv_norm` (index of `c O_w` in `O_w` through the residue field) read on
`distribHaarChar`.

Consumer: the scalars `|a|^{n/2}` of the local Weil representation (`ERH.Colmez.WeilDatum.opM`) and
the product formula in the automorphy of the theta series (Yuan–Zhang §6.1).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- **The modulus is the normalised absolute value.** -/
theorem haarMod_eq_norm (c : (LocField w)ˣ) : haarMod K w c = ‖(c : LocField w)‖ := by
  have h1 := genIndex_eq_inv_norm c
  rw [genIndex_eq_inv_distribHaarChar, inv_inj] at h1
  exact h1

end ERH.Colmez
