
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.Regression



/-!
# GL₂ Weil–Deligne operators and affine spectral correspondence

* `WD.Datum.classEquiv` and `WD.Datum.classEquiv_tensor` classify operator
  triples by four depth-zero families of labels.
* `WD.Datum.twisted_L` computes the reverse characteristic polynomial on
  inertia-fixed vectors killed by monodromy. `DepthZero.characterize` uses
  residue-field Gauss sums for the epsilon polynomials.
* `hitchin_kostant`, `Higgs.bnr`, `freeLine_iff_cyclic`, and
  `centralizerEquiv` work over arbitrary commutative rings.

The labels do not construct smooth automorphic representations.
-/

