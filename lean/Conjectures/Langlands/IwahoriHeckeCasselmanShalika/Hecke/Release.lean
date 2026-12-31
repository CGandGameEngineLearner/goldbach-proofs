
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Comparison
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Regression

/-!
# Mixed-level Hecke convolution

The convolution `LFInfra.Hecke.mixed` is defined on Mathlib's `HeckeCosetModule`.
Use `attr [local instance] LFInfra.Hecke.coeffModule LFInfra.Hecke.heckeSemiring
LFInfra.Hecke.heckeAlgebra` for local algebra notat. Over a commutative ring
`heckeRing` supplies the ring structure with the same multiplication.
External clients are compiled separately so the release depends only on Mathlib.
-/
