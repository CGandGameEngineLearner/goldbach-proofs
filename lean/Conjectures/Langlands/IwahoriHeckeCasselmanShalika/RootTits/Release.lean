
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.StandardLevi
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.BruhatSL2
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.Regression

/-!
# Finite integral root data, BN-pairs and Chevalley groups

* `FiniteRootDatum.dualWeyl` and `FiniteRootDatum.leviWeyl` identify the Weyl groups
  by their faithful actions on the two full lattices.
* `FiniteRootDatum.factorEquiv` and `FiniteRootDatum.length_factorEquiv` give unique
  parabolic factorization and ambient length additivity.
* `TitsBNPair.bruhat`, `TitsBNPair.bruhatEquiv` and `TitsBNPair.orderIso` give
  the double coset decomposition and standard parabolic classification.
* `A2.commutator`, `C2.commutator` and their opposite-root formulas cover the
  integral matrices. The root parameters of Weyl and torus conjugation use
  the same reflection permutations and pairings as the root data.
-/
