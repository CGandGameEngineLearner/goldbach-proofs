
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.BNPair
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Decomposition
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Periodic
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Regression
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Retraction

/-!
# Higher rank Bruhat–Tits buildings and Iwahori–Bruhat decomposition

* `Building.verticesEquiv`, `Building.simplex_iff_periodic`, `Building.flags`
  and `Building.flag_realization` describe the lattice complex.
* `Building.common_simplices`, `Building.retract_simplicial` and
  `Building.apartment_retraction` give the apartment comparison.
* `Building.faceFix_all`, `Building.parahoric_iff` and `Building.iw_image`
  distinguish the full chain stabilizer and its integral part.
* `dot_matrix`, `decomposition`, `imLength_formula`, `index_formula`,
  `length_additive` and `quadratic` use actual lattice exponents.
* `BN.sl_pair` and `BN.gl_pair` use the geometric coordinates of the
  fundamental alcove. The two conventions are exchanged by `changeSign`.
-/

