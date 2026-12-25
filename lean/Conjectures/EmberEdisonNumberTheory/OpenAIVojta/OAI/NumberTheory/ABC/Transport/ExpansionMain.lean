module

public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.ExpansionSpec
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.ExpansionPath
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.BoxMain
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.HermiteMain

/-!
# Box expansion (end of §7)
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

public theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established

end OAI.NumberTheory.ABC.Transport.Expansion
