import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_ST_LogDensity
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/ST/LogChebot.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.ST.LogChebot -/
section
noncomputable section
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.RankCircuits
open scoped Classical

 
class LogChebot : Prop where
  density {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) :
    LogDensity (fun p ↦ ∑ v : FinEmb K p, if frobeniusAt v = g then pWeight p else 0) 1

end OAI.NumberTheory.BSD.RADCOM
