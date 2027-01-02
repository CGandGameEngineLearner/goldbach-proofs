import Conjectures.LanglandsBridges.Assembly.LiuV4.IdealRoute
import Conjectures.LanglandsBridges.V4TwistedInvariantTraceNullstellensatz
namespace LiuGlobalTransfer
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
theorem tracePointDone : TracePointTask :=
  Conjectures.LanglandsBridges.V4TwistedInvariantTraceNullstellensatz
theorem cuspTraceByIdeal (a : CuspIdealTask) : CuspTraceTask :=
  cuspByIdeal a tracePointDone
theorem traceByProperIdeal (a : CuspIdealTask) (s : SupportTask) : TraceOnly :=
  traceByIdeal a tracePointDone s
#print axioms tracePointDone
#print axioms cuspTraceByIdeal
#print axioms traceByProperIdeal
end LiuGlobalTransfer
