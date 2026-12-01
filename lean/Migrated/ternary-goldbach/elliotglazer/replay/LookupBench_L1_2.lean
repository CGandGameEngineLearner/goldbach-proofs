import ExpLookup
import LookupBench_L0_2
open RadixExp
namespace LookupBench
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem c512 : p512.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c544 : p544.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c576 : p576.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c608 : p608.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c640 : p640.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c672 : p672.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c704 : p704.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c736 : p736.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
end LookupBench
