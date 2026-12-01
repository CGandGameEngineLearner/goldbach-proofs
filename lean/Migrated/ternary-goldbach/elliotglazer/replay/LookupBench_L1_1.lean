import ExpLookup
import LookupBench_L0_1
open RadixExp
namespace LookupBench
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem c256 : p256.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c288 : p288.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c320 : p320.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c352 : p352.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c384 : p384.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c416 : p416.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c448 : p448.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c480 : p480.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
end LookupBench
