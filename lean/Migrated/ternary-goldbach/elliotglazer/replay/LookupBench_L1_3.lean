import ExpLookup
import LookupBench_L0_3
open RadixExp
namespace LookupBench
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem c768 : p768.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c800 : p800.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c832 : p832.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c864 : p864.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c896 : p896.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c928 : p928.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c960 : p960.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c992 : p992.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
end LookupBench
