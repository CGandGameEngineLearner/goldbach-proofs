import ExpLookup
import LookupBench_L0_0
open RadixExp
namespace LookupBench
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem c0 : p0.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c32 : p32.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c64 : p64.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c96 : p96.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c128 : p128.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c160 : p160.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c192 : p192.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
theorem c224 : p224.all (fun (n,b) => decide ((eval arithmeticScale ExpLookup.rows n).lo=b.lo ∧ (eval arithmeticScale ExpLookup.rows (n+1)).hi=b.hi))=true := by decide +kernel
end LookupBench
