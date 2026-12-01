import LookupSamples
import FirstSampleBank_L0_0
open ExpLookup
namespace FirstSampleBank
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem bank0_ok : bank0.all Sample.check=true := by decide +kernel
#print axioms bank0_ok
theorem bank32_ok : bank32.all Sample.check=true := by decide +kernel
#print axioms bank32_ok
theorem bank64_ok : bank64.all Sample.check=true := by decide +kernel
#print axioms bank64_ok
theorem bank96_ok : bank96.all Sample.check=true := by decide +kernel
#print axioms bank96_ok
theorem bank128_ok : bank128.all Sample.check=true := by decide +kernel
#print axioms bank128_ok
theorem bank160_ok : bank160.all Sample.check=true := by decide +kernel
#print axioms bank160_ok
theorem bank192_ok : bank192.all Sample.check=true := by decide +kernel
#print axioms bank192_ok
theorem bank224_ok : bank224.all Sample.check=true := by decide +kernel
end FirstSampleBank
