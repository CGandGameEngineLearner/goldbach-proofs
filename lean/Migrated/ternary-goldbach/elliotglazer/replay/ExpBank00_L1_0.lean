import BankAccess
import FirstSampleBank
import ExpBank00_L0_0
open ExpLookup
namespace ExpBank00
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem b256_ok : b256.all Sample.check=true := by decide +kernel
theorem b288_ok : b288.all Sample.check=true := by decide +kernel
theorem b320_ok : b320.all Sample.check=true := by decide +kernel
theorem b352_ok : b352.all Sample.check=true := by decide +kernel
theorem b384_ok : b384.all Sample.check=true := by decide +kernel
theorem b416_ok : b416.all Sample.check=true := by decide +kernel
theorem b448_ok : b448.all Sample.check=true := by decide +kernel
theorem b480_ok : b480.all Sample.check=true := by decide +kernel
end ExpBank00
