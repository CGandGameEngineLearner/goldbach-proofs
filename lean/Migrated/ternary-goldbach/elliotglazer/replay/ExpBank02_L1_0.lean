import BankAccess
import ExpBank02_L0_0
open ExpLookup
namespace ExpBank02
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem b0_ok : b0.all Sample.check=true := by decide +kernel
theorem b32_ok : b32.all Sample.check=true := by decide +kernel
theorem b64_ok : b64.all Sample.check=true := by decide +kernel
theorem b96_ok : b96.all Sample.check=true := by decide +kernel
theorem b128_ok : b128.all Sample.check=true := by decide +kernel
theorem b160_ok : b160.all Sample.check=true := by decide +kernel
theorem b192_ok : b192.all Sample.check=true := by decide +kernel
theorem b224_ok : b224.all Sample.check=true := by decide +kernel
end ExpBank02
