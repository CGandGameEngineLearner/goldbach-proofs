import BankAccess
import FirstSampleBank
import ExpBank00_L0_1
open ExpLookup
namespace ExpBank00
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem b512_ok : b512.all Sample.check=true := by decide +kernel
theorem b544_ok : b544.all Sample.check=true := by decide +kernel
theorem b576_ok : b576.all Sample.check=true := by decide +kernel
theorem b608_ok : b608.all Sample.check=true := by decide +kernel
theorem b640_ok : b640.all Sample.check=true := by decide +kernel
theorem b672_ok : b672.all Sample.check=true := by decide +kernel
theorem b704_ok : b704.all Sample.check=true := by decide +kernel
theorem b736_ok : b736.all Sample.check=true := by decide +kernel
end ExpBank00
