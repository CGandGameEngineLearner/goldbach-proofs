import BankAccess
import FirstSampleBank
import ExpBank00_L0_2
open ExpLookup
namespace ExpBank00
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem b768_ok : b768.all Sample.check=true := by decide +kernel
theorem b800_ok : b800.all Sample.check=true := by decide +kernel
theorem b832_ok : b832.all Sample.check=true := by decide +kernel
theorem b864_ok : b864.all Sample.check=true := by decide +kernel
theorem b896_ok : b896.all Sample.check=true := by decide +kernel
theorem b928_ok : b928.all Sample.check=true := by decide +kernel
theorem b960_ok : b960.all Sample.check=true := by decide +kernel
theorem b992_ok : b992.all Sample.check=true := by decide +kernel
end ExpBank00
