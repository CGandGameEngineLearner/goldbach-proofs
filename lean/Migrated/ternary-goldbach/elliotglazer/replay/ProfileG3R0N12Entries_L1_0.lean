import ScaledEntries
import ProfileG3R0N12Data
import ProfileG3R0N12Entries_L0_0
open ScaledGrid ExpLookup
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
theorem samples160Ok : samples160.all Sample.check=true := by decide +kernel
theorem samples192Ok : samples192.all Sample.check=true := by decide +kernel
theorem samples224Ok : samples224.all Sample.check=true := by decide +kernel
end ProfileG3R0N12
