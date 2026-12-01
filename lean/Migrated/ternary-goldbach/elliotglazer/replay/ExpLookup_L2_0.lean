import RadixExpData
import ExpLookup_L1_0
open RadixExp
namespace ExpLookup
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem table_check : rows = standardRows := by decide +kernel
end ExpLookup
