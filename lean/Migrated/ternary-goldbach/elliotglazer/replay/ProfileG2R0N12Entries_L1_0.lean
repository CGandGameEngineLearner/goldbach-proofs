import ScaledEntries
import ProfileG2R0N12Data
import ProfileG2R0N12Entries_L0_0
open ScaledGrid ExpLookup
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem bankOk : samples.all Sample.check=true := by decide +kernel
def bankIds : Table Nat := (.branch 96 (.leaf bankIdsP0) (.leaf bankIdsP96))
theorem a0 : Checked acheck 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem a48 : Checked acheck 48 49 := segment_sound (size:=1) (by decide +kernel)
end ProfileG2R0N12
