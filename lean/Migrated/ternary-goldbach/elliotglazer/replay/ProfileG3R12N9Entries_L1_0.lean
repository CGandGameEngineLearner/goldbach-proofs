import ScaledEntries
import ProfileG3R12N9Data
import ProfileG3R12N9Entries_L0_0
open ScaledGrid ExpLookup
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
def bank : BankTree := (.branch 64 (.branch 32 (.leaf samples0) (.leaf samples32)) (.branch 32 (.leaf samples64) (.branch 32 (.leaf samples96) (.leaf samples128))))
def bankIds : Table Nat := (.branch 96 (.leaf bankIdsP0) (.leaf bankIdsP96))
theorem a0 : Checked acheck 0 40 := segment_sound (size:=40) (by decide +kernel)
end ProfileG3R12N9
