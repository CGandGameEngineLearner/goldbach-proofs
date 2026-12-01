import ScaledEntries
import ProfileG3R0N12Data
import ProfileG3R0N12Entries_L0_0
import ProfileG3R0N12Entries_L0_1
open ScaledGrid ExpLookup
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def bank : BankTree := (.branch 128 (.branch 64 (.branch 32 (.leaf samples0) (.leaf samples32)) (.branch 32 (.leaf samples64) (.leaf samples96))) (.branch 64 (.branch 32 (.leaf samples128) (.leaf samples160)) (.branch 32 (.leaf samples192) (.leaf samples224))))
def bankIds : Table Nat := (.branch 96 (.leaf bankIdsP0) (.branch 96 (.leaf bankIdsP96) (.leaf bankIdsP192)))
theorem a0 : Checked acheck 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem a48 : Checked acheck 48 49 := segment_sound (size:=1) (by decide +kernel)
end ProfileG3R0N12
