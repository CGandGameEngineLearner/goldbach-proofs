import ScaledEntries
import ProfileG3R0N12Data
import ProfileG3R0N12Entries_L1_1
import ProfileG3R0N12Entries_L2_0
import ProfileG3R0N12Entries_L4_0
open ScaledGrid ExpLookup
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem expOK (i : Nat) (hi : i < 231) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG3R0N12
