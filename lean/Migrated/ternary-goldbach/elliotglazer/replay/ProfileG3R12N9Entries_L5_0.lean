import ScaledEntries
import ProfileG3R12N9Data
import ProfileG3R12N9Entries_L1_0
import ProfileG3R12N9Entries_L2_0
import ProfileG3R12N9Entries_L4_0
open ScaledGrid ExpLookup
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem expOK (i : Nat) (hi : i < 152) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG3R12N9
