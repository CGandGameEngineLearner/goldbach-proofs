import ScaledEntries
import ProfileG2R0N12Data
import ProfileG2R0N12Entries_L0_0
import ProfileG2R0N12Entries_L1_0
import ProfileG2R0N12Entries_L4_0
open ScaledGrid ExpLookup
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (sampleAt_checked samples bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG2R0N12
