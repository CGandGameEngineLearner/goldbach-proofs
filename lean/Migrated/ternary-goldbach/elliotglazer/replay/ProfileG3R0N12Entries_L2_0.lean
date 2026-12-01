import ScaledEntries
import ProfileG3R0N12Data
import ProfileG3R0N12Entries_L0_1
import ProfileG3R0N12Entries_L1_0
import ProfileG3R0N12Entries_L1_1
open ScaledGrid ExpLookup
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem bankOk : bank.checked := ⟨⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,samples96Ok⟩⟩,⟨⟨samples128Ok,samples160Ok⟩,⟨samples192Ok,samples224Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
theorem aa : Checked acheck 0 49 := (Checked.join a0 a48)
end ProfileG3R0N12
