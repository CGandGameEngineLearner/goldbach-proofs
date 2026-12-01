import ScaledEntries
import ProfileG3R12N9Data
import ProfileG3R12N9Entries_L0_0
import ProfileG3R12N9Entries_L1_0
open ScaledGrid ExpLookup
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem bankOk : bank.checked := ⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,⟨samples96Ok,samples128Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
theorem aa : Checked acheck 0 40 := a0
end ProfileG3R12N9
