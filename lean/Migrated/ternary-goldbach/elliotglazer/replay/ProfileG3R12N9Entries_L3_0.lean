import ScaledEntries
import ProfileG3R12N9Data
import ProfileG3R12N9Entries_L2_0
open ScaledGrid ExpLookup
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem e48 : Checked echeck 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem e96 : Checked echeck 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem e144 : Checked echeck 144 152 := segment_sound (size:=8) (by decide +kernel)
theorem atanOK (i : Nat) (hi : i < 40) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
end ProfileG3R12N9
