import ScaledEntries
import ProfileG3R0N12Data
import ProfileG3R0N12Entries_L2_0
open ScaledGrid ExpLookup
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem e48 : Checked echeck 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem e96 : Checked echeck 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem e144 : Checked echeck 144 192 := segment_sound (size:=48) (by decide +kernel)
theorem e192 : Checked echeck 192 231 := segment_sound (size:=39) (by decide +kernel)
theorem atanOK (i : Nat) (hi : i < 49) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
end ProfileG3R0N12
