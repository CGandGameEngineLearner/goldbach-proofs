import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L1_0
import ProfileG1R13N12Batch_L1_4
import ProfileG1R13N12Batch_L2_1
import ProfileG1R13N12Batch_L3_2
import ProfileG1R13N12Batch_L4_4
import ProfileG1R13N12Batch_L4_5
import ProfileG1R13N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked21 : Checked check21 0 225 := (Checked.join (Checked.join row21Part0 row21Part48) (Checked.join row21Part96 (Checked.join row21Part144 row21Part192)))
theorem checked22 : Checked check22 0 185 := (Checked.join (Checked.join row22Part0 row22Part48) (Checked.join row22Part96 row22Part144))
theorem checked23 : Checked check23 0 185 := (Checked.join (Checked.join row23Part0 row23Part48) (Checked.join row23Part96 row23Part144))
theorem checked24 : Checked check24 0 185 := (Checked.join (Checked.join row24Part0 row24Part48) (Checked.join row24Part96 row24Part144))
end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 166) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R13N12
