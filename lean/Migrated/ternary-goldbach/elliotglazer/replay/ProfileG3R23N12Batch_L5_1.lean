import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape1positive
import ProfileTape4positive
import ProfileTape8positive
import ScaledEntries
import DirectSound
import ProfileTape16positiveFormula
import ProfileTape1positiveFormula
import ProfileTape4positiveFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R23N12Batch_L1_0
import ProfileG3R23N12Batch_L1_4
import ProfileG3R23N12Batch_L2_1
import ProfileG3R23N12Batch_L3_2
import ProfileG3R23N12Batch_L4_5
import ProfileG3R23N12Batch_L4_6
import ProfileG3R23N12Batch_L4_7
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked31 : Checked check31 0 185 := (Checked.join (Checked.join row31Part0 row31Part48) (Checked.join row31Part96 row31Part144))
theorem checked32 : Checked check32 0 185 := (Checked.join (Checked.join row32Part0 row32Part48) (Checked.join row32Part96 row32Part144))
theorem checked33 : Checked check33 0 185 := (Checked.join (Checked.join row33Part0 row33Part48) (Checked.join row33Part96 row33Part144))
theorem checked34 : Checked check34 0 185 := (Checked.join (Checked.join row34Part0 row34Part48) (Checked.join row34Part96 row34Part144))
end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 196) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG3R23N12
