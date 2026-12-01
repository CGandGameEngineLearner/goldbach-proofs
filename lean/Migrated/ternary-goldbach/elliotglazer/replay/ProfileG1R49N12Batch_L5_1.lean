import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R49N12Batch_L1_0
import ProfileG1R49N12Batch_L1_3
import ProfileG1R49N12Batch_L1_4
import ProfileG1R49N12Batch_L2_1
import ProfileG1R49N12Batch_L3_2
import ProfileG1R49N12Batch_L4_4
import ProfileG1R49N12Batch_L4_5
import ProfileG1R49N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked57 : Checked check57 0 185 := (Checked.join (Checked.join row57Part0 row57Part48) (Checked.join row57Part96 row57Part144))
theorem checked58 : Checked check58 0 185 := (Checked.join (Checked.join row58Part0 row58Part48) (Checked.join row58Part96 row58Part144))
theorem checked59 : Checked check59 0 185 := (Checked.join (Checked.join row59Part0 row59Part48) (Checked.join row59Part96 row59Part144))
theorem checked60 : Checked check60 0 185 := (Checked.join (Checked.join row60Part0 row60Part48) (Checked.join row60Part96 row60Part144))
end ProfileG1R49N12
open ScaledGrid ExpLookup
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 160) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R49N12
