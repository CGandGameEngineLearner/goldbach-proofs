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
import ProfileG3R23N12Batch_L0_6
import ProfileG3R23N12Batch_L0_7
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples192Ok : samples192.all Sample.check=true := by decide +kernel
def bank : BankTree := (.branch 96 (.branch 32 (.leaf samples0) (.branch 32 (.leaf samples32) (.leaf samples64))) (.branch 64 (.branch 32 (.leaf samples96) (.leaf samples128)) (.branch 32 (.leaf samples160) (.leaf samples192))))
def bankIds : Table Nat := (.branch 96 (.leaf bankIdsP0) (.branch 96 (.leaf bankIdsP96) (.leaf bankIdsP192)))
end ProfileG3R23N12
