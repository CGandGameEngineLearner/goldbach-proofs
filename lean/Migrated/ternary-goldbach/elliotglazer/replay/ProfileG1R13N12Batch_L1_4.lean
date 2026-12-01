import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_5
import ProfileG1R13N12Batch_L0_6
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def bank : BankTree := (.branch 96 (.branch 32 (.leaf samples0) (.branch 32 (.leaf samples32) (.leaf samples64))) (.branch 32 (.leaf samples96) (.branch 32 (.leaf samples128) (.leaf samples160))))
def bankIds : Table Nat := (.branch 96 (.leaf bankIdsP0) (.leaf bankIdsP96))
end ProfileG1R13N12
