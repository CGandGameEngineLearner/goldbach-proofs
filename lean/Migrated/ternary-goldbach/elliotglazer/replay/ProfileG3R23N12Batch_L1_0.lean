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
import ProfileG3R23N12Batch_L0_0
import ProfileG3R23N12Batch_L0_1
import ProfileG3R23N12Batch_L0_2
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.branch 96 (.leaf etabP96) (.leaf etabP192)))
def atab : Table Entry := (.leaf atabP0)
def v23 (i : Nat) := args23.getD i 0
def w23 : Table Entry := (.branch 288 (.branch 96 (.leaf w23P0) (.branch 96 (.leaf w23P96) (.leaf w23P192))) (.branch 192 (.branch 96 (.leaf w23P288) (.leaf w23P384)) (.branch 96 (.leaf w23P480) (.leaf w23P576))))
def v24 (i : Nat) := args24.getD i 0
def w24 : Table Entry := (.branch 192 (.branch 96 (.leaf w24P0) (.leaf w24P96)) (.branch 96 (.leaf w24P192) (.branch 96 (.leaf w24P288) (.leaf w24P384))))
def v25 (i : Nat) := args25.getD i 0
def w25 : Table Entry := (.branch 96 (.leaf w25P0) (.branch 96 (.leaf w25P96) (.leaf w25P192)))
end ProfileG3R23N12
