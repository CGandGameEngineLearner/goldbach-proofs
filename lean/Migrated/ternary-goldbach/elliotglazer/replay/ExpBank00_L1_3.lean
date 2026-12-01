import BankAccess
import FirstSampleBank
import ExpBank00_L0_0
import ExpBank00_L0_1
import ExpBank00_L0_2
open ExpLookup
namespace ExpBank00
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def bank : BankTree := (.branch 512 (.branch 256 (.branch 128 (.branch 64 (.branch 32 (.leaf FirstSampleBank.bank0) (.leaf FirstSampleBank.bank32)) (.branch 32 (.leaf FirstSampleBank.bank64) (.leaf FirstSampleBank.bank96))) (.branch 64 (.branch 32 (.leaf FirstSampleBank.bank128) (.leaf FirstSampleBank.bank160)) (.branch 32 (.leaf FirstSampleBank.bank192) (.leaf FirstSampleBank.bank224)))) (.branch 128 (.branch 64 (.branch 32 (.leaf b256) (.leaf b288)) (.branch 32 (.leaf b320) (.leaf b352))) (.branch 64 (.branch 32 (.leaf b384) (.leaf b416)) (.branch 32 (.leaf b448) (.leaf b480))))) (.branch 256 (.branch 128 (.branch 64 (.branch 32 (.leaf b512) (.leaf b544)) (.branch 32 (.leaf b576) (.leaf b608))) (.branch 64 (.branch 32 (.leaf b640) (.leaf b672)) (.branch 32 (.leaf b704) (.leaf b736)))) (.branch 128 (.branch 64 (.branch 32 (.leaf b768) (.leaf b800)) (.branch 32 (.leaf b832) (.leaf b864))) (.branch 64 (.branch 32 (.leaf b896) (.leaf b928)) (.branch 32 (.leaf b960) (.leaf b992))))))
end ExpBank00
