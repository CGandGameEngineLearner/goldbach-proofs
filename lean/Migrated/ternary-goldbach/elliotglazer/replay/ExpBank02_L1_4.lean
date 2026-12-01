import BankAccess
import ExpBank02_L0_0
import ExpBank02_L0_1
import ExpBank02_L0_2
import ExpBank02_L0_3
open ExpLookup
namespace ExpBank02
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def bank : BankTree := (.branch 512 (.branch 256 (.branch 128 (.branch 64 (.branch 32 (.leaf b0) (.leaf b32)) (.branch 32 (.leaf b64) (.leaf b96))) (.branch 64 (.branch 32 (.leaf b128) (.leaf b160)) (.branch 32 (.leaf b192) (.leaf b224)))) (.branch 128 (.branch 64 (.branch 32 (.leaf b256) (.leaf b288)) (.branch 32 (.leaf b320) (.leaf b352))) (.branch 64 (.branch 32 (.leaf b384) (.leaf b416)) (.branch 32 (.leaf b448) (.leaf b480))))) (.branch 256 (.branch 128 (.branch 64 (.branch 32 (.leaf b512) (.leaf b544)) (.branch 32 (.leaf b576) (.leaf b608))) (.branch 64 (.branch 32 (.leaf b640) (.leaf b672)) (.branch 32 (.leaf b704) (.leaf b736)))) (.branch 128 (.branch 64 (.branch 32 (.leaf b768) (.leaf b800)) (.branch 32 (.leaf b832) (.leaf b864))) (.branch 64 (.branch 32 (.leaf b896) (.leaf b928)) (.branch 32 (.leaf b960) (.leaf b992))))))
end ExpBank02
