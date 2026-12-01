import BankAccess
import ExpBank01_L1_0
import ExpBank01_L1_1
import ExpBank01_L1_2
import ExpBank01_L1_3
import ExpBank01_L1_4
open ExpLookup
namespace ExpBank01
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem ok : bank.checked := ⟨⟨⟨⟨⟨b0_ok,b32_ok⟩,⟨b64_ok,b96_ok⟩⟩,⟨⟨b128_ok,b160_ok⟩,⟨b192_ok,b224_ok⟩⟩⟩,⟨⟨⟨b256_ok,b288_ok⟩,⟨b320_ok,b352_ok⟩⟩,⟨⟨b384_ok,b416_ok⟩,⟨b448_ok,b480_ok⟩⟩⟩⟩,⟨⟨⟨⟨b512_ok,b544_ok⟩,⟨b576_ok,b608_ok⟩⟩,⟨⟨b640_ok,b672_ok⟩,⟨b704_ok,b736_ok⟩⟩⟩,⟨⟨⟨b768_ok,b800_ok⟩,⟨b832_ok,b864_ok⟩⟩,⟨⟨b896_ok,b928_ok⟩,⟨b960_ok,b992_ok⟩⟩⟩⟩⟩
end ExpBank01
