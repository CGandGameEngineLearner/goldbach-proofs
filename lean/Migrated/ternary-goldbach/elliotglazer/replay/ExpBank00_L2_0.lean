import BankAccess
import FirstSampleBank
import ExpBank00_L1_0
import ExpBank00_L1_1
import ExpBank00_L1_2
import ExpBank00_L1_3
open ExpLookup
namespace ExpBank00
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem ok : bank.checked := ⟨⟨⟨⟨⟨FirstSampleBank.bank0_ok,FirstSampleBank.bank32_ok⟩,⟨FirstSampleBank.bank64_ok,FirstSampleBank.bank96_ok⟩⟩,⟨⟨FirstSampleBank.bank128_ok,FirstSampleBank.bank160_ok⟩,⟨FirstSampleBank.bank192_ok,FirstSampleBank.bank224_ok⟩⟩⟩,⟨⟨⟨b256_ok,b288_ok⟩,⟨b320_ok,b352_ok⟩⟩,⟨⟨b384_ok,b416_ok⟩,⟨b448_ok,b480_ok⟩⟩⟩⟩,⟨⟨⟨⟨b512_ok,b544_ok⟩,⟨b576_ok,b608_ok⟩⟩,⟨⟨b640_ok,b672_ok⟩,⟨b704_ok,b736_ok⟩⟩⟩,⟨⟨⟨b768_ok,b800_ok⟩,⟨b832_ok,b864_ok⟩⟩,⟨⟨b896_ok,b928_ok⟩,⟨b960_ok,b992_ok⟩⟩⟩⟩⟩
end ExpBank00
