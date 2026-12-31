import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

namespace Gk05
open CertTree

private def c_p6_i0_p15 : List CertTree := []
private theorem th_p6_i0_p15 : checkPairCert (6) 0x8820 5 15 hUAList c_p6_i0_p15 = true := rfl
private def c_p6_i0_p24 : List CertTree := []
private theorem th_p6_i0_p24 : checkPairCert (6) 0x1008820 5 24 hUAList c_p6_i0_p24 = true := rfl
private def c_p6_i0_p26 : List CertTree := []
private theorem th_p6_i0_p26 : checkPairCert (6) 0x5008820 5 26 hUAList c_p6_i0_p26 = true := rfl
private def c_p6_i0_p29 : List CertTree := [L [0x1a301c3c0010004]]
private theorem th_p6_i0_p29 : checkPairCert (6) 0x25008820 5 29 hUAList c_p6_i0_p29 = true := rfl
private def c_p6_i0_p44 : List CertTree := []
private theorem th_p6_i0_p44 : checkPairCert (6) 0x100025008820 5 44 hUAList c_p6_i0_p44 = true := rfl
private def c_p6_i0_p51 : List CertTree := []
private theorem th_p6_i0_p51 : checkPairCert (6) 0x8100025008820 5 51 hUAList c_p6_i0_p51 = true := rfl
private def c_p6_i0_p59 : List CertTree := []
private theorem th_p6_i0_p59 : checkPairCert (6) 0x808100025008820 5 59 hUAList c_p6_i0_p59 = true := rfl
private def c_p6_i0_p60 : List CertTree := [L [0x1393a1c680010004]]
private theorem th_p6_i0_p60 : checkPairCert (6) 0x1808100025008820 5 60 hUAList c_p6_i0_p60 = true := rfl
private def c_p6_i0_p65 : List CertTree := [L [0x323826c14cc293851e0a2a140030004],L [0x9b41278266148c28f05000a0010ece9d983b1e22cc0020004],L [0x58f0b0e90332030403c0028004]]
private theorem th_p6_i0_p65 : checkPairCert (6) 0x21808100025008820 5 65 hUAList c_p6_i0_p65 = true := rfl
private def c_p6_i0_p66 : List CertTree := [L [0xce099bb1a1e000c00219ac1a3a34600018004]]
private theorem th_p6_i0_p66 : checkPairCert (6) 0x61808100025008820 5 66 hUAList c_p6_i0_p66 = true := rfl
private def c_p6_i0_p71 : List CertTree := [L [0x390a6c14cc29605270a3c147428d05150a0028002281a026604b00018004,0x9d85],L [0x4da393c7330a58147828e85000c001104d2098116622b00020004]]
private theorem th_p6_i0_p71 : checkPairCert (6) 0x861808100025008820 5 71 hUAList c_p6_i0_p71 = true := rfl
private def c_p6_i0_p74 : List CertTree := [L [0x47788e7439d87330e581c600030004],L [0x1dc23b82763c69e0d331a3a34600038004],L [0x651cc9d91c2238246f08d9919a2330463c0048004]]
private theorem th_p6_i0_p74 : checkPairCert (6) 0x4861808100025008820 5 74 hUAList c_p6_i0_p74 = true := rfl
private def c_p6_i0_p80 : List CertTree := [L [0x4d781ccc0010004],L [0x86d409e811d01da07214cc28f05000e001128c250f118422cc0020004,0x45e0001],L [0x418434f06998d2c1a3a34600030004],L [0x1dc13b58410881e10332030403c0038004]]
private theorem th_p6_i0_p80 : checkPairCert (6) 0x104861808100025008820 5 80 hUAList c_p6_i0_p80 = true := rfl
private def c_p6_i0_p81 : List CertTree := [L [0x26544bc296050006001055d8ab315582a740020004],L [0x2ca241447689b05330a4e14782800a0008850509d8d331a3a34600028004,0x5068800100083528696000200087744ca897d1],L [0x12fa200040020003399472ec8e111c1235846600030004]]
private theorem th_p6_i0_p81 : checkPairCert (6) 0x304861808100025008820 5 81 hUAList c_p6_i0_p81 = true := rfl
private def c_p6_i0_p86 : List CertTree := [L [0x480a8414e429b05330a4e147828a85001600100a1013c027604cc0020004,0x8c00010008475876b2685],L [0x40010dab165627ac4758e429985000c001140c08c2117622cc0020004,0x141608bc],L [0x8f451e523c247768e3c69e0d331a3a34600048004],L [0x20c741588274821103c206640600038004]]
private theorem th_p6_i0_p86 : checkPairCert (6) 0x4304861808100025008820 5 86 hUAList c_p6_i0_p86 = true := rfl
private def c_p6_i0_p99 : List CertTree := [B [0x39c65f8d282a405410a6c1400380040e660004002301d0e8e1d080018004,0xe76000400226e3] 24 (L [0x200088e81918000400100018002]) (B [0xe8200040020003] 26 (L [0x6094c0b08de11850e3400140020003]) (B [0x320a00040020003] 74 (L [0x39e00010008000982523e3000400100018002]) (L [0x1]))),B [0x51343acc00180042fc68214e429b05320a00140020ed61d8e3b080018004,0x28c1] 15 (L [0xe8f000200109e513bb270a000c0020003]) (L [0x1]),L [0x11e3a000400200035084a0cc7a38f411e763c680030004],L [0x4b078001000885290a3a14142345958b28963b2c6658740048004]]
private theorem th_p6_i0_p99 : checkPairCert (6) 0x8004304861808100025008820 5 99 hUAList c_p6_i0_p99 = true := rfl
private def c_p6_i0_p110 : List CertTree := [L [0x360a66149c28f05001600100a100010008eecddcd015102a004f00028004,0xeeec08c0002000841b9802ab85510a90150829c85],L [0x885b8e7719ee27dc41b87b72b85480a6c1400480046b301d440010004,0x35e36b781d083998004],L [0x1a7834cc0010004],L [0x885b8ef719ee500a90150429c85360a00200022e181da23b080018004,0xb98d71e00020008000d7250ed01d763acc7478005],L [0x410a7614e429b05000a00108de00010008ad45599ab1a238447040028004,0x2b4a00020010001a105],L [0x89b0800080040006583c00080044da09a60b2896412c7858cc0030004,0xa16e410a7614e428004],L [0x4a829468bf197d12fa05f08bde17b32f305e3c0050004]]
private theorem th_p6_i0_p110 : checkPairCert (6) 0x4008004304861808100025008820 5 110 hUAList c_p6_i0_p110 = true := rfl
private def c_p6_i0 : List (List CertTree) := [c_p6_i0_p15,c_p6_i0_p24,c_p6_i0_p26,c_p6_i0_p29,c_p6_i0_p44,c_p6_i0_p51,c_p6_i0_p59,c_p6_i0_p60,c_p6_i0_p65,c_p6_i0_p66,c_p6_i0_p71,c_p6_i0_p74,c_p6_i0_p80,c_p6_i0_p81,c_p6_i0_p86,c_p6_i0_p99,c_p6_i0_p110]
private theorem th_p6_i0 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 5 [11,15,24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] c_p6_i0 = true := by
  unfold c_p6_i0
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p15 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p24 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i0_p110 ?_
  rfl

private def c_p6_i1_p15 : List CertTree := []
private theorem th_p6_i1_p15 : checkPairCert (6) 0x8800 11 15 hUAList c_p6_i1_p15 = true := rfl
private def c_p6_i1_p24 : List CertTree := []
private theorem th_p6_i1_p24 : checkPairCert (6) 0x1008800 11 24 hUAList c_p6_i1_p24 = true := rfl
private def c_p6_i1_p26 : List CertTree := []
private theorem th_p6_i1_p26 : checkPairCert (6) 0x5008800 11 26 hUAList c_p6_i1_p26 = true := rfl
private def c_p6_i1_p29 : List CertTree := [L [0x58600008004]]
private theorem th_p6_i1_p29 : checkPairCert (6) 0x25008800 11 29 hUAList c_p6_i1_p29 = true := rfl
private def c_p6_i1_p44 : List CertTree := [L [0x3c2c0008004],L [0x1a30343c0010004]]
private theorem th_p6_i1_p44 : checkPairCert (6) 0x100025008800 11 44 hUAList c_p6_i1_p44 = true := rfl
private def c_p6_i1_p51 : List CertTree := [L [0x211d423484600018004],L [0x1c600008004],L [0x2a740008004]]
private theorem th_p6_i1_p51 : checkPairCert (6) 0x8100025008800 11 51 hUAList c_p6_i1_p51 = true := rfl
private def c_p6_i1_p59 : List CertTree := [L [0x4a6694600010004],L [0x6998d1d1a30343c0020004],L [0x2f663a600010004]]
private theorem th_p6_i1_p59 : checkPairCert (6) 0x808100025008800 11 59 hUAList c_p6_i1_p59 = true := rfl
private def c_p6_i1_p60 : List CertTree := [L [0xa43b4858907520d241805660a3c0038004],L [0x99bb1a1e000800219ac1a3a34600018004]]
private theorem th_p6_i1_p60 : checkPairCert (6) 0x1808100025008800 11 60 hUAList c_p6_i1_p60 = true := rfl
private def c_p6_i1_p65 : List CertTree := [L [0x503aa0680010004],L [0x3b16722cd85960b27163a2c545800d00089a7534d269805660ab00028004,0x522099c11e8235043a0a10b],L [0x5e608de11b32334463c0028004]]
private theorem th_p6_i1_p65 : checkPairCert (6) 0x21808100025008800 11 65 hUAList c_p6_i1_p65 = true := rfl
private def c_p6_i1_p66 : List CertTree := [L [0xa30544ea898511e001000207420584822c0018004],L [0xd0f00020010e5d9cac1a3a34600020004],L [0x36763a600010004],L [0x6704cdd99ac2030403c0028004]]
private theorem th_p6_i1_p66 : checkPairCert (6) 0x61808100025008800 11 66 hUAList c_p6_i1_p66 = true := rfl
private def c_p6_i1_p71 : List CertTree := [L [0x158eab1a563004f00020004],L [0x278e722ccc5990b23163c2c0030004],L [0x1db31d783a600018004]]
private theorem th_p6_i1_p71 : checkPairCert (6) 0x861808100025008800 11 71 hUAList c_p6_i1_p71 = true := rfl
private def c_p6_i1_p74 : List CertTree := [L [0x2001122519ca1e94842ce459b0b27162a2c004000456300acc0010004,0x2bc],L [0x4f288e51c8b33163c2c0028004],L [0x4e6513ca23946c2cc858f0b000c001105e0d331a3a34600020004],L [0x3b847704ed6103c206640600030004]]
private theorem th_p6_i1_p74 : checkPairCert (6) 0x4861808100025008800 11 74 hUAList c_p6_i1_p74 = true := rfl
private def c_p6_i1_p80 : List CertTree := [L [0x4f00008004],L [0x1ea03b41285a10b3b16722cd85938b151600300022e2c5c3a0acc0018004,0x15e000100089140ce81650],L [0x859408e8210b3b16722cd85938b000e00111e10d331a3a34600020004,0x23bc477634b06878004],L [0x207840cc0010004]]
private theorem th_p6_i1_p80 : checkPairCert (6) 0x104861808100025008800 11 80 hUAList c_p6_i1_p80 = true := rfl
private def c_p6_i1_p81 : List CertTree := [L [0x180eb018601e000c0020ed10ea20b440018004029404f00010004],L [0x9acc55e0abb15582a740028004],B [0x68f44ca891d11da2722c0028004489490ec6a08d331a3a34600030004,0x122380010008822c0008004] 15 (L [0x7960f0b1a1e000c0020003]) (B [0x1a5800040020003] 60 (L [0xb1e00010008000d21e19d1000400100018002]) (L [0x0])),L [0x854080c00020008722c8c580020008403c00080044282411c0010004],L [0x76ccece93c127784eb00028004],L [0x26d28da09b3c367658cc0028004],L [0x6740ce099bb33585f28be397bc2f305e3c0048004]]
private theorem th_p6_i1_p81 : checkPairCert (6) 0x304861808100025008800 11 81 hUAList c_p6_i1_p81 = true := rfl
private def c_p6_i1_p86 : List CertTree := [L [0x4da29b0869e0d0f000800110ab1b5633ac4f5800200041a6634600010004,0x0],L [0x1d823af00010004],L [0x23d147948f091dda3b3473040f00038004],L [0x1dc23b8276f0ece9d982c9458cc0038004]]
private theorem th_p6_i1_p86 : checkPairCert (6) 0x4304861808100025008800 11 86 hUAList c_p6_i1_p86 = true := rfl
private def c_p6_i1_p99 : List CertTree := [B [0xac1157800080022563471600080020ad015942b1c0018004] 24 (B [0xdab1798000400100018002] 29 (B [0x18002] 81 (L [0x1]) (L [0x13b3153a00080020003])) (B [] 81 (L [0x55d8001000800097e8a698000400100018002]) (L [0x1]))) (B [0x3] 29 (B [0x363a000400217e3000200100018002] 81 (L [0x1]) (L [0x13b3153a00080020003])) (B [0x5f8c0008004] 81 (L [0xabb000200100012fd1000200100018002]) (B [] 44 (L [0x8aac000200100018002]) (L [0x1])))),B [0x2fc68e2c0010004] 24 (B [0x11b56000200100018002] 26 (L [0x20010b0c00010008af1cb208ec21d7800100020002333400040020003,0x1c9a000200100011d9800020010001241a]) (B [0x3] 71 (L [0x200095e39d98000400100018002]) (L [0x1]))) (B [0x3b400008004] 86 (L [0x1d780004002000257acae692b18ec1000800100018002]) (B [0x3] 26 (L [0x2334822c0020004578e3b0475e00030008000958d199a1e34000c0020003,0x1d76000c00200035784582c00100044834762cc8580030008000d08d1c9a,0x5b7e000401b24c13a7e00080162dbf537e890400180270008001c9e50ec2,0x5b7ea6fc001004d]) (B [0x3] 71 (L [0x200095e39de3000400100018002]) (L [0x1])))),B [0x146391ca00040010bf1a50b47166c2c0020004] 15 (L [0x268f0002001000113d6231e000800213d0278200080020003]) (B [0x47040008004] 24 (B [0x10003] 26 (L [0xc9e190b2334000c0020003]) (L [0x1])) (B [0x3] 26 (L [0x8cd000100080008ca8193c3216000c0020003]) (L [0x1]))),B [0x26bc27a04f040018004] 24 (B [0x336ac00040020003] 29 (B [0x64e740008004] 44 (L [0x8002]) (L [0x29b080008004])) (B [0x69b440008004] 44 (L [0x8002]) (L [0x29b080008004]))) (B [0x279400040020003] 26 (L [0x13689b1d3616000c0020003]) (B [0x3] 29 (B [0x4e740008004] 44 (L [0x8002]) (L [0x29b080008004])) (B [0x9b440008004] 44 (L [0x8002]) (L [0x29b080008004])))),B [] 24 (B [] 86 (B [0x2] 26 (L [0x66680008004000600092239d982c34000c0020003]) (L [0x1])) (L [0x1d9800020010001244739a07328e5e1c9a391600180020003])) (B [0x24562ca059040018004] 26 (L [0x66680008004000600092239d8b2c34000c0020003]) (L [0x1])),L [0x9b0b000200110a82147428264680020004]]
private theorem th_p6_i1_p99 : checkPairCert (6) 0x8004304861808100025008800 11 99 hUAList c_p6_i1_p99 = true := rfl
private def c_p6_i1_p110 : List CertTree := [L [0x40f00008004],L [0x237800140021cee2cdcae2d585a50b47166c2c00380045c3047440010004,0x5ca0b90400100044816762c0010004238446ec00100045c66b8b08e511c7,0x2e632334463c0018004],L [0x28475066a06940c17e32f785e3c0038004],L [0x39dc902d1c5a08b3616001c00226d14da09aed34c1942327864680038004,0x50b71dee]]
private theorem th_p6_i1_p110 : checkPairCert (6) 0x4008004304861808100025008800 11 110 hUAList c_p6_i1_p110 = true := rfl
private def c_p6_i1 : List (List CertTree) := [c_p6_i1_p15,c_p6_i1_p24,c_p6_i1_p26,c_p6_i1_p29,c_p6_i1_p44,c_p6_i1_p51,c_p6_i1_p59,c_p6_i1_p60,c_p6_i1_p65,c_p6_i1_p66,c_p6_i1_p71,c_p6_i1_p74,c_p6_i1_p80,c_p6_i1_p81,c_p6_i1_p86,c_p6_i1_p99,c_p6_i1_p110]
private theorem th_p6_i1 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 11 [15,24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] c_p6_i1 = true := by
  unfold c_p6_i1
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p15 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p24 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i1_p110 ?_
  rfl

private def c_p6_i2_p24 : List CertTree := []
private theorem th_p6_i2_p24 : checkPairCert (6) 0x1008000 15 24 hUAList c_p6_i2_p24 = true := rfl
private def c_p6_i2_p26 : List CertTree := []
private theorem th_p6_i2_p26 : checkPairCert (6) 0x5008000 15 26 hUAList c_p6_i2_p26 = true := rfl
private def c_p6_i2_p29 : List CertTree := []
private theorem th_p6_i2_p29 : checkPairCert (6) 0x25008000 15 29 hUAList c_p6_i2_p29 = true := rfl
private def c_p6_i2_p44 : List CertTree := [L [0x11a3a34600010004]]
private theorem th_p6_i2_p44 : checkPairCert (6) 0x100025008000 15 44 hUAList c_p6_i2_p44 = true := rfl
private def c_p6_i2_p51 : List CertTree := []
private theorem th_p6_i2_p51 : checkPairCert (6) 0x8100025008000 15 51 hUAList c_p6_i2_p51 = true := rfl
private def c_p6_i2_p59 : List CertTree := [L [0x284b00008004],L [0x9b2c1a3a34600018004]]
private theorem th_p6_i2_p59 : checkPairCert (6) 0x808100025008000 15 59 hUAList c_p6_i2_p59 = true := rfl
private def c_p6_i2_p60 : List CertTree := [L [0x4cdd99ac1e3a3c680020004]]
private theorem th_p6_i2_p60 : checkPairCert (6) 0x1808100025008000 15 60 hUAList c_p6_i2_p60 = true := rfl
private def c_p6_i2_p65 : List CertTree := [B [0x210f3b1e643cb078f0f1a1e223c003800451340ab00010004] 24 (L [0x120c00010008000838e870f0530000c0020003]) (L [0x1]),B [0x321e583c0010004] 29 (L [0x4001242c000200100018002]) (L [0x1485800040020003])]
private theorem th_p6_i2_p65 : checkPairCert (6) 0x21808100025008000 15 65 hUAList c_p6_i2_p65 = true := rfl
private def c_p6_i2_p66 : List CertTree := [L [0x4e5d8f2c1e3a3c680020004]]
private theorem th_p6_i2_p66 : checkPairCert (6) 0x61808100025008000 15 66 hUAList c_p6_i2_p66 = true := rfl
private def c_p6_i2_p71 : List CertTree := [L [0x2f1e583c9c7900f1d1e1c3c007800405660ab00010004573a0aec0010004,0x99c71e8e231d287a40f411e763cd87990f],L [0x2a2b00008004],L [0x284ed0960d331a3a34600028004],L [0x91bb235846600018004]]
private theorem th_p6_i2_p71 : checkPairCert (6) 0x861808100025008000 15 71 hUAList c_p6_i2_p71 = true := rfl
private def c_p6_i2_p74 : List CertTree := [B [0x11ca1a948e3cec780040008a2680008004] 24 (L [0x40010733000200100018002]) (B [0x652800080040e660004002000348947328da517ca279441280030004] 29 (L [0x400128ac000200100018002]) (L [0xa8bb515800080020003])),B [0x361e643c001000442763acc0010004425884680010004] 24 (L [0x8002]) (L [0x285040008004]),B [0x643cbc780020008000d0610f331e583c680020004] 29 (L [0x23c740008004]) (L [0x282f00008004])]
private theorem th_p6_i2_p74 : checkPairCert (6) 0x4861808100025008000 15 74 hUAList c_p6_i2_p74 = true := rfl
private def c_p6_i2_p80 : List CertTree := [B [0x20a03541347a50f411e763c447800700080af0000800460340aec0010004,0xa23c9c780020008c1040008004] 24 (B [0x471e00040020002] 71 (L [0x1]) (L [0x179800020010d87874200040010001301d053000080020003])) (B [] 71 (L [0x1d1c00080040004ae74bc782c2000600100013047000200100018002]) (L [0x1])),B [0x20a0823cec7800300081cf00008004] 24 (B [0x89e3a38f000400100018002] 29 (L [0xa11d000200100018002]) (B [0x3] 59 (L [0x487646ec39980030008000c0012bbb428e00080020003]) (L [0x1]))) (B [0x27a000040020003] 29 (L [0x5228211d000400100018002]) (B [0x3] 65 (L [0x7608001000800095e0a450000400100018002]) (B [] 59 (L [0x90ed0960733000600100018002577600040020003]) (L [0x1])))),B [0x3af00008004] 24 (B [0x80018002] 59 (L [0x243b333000080020003]) (L [0x1])) (B [0x3] 65 (L [0x12209cd0000400100018002]) (B [] 59 (L [0x243b33a000080020003]) (L [0x1]))),B [] 29 (L [0xa3bb000200100010f1d000200100018002]) (B [0x8f080008004] 60 (L [0x8ef0ce819bb000600100018002]) (L [0x28eec0008004])),B [0x428246680010004] 24 (B [] 71 (L [0x1]) (L [0xb1d960f2330000c0020003])) (L [0x1428e46ec0010004])]
private theorem th_p6_i2_p80 : checkPairCert (6) 0x104861808100025008000 15 80 hUAList c_p6_i2_p80 = true := rfl
private def c_p6_i2_p81 : List CertTree := [L [0x68f44e689b512fa24744ec7938f201e00200020f471e823c680018004,0x23c7400080040006912921e243b1e663cb00028004]]
private theorem th_p6_i2_p81 : checkPairCert (6) 0x304861808100025008000 15 81 hUAList c_p6_i2_p81 = true := rfl
private def c_p6_i2_p86 : List CertTree := [L [0x20011a5db4ac0284050409980050008d275a4d014a028e04f00028004,0x8118],L [0xb047605817082e085bc0b7616cc0038004],L [0x1518ea2ed4560d4a1a84350469e0d331a3a34600050004],L [0x88358ceb238f421e763cd87978f271e002000226bc1e823c680018004,0x14da29b0935da6ac1e943ccc78e8007],L [0xa441237846600018004488e90ed216241a239446cc0030004]]
private theorem th_p6_i2_p86 : checkPairCert (6) 0x4304861808100025008000 15 86 hUAList c_p6_i2_p86 = true := rfl
private def c_p6_i2_p99 : List CertTree := [L [0x331e643c002800427ac4f409e513c727824ef09dd93b327584e740050004,0x2823cec79c8f]]
private theorem th_p6_i2_p99 : checkPairCert (6) 0x8004304861808100025008000 15 99 hUAList c_p6_i2_p99 = true := rfl
private def c_p6_i2_p110 : List CertTree := [B [0x2fdcac3d1c7800300081d1c0008004] 26 (B [0x18002] 44 (B [0xd5cd289a000400100018002] 51 (B [0x18002] 59 (L [0x8002]) (B [0x3] 60 (B [0x411e00040020002] 65 (L [0x1]) (L [0x11bc000200100019d8f0e7800080020003])) (B [] 65 (L [0x182080010008000dd60a41a000400100018002]) (L [0x1])))) (B [0x3] 59 (L [0x8002]) (B [0x3] 60 (B [0x411e00040020002] 65 (L [0x1]) (L [0x129e00010008000d21e11bc000400100019d8f0e7800080020003])) (B [] 65 (L [0x6d0400080040006c104ee080020008000dd60a41a000400100018002]) (L [0x1]))))) (B [0x3] 80 (L [0x60a0000400200030004eb415cd0733000600100018002]) (B [] 51 (B [0x20e6600040020002] 59 (L [0x8002]) (B [0x3] 60 (L [0x80020e7800040020002]) (L [0x2eb040008004]))) (B [0xeb280008004] 59 (L [0x8002]) (B [0x3] 60 (L [0x80020e7800040020002]) (L [0x2eb040008004])))))) (B [0x3] 44 (B [0xc00128ee000200100018002] 51 (B [0x18002] 59 (L [0x8002]) (B [0x3] 60 (B [0x411e00040020002] 65 (L [0x1]) (L [0x69e00010008000d21e11bc000400100019d8f0e7800080020003])) (B [] 65 (L [0x6d0400080040006c104ee080020008000dd60a42c000400100018002]) (L [0x1])))) (B [0x3] 59 (L [0x8002]) (B [0x3] 60 (B [0x411e00040020002] 65 (L [0x1]) (L [0x11bc000200100019d8f0e7800080020003])) (B [] 65 (L [0x182080010008000dd60a42c000400100018002]) (L [0x1]))))) (B [0x3] 80 (L [0x60a0000400200030004eb415f70733000600100018002]) (B [] 51 (B [0x20e6600040020002] 59 (L [0x8002]) (B [0x3] 60 (L [0x80020e7800040020002]) (L [0x2eb040008004]))) (B [0xeb280008004] 59 (L [0x8002]) (B [0x3] 60 (L [0x80020e7800040020002]) (L [0x2eb040008004])))))),L [0x5a6b00010008000da63b49d1aa034600020004],B [0x17ee561e8e3c0018004] 24 (L [0x6034598cb20960f23a20020002000233dc4fb970c2b98503000140020003,0x46f000080040004c1598283047]) (B [] 26 (B [0x3] 86 (L [0x6d5800080040006000982b241a000400100018002]) (B [] 44 (B [0x3050000200100018002] 51 (L [0x8002]) (B [0x3] 71 (L [0x278e0004002000300049508ce380020008000d8239cee000400100018002]) (B [] 59 (L [0x200080018002]) (B [0x3] 60 (B [0x18002] 65 (L [0x1]) (L [0x253c00020010001a80f237800080020003])) (B [] 65 (L [0xe6080010008000d820999a000400100018002]) (L [0x1])))))) (B [0x3] 80 (L [0x60a0c11d819a11a000800100018002]) (B [] 51 (L [0x8002]) (B [0x3] 71 (L [0x278e0004002000300049508ce380020008000d8239ce3000400100018002]) (B [] 59 (L [0x200080018002]) (B [0x3] 60 (B [0x18002] 65 (L [0x1]) (L [0x19bc00020010001a80f237800080020003])) (B [] 65 (L [0xe6080010008000d820999a000400100018002]) (L [0x1]))))))))) (B [0x608e00040020003] 86 (L [0x6d5800080040006000982b246e000400100018002]) (B [] 44 (B [0x3050000200100018002] 51 (L [0x8002]) (B [0x3] 59 (L [0x91bc000200100018002]) (B [0x3] 60 (L [0x91bc000200100018002]) (L [0x2c1040008004])))) (B [0x3] 80 (L [0xc141819a16e000600100018002]) (B [] 51 (L [0x8002]) (B [0x3] 59 (L [0x91bc000200100018002]) (B [0x3] 60 (L [0x91bc000200100018002]) (L [0x2c1040008004])))))))),B [0x471e00040022e1d27a04f1c0018004] 26 (B [] 99 (L [0x1]) (L [0x513400040020002321e00040020003])) (B [] 99 (L [0x32c60004002000251dc00040020003]) (L [0x1])),B [] 26 (B [0x3] 80 (L [0x89bb9471a0e342a06d40ca8000600080008e639c9a000400100018002,0xb9052e08002000c58f000080040004af412a80002]) (B [] 51 (L [0x8002]) (B [] 74 (L [0x8002]) (L [0x1])))) (B [0x2c8e00040020003] 80 (L [0x4001147726ee41dc8540da81950000c00100011cee000200100018002,0x1720a5c100040018b1e0001000800095e82550]) (B [] 51 (L [0x8002]) (B [] 74 (L [0x8002]) (L [0x1])))),B [0x8e3c0008004518ea2740010004] 24 (L [0x39946460001000400060009471a8d64830000c00200023b1e00040020003]) (B [] 26 (B [0x3] 86 (L [0x6d5800080040006000946b1c9a000400100018002]) (B [] 80 (L [0x8002]) (L [0x1]))) (B [0x3] 86 (L [0x6d5800080040006000946b1cee000400100018002]) (B [] 80 (L [0x8002]) (L [0x1])))),B [0x33ac671c0010004] 26 (B [0x3] 29 (L [0x211d00020010001208f333a00080020003]) (L [0x1])) (B [0x3] 29 (L [0x211d00020010001208f333a00080020003]) (L [0x1])),B [0x1b5636a06c740018004] 26 (B [] 99 (L [0x1]) (L [0x8468000800400060009068a08f3634000c0020003])) (B [] 99 (L [0xef180010008000c00126e342dc00080020003]) (L [0x1])),B [0x12ab251d39a0731c0020004] 24 (L [0x76600008004000600090b1a10f3930000c0020003]) (L [0x1])]
private theorem th_p6_i2_p110 : checkPairCert (6) 0x4008004304861808100025008000 15 110 hUAList c_p6_i2_p110 = true := rfl
private def c_p6_i2 : List (List CertTree) := [c_p6_i2_p24,c_p6_i2_p26,c_p6_i2_p29,c_p6_i2_p44,c_p6_i2_p51,c_p6_i2_p59,c_p6_i2_p60,c_p6_i2_p65,c_p6_i2_p66,c_p6_i2_p71,c_p6_i2_p74,c_p6_i2_p80,c_p6_i2_p81,c_p6_i2_p86,c_p6_i2_p99,c_p6_i2_p110]
private theorem th_p6_i2 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 15 [24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] c_p6_i2 = true := by
  unfold c_p6_i2
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p24 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i2_p110 ?_
  rfl

private def c_p6_i3_p26 : List CertTree := []
private theorem th_p6_i3_p26 : checkPairCert (6) 0x5000000 24 26 hUAList c_p6_i3_p26 = true := rfl
private def c_p6_i3_p29 : List CertTree := []
private theorem th_p6_i3_p29 : checkPairCert (6) 0x25000000 24 29 hUAList c_p6_i3_p29 = true := rfl
private def c_p6_i3_p44 : List CertTree := []
private theorem th_p6_i3_p44 : checkPairCert (6) 0x100025000000 24 44 hUAList c_p6_i3_p44 = true := rfl
private def c_p6_i3_p51 : List CertTree := []
private theorem th_p6_i3_p51 : checkPairCert (6) 0x8100025000000 24 51 hUAList c_p6_i3_p51 = true := rfl
private def c_p6_i3_p59 : List CertTree := [L [0x2aeb00008004],L [0x290b00008004],L [0x26cb00008004],L [0x127664e740010004]]
private theorem th_p6_i3_p59 : checkPairCert (6) 0x808100025000000 24 59 hUAList c_p6_i3_p59 = true := rfl
private def c_p6_i3_p60 : List CertTree := [L [0x4cdd93ac273a4e680020004]]
private theorem th_p6_i3_p60 : checkPairCert (6) 0x1808100025000000 24 60 hUAList c_p6_i3_p60 = true := rfl
private def c_p6_i3_p65 : List CertTree := [L [0x24f04ecc1c9836306460bcc119820303460004800415662ab00010004]]
private theorem th_p6_i3_p65 : checkPairCert (6) 0x21808100025000000 24 65 hUAList c_p6_i3_p65 = true := rfl
private def c_p6_i3_p66 : List CertTree := [L [0x9cbb27584e740018004]]
private theorem th_p6_i3_p66 : checkPairCert (6) 0x61808100025000000 24 66 hUAList c_p6_i3_p66 = true := rfl
private def c_p6_i3_p71 : List CertTree := [L [0x24f1d28c20983b30406068c000600082aec0008004],B [] 59 (L [0x8d980010008000c001213b368e00080020003]) (L [0x1])]
private theorem th_p6_i3_p71 : checkPairCert (6) 0x861808100025000000 24 71 hUAList c_p6_i3_p71 = true := rfl
private def c_p6_i3_p74 : List CertTree := [L [0xabbb575822cc0018004],L [0xa43b206640b00018004],L [0x939d0002001106120bc41664eb00020004],L [0x9cc7398472ece561c9d2f825ef00038004]]
private theorem th_p6_i3_p74 : checkPairCert (6) 0x4861808100025000000 24 74 hUAList c_p6_i3_p74 = true := rfl
private def c_p6_i3_p80 : List CertTree := [L [0x11a0be6170c26984a30826080c0d181530003800202c205820aec0018004,0xb4c769660008002245039a06d40be811d0],L [0x48a07340da817d023a09a6128c20982030346000500040e841cec0010004,0xb0476082c0cc0018004],L [0x1d660008002000348a07340da819502fa0826000300041d843aec0010004,0xa8c1],B [0x4eec9d9939d00060010ca8209839306c60bcc000500088f080008004] 44 (L [0x93ac000200100018002]) (L [0x28ef00008004]),L [0x50a3a1412c7658cc0020004]]
private theorem th_p6_i3_p80 : checkPairCert (6) 0x104861808100025000000 24 80 hUAList c_p6_i3_p80 = true := rfl
private def c_p6_i3_p81 : List CertTree := [L [0x48764ecc9d6139d000a0010001a3d12fa20008002241a278e4f040018004,0xa44a]]
private theorem th_p6_i3_p81 : checkPairCert (6) 0x304861808100025000000 24 81 hUAList c_p6_i3_p81 = true := rfl
private def c_p6_i3_p86 : List CertTree := [B [0x6bf1c00080042f3000040021b5620ac8e6068c000400082b280008004,0x0] 29 (B [0x18002] 44 (L [0x528e80010008000920ea118000400100018002]) (B [0x3] 65 (L [0x2551000200100018002]) (L [0x1]))) (B [0x157800040020003] 44 (B [0x12418000200100018002] 65 (L [0x252c000200100018002]) (L [0x1])) (B [0x3] 65 (L [0x2556000200100018002]) (L [0x1]))),B [0x1b562fac8e600018004] 71 (L [0x75e0001000800095e3a456000400100018002]) (B [] 44 (L [0x200080018002]) (B [0x1d7800040020003] 65 (L [0xaf050ab0eb3000600100018002]) (L [0x1]))),L [0xa8c7238246f00018004],B [0x1b562fac8e6000180044d784f040010004] 29 (B [0x4e740008004] 74 (L [0x33940004002000241ac00040020003]) (B [] 44 (L [0x93ac000200100018002]) (B [0x9b080008004] 51 (L [0x93b3000200100018002]) (L [0x29aec0008004])))) (B [0x9b440008004] 74 (L [0x33940004002000241ac00040020003]) (B [] 44 (L [0x93ac000200100018002]) (B [0x9b080008004] 51 (L [0x93b3000200100018002]) (L [0x29aec0008004])))),B [] 29 (B [0x3] 71 (L [0x911ce5e1c9d000600100018002]) (B [] 65 (L [0x8002]) (L [0x1]))) (B [0x24472c7800080020003] 65 (L [0x8002]) (L [0x1])),L [0x1428e85040010004]]
private theorem th_p6_i3_p86 : checkPairCert (6) 0x4304861808100025000000 24 86 hUAList c_p6_i3_p86 = true := rfl
private def c_p6_i3_p99 : List CertTree := [L [0xa45648a29074e681cca398e7304e5e1cbb395872680058004]]
private theorem th_p6_i3_p99 : checkPairCert (6) 0x8004304861808100025000000 24 99 hUAList c_p6_i3_p99 = true := rfl
private def c_p6_i3_p110 : List CertTree := [B [0x1ddcd66170c23981a3000280020abb00020011dd9bbac15c62b400020004,0x57309a6104c00040008ef045688ac200060010001a46e33dc5fb89f7106e,0x196e] 86 (L [0x69ac0004002000351ac00040021dee00020011deb2fc7000400100018002]) (L [0x1503072600010004778e00040020003]),L [0xb4d6698ed305a5db4b323a247400038004],L [0xb05660a0c10581d96512c8e59080038004],B [0xad1cda89b41365800100020003363a00040022b635684acec0018004] 51 (L [0x76cc0008004513000040020003]) (L [0x1])]
private theorem th_p6_i3_p110 : checkPairCert (6) 0x4008004304861808100025000000 24 110 hUAList c_p6_i3_p110 = true := rfl
private def c_p6_i3 : List (List CertTree) := [c_p6_i3_p26,c_p6_i3_p29,c_p6_i3_p44,c_p6_i3_p51,c_p6_i3_p59,c_p6_i3_p60,c_p6_i3_p65,c_p6_i3_p66,c_p6_i3_p71,c_p6_i3_p74,c_p6_i3_p80,c_p6_i3_p81,c_p6_i3_p86,c_p6_i3_p99,c_p6_i3_p110]
private theorem th_p6_i3 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 24 [26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] c_p6_i3 = true := by
  unfold c_p6_i3
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i3_p110 ?_
  rfl

private def c_p6_i4_p60 : List CertTree := [L [0x15776aeb015980030008ae740008004],L [0xb58167400180040006a0f135e20bc3b7864f0bde08bc33343c680048004,0xa8b3]]
private theorem th_p6_i4_p60 : checkPairCert (6) 0x1808100024000000 26 60 hUAList c_p6_i4_p60 = true := rfl
private def c_p6_i4_p65 : List CertTree := [L [0x2fb35f5804f00018004],L [0x4d34946920d211a3b346c68ccd139a1e342a68007000405660ab00010004,0xb8f00008004398247047608741],L [0x2b3c566616b00018004],L [0xa0cc0008004]]
private theorem th_p6_i4_p65 : checkPairCert (6) 0x21808100024000000 26 65 hUAList c_p6_i4_p65 = true := rfl
private def c_p6_i4_p66 : List CertTree := []
private theorem th_p6_i4_p66 : checkPairCert (6) 0x61808100024000000 26 66 hUAList c_p6_i4_p66 = true := rfl
private def c_p6_i4_p71 : List CertTree := [L [0x5c78b8cc0010004],L [0x22f00008004],L [0x333464680010004],L [0x1dc23b7858cc0018004]]
private theorem th_p6_i4_p71 : checkPairCert (6) 0x861808100024000000 26 71 hUAList c_p6_i4_p71 = true := rfl
private def c_p6_i4_p74 : List CertTree := [L [0x2fbc5f6616ec0018004],L [0xe841ccc396000300088528e6519ca2c942b295cd241a41343c680048004,0xe780004002289a36344e680018004],L [0x1c9a333464680018004],L [0x11de23ac237646cc0020004],L [0x7708ee09db33b585ef00028004]]
private theorem th_p6_i4_p74 : checkPairCert (6) 0x4861808100024000000 26 74 hUAList c_p6_i4_p74 = true := rfl
private def c_p6_i4_p80 : List CertTree := [L [0x3733028e04f00018004],L [0x4a34906908d1d9a36346668b0d139a1e34004000235ac05760acc0018004,0x2b9415e81cd032a03b40568289a],L [0x2fb3118222f00018004],L [0x26bc237646cc0018004],L [0x20c741665ef00018004]]
private theorem th_p6_i4_p80 : checkPairCert (6) 0x104861808100024000000 26 80 hUAList c_p6_i4_p80 = true := rfl
private def c_p6_i4_p81 : List CertTree := [L [0xc11d820b01d118422f00028004],L [0x5c84b8f05608abb15662ab00030004],L [0x4a844f049de13bb27664eb00030004]]
private theorem th_p6_i4_p81 : checkPairCert (6) 0x304861808100024000000 26 81 hUAList c_p6_i4_p81 = true := rfl
private def c_p6_i4_p86 : List CertTree := [L [0xe8cdd160151028e04f00028004],L [0x6b6600080021b5627ac475856b08d660343c6800380040ba217040010004,0x35bc],L [0x2c3a00100021b5633ac846904d1c9a3234001800216512c8258cc0018004,0x94ecb21163c],L [0x47a28f291e123bb47665ef00030004]]
private theorem th_p6_i4_p86 : checkPairCert (6) 0x4304861808100024000000 26 86 hUAList c_p6_i4_p86 = true := rfl
private def c_p6_i4_p99 : List CertTree := [B [0x3ab00010008ad8d1f18ee36b34be6878d000600081d400008004] 29 (B [0x8658c571b71d603aa27528e80060008eb0446388bc000600100018002,0x759422cc44d00030008838d08e9d9d333a72680028004755823444610003,0x2e1d363a4e7540d241a000a00115ce80010008598c0008004] 59 (L [0x80038003002f022403d000000630076007400d000400101cec0008004,0x4c7e9308ae080050058d5054e0a63f2e8456fc00280116a82a70531f95c1,0x801d5a9fa9bf4c7e570400200576a82a6fd31f95c100080135a9fa9bf,0x6a82a70531f95bf]) (L [0x200bdc5fa63f4982000c01617412b7e00080088004000e9a680008004,0x38bf4c7e000802bb8bf])) (B [0xe8e00040020003] 44 (B [0x15cd289a000400100018002] 51 (B [0x20e6600040020002] 59 (L [0x97d1427690680018004757800040020002]) (L [0x1])) (B [0xeb280008004] 59 (L [0x97d1425890680018004757800040020002]) (L [0x1]))) (B [0x3] 51 (L [0x12f66000400200020e6600040020002]) (B [0xeb280008004] 59 (B [0x4834846800100040e7800040020002] 66 (L [0x1]) (L [0x517672eccdd93bb23762aec00580045776000400200032f3400040020003,0x6a7ea6fd2608003005800100039b3b00020010001a8634ac6658d81dae3b,0xd4fd4df800200aea6fc000804d4c8256fc001002f])) (L [0x1])))),B [0x23e32fc6ac68001800415a02b1c0010004] 44 (B [0x2b9a513400080020002] 81 (B [] 51 (B [0x2533000200100018002] 59 (L [0x4001373c157600080020002]) (L [0x2dd080008004])) (B [0x3] 59 (L [0x40010abc157600080020002]) (L [0x2dd080008004]))) (L [0x3733155800080020003])) (B [] 81 (L [0xaca000200100013751000200100018002]) (B [] 51 (B [0x251a000200100018002] 59 (L [0x4001373c157600080020002]) (L [0x2dd080008004])) (B [0x3] 59 (L [0x40010abc157600080020002]) (L [0x2dd080008004])))),B [0x11f180010008471c0008004] 44 (L [0xb050000200100018002]) (B [0x3] 80 (L [0x28d04d7846ec0018004000600098283033000400100018002]) (L [0x1])),B [0x8e68000800427a04f1c0010004] 44 (B [0x18002] 81 (B [] 51 (B [0x18002] 59 (L [0x8002]) (B [] 66 (L [0x8002]) (L [0x1]))) (B [0x3] 59 (L [0x8002]) (L [0x2b9080008004]))) (L [0xd9600010008000c0011c9a275800080020003])) (B [] 81 (L [0x7344000800400060009728a563000400100018002]) (B [] 51 (B [0x18002] 59 (L [0x8002]) (B [] 66 (L [0x8002]) (L [0x1]))) (B [0x3] 59 (L [0x8002]) (L [0x2b9080008004])))),B [0xb28000100088f8c0008004] 29 (L [0x513a947520ea11d000e0010bd99641000400115eb2bc72f78000c0020003,0xe4d000100085928b0e80020008838cef19963]) (B [0x3] 86 (L [0x163c000200100012bd64ac600080020003]) (B [] 51 (B [0x18002] 71 (L [0x58f00008004000600095e39db3000400100018002]) (B [] 59 (L [0x12c7600040022bbc000200100018002]) (B [] 66 (L [0xaf08da51641000600100018002]) (L [0x1])))) (B [0x3] 71 (L [0x58f00008004000600095e39de3000400100018002]) (B [] 59 (B [0x2bbc000200100018002] 66 (L [0x1]) (L [0x19bb00020010001a69a2c7600080020003])) (B [] 66 (L [0x9b0800080040006af08db19641000600100018002]) (L [0x1])))))),B [0x8e68000800433ac671c0010004] 29 (L [0x108e80010008a14505e209a368400100020002333a00040020003]) (L [0x1]),B [0x19b5636a06c740018004] 44 (L [0x26cb00008004]) (L [0x29b440008004])]
private theorem th_p6_i4_p99 : checkPairCert (6) 0x8004304861808100024000000 26 99 hUAList c_p6_i4_p99 = true := rfl
private def c_p6_i4_p110 : List CertTree := [L [0x36dc67b95cd2b1a001400108e880010008d709ade35b36b5847580028004,0x1add80010008000d83728ee48dc85b8ef71cee],L [0x2f66001000228ee42dc77b8e771b6e33dcae6958d000800085ef00008004,0x5f8cbe897c2],L [0x2a3b90b7281a4a34906800280045c94b90971e2e3332a265400030004]]
private theorem th_p6_i4_p110 : checkPairCert (6) 0x4008004304861808100024000000 26 110 hUAList c_p6_i4_p110 = true := rfl
private def c_p6_i4 : List (List CertTree) := [c_p6_i4_p60,c_p6_i4_p65,c_p6_i4_p66,c_p6_i4_p71,c_p6_i4_p74,c_p6_i4_p80,c_p6_i4_p81,c_p6_i4_p86,c_p6_i4_p99,c_p6_i4_p110]
private theorem th_p6_i4 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 26 [29,44,51,59,60,65,66,71,74,80,81,86,99,110] c_p6_i4 = true := by
  unfold c_p6_i4
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i4_p110 ?_
  rfl

private def c_p6_i5_p60 : List CertTree := [L [0x2f7840f045e241d473a7674e4e9b1d273a347400680045166a2b00010004,0x2a0f135e193c],L [0x14a662ab00010004],L [0x266ec0008004]]
private theorem th_p6_i5_p60 : checkPairCert (6) 0x1808100020000000 29 60 hUAList c_p6_i5_p60 = true := rfl
private def c_p6_i5_p65 : List CertTree := [L [0x5f66beb00010004],L [0x2b3c5666acb00018004]]
private theorem th_p6_i5_p65 : checkPairCert (6) 0x21808100020000000 29 65 hUAList c_p6_i5_p65 = true := rfl
private def c_p6_i5_p66 : List CertTree := []
private theorem th_p6_i5_p66 : checkPairCert (6) 0x61808100020000000 29 66 hUAList c_p6_i5_p66 = true := rfl
private def c_p6_i5_p71 : List CertTree := [L [0xb6616b00010004],L [0x2e3c5c66b8b00018004],L [0x1c9d333a64740018004],L [0xee11db33b585ef00020004]]
private theorem th_p6_i5_p71 : checkPairCert (6) 0x861808100020000000 29 71 hUAList c_p6_i5_p71 = true := rfl
private def c_p6_i5_p74 : List CertTree := [L [0x4cc0008004],L [0x5f78becc0010004479473287a50aca423a34740030004],L [0x22cc0008004],L [0x393a66740010004],L [0x20c22c7858cc0018004]]
private theorem th_p6_i5_p74 : checkPairCert (6) 0x4861808100020000000 29 74 hUAList c_p6_i5_p74 = true := rfl
private def c_p6_i5_p80 : List CertTree := [L [0x1ba1373305780aec0020004],L [0x477658cc0010004]]
private theorem th_p6_i5_p80 : checkPairCert (6) 0x104861808100020000000 29 80 hUAList c_p6_i5_p80 = true := rfl
private def c_p6_i5_p81 : List CertTree := [L [0x34c70b8216f00018004],B [0xd8e800100088f44be8800200082b040008004] 44 (L [0x120ea11d000400100018002]) (B [0x6bf080008004] 60 (L [0x1576000400200030004bef12a8a533000600100018002]) (L [0x0])),B [0xd8e800100088f44be8800200083d040008004] 44 (L [0x18002]) (B [0x3] 60 (L [0x159e20d1000400100018002]) (L [0x0])),L [0x27824ef00010004],L [0x243c00020010001a3d12fa26c7400180042c8e59040010004]]
private theorem th_p6_i5_p81 : checkPairCert (6) 0x304861808100020000000 29 81 hUAList c_p6_i5_p81 = true := rfl
private def c_p6_i5_p86 : List CertTree := [L [0xa10141027804cc0020004],L [0x1d213a3305780aec0020004],L [0x1b9985ca0b8216f00020004],L [0xd6f0000800436ac41587ab241d423a4e7400300046b661d040010004],L [0x6a10d3c1a7634cc0020004],L [0x26d14d7859040018004],L [0x47a28f291dda3b3328464f00030004]]
private theorem th_p6_i5_p86 : checkPairCert (6) 0x4304861808100020000000 29 86 hUAList c_p6_i5_p86 = true := rfl
private def c_p6_i5_p99 : List CertTree := [B [0x423a8274ece999d001a0011d6508d111a0231c46108c1117822cc0040004,0x19632cc6c07570eab1d513a947520ea39d] 44 (L [0x9b8d5d6282c39584eb00028004115800040020003]) (B [0x3] 59 (L [0x76007400180084dc6beed41d9cbb36764eec0030004117600040020003,0x4c7e5d04002004d6a82ad0531f974100080044002002f022403d00000063,0x1aa0ab414c7e5cfc00200756a7eacfd31f97410008015daa0ab3f]) (L [0x1])),L [0x49d600010008bf457e12fbc5f76becc9e813ca278e4f040048004],B [0x4ac690751cea11d413a00140022bca578eaecd5d617d02f825ef00038004,0x578400040020003] 59 (L [0x72ec00080044d3a00040020003]) (L [0x1])]
private theorem th_p6_i5_p99 : checkPairCert (6) 0x8004304861808100020000000 29 99 hUAList c_p6_i5_p99 = true := rfl
private def c_p6_i5_p110 : List CertTree := [L [0x1de38d511a8434f00020004],L [0x17e39951328464f00020004],L [0x7744ee39dc23b7876cc0028004]]
private theorem th_p6_i5_p110 : checkPairCert (6) 0x4008004304861808100020000000 29 110 hUAList c_p6_i5_p110 = true := rfl
private def c_p6_i5 : List (List CertTree) := [c_p6_i5_p60,c_p6_i5_p65,c_p6_i5_p66,c_p6_i5_p71,c_p6_i5_p74,c_p6_i5_p80,c_p6_i5_p81,c_p6_i5_p86,c_p6_i5_p99,c_p6_i5_p110]
private theorem th_p6_i5 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 29 [44,51,59,60,65,66,71,74,80,81,86,99,110] c_p6_i5 = true := by
  unfold c_p6_i5
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i5_p110 ?_
  rfl

private def c_p6_i6_p60 : List CertTree := [B [0x4a586cb000180045c789af105e17bc237840f045e2b2c395834b00050004,0x243c] 59 (B [0x3ab0000800451768eec9dd99ac0008001181dafbc000400100018002] 51 (L [0x40079860a93f00040075660a93f00040054003000750661ccc0010004,0x537e000402fadbf0002015d8e0b13f6182b705660a93f000c01418e0a9bf]) (L [0x601418e0a9bf00040079860a93f00040074002000757582ab00010004,0x14df800100bec70589fb0c1])) (B [0x3] 51 (L [0x4778a2cc9d98eb33b580014002283c000200105560733000400100018002,0x5982a4fc0018050697ec5056dfa93f00080079660a93f000400540020007,0x5b7e000402bb4bf]) (L [0x1])),L [0x15176a2cc00100044d7882f0bde11bc207872b00030004]]
private theorem th_p6_i6_p60 : checkPairCert (6) 0x1808100000000000 44 60 hUAList c_p6_i6_p60 = true := rfl
private def c_p6_i6_p65 : List CertTree := [L [0x575894b1216212c39586cb09d6102c1a582ab02d600130008dccc0008004,0x16982a304be08f4111821d057d62e2c],L [0x5678accc0010004]]
private theorem th_p6_i6_p65 : checkPairCert (6) 0x21808100000000000 44 65 hUAList c_p6_i6_p65 = true := rfl
private def c_p6_i6_p66 : List CertTree := []
private theorem th_p6_i6_p66 : checkPairCert (6) 0x61808100000000000 44 66 hUAList c_p6_i6_p66 = true := rfl
private def c_p6_i6_p71 : List CertTree := [L [0x3b8ed2b18162bac515890b10961cac365866b09d6102c1e582ab00080004,0x1423a0c7],L [0x418e771d5d6242c425872b0d9613ac20582ab0456000f00080aec0008004,0x1698ec11d463a847],L [0x6e6616f00010004],L [0x39e073300040011823abc7508e851cee39cac275840b00040004],L [0x5c78b8cc0010004],L [0x2b3b566646f00018004],L [0x2f785eec0010004]]
private theorem th_p6_i6_p71 : checkPairCert (6) 0x861808100000000000 44 71 hUAList c_p6_i6_p71 = true := rfl
private def c_p6_i6_p74 : List CertTree := [L [0x33944f282e52bac485884b0e561b2c1e582ab0006000477660b080010004,0x3bbc0002001182523ca],L [0xe6600080022bca479467286a534ac39582ab000380040e841d040010004,0xa2b000080040006c1288e52b2c485884b0d9613ac1e5800200023747],L [0x11ca5758acb1456242c475884b0e561b2c33584eb00058004],L [0x5f78becc0010004],L [0x8211041207840cc0020004],L [0x17c22f825ef00018004]]
private theorem th_p6_i6_p74 : checkPairCert (6) 0x4861808100000000000 44 74 hUAList c_p6_i6_p74 = true := rfl
private def c_p6_i6_p80 : List CertTree := [L [0x778416f00010004],L [0xe780008002000360a05f408280d50695872b0556000700081d080008004,0x3a47],L [0x46f00008004]]
private theorem th_p6_i6_p80 : checkPairCert (6) 0x104861808100000000000 44 80 hUAList c_p6_i6_p80 = true := rfl
private def c_p6_i6_p81 : List CertTree := [B [0x20a223440010004] 80 (L [0x3358000c0023a5141a285406a80ad01e5800180020733000200100018002,0x1d1e19c1]) (B [0x47a200040020003] 51 (B [0x20e6600040020002] 71 (L [0x1d63b5b3000400100018002]) (B [0x3] 59 (L [0x3abb1e583ab000180045fa2ad44be8a43b427600140020002]) (L [0x57d62b2c1e58000c0020003]))) (B [] 74 (L [0x3aca000200100018002]) (B [] 71 (L [0x1d63b5c2000400100018002]) (B [0x3] 59 (B [0xad44be8a42c425800100020002] 66 (L [0x0]) (B [0x4aa2d2ed35d9cbb277634ec55d80080008a14400080041d5800040020003,0x11bb5c586cb000180040e7600040023751] 60 (L [0xa00cd3609ebf000400793209ebf00040074003000750781cf00010004,0x527e000403029bf0002017dc5fa6413d7e000c02838bf6282a6fd49fa6bf]) (L [0x0]))) (B [0x2fac565800080020003] 60 (B [0x17bc415800080020002] 65 (L [0x1]) (L [0x4d7894f0e5e13bc237834f0005800450a200040020f2c0e7800080020003,0x669b04f5f8002003c00100039dd14878000800234d136a22b45b9e2e3c,0x293f00020181c9fa6c13d7e000c028393f6282a4fcf5f8004])) (L [0x0])))))),B [0x47a2acb00010004] 51 (B [0x12533000200100018002] 59 (L [0x8002]) (L [0x2dd080008004])) (B [0x3] 59 (L [0x8002]) (L [0x2dd080008004])),L [0x2d31c0008004],B [0x2b2c00020011823800100085f440008004] 80 (L [0x303b47848eb08de0004000800098282fb3000400100018002]) (B [0x47a200040020003] 51 (L [0x5419a533000400100018002]) (B [0x3] 59 (L [0x11bc000200100018002]) (B [0x3] 60 (L [0x8002237800040020002]) (L [0x0])))),B [0x8f440008004] 51 (B [0x252c000200100018002] 59 (L [0x277800040020002]) (B [] 66 (L [0x0]) (L [0x1]))) (B [0x3] 59 (L [0x13bc277600080020002]) (L [0x2b9080008004])),B [] 59 (L [0x8002]) (B [] 66 (L [0x0]) (L [0x1])),B [] 59 (L [0x8002]) (L [0x295080008004]),B [0xd1e880010008771c0008004] 51 (L [0x276cc0008004]) (L [0x291280008004])]
private theorem th_p6_i6_p81 : checkPairCert (6) 0x304861808100000000000 44 81 hUAList c_p6_i6_p81 = true := rfl
private def c_p6_i6_p86 : List CertTree := [L [0x118422f00010004],L [0x37426e78dccc0018004],L [0xd6f00008004],L [0x26d14d7877080018004]]
private theorem th_p6_i6_p86 : checkPairCert (6) 0x4304861808100000000000 44 86 hUAList c_p6_i6_p86 = true := rfl
private def c_p6_i6_p99 : List CertTree := [L [0x5de10f4a1e8e3d040020004],B [0x475884b10561dac335800300023aca758241588289050208440f00038004,0x411c81980020008958dad6302c5758acb1456282c] 59 (L [0x1371a43b2076b8b0d9600050008000d7dd9cbb2776000c0020003]) (L [0x1]),L [0x12776000400237516e84dd05b9e13d027944f1c0038004],L [0x15fa2bf297e11b50368e6d040030004],L [0x1397600040022e515c84b90571e1cd03994731c0038004]]
private theorem th_p6_i6_p99 : checkPairCert (6) 0x8004304861808100000000000 44 99 hUAList c_p6_i6_p99 = true := rfl
private def c_p6_i6_p110 : List CertTree := [L [0x2aeb145626ac485800100022fc741c683440018004]]
private theorem th_p6_i6_p110 : checkPairCert (6) 0x4008004304861808100000000000 44 110 hUAList c_p6_i6_p110 = true := rfl
private def c_p6_i6 : List (List CertTree) := [c_p6_i6_p60,c_p6_i6_p65,c_p6_i6_p66,c_p6_i6_p71,c_p6_i6_p74,c_p6_i6_p80,c_p6_i6_p81,c_p6_i6_p86,c_p6_i6_p99,c_p6_i6_p110]
private theorem th_p6_i6 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 44 [51,59,60,65,66,71,74,80,81,86,99,110] c_p6_i6 = true := by
  unfold c_p6_i6
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i6_p110 ?_
  rfl

private def c_p6_i7_p60 : List CertTree := [B [0x8001135e11bc5c66a0cd299a3b3416676ccc9997b3206634cc0060004,0x367890cc0010004567858f145993b3] 59 (L [0x40079860acbf0004007400200071d660004002303b5f7800080020003,0x169f800100bec70589fb0c10006015d8e0ad3f]) (L [0x1]),L [0x2aeec0008004]]
private theorem th_p6_i7_p60 : checkPairCert (6) 0x1808000000000000 51 60 hUAList c_p6_i7_p60 = true := rfl
private def c_p6_i7_p65 : List CertTree := [L [0x5c7800040021b415666a2cd419a6b34a6684cced997b32c664ecc0058004,0x0]]
private theorem th_p6_i7_p65 : checkPairCert (6) 0x21808000000000000 51 65 hUAList c_p6_i7_p65 = true := rfl
private def c_p6_i7_p66 : List CertTree := []
private theorem th_p6_i7_p66 : checkPairCert (6) 0x61808000000000000 51 66 hUAList c_p6_i7_p66 = true := rfl
private def c_p6_i7_p71 : List CertTree := [L [0x62aec00080045f8e911d0a39647238eb8cd419a0b33b664ecc0050004,0x11e6600040022bc7566664cc0018004]]
private theorem th_p6_i7_p71 : checkPairCert (6) 0x861808000000000000 51 71 hUAList c_p6_i7_p71 = true := rfl
private def c_p6_i7_p74 : List CertTree := [B [0x8ecc0008004] 71 (L [0x69e0d33000400100013747000200100018002]) (B [0x17b3206600080020003] 59 (B [0x244a429400080020002] 66 (L [0x0]) (B [0x2794d2ed71d9b3b327634ec0040004579400040020eb3157600080020003,0x8dda6b3000400115a528ca] 60 (L [0xa00b1520a5bf000400794e0a5bf00040074003000757782af00010004,0x597e00040302d3f0002017da9fa9c14b7e000c02bb53f6282b4fd65faa3f]) (L [0x0]))) (B [0x2fb3566600080020003] 60 (B [0x416600040020002] 65 (L [0x1]) (L [0x5c789af0c9e0d3c000c0010b1e00010008af2800080041e6600040020003,0x58a9052df8002003c0010003a43c3b7846f145980040008000cda513ca,0x2cbf00020181adfaa414b7e000c02bb5bf6282b2fd2df8004])) (L [0x0]))),B [0x17d9ab3347665ecc0020004] 59 (L [0xd3c000200100018002]) (B [0x3] 60 (L [0x80021a7800040020002]) (L [0x0])),B [0x2b3347665ecc0018004] 59 (L [0x11bc000200100018002]) (B [0x3] 60 (L [0x8002237800040020002]) (L [0x0])),L [0x147665ecc0010004],B [0x8ecc0008004] 59 (L [0x8002]) (B [0x3] 60 (L [0x8002327800040020002]) (L [0x0]))]
private theorem th_p6_i7_p74 : checkPairCert (6) 0x4861808000000000000 51 74 hUAList c_p6_i7_p74 = true := rfl
private def c_p6_i7_p80 : List CertTree := [B [0x76cc0008004] 59 (B [0x5c6694ccbd9800d0008bf1d5e8000200083acc5610abb000600100018002,0x10a823bb0004001146826d048a06d40b2813d023a0d6eda5d903b] 60 (L [0xa00c93a0a2bf00040079360a2bf00040074003000757782af00010004,0x597e00040302d3f0002017da9fa6c1457e000c02bb53f6282b4fd65fa73f]) (L [0x0])) (B [0xbecd3599633276600100020003] 60 (B [0xa2cd299800200086d40bde2e33476646cc0028004158200040020002] 71 (L [0x1]) (L [0xeaf4000080041e662af0001000469a0d6f121e20bc207800140020003,0x6b7e9d0515f800300aed6fd8a0acbf457e00100192741457e000800f0004,0xb2fc0008060])) (L [0x0])),L [0x2becd3599db32c664ecc0028004],B [0x94cc000800436a0becd719a6b33b6658cc0030004] 60 (L [0x8002]) (L [0x0]),L [0xa6b34a6676cc0018004]]
private theorem th_p6_i7_p80 : checkPairCert (6) 0x104861808000000000000 51 80 hUAList c_p6_i7_p80 = true := rfl
private def c_p6_i7_p81 : List CertTree := [L [0x758eeaec56500030008dd45a68a6d13ba241446a8a8332f663acc0048004,0x20010001ba516ba2b9450689b515f66accd2999633276646cc0058004,0x51d999331e66000c0020ac1]]
private theorem th_p6_i7_p81 : checkPairCert (6) 0x304861808000000000000 51 81 hUAList c_p6_i7_p81 = true := rfl
private def c_p6_i7_p86 : List CertTree := [L [0x34f000080047594eb040010004],L [0x28334a6682cc0018004]]
private theorem th_p6_i7_p86 : checkPairCert (6) 0x4304861808000000000000 51 86 hUAList c_p6_i7_p86 = true := rfl
private def c_p6_i7_p99 : List CertTree := [L [0x416676ccbd980110008eb449e800020008eb29d60babc27ac4f1c0028004,0x8000d371a16332c6d6cd819afb35c66aecd599a8b3506694cd219a3b3,0x49e10001]]
private theorem th_p6_i7_p99 : checkPairCert (6) 0x8004304861808000000000000 51 99 hUAList c_p6_i7_p99 = true := rfl
private def c_p6_i7_p110 : List CertTree := [L [0x5c669acd2999db300100010ca100010008eb59d653ac77582658c0028004,0x142dc83b9ad9b4b3],L [0x47780004002305660948f8c0018004],L [0x121e00010008bf597e3a463489490ec0028004]]
private theorem th_p6_i7_p110 : checkPairCert (6) 0x4008004304861808000000000000 51 110 hUAList c_p6_i7_p110 = true := rfl
private def c_p6_i7 : List (List CertTree) := [c_p6_i7_p60,c_p6_i7_p65,c_p6_i7_p66,c_p6_i7_p71,c_p6_i7_p74,c_p6_i7_p80,c_p6_i7_p81,c_p6_i7_p86,c_p6_i7_p99,c_p6_i7_p110]
private theorem th_p6_i7 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 51 [59,60,65,66,71,74,80,81,86,99,110] c_p6_i7 = true := by
  unfold c_p6_i7
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i7_p110 ?_
  rfl

private def c_p6_i8_p60 : List CertTree := []
private theorem th_p6_i8_p60 : checkPairCert (6) 0x1800000000000000 59 60 hUAList c_p6_i8_p60 = true := rfl
private def c_p6_i8_p66 : List CertTree := []
private theorem th_p6_i8_p66 : checkPairCert (6) 0x61800000000000000 59 66 hUAList c_p6_i8_p66 = true := rfl
private def c_p6_i8_p71 : List CertTree := [L [0xdd080008004],L [0x508e4f1c823b4bb577690ed09d9cbb36765eec8dd800e00083b080008004,0x75e00010008c11d7e3a8c7],L [0x578ea31d423a43b42766cec0030004],L [0x64f00008004]]
private theorem th_p6_i8_p71 : checkPairCert (6) 0x861800000000000000 59 71 hUAList c_p6_i8_p71 = true := rfl
private def c_p6_i8_p74 : List CertTree := [B [0x47944f29a5dabbb487684ece5d99bb327646ec00580046e8e3b080010004,0x2b3b3676000800228ca] 60 (L [0xed6f171e26bc2f7840f000280045f9400040020f3b1d7800080020003,0x637ea9054df800300bec6fd8a0b0bf537e00100162a41537e000800f0004,0xc2fc0008060]) (L [0x0]),L [0x41080008004],L [0xbf1c0008004],L [0x5f080008004]]
private theorem th_p6_i8_p74 : checkPairCert (6) 0x4861800000000000000 59 74 hUAList c_p6_i8_p74 = true := rfl
private def c_p6_i8_p80 : List CertTree := [L [0x136816506976c0ed5dda8bb487684ece5d9b3b33764eec0060004],B [0x8a341368165020a0d2ed5dda43b427672ec9dd800a00083b080008004,0x36a0d6ed71d97bb00080011d238001] 60 (L [0x200112a8373c477846f0002000460a000040020f3b1d7800080020003,0x4d7e000c02fb1bf6282c2fd35f800400649d0535f8002003c001000399bb,0x30bf000201818dfa741]) (L [0x0]),L [0xc9e00010008bf1c0008004],L [0x47848ef00010004]]
private theorem th_p6_i8_p80 : checkPairCert (6) 0x104861800000000000000 59 80 hUAList c_p6_i8_p80 = true := rfl
private def c_p6_i8_p81 : List CertTree := [B [0xad4536897d123a24145a5d80060008eb1c0008004] 60 (B [0x283c397600080020002] 80 (L [0x8002]) (B [0x1e76000400223d136a2e8f1ade2e3c32784ef000380041d7800040020003,0x954521e00020008bf440008004] 74 (L [0xa00cd6e0a63f000400b1360a63f0004007800300075f943b280010004,0x537e000403730bf000201818dfa6c14c7e000c02fb1bf6282c2fd6dfa9bf]) (L [0x637ec50585fa63f000800cd360a63f0004007800200076e7658ec0010004,0x617e000403031bf4d8298fc001805f]))) (L [0x0]),B [0x9b4559d80020008c11c0008004] 60 (L [0x4001194a327800080020002]) (L [0x0])]
private theorem th_p6_i8_p81 : checkPairCert (6) 0x304861800000000000000 59 81 hUAList c_p6_i8_p81 = true := rfl
private def c_p6_i8_p86 : List CertTree := [L [0x41080008004],L [0x181dabbb517690ed09d9cbb367666ec0040004],L [0x39ac6d5981da8bb487684ec0030004],L [0x23d147848ef00018004]]
private theorem th_p6_i8_p86 : checkPairCert (6) 0x4304861800000000000000 59 86 hUAList c_p6_i8_p86 = true := rfl
private def c_p6_i8_p99 : List CertTree := [L [0x4be100010008eb41d653ac72fac5f440028004],L [0x2dd45ba51b5636a06d1c0028004],L [0x9cd139a073280018004],L [0xa45148a091280018004]]
private theorem th_p6_i8_p99 : checkPairCert (6) 0x8004304861800000000000000 59 99 hUAList c_p6_i8_p99 = true := rfl
private def c_p6_i8_p110 : List CertTree := [L [0x50c6a159428a8475084a0f00030004]]
private theorem th_p6_i8_p110 : checkPairCert (6) 0x4008004304861800000000000000 59 110 hUAList c_p6_i8_p110 = true := rfl
private def c_p6_i8 : List (List CertTree) := [c_p6_i8_p60,c_p6_i8_p66,c_p6_i8_p71,c_p6_i8_p74,c_p6_i8_p80,c_p6_i8_p81,c_p6_i8_p86,c_p6_i8_p99,c_p6_i8_p110]
private theorem th_p6_i8 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 59 [60,65,66,71,74,80,81,86,99,110] c_p6_i8 = true := by
  unfold c_p6_i8
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p60 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i8_p110 ?_
  rfl

private def c_p6_i9_p65 : List CertTree := []
private theorem th_p6_i9_p65 : checkPairCert (6) 0x21000000000000000 60 65 hUAList c_p6_i9_p65 = true := rfl
private def c_p6_i9_p71 : List CertTree := []
private theorem th_p6_i9_p71 : checkPairCert (6) 0x861000000000000000 60 71 hUAList c_p6_i9_p71 = true := rfl
private def c_p6_i9_p74 : List CertTree := [B [0x5c7882f0001000457949128ce5194a2794bef11de1cbc2f783af00050004,0x0] 71 (L [0x568ea31cee39b471a780020002103c00020011de3ba4a000400100018002,0x4e7e0008011ab414b7e00080100004000ed6f0b1e000200083d29ba3b047,0x273f000201d1720acbf5682000c034ae41]) (B [0x35bc207800080020003] 65 (L [0x6001182528c12c823d040020004699400040020d3c158200080020003,0x547e96fc0020023508296fc001001a0008001d35e000100086d295a09dbc,0x151f800100dcbcfd420a5bf000601a579facc1]) (L [0x1])),L [0x16e8e3d040010004],B [0x244a477882f00018004] 65 (L [0x518200040021dbc368200080020003]) (L [0x1])]
private theorem th_p6_i9_p74 : checkPairCert (6) 0x4861000000000000000 60 74 hUAList c_p6_i9_p74 = true := rfl
private def c_p6_i9_p80 : List CertTree := [L [0x1748e3d040010004],B [0x39a08ef0bde000300084f1c0008004] 65 (P [0x51a06541820afc1338200140022bd000020010b1e13c1000400100018002,0x0] [(54,1),(59,1),(72,1),(74,1),(77,1),(92,1)] [L [0x6b82ccfd5df80040076b9055df800200580010003bebe7882eaf40018006,0x333f00020171c1fae41577e000c02bb83f],L [0x0],L [0x6b82ccfd5df80040076b9055df800200580010003bec2787aeb040018006,0x333f00020171c1fae41577e000c02bb83f],L [0x6b82ccfd5df80040076b9055df800200580010003bec27882eb040018006,0x333f00020171c1fae41577e000c02bb83f],L [0x6b82ccfd5df80040076b9055df800200580010003bebe7882eb040018006,0x333f00020171c1fae41577e000c02bb83f],L [0x0]]) (L [0x1]),L [0x2c11c0008004],B [0x11de000100086d1c0008004] 65 (L [0xeaf0545e0002000894f000080044da000040021b41000200100018002,0x20135f5fbabf00040129f5fbc41757e000c02435c1667e000801d8004,0x3abf]) (L [0x1]),L [0x2a31c0008004]]
private theorem th_p6_i9_p80 : checkPairCert (6) 0x104861000000000000000 60 80 hUAList c_p6_i9_p80 = true := rfl
private def c_p6_i9_p81 : List CertTree := [B [0x27a2474541e26bc477882f0ede1cbc2f7840f00070004758e3d040010004,0x5fa290f0001000436a2d6f0001000469a2b9455a8a551] 80 (L [0x640010003b73c2c780008002193c00020011d683a51000400100018002,0x9cfc00080746382c4fd860800300c0c70539f80020066c30535f8002]) (B [0x327800040020003] 74 (L [0x400cd6e0a6bf000400b000200072c7800040023aca6ea200080020003,0x151f800100dcd30589fadc100060181a60aa3f]) (L [0x1])),L [0x4aa26d4559e283c4d788ef105e1dbc397800280023047608267280018004,0x160a000040022e51]]
private theorem th_p6_i9_p81 : checkPairCert (6) 0x304861000000000000000 60 81 hUAList c_p6_i9_p81 = true := rfl
private def c_p6_i9_p86 : List CertTree := [L [0x2eb280008004]]
private theorem th_p6_i9_p86 : checkPairCert (6) 0x4304861000000000000000 60 86 hUAList c_p6_i9_p86 = true := rfl
private def c_p6_i9_p99 : List CertTree := []
private theorem th_p6_i9_p99 : checkPairCert (6) 0x8004304861000000000000000 60 99 hUAList c_p6_i9_p99 = true := rfl
private def c_p6_i9_p110 : List CertTree := [B [0xb8f15de2b3c000600100019cd139a073280018004] 71 (B [0x18002] 86 (L [0x28d600020010001bbd65f8e00080020003]) (L [0x1])) (B [0x3] 86 (L [0x3ad600020010001bbd65fdc00080020003]) (L [0x1])),L [0x13bac77440010004],L [0x2d3580008004],L [0x546b28d05194a3040020004]]
private theorem th_p6_i9_p110 : checkPairCert (6) 0x4008004304861000000000000000 60 110 hUAList c_p6_i9_p110 = true := rfl
private def c_p6_i9 : List (List CertTree) := [c_p6_i9_p65,c_p6_i9_p71,c_p6_i9_p74,c_p6_i9_p80,c_p6_i9_p81,c_p6_i9_p86,c_p6_i9_p99,c_p6_i9_p110]
private theorem th_p6_i9 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 60 [65,66,71,74,80,81,86,99,110] c_p6_i9 = true := by
  unfold c_p6_i9
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p65 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i9_p110 ?_
  rfl

private def c_p6_i10_p99 : List CertTree := [L [0x4ce800010008ef440008004]]
private theorem th_p6_i10_p99 : checkPairCert (6) 0x8004304860000000000000000 65 99 hUAList c_p6_i10_p99 = true := rfl
private def c_p6_i10_p110 : List CertTree := [L [0x1af1b5d04aac95440020004],L [0x15b1ab515694ad080020004]]
private theorem th_p6_i10_p110 : checkPairCert (6) 0x4008004304860000000000000000 65 110 hUAList c_p6_i10_p110 = true := rfl
private def c_p6_i10 : List (List CertTree) := [c_p6_i10_p99,c_p6_i10_p110]
private theorem th_p6_i10 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 65 [66,71,74,80,81,86,99,110] c_p6_i10 = true := by
  unfold c_p6_i10
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i10_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i10_p110 ?_
  rfl

private def c_p6_i11_p99 : List CertTree := [L [0x2eb45d651b5636a06d1c0028004]]
private theorem th_p6_i11_p99 : checkPairCert (6) 0x8004304840000000000000000 66 99 hUAList c_p6_i11_p99 = true := rfl
private def c_p6_i11_p110 : List CertTree := [L [0x41ac83440010004]]
private theorem th_p6_i11_p110 : checkPairCert (6) 0x4008004304840000000000000000 66 110 hUAList c_p6_i11_p110 = true := rfl
private def c_p6_i11 : List (List CertTree) := [c_p6_i11_p99,c_p6_i11_p110]
private theorem th_p6_i11 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 66 [71,74,80,81,86,99,110] c_p6_i11 = true := by
  unfold c_p6_i11
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i11_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p6_i11_p110 ?_
  rfl

private def c_p6_i12 : List (List CertTree) := [[L [0x27340000800477a273580010004]],[L [0x6bc6a1580010004]]]
private theorem th_p6_i12 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 71 [74,80,81,86,99,110] c_p6_i12 = true := rfl

private def c_p6_i13 : List (List CertTree) := [[],[]]
private theorem th_p6_i13 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 74 [80,81,86,99,110] c_p6_i13 = true := rfl

private def c_p6_i14 : List (List CertTree) := [[],[]]
private theorem th_p6_i14 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 80 [81,86,99,110] c_p6_i14 = true := rfl

private def c_p6_i15 : List (List CertTree) := [[],[]]
private theorem th_p6_i15 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 81 [86,99,110] c_p6_i15 = true := rfl

private def c_p6_i16 : List (List CertTree) := [[],[]]
private theorem th_p6_i16 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 86 [99,110] c_p6_i16 = true := rfl

private def c_p6_i17 : List (List CertTree) := [[]]
private theorem th_p6_i17 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 99 [110] c_p6_i17 = true := rfl

private def c_p6_i18 : List (List CertTree) := []
private theorem th_p6_i18 : checkHp0Cert (6) 0x4008004304861808100025008820 hUAList 110 [] c_p6_i18 = true := rfl

theorem verify_hs_p6 : ∃ c, checkForSCert (6) c = true := by
  refine ⟨[c_p6_i0,c_p6_i1,c_p6_i2,c_p6_i3,c_p6_i4,c_p6_i5,c_p6_i6,c_p6_i7,c_p6_i8,c_p6_i9,c_p6_i10,c_p6_i11,c_p6_i12,c_p6_i13,c_p6_i14,c_p6_i15,c_p6_i16,c_p6_i17,c_p6_i18], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(6))) = 0x4008004304861808100025008820 := rfl
  have hA : (Nat.land 0x4008004304861808100025008820 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x4008004304861808100025008820 = [5,11,15,24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_p6_i0 ?_
  refine checkForSCertLoop_cons th_p6_i1 ?_
  refine checkForSCertLoop_cons th_p6_i2 ?_
  refine checkForSCertLoop_cons th_p6_i3 ?_
  refine checkForSCertLoop_cons th_p6_i4 ?_
  refine checkForSCertLoop_cons th_p6_i5 ?_
  refine checkForSCertLoop_cons th_p6_i6 ?_
  refine checkForSCertLoop_cons th_p6_i7 ?_
  refine checkForSCertLoop_cons th_p6_i8 ?_
  refine checkForSCertLoop_cons th_p6_i9 ?_
  refine checkForSCertLoop_cons th_p6_i10 ?_
  refine checkForSCertLoop_cons th_p6_i11 ?_
  refine checkForSCertLoop_cons th_p6_i12 ?_
  refine checkForSCertLoop_cons th_p6_i13 ?_
  refine checkForSCertLoop_cons th_p6_i14 ?_
  refine checkForSCertLoop_cons th_p6_i15 ?_
  refine checkForSCertLoop_cons th_p6_i16 ?_
  refine checkForSCertLoop_cons th_p6_i17 ?_
  refine checkForSCertLoop_cons th_p6_i18 ?_
  rfl

private def c_m70_i0_p84 : List CertTree := [B [0x65200008004] 81 (L [0xc6744b24000200084f50be8800200084750000800439a200040020003,0x2c3f5582a4fd3e08004]) (L [0x1]),L [0x26d440008004],L [0x25f440008004]]
private theorem th_m70_i0_p84 : checkPairCert (-70) 0x1201000000000000000000 72 84 hUAList c_m70_i0_p84 = true := rfl
private def c_m70_i0_p87 : List CertTree := [B [] 84 (L [0x32a2000400213d727a84144001800439a25920001000439a800040020003]) (L [0x0]),B [0xb240001000847440008004] 84 (L [0x5eb1054e0a63f0006009c00200072f9000040021b5433ae00080020003,0x4f7e0004019ac415382a0fd31f80040064b10531f8002]) (L [0x0]),L [0x32a865440010004]]
private theorem th_m70_i0_p87 : checkPairCert (-70) 0x9201000000000000000000 72 87 hUAList c_m70_i0_p87 = true := rfl
private def c_m70_i0_p96 : List CertTree := [B [0x11e01ec065200018004] 84 (L [0x1]) (L [0x0]),B [0x47800008004] 81 (L [0x28344000800400062b440008004]) (L [0x50701cc83290000c0020003]),B [] 81 (B [0x32a200040020003] 84 (L [0x1]) (L [0x0])) (B [0x339c065800010004] 84 (L [0x1]) (L [0x0])),B [0x65800008004] 81 (B [0x3] 84 (L [0x1]) (L [0x0])) (B [0x3] 84 (L [0x1]) (L [0x0]))]
private theorem th_m70_i0_p96 : checkPairCert (-70) 0x1009201000000000000000000 72 96 hUAList c_m70_i0_p96 = true := rfl
private def c_m70_i0_p99 : List CertTree := [B [0x2b484d9095200018004] 81 (L [0x33c6358c4719b5132a25f450641dc80010001000102d1000200100018002,0x3d826904adf8003000c41200008004]) (B [0x27c635200010004] 84 (B [0x18002] 87 (L [0x8002]) (L [0x39a8000400208c805a800080020003])) (L [0x1])),B [0x10631ac695200018004] 96 (B [0x10a4000100084780000800450c000040020003] 81 (B [] 87 (L [0x950505f9dbf358265040028006]) (L [0x88380b301cd432a86d44be8800600088f5000080044dc62b440010004,0xce40001])) (B [0xcb0000100083d8c0008004] 87 (L [0x4a7e7704ca08003000c9b5c0008004]) (L [0x4f8c00080044dc68f500010004]))) (B [0x3] 81 (B [0x6544000800415a200040020003] 84 (L [0x2541417e76fcca10004000c8f500008004]) (L [0x497e8905020993f000c0018da897d141907720ce4000500082b5c0008004,0x159fa6c1])) (L [0x1])),B [0x63d440008004] 84 (L [0x1]) (L [0x28f5c0008004]),B [] 81 (B [0x36c65f44001000433c66544001000423a200040020003] 84 (L [0x558292fd0208003000c47500008004]) (L [0x567e92fd0208003000c475c0008004])) (B [] 84 (B [] 87 (L [0x1]) (L [0x1954000200100019b5433c6000800217c823a800080020003])) (B [] 87 (L [0x16570002001000199482fae0008002215736c600080020003]) (L [0x1]))),B [] 96 (B [0x2fa200040021ce036c600080020003] 84 (L [0xa70549fa83f4c8293040028006]) (L [0xa70549fa83f4c8293040028006])) (L [0x1]),L [0x136c06d440010004]]
private theorem th_m70_i0_p99 : checkPairCert (-70) 0x9009201000000000000000000 72 99 hUAList c_m70_i0_p99 = true := rfl
private def c_m70_i0_p102 : List CertTree := [B [0xb3328484d908f200020004] 96 (L [0x39c000040020ec8000200115ea11e6000400115f028d1000400100018002,0xa00192aa1b5432a83d510a4000500084f80000800441a883200010004,0x21bf3d826efcc5f95c2]) (B [0x8f30ee63b906720002000411a800040020003] 81 (L [0x400110689b5132a23d44002000439cc00040020d4811a200080020003,0x600e549fa4c1407e56fc002002f348256fc001001a0008001d2a413c8,0x101f80010084a4fcd2095bf]) (L [0x1])),L [0x83d4400080044aa80004002000347cc59988f3000300083d800008004,0x27798ce40002],B [0x83440008004] 96 (L [0x20010ceb80010008658000080043390000400220d43bcc00080020003,0x53829afd260a3bf418200140031b48]) (B [0x3339000040020003] 87 (L [0x1]) (L [0x1])),L [0x139c673500010004]]
private theorem th_m70_i0_p102 : checkPairCert (-70) 0x49009201000000000000000000 72 102 hUAList c_m70_i0_p102 = true := rfl
private def c_m70_i0_p105 : List CertTree := [L [0x175c0008004],B [0x8520da4000200085fa4b3490691dd2952106400060008ad500008004] 99 (L [0x2001142899c827d24f200020004000600095b1a86950ae000c0020003,0x26bf35826504001800647d200040021951]) (L [0x0]),B [0x17e92cd285200018004] 102 (B [0x6d44000800432cc0004002255139903d8000180044ad200040020003] 99 (B [0x8fa4000800432c63d8c0010004] 84 (L [0x111f9f413b8271040020006]) (L [0x223f3e8277040018006])) (L [0x82fcfa09c41357e001000320d14790672000180044dae95500010004])) (B [0x41906d2000100044da800040020003] 99 (L [0x60018ca88f5100040010ce413e91eae000c00226d747d200080020003,0x88fcfa09dc1]) (L [0x0])),L [0xe731cd732c665500020004]]
private theorem th_m70_i0_p105 : checkPairCert (-70) 0x249009201000000000000000000 72 105 hUAList c_m70_i0_p105 = true := rfl
private def c_m70_i0_p117 : List CertTree := [L [0x32ea47d47baab4851909b211e4214833903b20006000469c61d800010004,0x52ba9cf5],B [0x77d4e7a99754a908f20ce400060008418c0008004] 84 (B [] 105 (L [0x157c000040020003]) (L [0x2be02c9000080020003])) (L [0x0]),B [0x27c000040021df542907320ce4000400084f8c0008004] 84 (B [0x3] 87 (B [] 102 (L [0x1]) (L [0x263f417e6504001800627ae00040020003])) (B [] 102 (L [0x4c828304001000641a800040020003]) (L [0x1]))) (B [0x3] 87 (B [] 102 (L [0x1]) (L [0x0])) (B [] 102 (L [0x4c828304001000641ea00040020003]) (L [0x0])))]
private theorem th_m70_i0_p117 : checkPairCert (-70) 0x200249009201000000000000000000 72 117 hUAList c_m70_i0_p117 = true := rfl
private def c_m70_i0_p120 : List CertTree := [B [0x2b48509000080020af86b90bf212a4000400080b980008004] 81 (L [0x2001082400010008eb8c3b002e9000600100010748000200100018002,0x7a880010008b98d724000200084fe0000800447a2000400219f8]) (B [0x27f000040020003] 84 (L [0x47a883513641dc800100010174800100080008dbc0f785ca8000c0020003,0x2c904120764000600080b8c000800400040b50000800451f085e0e7c19f8,0x318232fc3608003000caf508ea17c8]) (B [0x26f82ff03b200018004] 87 (L [0x2eb8c000800423f06da48349657000800100018002]) (L [0x2eb8c00080042090000400221783b9000080020003]))),B [0x41e17e42b4850909b200028004] 81 (B [0x6de0ee40002000800080018002] 84 (L [0x34d41aa823500018004]) (B [0x200109fc2e484a90000c00223d133a23d4476400040008238c0008004,0x1648] 102 (L [0x800188f30001000873e000080042fa25f20001000469cc35980010004,0x600e4de08cbf000400bc8a08cbf000400680030007348256fc89f8cc1,0x15bf0002015d01f8001008494fd01f8002008294fd060a03f]) (L [0x239000080022bd12f90000800220c8000200110bc0001000823440008004,0x4a7e80fc00100414a7e830501f80030072450465f800200340010003b051,0x80fc0008042]))) (B [0x7720000800442f04fe00010004] 84 (L [0x4001000128c841a800080021cf811a8000800200021d9000040020003,0x23d400020010cfc08e6]) (B [0xda40001000859e0000800411c600040020003] 102 (L [0x400115fc25781ef0c19973319e623cc3598004000469cc00040020003,0x378232fc0018039378232fc001002f0008001d46423c8000400115f017c8,0xadf800100aea70505f9bc1197e0010020a9c1]) (B [0x2ff095200010004] 96 (L [0x8002]) (L [0x1])))),B [0xa3e15a428484a908520be400060008c1986b180020008c1500008004] 81 (L [0x41a200040021cf81aae000800200021aa200040020003]) (L [0x1]),B [0x2ff0a32142400030008b9500008004] 81 (L [0x2cd200040021b480002001000180024df09b2000100041ea200040020003]) (B [0x4df0952000100045ccc00040020003] 87 (B [0x77a50a41b48000600100018002] 99 (B [0x33c600040022e6347ae00080020003] 96 (L [0x24bf417e4d040018006]) (L [0x24bf417e4d040018006])) (L [0x1])) (B [0x10bc1dc83690000c0020003] 99 (L [0x33c600040022e6347f000080020003]) (L [0x1]))),B [0xcb24000100086de1364254842907720002800457c647980010004] 84 (L [0x8f50000800433f0000400217c823a800080020003]) (L [0x1])]
private theorem th_m70_i0_p120 : checkPairCert (-70) 0x1200249009201000000000000000000 72 120 hUAList c_m70_i0_p120 = true := rfl
private def c_m70_i0 : List (List CertTree) := [c_m70_i0_p84,c_m70_i0_p87,c_m70_i0_p96,c_m70_i0_p99,c_m70_i0_p102,c_m70_i0_p105,c_m70_i0_p117,c_m70_i0_p120]
private theorem th_m70_i0 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 72 [81,84,87,96,99,102,105,117,120] c_m70_i0 = true := by
  unfold c_m70_i0
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p87 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p96 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p102 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p105 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p117 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i0_p120 ?_
  rfl

private def c_m70_i1_p84 : List CertTree := []
private theorem th_m70_i1_p84 : checkPairCert (-70) 0x1200000000000000000000 81 84 hUAList c_m70_i1_p84 = true := rfl
private def c_m70_i1_p87 : List CertTree := [L [0x15ca2ad4542899510ea20b440030004],B [0x65440008004] 84 (L [0x1]) (L [0x0]),B [0x834400080041eae65440010004] 84 (L [0x1]) (L [0x0]),B [0x65440008004] 84 (L [0x1]) (L [0x0]),B [0x65440008004] 84 (L [0x1]) (L [0x0])]
private theorem th_m70_i1_p87 : checkPairCert (-70) 0x9200000000000000000000 81 87 hUAList c_m70_i1_p87 = true := rfl
private def c_m70_i1_p96 : List CertTree := [L [0x2ae05500010004]]
private theorem th_m70_i1_p96 : checkPairCert (-70) 0x1009200000000000000000000 81 96 hUAList c_m70_i1_p96 = true := rfl
private def c_m70_i1_p99 : List CertTree := [B [0x7344000800448c6838ccb191e34aa26d44be880070008a15c0008004] 84 (L [0x1]) (L [0x2a1800008004]),B [] 84 (B [] 96 (B [0x3] 87 (L [0xb0fd4dfa9414f7e9308002800633c00004002195432a200080020003]) (L [0x1])) (L [0x32a2000400221572fa200080020003])) (L [0x4db19cd132a2000c0020003]),L [0x4da880010008675c0008004]]
private theorem th_m70_i1_p99 : checkPairCert (-70) 0x9009200000000000000000000 81 99 hUAList c_m70_i1_p99 = true := rfl
private def c_m70_i1_p102 : List CertTree := [B [0x47980008004] 84 (B [0x10003] 87 (L [0x8002]) (B [0x47cc7344001000432c691440010004] 96 (L [0x42cc599907017e0000800109e88f63000400115b1ab54000400100018002,0x447e8304f9f9dc135825f040030006]) (L [0x1]))) (L [0x55b319662ccc3d99428a0d11da2001c0020003]),B [0xcf3285141a27344002000447cc47987b326d148a265440030004] 84 (L [0x1000435500008004]) (L [0x1]),B [0x19e62ccc83440018004] 84 (L [0x1]) (L [0x28f98e688002000865980008004]),B [0x67980008004] 84 (B [] 99 (L [0x1]) (L [0xaafd4a0a83f4c7e9304002800636a2000400219512fa800080020003])) (L [0x1])]
private theorem th_m70_i1_p102 : checkPairCert (-70) 0x49009200000000000000000000 81 102 hUAList c_m70_i1_p102 = true := rfl
private def c_m70_i1_p105 : List CertTree := [B [0x35a40008004] 84 (B [0x10003] 87 (B [0x18002] 96 (L [0x387e6b04001000656a800040020003]) (L [0x1])) (L [0x15fc000040020003])) (B [0x41a40008004] 102 (L [0x5fc000040022e691ecc3b9800180045fcc00040020003]) (B [0x4aa200040020003] 87 (B [0xbf1a857000400100018002] 96 (L [0x3b7e6b04b208003000c6d44000800448c65980001000456ae00040020003,0x0]) (L [0x1])) (L [0x5fc000040020003]))),L [0x150a28f44828800300083b800008004],B [] 84 (B [0x3] 87 (B [0x3] 96 (L [0x557ea0fd2a0a23f4382830800300064da800040020003]) (L [0x1])) (B [] 99 (L [0x507e88fd0609f3f3b826b04003800632c65f80001000456c600040020003,0x29c1]) (L [0x156c000040020003]))) (B [0x17e94aa200080020003] 87 (B [0x3] 96 (L [0x477e7d04d610004000c6d44000800448c6598000100044dae00040020003,0x26bf]) (L [0x1])) (B [0x47d26d440010004] 99 (L [0x885a5231a0e332c6598000280041ec000040022b6050d200080020003,0x1de000020010ce88001]) (L [0x0]))),B [] 84 (B [0x3] 87 (L [0x1]) (B [] 99 (L [0x48c00004002000342a2000400219632fc0000800223e947a800080020003,0xaafd4a0a6bf4a827d040028006]) (L [0x1]))) (B [0x5fa40008004] 102 (L [0x89b5ce6893e0000600112b4a45142a2000c00219662ccc00080020003,0x3e7e000801b0004000ea4f941f26c24a8288f90611f42000e0018ef00001,0x20bf000201294e0a83f000400ed4e0a6bf417e000c01ca6c1]) (B [0x6da4000800427c000040020003] 87 (L [0x1]) (L [0x28fa40008004]))),B [] 84 (B [] 102 (B [0x3] 87 (B [] 99 (L [0x1]) (L [0x855c000800432cc00040020003])) (B [] 99 (L [0x36c0000400220d100020010ef4a16639c6658c002000448c600040020003,0x508294fd0df80040082a5050df80020076a505420a1bf000600cc0020007,0x497e00040212941]) (L [0x1]))) (B [0x106a0001000867a400080042fa200040020003] 99 (B [0x36c65f8c0010004] 96 (L [0x13e0a4bf467e87080020006]) (L [0x2c42557ea705420a541467c870c003800642ae775c0010004])) (B [0x48ae835c0010004] 96 (L [0x155fa9c15286a10935fa6434a7e92f4004000633c059800010004]) (L [0x7750000800439a265440010004])))) (B [0x6da400080042cc000040020003] 87 (L [0x2595c0008004]) (L [0x918c0008004])),B [] 84 (B [0x3] 87 (B [0x3] 96 (L [0x2941508294fc001800639a800040020003]) (L [0x1])) (B [0x3] 96 (L [0x14a0a84100040018001a16039a800080020003]) (L [0x1]))) (B [0x3] 87 (B [0x3] 96 (L [0x5282a104001000641c66780001000439c600040020003]) (L [0x1])) (L [0x3])),B [] 84 (B [] 102 (B [0x3] 87 (L [0x2675c0008004]) (L [0x2838c0008004])) (L [0x36a200040020003])) (B [0x33c000040020003] 87 (L [0x2675c0008004]) (L [0x838c0008004]))]
private theorem th_m70_i1_p105 : checkPairCert (-70) 0x249009200000000000000000000 81 105 hUAList c_m70_i1_p105 = true := rfl
private def c_m70_i1_p117 : List CertTree := [B [0x854400080043bea59d55e8a85148a2834400300040006d7a40008004] 96 (L [0x93e0000200115b31966000400100018002]) (B [0x56a2654400100040006d7980008004] 99 (L [0x1]) (L [0x0])),L [0xa00108348001000859d49faae5157a2ad4542880060008c15c0008004,0x120a800040021df548a285450689951],B [0x19d40002001107a9df548a285440020004] 87 (B [0x1ce94aae6d5c001800433ae00040020003] 96 (L [0x5082950511f8003000c73800008004]) (L [0x5082950511f8003000c67980008004])) (L [0x1]),L [0x136d26d5000100043bea854506880030008955c0008004]]
private theorem th_m70_i1_p117 : checkPairCert (-70) 0x200249009200000000000000000000 81 117 hUAList c_m70_i1_p117 = true := rfl
private def c_m70_i1_p120 : List CertTree := [B [0x23f81ef041440018004] 96 (L [0x40010760000200100018002]) (L [0x1]),B [0x41e07bc00020008dd5c0008004] 84 (B [0x256a800040020003] 96 (B [0x23f8000200100018002] 99 (B [] 102 (L [0x1]) (L [0x32825efc7608003000c838c000800415c600040020003])) (B [] 102 (L [0x327e5f047608003000c859800080045ca800040020003]) (L [0x1]))) (B [0x8f5000080040006dda40008004] 99 (B [] 102 (L [0x1]) (L [0x60018cfc2863000400110bc306341c6478c002000415c600040020003,0x6504bdf8ec1])) (B [] 102 (L [0x50a2000400219e60002001107ab06642cc479800200045ca800040020003,0x193f2f823b040018006]) (L [0x1])))) (B [0x3be00008004] 117 (L [0xdd81afc35e9000600100018002]) (B [0x47f000040020003] 96 (B [0x17e0000200100018002] 99 (L [0x22b8c0008004]) (L [0x2dd980008004])) (B [0xad4400080040006dda40008004] 99 (L [0x22b8c0008004]) (L [0x2dd980008004])))),B [0xf785fa2ad440018004] 84 (B [0x8f500008004] 117 (B [0x18002] 87 (L [0xc15c000800420ea419882a0d57000800100018002]) (B [0x3] 99 (B [] 102 (L [0x1]) (L [0x60018cfc2863000400110bc306341c6478c00200041ac600040020003,0x6f04d1f9141])) (B [] 102 (L [0x50a2000400219e60002001107ab06642cc4798002000457a800040020003,0x1bbf348245040018006]) (L [0x1])))) (L [0x60010001216641a8000800221781aa8000800200021da200040020003,0x200109fc30545ca895508ea00050008a15122880020008d35ccfc0d66,0x39a200040021dd4])) (B [0x3] 87 (L [0x4dae955c8eba3d1001600106b18001000841988288d57000600100018002,0x400010003a8573bae675ce688004000885e0dbc17f82cf04fe182bae57,0x201213df9441227e000c02127bf498286fc89f80040082510489f8002,0x21bf]) (B [0x47f000040020003] 99 (L [0x2358c0008004]) (B [] 102 (L [0x5ccc6798b3311e6000c00110bc000100085f44000800469cc00040020003,0x5e0010003a6e636cc00080021df839f095992332851000a00109fc3066,0x68fc00080575b8292fcde080030084b704d1f800200826f0489f8002]) (L [0x1])))),B [0x8fe00008004] 84 (B [0x3] 96 (B [0x4f800008004] 99 (B [] 102 (L [0x1]) (L [0x2241417e7d04edf8004000c838c000800427c600040020003])) (B [] 102 (L [0x111fa0c13e7e7704be10005000c859800080044aa800040020003]) (L [0x1]))) (B [0xb9a40008004] 99 (B [] 102 (L [0x1]) (L [0x800195fc19f850c6598c002000442f0838c001000427c600040020003,0x448282fcfa097c1])) (B [] 102 (L [0x8001943a967557cc6798002000441ea859800100044aa800040020003,0x447e8304f9f97c1]) (L [0x1])))) (B [0x3] 96 (B [0x4f800008004] 99 (L [0x24f8c0008004]) (L [0x2b9980008004])) (B [0xb9a40008004] 99 (L [0x24f8c0008004]) (L [0x2b9980008004]))),B [0x8fe00008004] 84 (B [] 117 (B [0x2] 96 (B [] 105 (L [0x1]) (B [0x2cc000040020003] 99 (B [] 102 (L [0x8d050df8002000c000d0700001000885980008004]) (L [0x497e770400180330008001d23000010008000d0bc20e339c66d800020004,0x4a7e92fc0010050497e000402121c1347e000801da53f])) (L [0x3482000c003000336c00004002246041c00008002216642a277d40018004,0x11a0a1bf]))) (B [] 105 (B [0x57d200040020003] 99 (L [0x467e8704d208003000c000d0b480010008838c0008004]) (B [0x69ba40008004] 102 (L [0x600cc00200073bcc0004002000341a200040021cf54acc85980018004,0x4a829304edf9a3f000801410df800100909304d1f8002008295052609a3f]) (L [0x467e8704001000642d277a4001000448a883500010004]))) (L [0x1]))) (L [0x885a400080044aa80004002217842a8000800217e02fa200080020003,0x60018efc1b634da87344002000450a8000400219f80002001106a0001,0x95052609bbf])) (B [0x3] 96 (L [0x259800008004]) (L [0x2afa40008004])),B [] 84 (B [0x8f500008004] 117 (B [] 87 (L [0x10ab8001000883d4000800433ae00040020003]) (B [] 96 (B [] 105 (L [0x1]) (B [0x68380000800442a200040020003] 99 (L [0x4a7e92fcee08003000c738c0008004]) (L [0x129fa4bf3b82000c003000336c0000400200034ac085980010004]))) (B [] 105 (B [0x685a4000800441ea00040020003] 99 (L [0x95052608002000c838c0008004]) (L [0x25414982000800300034dd20004002000350d285980010004])) (L [0x1])))) (L [0x6750000800441f077e12aa245442a800140020003])) (B [] 117 (L [0xceb800100088fe143aa45142a2001000220f53bea00080020003]) (B [0x8f440008004] 87 (B [0x48c6734400100043bf06de0e71a6d74aae855c003000433ae00040020003,0x0] 96 (L [0xa10529fa1c1417e77040028006]) (L [0x4012129f8001008294fd25fa1c1000600ed0609dbf000400e40020007,0x129fa4bf])) (B [] 96 (B [] 105 (L [0x1]) (B [0x68380000800442a200040020003] 99 (L [0x4a7e92fcee08003000c738c0008004]) (L [0x41cc67800010004]))) (B [] 105 (B [0x685a4000800441f000040020003] 99 (L [0x95052608002000c838c0008004]) (L [0x286939d267980018004])) (L [0x1]))))),B [] 84 (B [0x8f500008004] 117 (B [0x3] 96 (B [0x3] 99 (B [] 102 (L [0x1]) (L [0x283f437e8304001800642f0838c001000448a200040020003])) (B [] 102 (L [0x1420a1c1417e7d04002000641ea859800100043bc000040020003]) (L [0x1]))) (B [0x3] 99 (B [] 102 (L [0x1]) (L [0xa0fd0df9f41000600192bc216341c6738c002000448a200040020003])) (B [] 102 (L [0x1420a1c100040018e7aa56642cc839800200043bea00040020003]) (L [0x1])))) (L [0xdaa0001000883e0efc255448a8855000280044dae00040020003])) (B [] 117 (L [0x48a2000400226f5000200111fc217841ea77d400200044aae00040020003]) (B [0x3] 96 (B [0x3] 99 (B [] 102 (L [0x1]) (L [0x20e3000200100019de300020010001a45136c600080020003])) (B [] 102 (L [0x216600020010001a46600020010001a6e63bc000080020003]) (L [0x1]))) (B [0x3] 99 (B [] 102 (L [0x1]) (L [0x1ce300020010001a45136c600080020003])) (B [] 102 (L [0x246600020010001a6e63bf000080020003]) (L [0x1]))))),B [0x11fc00010008955c0008004] 84 (B [0x3] 96 (B [] 105 (L [0x1]) (L [0xa0fd0dfa0c1000600190719de000040010001a45139c000080020003])) (B [] 105 (L [0x1420a1c1000400190b320e900040010001a5693bea00080020003]) (L [0x1]))) (B [0x3] 96 (B [] 105 (L [0x1]) (L [0xa0fd0dfa0c1000600190719de000040010001a45139c000080020003])) (B [] 105 (L [0x1420a1c1000400190b320e900040010001a5693bf000080020003]) (L [0x1]))),L [0x2775c0008004]]
private theorem th_m70_i1_p120 : checkPairCert (-70) 0x1200249009200000000000000000000 81 120 hUAList c_m70_i1_p120 = true := rfl
private def c_m70_i1 : List (List CertTree) := [c_m70_i1_p84,c_m70_i1_p87,c_m70_i1_p96,c_m70_i1_p99,c_m70_i1_p102,c_m70_i1_p105,c_m70_i1_p117,c_m70_i1_p120]
private theorem th_m70_i1 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 81 [84,87,96,99,102,105,117,120] c_m70_i1 = true := by
  unfold c_m70_i1
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p87 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p96 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p102 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p105 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p117 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i1_p120 ?_
  rfl

private def c_m70_i2_p87 : List CertTree := []
private theorem th_m70_i2_p87 : checkPairCert (-70) 0x9000000000000000000000 84 87 hUAList c_m70_i2_p87 = true := rfl
private def c_m70_i2_p96 : List CertTree := [B [0x73808f026d44aa883500028004] 87 (L [0x2cae4f5c002000432a80004002246042ae000800210541dae00080020003,0x527e99051a0a03f3d8200200031dd700020010cf023d4000400107b02857,0xb70561fa9c1]) (L [0x1]),L [0x2595c000800439c065800010004],L [0x2675c0008004]]
private theorem th_m70_i2_p96 : checkPairCert (-70) 0x1009000000000000000000000 84 96 hUAList c_m70_i2_p96 = true := rfl
private def c_m70_i2_p99 : List CertTree := [B [0x26d448a883500018004] 87 (L [0x2415c0008004]) (L [0x1]),B [0x735000080042cc683500010004] 87 (L [0x1]) (B [0x65500008004] 96 (L [0x8001d0aa000100085f80000800436a80004002256047c600080020003,0x477e0004023ab41537ea104001803b56828efc0010036508288fc0010033]) (L [0x1])),L [0x26550000800433c673500010004]]
private theorem th_m70_i2_p99 : checkPairCert (-70) 0x9009000000000000000000000 84 99 hUAList c_m70_i2_p99 = true := rfl
private def c_m70_i2_p102 : List CertTree := [B [0x35980008004] 87 (L [0x8002]) (L [0x15fc62b800010004]),B [0x95500008004] 96 (L [0x4f8292fd0df9bc2000800194330f6656c06d80002000457c000040020003,0x0]) (L [0x1]),B [] 87 (B [0x3] 96 (L [0x467e88fd0609f413884002c003000323c00004002286350ae00080020003,0x15a0aac1507e9b0529f23c1]) (L [0x1])) (L [0x156c000040020003]),B [] 87 (L [0x147ae00040020003]) (B [0x5f980008004] 99 (B [0x1071a45442a8000c00219632cc600080020003] 96 (L [0x417e00080198006000e778c000800447cc675000100044dc04f800010004,0x537e9b04001803b5682a0fd360a3bf000800e5420a6bf447e000c01b26c1,0x88fc000804a477e0004023ab41]) (L [0x6c0010003a3d433a800080021de300020010e6a0001000895980008004,0x88fc000804a5682a6fd42080030076ad0511f80020072a10505f8002])) (B [0x36cc00040020003] 96 (L [0x5382a4fd35fa643477e8d0c004000639a8000400226e047cc00080020003,0x537e9b04001803b59828efc00100394d8282fc00100330008001d61e2ac1,0x477e0004023acc1]) (L [0x1]))),B [] 87 (B [] 99 (B [0x3] 96 (L [0x4f7e9904001000642ae00040020003]) (L [0x1])) (L [0x86d98b30000200089180eeb80020008739800080042cae00040020003,0x527e9efd320a4c10008001906a0001])) (B [0x36cc00040020003] 96 (L [0x161fa93f4c828d08002000642cc00040020003]) (L [0x1])),B [] 87 (B [0x6675c0008004] 96 (L [0x5582a70400100063bae00040020003]) (L [0x1])) (B [0x3] 96 (L [0x5582a70400100063bcc00040020003]) (L [0x1]))]
private theorem th_m70_i2_p102 : checkPairCert (-70) 0x49009000000000000000000000 84 102 hUAList c_m70_i2_p102 = true := rfl
private def c_m70_i2_p105 : List CertTree := [B [0x4dd23da47748ae911d217a5baa35d45ca89550005800402c605800010004,0x32a8000400221693bd267a55aa28d447a800180022fe9] 87 (L [0x800202ae00040020002]) (L [0x1]),B [0x67a4b34a6d447a87350caa0006000841800008004] 99 (L [0x2fa800080021b6948c6838c00180043bc600040022be351d200080020003,0xa6fd49fa6c144827b04002800627c600040022854]) (L [0x1]),B [0x59a40008004] 87 (B [0x3] 99 (L [0x567ea70529fa3c1447e001400328604aae00080020003]) (B [0x3] 96 (L [0x4f829b0531fa53e47828cfcfa1000a000c6798000800447ae00040020003,0xa7054a0a83f]) (L [0x1]))) (B [0x65a40008004] 102 (L [0x2001137493e0000400111f49de948a8855000200042fcc00040020003,0x1cd4]) (B [0x3bd267a4001000427c0000400223e939a800080020003] 99 (L [0x41c60004002215436a8000800228634ad200080020003]) (L [0x1]))),B [0x67a40008004] 87 (B [] 102 (B [0x3] 99 (L [0x6c0010003a8414d7e000800320d400020011230216642ae000c0020003,0x201094e0a9414d7e8cfc002004152828cfc001003b5382a50519f8003,0x263f]) (L [0x1])) (L [0x32a800040020003])) (L [0xa4632fc000080020003]),L [0x139a800040021b6000020010ef480010008838c0008004]]
private theorem th_m70_i2_p105 : checkPairCert (-70) 0x249009000000000000000000000 84 105 hUAList c_m70_i2_p105 = true := rfl
private def c_m70_i2_p117 : List CertTree := [B [0xad500008004] 96 (L [0xafe0000200100018002]) (B [0x47a800040020003] 99 (L [0x1]) (B [] 102 (P [0x51cc000c002000323eac1995f325661acc001400237665fea00080020003,0x287533cc000800220f542cc00080021b5400020010cba9675] [(39,1),(57,1),(59,1),(72,1),(77,1),(92,1)] [L [0x0],L [0x9aa104bdf8002006c650481f8002004e0010003aac2467e88fc0018006,0x5efc000805f508282fcca08003],L [0x9aa104bdf8002006c650481f8002004e0010003aabe467e88fc0018006,0x5efc000805f508282fcca08003],L [0x9aa104bdf8002006c650481f8002004e0010003aabe468688fc0018006,0x5efc000805f508282fcca08003],L [0x0],L [0x9aa104bdf8002006c650481f8002004e0010003aac2467e890c0018006,0x5efc000805f508282fcca08003]]) (L [0x1]))),L [0x2355c0008004],B [0x8f500008004] 99 (L [0x2478c0008004]) (L [0x2c1980008004]),B [] 96 (B [] 105 (B [] 99 (B [] 102 (L [0x1]) (L [0x200115f4a3e941c6598c00200040006658c000800427c600040020003,0x5682a705420a6c1468288f905e9f3e32880024003256942a800080021b60,0x0])) (B [] 102 (L [0x3278002c003166957cc0008002197551cc00080022e664dd200080020003,0x159fa9bf507e9afd31fa3c1467e89090619f42]) (L [0x1]))) (B [0x8915000080042ceaaf81430000300088fd4000800427c000040020003,0x65d54700002] 99 (B [] 102 (L [0x3e8264fc00100330010001d61f2641468482f8ca10005000c8f980008004,0x4682000c01da83f44828304fa0993d000a00e535fa0c13e8264f80020036,0x9aa0fd0609f41327c0010025293f477e000802423bf0002011d49fa3bf,0x4d7e7d04c9f8003]) (L [0x400cc00300074dc073810aa00030008838c00080045cc64f8c0010004,0x401211df8001008ea4fd1dfa341000600ed060993f000400d8fa0993f,0x223f0002012949fa3bf])) (B [] 102 (L [0xea0fd35f20c23e8464f8002800641ea859800100043bcc4f980010004,0x2011d49fa3bf4682000c01da241327e000801c9f41327e00080198006,0x417e0004026a93f477e000802423bf]) (L [0x3e8264fc00100330008001d0b020e04da8000c0021cf54ac06d800018004,0x527e8efc0010048477e0004023a93f477e8d04001803b])))) (B [0x11ea00010008b9a40008004] 99 (B [] 102 (L [0x1]) (L [0x2001122a00010008000d2ba9ce332c6598c002000427c600040020003,0x768304c9f8002006c0010003a6e300020010cfaa86342a8000c00220e3,0x88fc000804a557e88fc0010048557e8d0511f8003])) (B [] 102 (L [0x20010e6a0001000865d4b3aabe651cc959800280045ccc00040020003,0x400e4002000736cc0004002287533cc000800220f542cc00080021df5,0x417e0004026aac1467e8904c9f80040090ab05120993f000600ed120993f]) (L [0x1]))),B [0x8f500008004] 96 (B [0x3] 99 (B [] 102 (L [0x1]) (L [0x32c6000400200032cc600040020003])) (B [] 102 (L [0x51cc0004002000357cc00040020003]) (L [0x1]))) (B [0x3] 99 (L [0x2598c0008004]) (L [0x2af980008004])),B [] 96 (B [0x3] 99 (L [0x2658c0008004]) (L [0x2a3980008004])) (B [0x3] 99 (L [0x2658c0008004]) (L [0x2a3980008004])),B [0x8f500008004] 87 (L [0x10ab8001000883d4000800433ae00040020003]) (B [] 96 (B [0x3] 99 (B [] 102 (L [0x1]) (L [0x838c000800442a800040020003])) (B [] 102 (L [0x8598000800441ea00040020003]) (L [0x1]))) (B [0x3] 99 (B [] 102 (L [0x1]) (L [0x20e300020010001a15433c600080020003])) (B [] 102 (L [0x216600020010001a86641ea00080020003]) (L [0x1])))),B [0x8f500008004] 87 (L [0x6d5c000800441ea77d52aba45742ae00140020003]) (B [] 96 (B [] 105 (L [0x1]) (L [0x4d7e98fd0608003000c77d523000020008000d0b3215436c0000c0020003,0x0])) (B [] 105 (L [0x4c82000800300033bd2000400220e300020010001a6e941ea00080020003,0x26c1]) (L [0x1]))),B [] 96 (B [0x3] 99 (L [0x2738c0008004]) (L [0x295980008004])) (B [0x3] 99 (L [0x2738c0008004]) (L [0x295980008004]))]
private theorem th_m70_i2_p117 : checkPairCert (-70) 0x200249009000000000000000000000 84 117 hUAList c_m70_i2_p117 = true := rfl
private def c_m70_i2_p120 : List CertTree := [B [0xad5000080041ef0b9500010004] 96 (B [0x42a80008002167848c06d808302554000a001000108e0000200100018002,0x2854] 102 (L [0xb2fd35fa4be47828304f609dc137846304bdf15bf257e33040068006]) (L [0x40010efc13e057a8000c00228f847f09b80e7017e041a847500038004,0x7b04c6092bf000600197ea19d4])) (B [0x217833f08f500018004] 99 (B [0xb3c20e3000400100018002] 105 (L [0x8002]) (L [0x28f800020010833105411c6000c0020003])) (L [0xa45423a8000800228f83bf059e182a255441a800180020003])),B [0x8001173c28f842f077e0cfc167823f0ad511ea00090008d3800008004,0x4af0c15106a1054] 87 (L [0x97f5000200100018002]) (B [0x48a800040020003] 102 (L [0x1]) (L [0x1])),B [0x167856a8a3500018004] 87 (B [0x8000c9f00001000895e107c23f548a800100021df8000200100018002,0x10aa0001] 99 (B [] 105 (B [] 102 (L [0x1]) (L [0x1])) (L [0x50c600040021b5727c600080020003])) (B [] 105 (L [0x36d200040022fe950ea00080020003]) (B [] 102 (L [0x1]) (L [0x1])))) (B [0x8fe00008004] 117 (B [0x4af091510aa0003000883e0efc2bd4000600100018002] 96 (B [0x9be17f49ce00006001143c00010008675000080045fc04f800010004] 102 (L [0x223f32825f040018006]) (L [0xb88304f9f9dc100060141060993f000400d8ee097bf000400cc0020007,0xc9f8001])) (L [0x20010cfc000100089bd4000800439a84f8c00100045cf0b9a40010004,0x2b3f448200080032863])) (B [0x12bc21783bf0000c002000327c000040020003] 99 (B [0x1071800100084f8c0008004] 102 (L [0x1]) (L [0x1])) (B [0x915106a00020008bfa40008004] 102 (L [0x1]) (L [0x1])))),B [0x42f08f50001000400065f800008004] 99 (L [0x141c600040020003]) (L [0x2835000080040006afa40008004]),B [0xa180000800442a80004002257841f0915000180043bf08f500010004] 87 (L [0x26d5c0008004]) (L [0x2a1d40008004]),L [0x295e10bc20f848a88f500028004]]
private theorem th_m70_i2_p120 : checkPairCert (-70) 0x1200249009000000000000000000000 84 120 hUAList c_m70_i2_p120 = true := rfl
private def c_m70_i2 : List (List CertTree) := [c_m70_i2_p87,c_m70_i2_p96,c_m70_i2_p99,c_m70_i2_p102,c_m70_i2_p105,c_m70_i2_p117,c_m70_i2_p120]
private theorem th_m70_i2 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 84 [87,96,99,102,105,117,120] c_m70_i2 = true := by
  unfold c_m70_i2
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i2_p87 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i2_p96 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i2_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i2_p102 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i2_p105 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i2_p117 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m70_i2_p120 ?_
  rfl

private def c_m70_i3 : List (List CertTree) := [[L [0x2b98c831a85747ae355c0028004],L [0x29b800008004]],[B [0x42ae000400219662ccc955d1eb80040008a1800008004] 99 (L [0x48ae000800217e30002001107300010008675c000800450c600040020003,0x601054e0a23f000400d9360a0bf000400cc002000739ae00040021de6,0x111f8001009aa70541fa6c1]) (L [0x1]),L [0x291800008004]],[L [0xdb497e920d22ba5aebafd756aea15d36b96571dae1d5c0060004],L [0xb98c0008004],L [0x918c0008004],B [0x77a40008004] 99 (B [0x41d200040020003] 96 (L [0x5882a1040010006]) (L [0x5882a1040010006])) (L [0x0])],[L [0xa0f532eaad5d46ba55748ae8f5d0ab9dd733ae595c0058004],B [0x33ae000400223f541ea77d546ba55748ae855c0038004] 99 (B [0x3] 102 (L [0x1]) (L [0x1])) (B [0x3] 102 (L [0x1]) (L [0x0])),L [0x2855c0008004],L [0x273800008004]],[B [0x77e182bafd74dae595c8eb80060008e98c0008004] 96 (B [0xa35c000800433f05fe083c34e056c000140020003] 102 (L [0x600190732460000400112b3000100086da5733000200083d980008004,0x6b0499f8ec1]) (L [0xdab80010008b9e0000800415d22b800010004])) (L [0x1]),B [0xefc30575fae9b5cb2b80050008d78c0008004] 96 (L [0x1af4ae785cccb95c00200041ec000040020003]) (L [0x2b9e12bc1b7851ae00100020003]),L [0x2418c0008004],B [] 102 (L [0x267980008004]) (L [0x2ada40008004]),B [0x955c0008004] 117 (L [0x41ea0004002245742ae000800228634df000080020003]) (B [0x50c600040020003] 96 (L [0x600190732460000400110b3000100088f80000800442ae00040020003,0x9efd29fa0c1]) (B [] 102 (L [0x273980008004]) (L [0x2a1a40008004])))]]
private theorem th_m70_i3 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 87 [96,99,102,105,117,120] c_m70_i3 = true := rfl

private def c_m70_i4 : List (List CertTree) := [[],[L [0x5a732b6623cc3d99bb028601dc01d800040004],B [] 99 (L [0x1]) (L [0x1]),B [0x41cc858000100043bcc91800010004] 99 (L [0x1]) (L [0x1]),B [0x83990b00002000877980008004] 99 (L [0x1]) (L [0x1])],[L [0x90601dc023800018004],B [0x20c03b800010004] 99 (L [0x1]) (L [0xdd980008004]),B [] 99 (B [] 102 (L [0x1]) (L [0x2fc000040020003])) (L [0x1]),B [] 99 (B [] 102 (L [0x1]) (L [0x4a820018003216000020010db0000100088fa4ef4a46341c600100020003,0x2cbe5682a705420a6be])) (B [] 102 (L [0xc8fa50b000020008839923000020008779800080044dd200040020003,0xb30959fa9bf507e9b092a10006]) (L [0x0])),B [] 99 (B [] 102 (L [0x1]) (L [0x507e000c003216000020010db1800100088fa4ef4a46341c600100020003,0x15a0a9c1])) (B [] 102 (L [0xc8fa50b000020008839923000020008779800080044dcc00040020003,0x2b3f537ea1053610004]) (L [0x0])),B [] 99 (L [0x1]) (L [0x95980008004])],[B [0x107a9df557c0a38143000050008b9a40008004] 99 (B [0x2b6342c600080020003] 102 (L [0x3e7e000801b0006000e918c00080044dea738000100045ccc67980010004,0x3e7e00140242abf5282a0fd360a0c13e7e0018023a2413e7e000801ca0c1,0x26bf0002013541fa6c141827cfc002004a557ea0fd360a0c1]) (L [0x6c0010003a6e039c000080022463000200111fa800100086d800008004,0xa0fc000804a557ea0fc0010048557ea50541f8003008e8304f9f8002])) (B [0x4ac000040020003] 102 (L [0x400e4002000739c0000400226f556cc8598001800433cc00040020003,0x135f8001009ab0fd35f80020090b0fd4a0a6bf0006011d1209f3f]) (L [0x0])),L [0x95d40008004],L [0x10b3000100089ba40008004]],[L [0x4773000100089be0bfc376069c0ad80b30000600083ba40008004],L [0x23da40008004],B [] 99 (B [0xad8c0008004] 117 (B [] 102 (B [0x3] 105 (P [0x14df28424f7e9afd2a08005000c000d7348001000867a40008004] [(59,1),(65,1),(66,1),(72,1),(80,1),(87,1)] [L [0x801210609dbf000400e40020007527ea0fd2a0a4c1437c83040030006,0x4a7e00040282b3f418276fc001804a567ea10529f9dbf],L [0x801210609dbf000400e40020007527ea0fd2a0a4bd438483040030006,0x4a7e00040282b3f418276fc001804a567ea10529f9dbf],L [0x801210609dbf000400e400200075286a10d29ea4c1437c82f40030006,0x4a7e00040282b3f418276fc001804a567ea10529f9dbf],L [0x15a0a941417e77040020006],L [0x0],L [0x801210609dbf000400e40020007527ea0fd2a0a4c1438483040030006,0x4a7e00040282b3f418276fc001804a567ea10529f9dbf]]) (L [0x16e0aac1527e9f05360a63e498286f80040006000673d40008004])) (L [0x1])) (L [0x5cc6858ce70000300088fe107c1df857c6a38c00280045fd200040020003,0x5fcc6d800010004])) (B [0x9be00008004] 117 (L [0x1b7533cc00080022e785cd200080020003]) (L [0x4cf300010008bfa40008004])),B [0xb9a40008004] 99 (B [0xad8c0008004] 117 (L [0x1]) (L [0x107180010008738000080045ccc00040020003])) (L [0x1]),B [] 99 (B [0x47c600040020003] 102 (L [0x885e0000800441c0000400220f551cc959800180043bcc00040020003,0x527e0004024293f507e95040018042498286fc00100410008001d3748001,0x527ea0fc0010050]) (L [0x1])) (L [0xabe93bcc00080020003]),B [] 99 (B [0x347c600040020003] 105 (L [0xa4fd41fa4c100060018001a56041d200080020003]) (L [0x1])) (B [0x347c000040020003] 105 (L [0x246900020010001a56041d200080020003]) (L [0x1])),B [0x10b3000100088fe00008004] 99 (L [0x1]) (L [0x29be00008004])]]
private theorem th_m70_i4 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 96 [99,102,105,117,120] c_m70_i4 = true := rfl

private def c_m70_i5 : List (List CertTree) := [[],[L [0x573499e92cd2ad8c0020004],B [0x67a40008004] 102 (L [0x1]) (L [0x1]),B [0x4ad28fa50b18003000883a52318002000877a40008004] 102 (L [0x1]) (L [0x1]),L [0xa56947d2858c001800441d2918c0010004]],[B [0x23f500020010cf480010008ad8c0008004] 102 (L [0x51cc000400220f5000200110b300010008a1d4000800433cc00040020003]) (L [0x1]),B [0x8fd55b180020008b9a40008004] 102 (L [0x48cc000400220f53beaaf994730004000895d4000800439c600040020003,0x567ea70541fa0bf00080121120a0bf000400e4002000750ea85980010004,0x507e0004026ab3f448282fc001804a]) (L [0x1]),B [0x4dc68f8c0010004] 105 (L [0x2c41528298fc00180063bd200040020003]) (L [0x1]),L [0x283a40008004],B [] 105 (L [0x2abf537e9b04001800642d200040020003]) (L [0x1])],[B [0x35f842f077e15b180040008efa40008004] 102 (L [0x8002]) (L [0x2efd40008004]),L [0x16bf095e10bc1df833f0c18d5b180070008dda40008004],B [0xa18c00080044af085e0efc19f860c6ad8c0030004] 102 (B [] 117 (L [0x8002]) (L [0x41c600040022bf851cc000800217e32ccc00080020003])) (L [0x1]),B [0x12bc23f851c6000c00220f857c6000800221783bf0ad8c0018004] 102 (B [] 117 (L [0x1]) (L [0x173300010008738c00080045fd200040020003])) (B [0xdb480010008a1e00008004] 117 (L [0x39ea00040022ff55cf000080020003]) (L [0x1]))]]
private theorem th_m70_i5 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 99 [102,105,117,120] c_m70_i5 = true := rfl

private def c_m70_i6 : List (List CertTree) := [[],[L [0x9b69000200111faa17541eaaf995b328e64acc77980040004]],[L [0xae784df095980018004],L [0x14df095980010004],L [0x29be00008004]]]
private theorem th_m70_i6 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 102 [105,117,120] c_m70_i6 = true := rfl

private def c_m70_i7 : List (List CertTree) := [[]]
private theorem th_m70_i7 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 105 [117,120] c_m70_i7 = true := rfl

private def c_m70_i8 : List (List CertTree) := [[]]
private theorem th_m70_i8 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 117 [120] c_m70_i8 = true := rfl

private def c_m70_i9 : List (List CertTree) := []
private theorem th_m70_i9 : checkHp0Cert (-70) 0x1200249009201000000000000000000 hUAList 120 [] c_m70_i9 = true := rfl

theorem verify_hs_m70 : ∃ c, checkForSCert (-70) c = true := by
  refine ⟨[c_m70_i0,c_m70_i1,c_m70_i2,c_m70_i3,c_m70_i4,c_m70_i5,c_m70_i6,c_m70_i7,c_m70_i8,c_m70_i9], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-70))) = 0x1200249009201000000000000000000 := rfl
  have hA : (Nat.land 0x1200249009201000000000000000000 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x1200249009201000000000000000000 = [72,81,84,87,96,99,102,105,117,120] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m70_i0 ?_
  refine checkForSCertLoop_cons th_m70_i1 ?_
  refine checkForSCertLoop_cons th_m70_i2 ?_
  refine checkForSCertLoop_cons th_m70_i3 ?_
  refine checkForSCertLoop_cons th_m70_i4 ?_
  refine checkForSCertLoop_cons th_m70_i5 ?_
  refine checkForSCertLoop_cons th_m70_i6 ?_
  refine checkForSCertLoop_cons th_m70_i7 ?_
  refine checkForSCertLoop_cons th_m70_i8 ?_
  refine checkForSCertLoop_cons th_m70_i9 ?_
  rfl

private def c_m97_i0 : List (List CertTree) := [[]]
private theorem th_m97_i0 : checkHp0Cert (-97) 0x48000000000000000000000000 hUAList 99 [102] c_m97_i0 = true := rfl

private def c_m97_i1 : List (List CertTree) := []
private theorem th_m97_i1 : checkHp0Cert (-97) 0x48000000000000000000000000 hUAList 102 [] c_m97_i1 = true := rfl

theorem verify_hs_m97 : ∃ c, checkForSCert (-97) c = true := by
  refine ⟨[c_m97_i0,c_m97_i1], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-97))) = 0x48000000000000000000000000 := rfl
  have hA : (Nat.land 0x48000000000000000000000000 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x48000000000000000000000000 = [99,102] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m97_i0 ?_
  refine checkForSCertLoop_cons th_m97_i1 ?_
  rfl

end Gk05
