import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

namespace Gk05
open CertTree

private def c_p30_i8_p42 : List CertTree := [L [0x20a8c0008004],B [] 35 (L [0x888304fc00100320002001cbd51b233346000c0020003]) (L [0x1])]
private theorem th_p30_i8_p42 : checkPairCert (30) 0x40820000000 29 42 hUAList c_p30_i8_p42 = true := rfl
private def c_p30_i8_p44 : List CertTree := [L [0x168c0008004],L [0x348c0008004]]
private theorem th_p30_i8_p44 : checkPairCert (30) 0x140820000000 29 44 hUAList c_p30_i8_p44 = true := rfl
private def c_p30_i8_p47 : List CertTree := [L [0xb54168c0010004],L [0x5c54b88c0010004],L [0x241d423a8274e4e9b1d333a4e740038004],L [0x8ea80008004]]
private theorem th_p30_i8_p47 : checkPairCert (30) 0x940820000000 29 47 hUAList c_p30_i8_p47 = true := rfl
private def c_p30_i8_p50 : List CertTree := [L [0x2faa000200110991b321a64a27520e999d273a2a740040004],L [0x22a80008004],L [0x40a80008004],L [0x4a5e94a80010004],B [0x6c740008004] 42 (L [0x209f8001007200040038003]) (L [0x0])]
private theorem th_p30_i8_p50 : checkPairCert (30) 0x4940820000000 29 50 hUAList c_p30_i8_p50 = true := rfl
private def c_p30_i8_p51 : List CertTree := [L [0x69540ab00010004],L [0x8000d7d997b31a662acc459ab1d483a647400400046058c08c0010004,0x18150001],L [0xa0a80008004],B [0x6cccbd98002000858bc0008004] 50 (B [0x1623000200100018002] 42 (L [0xf4fc0008041827e000401c8002000e58a80008004]) (L [0x0])) (B [0x3] 35 (B [0x3] 42 (L [0x827e000401cbfc1797e00080190002000e58a80008004]) (L [0x0])) (B [0x3] 42 (L [0x209f8001007200040038003]) (L [0x0])))]
private theorem th_p30_i8_p51 : checkPairCert (30) 0xc940820000000 29 51 hUAList c_p30_i8_p51 = true := rfl
private def c_p30_i8_p57 : List CertTree := [B [0x1b1d00020010bdc9039603a94740020004695e16c80010004] 35 (L [0x15c66a08d1d18d230008001000180020b4600040020002]) (B [0x477200040020003] 42 (L [0x8002]) (L [0x0])),B [0x6c7400080042f72947400100041e643cbc0010004] 35 (L [0x8002]) (B [0x8ee40008004] 51 (L [0x2839000200100018002]) (L [0x1])),L [0x15164a2bc0010004],B [0x1b1d00020010bdc800100084ec80008004] 35 (L [0x8002]) (L [0x29acc0008004])]
private theorem th_p30_i8_p57 : checkPairCert (30) 0x20c940820000000 29 57 hUAList c_p30_i8_p57 = true := rfl
private def c_p30_i8_p65 : List CertTree := [L [0xeecc0008004],L [0xdccc0008004],L [0x116622a80010004],L [0x907508e9c9d363a66740028004],B [0x36828e740010004] 57 (L [0x1217962a000400100018002]) (B [0x3] 42 (B [0x1355252a32545ea80020004395e00040020003] 51 (L [0x797e00040213c416b7e000801c8002000e58cc0008004]) (L [0x3c416b7e000801c8001000e84740008004])) (L [0x0])),L [0x2539326664a80018004]]
private theorem th_p30_i8_p65 : checkPairCert (30) 0x2020c940820000000 29 65 hUAList c_p30_i8_p65 = true := rfl
private def c_p30_i8_p66 : List CertTree := [L [0x17dcafaa1e643cbc0020004],L [0x159cab2a27644ebc0020004],B [0x269d00020010be100010008a2bc0008004] 65 (B [0x4a848f08ca11b41338200140021632000200100018002] 57 (L [0x16392c5400080020002]) (B [0x90740008004] 42 (L [0x6b7e00040283bc16a7e000801c8002000e58a80008004]) (L [0x0]))) (B [0x3] 35 (B [0x947400080043346000400223c23646000800228b2000200100018002] 57 (L [0x16392c5400080020002]) (B [0x90740008004] 42 (L [0x3bc16a7e000801cb8416a7e00080190002000e58a80008004]) (L [0x0]))) (B [0x3] 57 (L [0x162a000200100018002]) (B [0x3] 42 (B [0x8f08ce1252a365400100020003] 50 (L [0x7a7e0004020bbc16a7e000801c8002000e58c80008004]) (L [0x3bc16a7e000801c8001000e82740008004])) (L [0x0])))),L [0x129ca5324a5466bc0020004]]
private theorem th_p30_i8_p66 : checkPairCert (30) 0x6020c940820000000 29 66 hUAList c_p30_i8_p66 = true := rfl
private def c_p30_i8_p77 : List CertTree := [L [0x115400040023bb2117222cc0018004],L [0x339a473580eaf9d573aa0749ce901d00140011b960d421a8234cc0020004,0x69900010008000d466a14d],B [0x254d369a67340018004] 35 (B [0x1591a81d473a000c0022e32000200100018002] 66 (B [0x19332c8400080020002] 42 (L [0xa2d9057df80020072cb057df80020064000c00396392c5400080020002,0x1a9f8001]) (L [0x0])) (B [0xa2740008004] 42 (B [0x16392c5400080020002] 51 (L [0x5f7e000802136415f7e000801cb2c15f7e00080190003000e58cc0008004,0x3ac1]) (L [0x36415f7e000801cb2c15f7e00080190002000e84740008004])) (L [0x0]))) (B [] 66 (B [0x15a123c23284000c0021633000200100018002] 65 (B [0x16412c6400080020002] 42 (L [0x20145adf800100a0d9057df80020072000c00396392c5400080020002,0x353f]) (L [0x0])) (B [0xa0740008004] 42 (B [0x16392c5400080020002] 50 (L [0x6a7e0004028ba415f7e0008020b6415f7e000801c8003000e58c80008004]) (L [0x6a7e0004028b6415f7e000801c8002000e82740008004])) (L [0x0]))) (B [0x3] 65 (B [0x19941473a00080022e32000200100018002] 42 (B [0x16392c5400080020002] 51 (L [0x6b7e00040283ac15f7e000802136415f7e000801c8003000e58cc0008004]) (L [0x6b7e000402836415f7e000801c8002000e84740008004])) (L [0x0])) (B [0x3] 42 (B [0x159523aa3254000c0021639000200100018002] 50 (B [0x58c80008004] 51 (L [0x5f7e00080213a415f7e0008020b6415f7e000801c8003000e58cc0008004,0x3ac1]) (L [0x3a415f7e0008020b6415f7e000801c8002000e84740008004])) (B [0x82740008004] 51 (L [0x3ac15f7e000802136415f7e000801c8002000e58cc0008004]) (L [0x36415f7e000801c8001000e84740008004]))) (L [0x0])))),L [0x565464cc0010004]]
private theorem th_p30_i8_p77 : checkPairCert (30) 0x2006020c940820000000 29 77 hUAList c_p30_i8_p77 = true := rfl
private def c_p30_i8_p80 : List CertTree := [L [0x207240cc0010004],B [0x1b5033a0ae7534e8004000858bc0008004] 77 (B [0x473a000400220d04a9a00080020003] 35 (B [0x159180010008b88c0008004] 42 (B [0x2f54000400216392c5400080020002] 66 (L [0xa2d30571f80020072c50571f80020064001000396422c6600080020002,0x2fbf00020171a9f8001]) (B [0xa2740008004] 51 (L [0x5c7e000802134c15c7e000801cb1415c7e00080190004000e58cc0008004,0x5f7e000402e3941]) (L [0x5f7e000402e34c15c7e000801cb1415c7e00080190003000e84740008004]))) (L [0x0])) (B [0xac74000800432a05f340010004] 42 (B [0x16392c5400080020002] 66 (L [0x20171a9f800100a2d30571f80020072000c00396422c6600080020002,0x2fbf]) (B [0xa2740008004] 51 (L [0x5f7e000402e39415c7e000802134c15c7e000801c8003000e58cc0008004]) (L [0x5f7e000402e34c15c7e000801c8002000e84740008004]))) (L [0x0]))) (B [0x563a8e740010004] 35 (B [0x5f41711a51d000600100018002] 42 (B [0x16392c5400080020002] 66 (L [0xa2d30571f80020072c50571f80020064000c00396422c6600080020002,0x1a9f8001]) (B [0xa2740008004] 51 (L [0x5c7e000802134c15c7e000801cb1415c7e00080190003000e58cc0008004,0x3941]) (L [0x34c15c7e000801cb1415c7e00080190002000e84740008004]))) (L [0x0])) (B [0x3] 42 (B [0xb8a929520aa2f5400100021639000200100018002] 66 (L [0x1a9f800100a2d30571f80020072000800396422c6600080020002]) (B [0xa2740008004] 51 (L [0x39415c7e000802134c15c7e000801c8002000e58cc0008004]) (L [0x34c15c7e000801c8001000e84740008004]))) (L [0x0]))),L [0x2f725ecc0010004],L [0x4a9a830905ca0b3415e82a80030004]]
private theorem th_p30_i8_p80 : checkPairCert (30) 0x12006020c940820000000 29 80 hUAList c_p30_i8_p80 = true := rfl
private def c_p30_i8_p86 : List CertTree := [L [0x36aca27520e939d000a00106a10d391a66000c002349d603aae740018004,0x1a5400040021cd6],L [0xdce5b9791c2236646b00028004],L [0x5f5e65080010004],L [0x284d418482e5059a0af415882a80038004]]
private theorem th_p30_i8_p86 : checkPairCert (30) 0x412006020c940820000000 29 86 hUAList c_p30_i8_p86 = true := rfl
private def c_p30_i8_p87 : List CertTree := [L [0x4d3a72740010004],L [0x4ebc0008004],L [0x1826b02f6054c08c0020004],L [0x17d7afaa33a067340020004],B [] 47 (L [0x0]) (L [0x0]),L [0x51aca341466a0af415882a80030004],L [0x8535097a12c4254848c0028004]]
private theorem th_p30_i8_p87 : checkPairCert (30) 0xc12006020c940820000000 29 87 hUAList c_p30_i8_p87 = true := rfl
def c_p30_i8 : List (List CertTree) := [c_p30_i8_p42,c_p30_i8_p44,c_p30_i8_p47,c_p30_i8_p50,c_p30_i8_p51,c_p30_i8_p57,c_p30_i8_p65,c_p30_i8_p66,c_p30_i8_p77,c_p30_i8_p80,c_p30_i8_p86,c_p30_i8_p87]
theorem th_p30_i8 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 29 [35,42,44,47,50,51,57,65,66,77,80,86,87] c_p30_i8 = true := by
  unfold c_p30_i8
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p42 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p47 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i8_p87 ?_
  rfl

private def c_p30_i9_p42 : List CertTree := []
private theorem th_p30_i9_p42 : checkPairCert (30) 0x40800000000 35 42 hUAList c_p30_i9_p42 = true := rfl
private def c_p30_i9_p44 : List CertTree := [L [0xd6a80008004],B [0x6c8c0008004] 42 (L [0x221f8001007200040038003]) (L [0x0])]
private theorem th_p30_i9_p44 : checkPairCert (30) 0x140800000000 35 44 hUAList c_p30_i9_p44 = true := rfl
private def c_p30_i9_p47 : List CertTree := [L [0xdca80008004],L [0x22a80008004],L [0xaca80008004]]
private theorem th_p30_i9_p47 : checkPairCert (30) 0x940800000000 35 47 hUAList c_p30_i9_p47 = true := rfl
private def c_p30_i9_p50 : List CertTree := [L [0x5580aa80010004],L [0x58a80008004]]
private theorem th_p30_i9_p50 : checkPairCert (30) 0x4940800000000 35 50 hUAList c_p30_i9_p50 = true := rfl
private def c_p30_i9_p51 : List CertTree := [B [0xa0cd1d990334a466c8cbd1800600083abc0008004] 50 (L [0xacccb118eaa000600100012bb2000200100018002]) (L [0x1]),B [] 42 (B [] 44 (L [0x1]) (L [0x21a0bfbf000400e400080073b5400040020003])) (L [0x0])]
private theorem th_p30_i9_p51 : checkPairCert (30) 0xc940800000000 35 51 hUAList c_p30_i9_p51 = true := rfl
private def c_p30_i9_p57 : List CertTree := [B [0x50729ae529c963915721ce50919da336465e8c9d1800e00080ab00008004,0x81180010008dce57dca8b9] 42 (L [0x16b54aca8c950eaa000800100018002]) (L [0x0]),B [0x2046000800208af000200117dca6b94a7258e50919b232f464e8c0040004,0x2b23504600080020eb9] 42 (B [0xa2c8ed5192a000600100018002] 44 (L [0x605800040020d23115800080020003]) (L [0x1])) (L [0x0]),L [0x2c0bc0008004],L [0x84e8c00080044d7258e5451a8234a466c8cbd1800700083cbc0008004,0x2b8cd7160002]]
private theorem th_p30_i9_p57 : checkPairCert (30) 0x20c940800000000 35 57 hUAList c_p30_i9_p57 = true := rfl
private def c_p30_i9_p66 : List CertTree := [B [0x10426b465e8c0018004] 42 (L [0x557872a000400100018002]) (L [0x0]),L [0x2abc0008004],L [0x4ebc0008004],L [0x575e58a80010004],B [0x11e100010008a2bc0008004] 42 (B [0x1282a4d5494a8d9519aa000a00100018002] 44 (L [0x3cc1707e000801dbbc1707e000801c8002000e64b00008004]) (L [0x3bc1707e000801c8001000e768c0008004])) (L [0x0]),L [0x66bc0008004],B [] 50 (L [0x0]) (L [0x0])]
private theorem th_p30_i9_p66 : checkPairCert (30) 0x6020c940800000000 35 66 hUAList c_p30_i9_p66 = true := rfl
private def c_p30_i9_p77 : List CertTree := [L [0x3a397466e8c80018004],L [0xdcb08211039206640a80028004],L [0x5f585f08bdc97b32f645ea80030004],B [0x4a9aa08c0010004] 42 (B [0x475400040022e39000200100018002] 44 (B [0x72b00008004] 66 (L [0xa2dd0595f80020076d90595f80020072000c0039942326600080020002,0x1c1f8001]) (B [0xa28c0008004] 51 (L [0x657e00080213741657e000801db641657e000801c8003000e64cc0008004,0x3ac1]) (L [0x3741657e000801db641657e000801c8002000e848c0008004]))) (B [0x76a80008004] 66 (L [0x1c1f800100a2d90595f8002007200080039942326600080020002]) (B [0xa28c0008004] 51 (L [0x3ac1657e00080213641657e000801c8002000e64cc0008004]) (L [0x3641657e000801c8001000e848c0008004])))) (L [0x0])]
private theorem th_p30_i9_p77 : checkPairCert (30) 0x2006020c940800000000 35 77 hUAList c_p30_i9_p77 = true := rfl
private def c_p30_i9_p80 : List CertTree := [L [0x36a059409e810501ea0d68d811a1233346002c0023bb9775e34cc0018004,0xef35dd63baa000600115e82450],L [0x3ae40008004],B [0x9a8c000800436a0ae8c0010004] 77 (B [0x254d000200100018002] 42 (B [0x569a00040022e395c5400080020002] 44 (B [0x11d60001000872b00008004] 66 (L [0xa2d70589f80020076d30589f8002007200100039942326600080020002,0x32bf00020171c1f8001]) (B [0xa28c0008004] 51 (L [0x627e000802135c1627e000801db4c1627e000801c8004000e64cc0008004,0x657e000402e3941]) (L [0x657e000402e35c1627e000801db4c1627e000801c8003000e848c0008004]))) (B [0x76a80008004] 66 (L [0x20145a60b13f000400e40018007478400040021942326600080020002,0x657e000402e383f]) (B [0x4754a28c0010004] 51 (L [0x657e000402e3941627e000802134c1627e000801c8003000e64cc0008004]) (L [0x657e000402e34c1627e000801c8002000e848c0008004])))) (L [0x0])) (B [0x5f5e00040020003] 42 (B [0x8e8c00080044a5400040022fb9000200100018002] 44 (B [0x15960001000872b00008004] 66 (L [0xa2d70589f80020076d30589f80020072000c0039942326600080020002,0x1c1f8001]) (B [0xa28c0008004] 51 (L [0x627e000802135c1627e000801db4c1627e000801c8003000e64cc0008004,0x3941]) (L [0x35c1627e000801db4c1627e000801c8002000e848c0008004]))) (B [0x15918001000876a80008004] 66 (L [0x1c1f800100a2d30589f8002007200080039942326600080020002]) (B [0xa28c0008004] 51 (L [0x3941627e000802134c1627e000801c8002000e64cc0008004]) (L [0x34c1627e000801c8001000e848c0008004])))) (L [0x0])),L [0x5684ace5599ab2c3b5e76a80030004]]
private theorem th_p30_i9_p80 : checkPairCert (30) 0x12006020c940800000000 35 80 hUAList c_p30_i9_p80 = true := rfl
private def c_p30_i9_p86 : List CertTree := [L [0x40e4819902a00060011a51b0235746a28cd918005000841080008004],L [0xd709ad9b5af2c7258a80028004],L [0x3b5e76a80010004]]
private theorem th_p30_i9_p86 : checkPairCert (30) 0x412006020c940800000000 35 86 hUAList c_p30_i9_p86 = true := rfl
private def c_p30_i9_p87 : List CertTree := [L [0x2955ceebb0235c469a8cd9180060008d335a5934ac2f845ecc0028004],L [0x13964000400225574d4600080022faf399a72b00018004],L [0x1566684c80010004],L [0x51ac000400226d74aae000800223c24758000800228cd515e8ec80018004,0x1]]
private theorem th_p30_i9_p87 : checkPairCert (30) 0xc12006020c940800000000 35 87 hUAList c_p30_i9_p87 = true := rfl
def c_p30_i9 : List (List CertTree) := [c_p30_i9_p42,c_p30_i9_p44,c_p30_i9_p47,c_p30_i9_p50,c_p30_i9_p51,c_p30_i9_p57,c_p30_i9_p66,c_p30_i9_p77,c_p30_i9_p80,c_p30_i9_p86,c_p30_i9_p87]
theorem th_p30_i9 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 35 [42,44,47,50,51,57,65,66,77,80,86,87] c_p30_i9 = true := by
  unfold c_p30_i9
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p42 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p47 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p57 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i9_p87 ?_
  rfl

private def c_p30_i10_p44 : List CertTree := []
private theorem th_p30_i10_p44 : checkPairCert (30) 0x140000000000 42 44 hUAList c_p30_i10_p44 = true := rfl
private def c_p30_i10_p47 : List CertTree := []
private theorem th_p30_i10_p47 : checkPairCert (30) 0x940000000000 42 47 hUAList c_p30_i10_p47 = true := rfl
private def c_p30_i10_p50 : List CertTree := [L [0x2acc945926b2276494a90951b2a2f5458a8815000a00083cbc0008004],B [0x72bc0008004] 44 (L [0x113061df8002007600040038003]) (L [0x1])]
private theorem th_p30_i10_p50 : checkPairCert (30) 0x4940000000000 42 50 hUAList c_p30_i10_p50 = true := rfl
private def c_p30_i10_p51 : List CertTree := [B [0x72bc0008004] 50 (B [0x3] 44 (L [0x877e0004020c441867e000801d8002000e72b00008004]) (L [0x877e00040208001000e76a80008004])) (B [0x3] 44 (L [0x1110619f8002007600040038003]) (L [0x1]))]
private theorem th_p30_i10_p51 : checkPairCert (30) 0xc940000000000 42 51 hUAList c_p30_i10_p51 = true := rfl
private def c_p30_i10_p57 : List CertTree := []
private theorem th_p30_i10_p57 : checkPairCert (30) 0x20c940000000000 42 57 hUAList c_p30_i10_p57 = true := rfl
private def c_p30_i10_p65 : List CertTree := [B [0xdca945526aa4a5476a8d9517aa2c543aa80048004] 47 (L [0x746434e46998d2a155e00140020003]) (L [0x1156600040020003]),B [0x8b90536093c12382c0a92951b2a2f5458a800480041e663cbc0010004,0x14550001] 44 (L [0x69580004002102a1e5800080020003]) (L [0x1]),L [0x264cc0008004],L [0xa6aa4a5476a80018004],B [0x9aa929500020008a0bc0008004] 44 (B [0x475800040020003] 51 (L [0x40c1787e00080213d41787e000801d8002000e72cc0008004]) (L [0x3d41787e000801d8001000e84a80008004])) (B [0x3] 51 (L [0x2060bc3f000401080008007476600040020003]) (L [0x1]))]
private theorem th_p30_i10_p65 : checkPairCert (30) 0x2020c940000000000 42 65 hUAList c_p30_i10_p65 = true := rfl
private def c_p30_i10_p66 : List CertTree := [L [0x23844109b952faa4d5494a8ed517aa2c543aa8695000d0008eab00008004,0x5654a0a90551b2a27543ca800480040006eb05d593aaf000600111e11942,0x2d6a9a552e2a],L [0x156848f09355252a3b546ca80030004575866bc0010004],B [0x4d5494a91d50003000872bc0008004] 65 (B [0x1cb2000200100018002] 44 (L [0x787e00040283cc1777e000801d8002000e72b00008004]) (L [0x787e00040280001000e76a80008004])) (B [0x3] 44 (B [0x3] 50 (L [0x3fc1777e0008020bcc1777e000801d8002000e72c80008004]) (L [0x3cc1777e000801d8001000e82a80008004])) (B [0x3] 50 (L [0xff05ddf8002008200040038003]) (L [0x1])))]
private theorem th_p30_i10_p66 : checkPairCert (30) 0x6020c940000000000 42 66 hUAList c_p30_i10_p66 = true := rfl
private def c_p30_i10_p77 : List CertTree := [B [0x339a65348e6ba2a6054a0a929523aa2f5400240023bc177643ce40018004,0x2b4d575482a80018004] 44 (L [0x796000100084108819902a000600100018002]) (B [0x76a80008004] 51 (L [0x4f089d50f33000600100018002]) (L [0x1])),L [0x1758240e40010004],B [0x4a548ea909520aa3b540024002000327640004002373327844f040018004,0x5754aca9455282a] 57 (L [0xb1c80010008000cd9513b9000400100018002]) (L [0x1]),L [0x258e40008004],B [0x2baa565494a80018004] 44 (B [0x3] 50 (B [0x475400040021cc1396400080020002] 51 (L [0x84e905b1f80020082dd05b1f80020076000c0039cc2396600080020002,0xeb05b1f8002]) (B [0x84a80008004] 66 (L [0x777e0004028ba416c7e0008020b7416c7e000801d8003000e73080008004]) (L [0x3a416c7e0008020b7416c7e000801d8002000ea2a80008004]))) (B [0x82a80008004] 51 (B [0x476600040021cc2396600080020002] 65 (L [0x787e00040283ac16c7e000802137416c7e000801d8003000e73040008004]) (L [0x3ac16c7e000802137416c7e000801d8002000ea0a80008004])) (B [0x11d50001000884b00008004] 66 (B [0x73080008004] 65 (L [0xeefc0008051787e000402837416c7e000801d8003000e73040008004]) (L [0x777e0004028b7416c7e000801d8002000ea0a80008004])) (B [0xa2a80008004] 65 (L [0x787e000402837416c7e000801d8002000e73040008004]) (L [0x37416c7e000801d8001000ea0a80008004]))))) (B [0x479a00040020003] 50 (B [0x1cc1000200100018002] 51 (L [0xeb05b1f80020084e905b1f8002008200080039cc2396600080020002]) (B [0x84a80008004] 66 (L [0x777e0004028ba416c7e00080208002000e73080008004]) (L [0x3a416c7e00080208001000ea2a80008004]))) (B [0x3] 51 (B [0x1cc2000200100018002] 65 (L [0x787e00040283ac16c7e00080210002000e73040008004]) (L [0x3ac16c7e00080210001000ea0a80008004])) (B [0x3] 66 (B [0x3] 65 (L [0xeefc0008051787e00040280002000e73040008004]) (L [0x777e00040288001000ea0a80008004])) (B [0x3] 65 (L [0x1e1f800100a000040038003]) (L [0x1])))))]
private theorem th_p30_i10_p77 : checkPairCert (30) 0x2006020c940000000000 42 77 hUAList c_p30_i10_p77 = true := rfl
private def c_p30_i10_p80 : List CertTree := [B [0xce8302a5c549aa92951daa3654001c0020003238446cc0010004] 57 (L [0x8002237200040020002]) (L [0x1]),B [0x4d5494a80010004] 44 (B [0x395e00040022b2c415400080022bac475800080020003] 77 (B [0x73340008004] 51 (L [0xb8e505a5f80020084d705a5f80020076000c0039cc2396600080020002,0x1b1f8001]) (B [0x84a80008004] 66 (L [0xd8fc000805c777e0004028b5c1697e000801d8003000e73080008004]) (L [0x6c7e000402e35c1697e000801d8002000ea2a80008004]))) (B [0xb8a80008004] 51 (L [0xe505a5f80020084d705a5f8002007600080039cc2396600080020002]) (B [0x84a80008004] 66 (L [0x777e0004028b5c1697e000801d8002000e73080008004]) (L [0x35c1697e000801d8001000ea2a80008004])))) (B [0x5f5e00040020003] 77 (B [0x2b4d479a00080022bd0419a00080020003] 51 (L [0x1b1f800100b8e505a5f8002008400080039cc2396600080020002]) (B [0x84a80008004] 66 (L [0xd8fc000805c777e00040288002000e73080008004]) (L [0x6c7e000402e0001000ea2a80008004]))) (B [0x3] 51 (L [0x697e00080210001000eaecd599a0b3475400100021cc2000200100018002,0x3941]) (B [] 66 (L [0x777e00040288001000eaf091e120c2000600100018002]) (L [0x1])))),L [0x1418482cc0010004],B [0x3566684bc0010004] 57 (L [0x284e40008004]) (L [0x2ad040008004])]
private theorem th_p30_i10_p80 : checkPairCert (30) 0x12006020c940000000000 42 80 hUAList c_p30_i10_p80 = true := rfl
private def c_p30_i10_p86 : List CertTree := [B [0x8eec8000800441acc0a92951daa32545ea8003000477824f400010004,0x36aca0a800100042772000400200032c54000400234d6000200109e10001,0xbea80008004] 51 (L [0x8002]) (L [0x2ef340008004]),L [0xb02a5f54a0a929520aa3b54001800235c2338266e40018004],L [0xae41427200080020003505494a8001000442a084bc0010004],L [0x55e823c247828ec80020004]]
private theorem th_p30_i10_p86 : checkPairCert (30) 0x412006020c940000000000 42 86 hUAList c_p30_i10_p86 = true := rfl
private def c_p30_i10_p87 : List CertTree := [L [0x4a548ea90951daa00180010da080010008d335a6134b369646d400028004,0x141aec0a97d52e2a5654a2a941526aa]]
private theorem th_p30_i10_p87 : checkPairCert (30) 0xc12006020c940000000000 42 87 hUAList c_p30_i10_p87 = true := rfl
def c_p30_i10 : List (List CertTree) := [c_p30_i10_p44,c_p30_i10_p47,c_p30_i10_p50,c_p30_i10_p51,c_p30_i10_p57,c_p30_i10_p65,c_p30_i10_p66,c_p30_i10_p77,c_p30_i10_p80,c_p30_i10_p86,c_p30_i10_p87]
theorem th_p30_i10 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 42 [44,47,50,51,57,65,66,77,80,86,87] c_p30_i10 = true := by
  unfold c_p30_i10
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p47 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p30_i10_p87 ?_
  rfl

def c_p30_i11 : List (List CertTree) := []
theorem th_p30_i11 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 44 [47,50,51,57,65,66,77,80,86,87] c_p30_i11 = true := by
  unfold c_p30_i11
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rfl

def c_p30_i12 : List (List CertTree) := []
theorem th_p30_i12 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 47 [50,51,57,65,66,77,80,86,87] c_p30_i12 = true := by
  unfold c_p30_i12
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rfl

def c_p30_i13 : List (List CertTree) := []
theorem th_p30_i13 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 50 [51,57,65,66,77,80,86,87] c_p30_i13 = true := by
  unfold c_p30_i13
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rfl

def c_p30_i14 : List (List CertTree) := []
theorem th_p30_i14 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 51 [57,65,66,77,80,86,87] c_p30_i14 = true := by
  unfold c_p30_i14
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rfl

def c_p30_i15 : List (List CertTree) := []
theorem th_p30_i15 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 57 [65,66,77,80,86,87] c_p30_i15 = true := rfl

def c_p30_i16 : List (List CertTree) := []
theorem th_p30_i16 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 65 [66,77,80,86,87] c_p30_i16 = true := rfl

def c_p30_i17 : List (List CertTree) := []
theorem th_p30_i17 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 66 [77,80,86,87] c_p30_i17 = true := rfl

def c_p30_i18 : List (List CertTree) := []
theorem th_p30_i18 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 77 [80,86,87] c_p30_i18 = true := rfl

def c_p30_i19 : List (List CertTree) := []
theorem th_p30_i19 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 80 [86,87] c_p30_i19 = true := rfl

def c_p30_i20 : List (List CertTree) := []
theorem th_p30_i20 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 86 [87] c_p30_i20 = true := rfl

def c_p30_i21 : List (List CertTree) := []
theorem th_p30_i21 : checkHp0Cert (30) 0xc12006020c940821224225 hUAList 87 [] c_p30_i21 = true := rfl

end Gk05
