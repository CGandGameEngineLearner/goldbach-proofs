import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

namespace Gk05
open CertTree

private def c_m10_i5_p60 : List CertTree := [B [0x8db0001000884f00008004] 57 (L [0x8002]) (L [0x1]),L [0x48db0001000884f00008004]]
private theorem th_m10_i5_p60 : checkPairCert (-10) 0x1240000000000000 54 60 hUAList c_m10_i5_p60 = true := rfl
private def c_m10_i5_p81 : List CertTree := [L [0x3af00008004],L [0x1416c72d80010004]]
private theorem th_m10_i5_p81 : checkPairCert (-10) 0x200001240000000000000 54 81 hUAList c_m10_i5_p81 = true := rfl
private def c_m10_i5_p84 : List CertTree := [B [0x566c82d8001800427a8bed800100041ea83b506aa3736696cb8d80030004,0x122a1db6236c000c0022154] 57 (L [0x20009d5c88b90e6c000c0022bd4476c00080020002]) (L [0x10b7800040020003]),L [0x48a876d88db00030008855159b20b6000600109ea2e36576ca0d80020004,0x1],L [0x13378000400221543ba882d80018004]]
private theorem th_m10_i5_p84 : checkPairCert (-10) 0x1200001240000000000000 54 84 hUAList c_m10_i5_p84 = true := rfl
private def c_m10_i5_p87 : List CertTree := [B [] 57 (L [0x80020e7200040020002]) (L [0x1]),B [0x5f5c0008004] 57 (L [0x8002]) (B [0x3b5c0008004] 84 (L [0x516c2af000180040004a1500008004336c00040023754000200100018002,0x32a8000400235d7]) (L [0x1])),B [0xbed800080042fae3d5c0010004] 57 (B [0x159ca539476c000c0020002] 84 (B [0x3] 60 (L [0x8d3c516c00080020002]) (L [0x1])) (L [0x516c000400200021a7200040020003])) (B [0x476c00040020003] 60 (L [0x80021a7800040020002]) (L [0x0])),B [0x5f5c0008004] 57 (L [0x2ace529ca3b6000600100018002]) (B [0x476c00040020003] 60 (L [0x8002]) (L [0x0])),B [] 57 (L [0x529ca3b6000400100018002]) (B [0x476c00040020003] 60 (B [] 81 (L [0x1]) (L [0x4a7800040021cb6337800080020003])) (L [0x0])),B [] 57 (B [0x3] 60 (L [0x276f00008004]) (L [0x291440008004])) (B [0x3] 60 (L [0x276f00008004]) (L [0x0]))]
private theorem th_m10_i5_p87 : checkPairCert (-10) 0x9200001240000000000000 54 87 hUAList c_m10_i5_p87 = true := rfl
private def c_m10_i5_p96 : List CertTree := [L [0x2fc04f817db2e36576ca0d921b20b6326c0030002000377ae2b440010004,0x2d7811f01ce0],L [0x17f019e02fc0b8d95db28364d6c90d91db20b6396c64d80060004],L [0x28d73ba876f00018004]]
private theorem th_m10_i5_p96 : checkPairCert (-10) 0x1009200001240000000000000 54 96 hUAList c_m10_i5_p96 = true := rfl
private def c_m10_i5_p102 : List CertTree := [B [] 57 (L [0x5f72aee559cb736696c00280020eb900020011d6b9060000400100018002,0x4a7282e4edc99394d6c8ed800500041da8000400219e627cc3d99d1cb5b9,0x48cc859945ca839]) (B [0x1dae00040020003] 60 (B [0x6e7800040020002] 96 (L [0x8002]) (L [0x236c00040020003])) (L [0x175a200040020003])),B [0xe5b00010008000dbb317e6696c9ad91db000500083d500008004] 60 (B [0x80018002] 81 (L [0xa6fd3609c4100060019af020e027a2000c0022fbc000200100018002]) (L [0x1])) (L [0x174a200040020003]),B [0x4d6c8ed80010004] 60 (L [0x200080018002]) (B [0x3] 81 (L [0x40010cf330515fa2654505b00050008000dae8ab66000400100018002,0x5c8282fc00100426a82b90505f800300760010003a851000200112332551,0x35415c82aafd05f800400aeacfc0008056]) (L [0x1])),L [0xb05732a865440018004],B [0x476c72d800100045fae675000100044dccacd80010004] 60 (B [0x3] 81 (L [0x1920b1415c7e000c003253c000200100018002]) (L [0x1])) (L [0x15fa200040020003]),B [0x9ad91db0002000877500008004] 60 (B [] 96 (B [] 81 (L [0x35415c82000800324604aa20008002213c000200100018002]) (L [0x1])) (L [0x20b63b7800080020003])) (B [] 96 (L [0x15f028e651a2000c0020003]) (B [] 81 (L [0x2bd1000200100018002]) (L [0x1]))),L [0x28ed8000800451ae83500010004],B [0x215742a885440018004] 60 (L [0x284f00008004]) (L [0x2a1800008004])]
private theorem th_m10_i5_p102 : checkPairCert (-10) 0x41009200001240000000000000 54 102 hUAList c_m10_i5_p102 = true := rfl
private def c_m10_i5_p105 : List CertTree := [B [0x6bd2c1a50b49de933d265a4bf4ab3600100011debbbbc1ea83d440020004,0xe9a51f4a8b600060011074abb6506c46d80020004] 57 (B [0x2e36000200100018002] 96 (L [0x27c000040023be06e7200080020003]) (L [0x1])) (L [0x4a6c00040020003]),B [0x19e932d25fa4001800420c0415c0010004] 57 (B [0x6b72a2e529cae36476c00140020002] 102 (L [0xb069506c00080022139000200115b32bb9416c000c0020003]) (L [0x1d6a3abc236c000c0020003])) (L [0x3ad420a200080020003]),B [0x576c000c00225693bd267a4cb497e9000a00109f000010008dcf00008004,0x11f4a8b600040011074b036] 57 (L [0x57332b66000400100018002]) (L [0x6ecc4f500010004])]
private theorem th_m10_i5_p105 : checkPairCert (-10) 0x241009200001240000000000000 54 105 hUAList c_m10_i5_p105 = true := rfl
private def c_m10_i5_p117 : List CertTree := [B [0x26f53beab8d959b0004000867a40008004] 60 (B [0x3] 102 (L [0x7380cde000200080008e6b9cb633a8000c00200026ecc67980010004]) (B [0x90d80008004] 96 (L [0x5faebed8e6a1cb6000800100011ce033c000080020002]) (L [0x6ea266f00010004]))) (B [0x2475476c0008002375133c000080020003] 102 (L [0x1b9fa6c13e82000c003000233a8000400200026ecc00040020003]) (B [] 84 (L [0x99d4000200100018002]) (L [0x0]))),B [0x60a200040020003566c9ad91db0003000883a40008004] 102 (L [0x6a7eb70535f2642000a001906a00010008000c001306651ea00080020003,0x35c1]) (B [] 84 (L [0xa0d4000200100018002]) (L [0x0])),B [0x85440008004566c9ad80010004] 60 (L [0x2fe65fc0915d22a2436427800180020003]) (B [0x3] 102 (L [0xb9056e08002000c85500008004000600097f3287550c0000c0020003]) (B [] 96 (L [0x4aea00040020003]) (L [0x1]))),L [0x94f000080040006afa52b325604aa294e40028004]]
private theorem th_m10_i5_p117 : checkPairCert (-10) 0x200241009200001240000000000000 54 117 hUAList c_m10_i5_p117 = true := rfl
private def c_m10_i5_p120 : List CertTree := [B [0x2fa8000400228f8566ca0d80018004] 81 (L [0xe6880010008000c00125362fa200080020003]) (L [0x1]),L [0x2d7a4e731ce039a873440028004],B [0x2fb6506c000800234d10002001147c2178566c8ed80020004] 57 (B [0x69ccd350ef000030008000d81ca5394172000c0020003] 87 (L [0x8002]) (L [0x1])) (B [0x1a731de000040010001a578606c82d800180043ba800040020003] 87 (L [0x8002]) (L [0x1])),L [0x5734a46048a891440020004],L [0x541b00010008a3e0000800457a89ba537326e04da29af00030004]]
private theorem th_m10_i5_p120 : checkPairCert (-10) 0x1200241009200001240000000000000 54 120 hUAList c_m10_i5_p120 = true := rfl
def c_m10_i5 : List (List CertTree) := [c_m10_i5_p60,c_m10_i5_p81,c_m10_i5_p84,c_m10_i5_p87,c_m10_i5_p96,c_m10_i5_p102,c_m10_i5_p105,c_m10_i5_p117,c_m10_i5_p120]
theorem th_m10_i5 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 54 [57,60,81,84,87,96,102,105,117,120] c_m10_i5 = true := by
  unfold c_m10_i5
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p87 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p96 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p102 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p105 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p117 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i5_p120 ?_
  rfl

private def c_m10_i6_p60 : List CertTree := []
private theorem th_m10_i6_p60 : checkPairCert (-10) 0x1200000000000000 57 60 hUAList c_m10_i6_p60 = true := rfl
private def c_m10_i6_p81 : List CertTree := [L [0x27a23d44468b7396972bee571ca839427276e4b1c8eb91a721ce40088004,0x2ad452289951],L [0x40f00008004],L [0x19bc0002001121ca139417276e40020004]]
private theorem th_m10_i6_p81 : checkPairCert (-10) 0x200001200000000000000 57 81 hUAList c_m10_i6_p81 = true := rfl
private def c_m10_i6_p84 : List CertTree := [B [0x41507aa2fb947723ae40028004] 60 (B [0x6b7800040020002] 81 (L [0x8002]) (L [0x5778000400208b90e7800080020003])) (L [0x1]),B [0x41507aa2fb947723ae40028004] 60 (L [0x8002]) (L [0x2dd440008004]),L [0x120a83d517dcab3947723ae40030004],B [0x8ee40008004] 60 (B [] 81 (L [0x1]) (L [0x4d7800040021b39337800080020003])) (B [] 81 (L [0x36a2000400228514da800080020003]) (L [0x1]))]
private theorem th_m10_i6_p84 : checkPairCert (-10) 0x1200001200000000000000 57 84 hUAList c_m10_i6_p84 = true := rfl
private def c_m10_i6_p87 : List CertTree := [B [0x6072a2e4001000433ae655c8ebab394a728ee4b1c800700083b440008004,0x0] 60 (L [0x23af00008004]) (L [0x1]),L [0x517290e400200043bae675ccabab394a728ee4b1c80070008bf440008004,0x572ba0d7],L [0x2955d0aba0d748728ee40028004]]
private theorem th_m10_i6_p87 : checkPairCert (-10) 0x9200001200000000000000 57 87 hUAList c_m10_i6_p87 = true := rfl
private def c_m10_i6_p96 : List CertTree := [L [0x1ec0dce5adcb4b95f72aee541c9db92c723ae4006800475a8355c0010004,0x24f808f01060],L [0x8000ccde000100088380ef02bb9517294e400280045ca2675c0010004,0x54300001]]
private theorem th_m10_i6_p96 : checkPairCert (-10) 0x1009200001200000000000000 57 96 hUAList c_m10_i6_p96 = true := rfl
private def c_m10_i6_p102 : List CertTree := [L [0x175a200040020003207800040023ad720c041500018004],B [0xa1990732bb95672a2e529ca3b9427276e4004800427a84f440010004] 87 (L [0x6e7ebefd420a0c200080019a6b96574872000c0022fe6000200100018002,0x0]) (L [0x1]),L [0xabe642cc839959ca8b9507294e51dc8008000859440008004],L [0xafd75fa8bf440018004]]
private theorem th_m10_i6_p102 : checkPairCert (-10) 0x41009200001200000000000000 57 102 hUAList c_m10_i6_p102 = true := rfl
private def c_m10_i6_p105 : List CertTree := [B [0x26e95c7294e40018004] 60 (B [0x3] 84 (B [0x41ccaf50001000447cca35000100043b7200040023ad460cc00080020003,0x56cc85500010004] 81 (L [0x3a7e00140283a4152829efce9f80040090a5053df9d3f000600ec0020007,0x9efc00080607482befd4a0a7bf]) (L [0xcf057e0a93f4f8274fc0028006])) (L [0x13b7200040020003])) (L [0x75a800040020003]),B [] 60 (B [0x3] 84 (L [0x146a00010008000c0012bd442cc00080020003]) (L [0x1])) (B [0x3] 84 (L [0x146a00010008000c0012bd442d200080020003]) (L [0x0])),L [0xa6e94a72000800228e047ae8f500018004],L [0x14dd20004002246048ae91500018004]]
private theorem th_m10_i6_p105 : checkPairCert (-10) 0x241009200001200000000000000 57 105 hUAList c_m10_i6_p105 = true := rfl
private def c_m10_i6_p117 : List CertTree := [L [0xa8b900020010001b7666ea26d800018004],L [0x57a89ba537326e04da29af00030004]]
private theorem th_m10_i6_p117 : checkPairCert (-10) 0x200241009200001200000000000000 57 117 hUAList c_m10_i6_p117 = true := rfl
private def c_m10_i6_p120 : List CertTree := [B [0xb9e129c80020008655c0008004] 81 (L [0x40011954000200100018002]) (L [0x14d7200040020003]),B [0xb9e1a5ca0b90006001137c21783bf0d6e4002000433d267980010004] 60 (B [] 117 (B [0x3] 81 (L [0x8002]) (B [0x3] 87 (L [0x5c82b2fcee08003000cc15d7eba45747ae001000219d7000200100018002,0x0]) (L [0x1]))) (L [0x6d80d9c99d733a866f0002800456f0a1e15de28bc477800140020003])) (L [0x133ae00040020003]),L [0xae784df094e4001800460d28f5c0010004],L [0x2b9e137c00020008bf5c0008004]]
private theorem th_m10_i6_p120 : checkPairCert (-10) 0x1200241009200001200000000000000 57 120 hUAList c_m10_i6_p120 = true := rfl
def c_m10_i6 : List (List CertTree) := [c_m10_i6_p60,c_m10_i6_p81,c_m10_i6_p84,c_m10_i6_p87,c_m10_i6_p96,c_m10_i6_p102,c_m10_i6_p105,c_m10_i6_p117,c_m10_i6_p120]
theorem th_m10_i6 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 57 [60,81,84,87,96,102,105,117,120] c_m10_i6 = true := by
  unfold c_m10_i6
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p87 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p96 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p102 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p105 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p117 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i6_p120 ?_
  rfl

private def c_m10_i7_p81 : List CertTree := []
private theorem th_m10_i7_p81 : checkPairCert (-10) 0x200001000000000000000 60 81 hUAList c_m10_i7_p81 = true := rfl
private def c_m10_i7_p84 : List CertTree := [L [0xae5442780008002245441a87750cea16545678a2f00038004],L [0x54288001000891510aa20d43ba88ef00028004]]
private theorem th_m10_i7_p84 : checkPairCert (-10) 0x1200001000000000000000 60 84 hUAList c_m10_i7_p84 = true := rfl
private def c_m10_i7_p87 : List CertTree := [L [0x2e9440008004],B [0x4aae775c0010004] 81 (L [0x39a200040022857000200100018002]) (L [0x1]),L [0x2955c0008004],L [0x291440008004]]
private theorem th_m10_i7_p87 : checkPairCert (-10) 0x9200001000000000000000 60 87 hUAList c_m10_i7_p87 = true := rfl
private def c_m10_i7_p96 : List CertTree := [L [0x175a83b440010004],B [0x8f80b3034bc4d785ef000280041ea83d440010004] 87 (L [0x36ae675c9eb80070008a1800008004397800040023a57000200100018002,0x84b304f9f800200720010003a8d741aeb8f0001800448c0bf5d2ab9dd7,0x8efc000806b6b82c4fd660800300a0d7051df8002]) (L [0x1]),B [0x4dc08f80e7000030008d7440008004] 84 (L [0x53828f08002000657a8a35106a1dd44878001400235d4000200100018002,0x1adfafbf]) (L [0x1]),B [0x4dc08ef00010004] 81 (L [0x760010003800350c0b9452a8a15136a200140022fd1000200100018002,0x6882b6fd4df800400aec4fc00080506882a6fc00100486a82d1054df8003,0x3541]) (L [0x1]),B [0x9af11de00020008b9440008004] 84 (L [0x7082c504001000657a8a35106a1dd4487800140022860000200100018002,0x0]) (L [0x1]),B [] 81 (L [0x10a880010008000d5e8a460000400100018002]) (L [0x1]),L [0x151ae83500010004]]
private theorem th_m10_i7_p96 : checkPairCert (-10) 0x1009200001000000000000000 60 96 hUAList c_m10_i7_p96 = true := rfl
private def c_m10_i7_p102 : List CertTree := [L [0x583325663bcc9af00020004],B [0x4dcc95980010004] 84 (L [0x41a800040022be647780008002000269a800040020003]) (L [0x1]),L [0x15fae735000100044dcc95980010004],B [0x959935e0002000883500008004] 96 (L [0x15f028e6000400100018002]) (B [] 81 (L [0x8002]) (L [0x1])),B [0x85500008004] 87 (L [0x2b5747cc00080020003]) (L [0x1])]
private theorem th_m10_i7_p102 : checkPairCert (-10) 0x41009200001000000000000000 60 102 hUAList c_m10_i7_p102 = true := rfl
private def c_m10_i7_p105 : List CertTree := [L [0x74c0000400226e947d285a50749ce936d267a559e000800084f5c0008004,0x1]]
private theorem th_m10_i7_p105 : checkPairCert (-10) 0x241009200001000000000000000 60 105 hUAList c_m10_i7_p105 = true := rfl
private def c_m10_i7_p117 : List CertTree := [B [0x4aeab8f135e00030008e9500008004] 81 (B [0x33ae00040022b75000200100018002] 96 (L [0x1]) (L [0x2bd100020010001afd150ea0008002243c33a200080020003])) (B [] 96 (L [0x738000080040006aef123000020008e9817fa99d7000600100018002]) (L [0x1])),L [0x139a8000400200036eccdd5c0010004],B [0x8f5c0008004] 102 (L [0x2b6600020010001b06651ea00080020003]) (B [] 84 (L [0x285400020010001afbc47a800080020003]) (L [0x1])),B [0xbf5c0008004] 102 (L [0x17f3287550a8000c0020003]) (L [0x1])]
private theorem th_m10_i7_p117 : checkPairCert (-10) 0x200241009200001000000000000000 60 117 hUAList c_m10_i7_p117 = true := rfl
private def c_m10_i7_p120 : List CertTree := [B [0x5778000400228784df08fe10bc1df839f0d6f0003800433d267980010004,0x0] 117 (L [0xef5c00080040004e9e12baa0f536ea00100020003]) (B [] 81 (L [0xda880010008000c00119d1000200100018002]) (L [0xaff856f000080020003])),L [0x573c28f850f0aef159e000500086d5c0008004],L [0x157f0acf00010004]]
private theorem th_m10_i7_p120 : checkPairCert (-10) 0x1200241009200001000000000000000 60 120 hUAList c_m10_i7_p120 = true := rfl
def c_m10_i7 : List (List CertTree) := [c_m10_i7_p81,c_m10_i7_p84,c_m10_i7_p87,c_m10_i7_p96,c_m10_i7_p102,c_m10_i7_p105,c_m10_i7_p117,c_m10_i7_p120]
theorem th_m10_i7 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 60 [81,84,87,96,102,105,117,120] c_m10_i7 = true := by
  unfold c_m10_i7
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p87 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p96 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p102 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p105 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p117 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i7_p120 ?_
  rfl

private def c_m10_i8_p84 : List CertTree := []
private theorem th_m10_i8_p84 : checkPairCert (-10) 0x1200000000000000000000 81 84 hUAList c_m10_i8_p84 = true := rfl
private def c_m10_i8_p87 : List CertTree := [L [0x174aec15d42b99572faedd452a8a0d136a259440050004],L [0x160aea15ceeba55141a26d440030004]]
private theorem th_m10_i8_p87 : checkPairCert (-10) 0x9200000000000000000000 81 87 hUAList c_m10_i8_p87 = true := rfl
private def c_m10_i8_p96 : List CertTree := [L [0x1af0215100040010001ae6041c0d345368a5513ba26d440038004]]
private theorem th_m10_i8_p96 : checkPairCert (-10) 0x1009200000000000000000000 81 96 hUAList c_m10_i8_p96 = true := rfl
private def c_m10_i8_p102 : List CertTree := [B [0xbf990731de669a295440028004] 84 (B [0xa15122a3051000600115b32bd44da8000c0020003] 87 (L [0x18a0ae3f5982a6f94210005000cef5c0008004]) (L [0x3be039c06d500018004])) (L [0x1]),L [0x16eccbf9943320e669a295440030004],B [0x2fe650cc95440018004] 87 (L [0x800242ae00040020002]) (L [0x1]),L [0x29b500008004]]
private theorem th_m10_i8_p102 : checkPairCert (-10) 0x41009200000000000000000000 81 102 hUAList c_m10_i8_p102 = true := rfl
private def c_m10_i8_p105 : List CertTree := [B [0xe9a55b4a6e941d2b9452a880060008ef5c0008004] 84 (L [0xbbe000020011af4a46657a8000c0020003]) (L [0x2be96ba200080020003]),L [0x13bc0775c0010004],B [0x4dd295440010004] 84 (L [0x142ae0004002000242c000040020003]) (L [0x216042ae000800200036bd2b9a40010004]),L [0x2a15c0008004]]
private theorem th_m10_i8_p105 : checkPairCert (-10) 0x241009200000000000000000000 81 105 hUAList c_m10_i8_p105 = true := rfl
private def c_m10_i8_p117 : List CertTree := [L [0x15feaaf440010004]]
private theorem th_m10_i8_p117 : checkPairCert (-10) 0x200241009200000000000000000000 81 117 hUAList c_m10_i8_p117 = true := rfl
private def c_m10_i8_p120 : List CertTree := [L [0x55e880010008e9e173c28786ba29b44002800477ccef5c0010004],B [0x2bf86ba2b9440018004] 87 (L [0x143028514aae000c0020003]) (L [0x1]),L [0x156ccad5c0010004]]
private theorem th_m10_i8_p120 : checkPairCert (-10) 0x1200241009200000000000000000000 81 120 hUAList c_m10_i8_p120 = true := rfl
def c_m10_i8 : List (List CertTree) := [c_m10_i8_p84,c_m10_i8_p87,c_m10_i8_p96,c_m10_i8_p102,c_m10_i8_p105,c_m10_i8_p117,c_m10_i8_p120]
theorem th_m10_i8 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 81 [84,87,96,102,105,117,120] c_m10_i8 = true := by
  unfold c_m10_i8
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i8_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i8_p87 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i8_p96 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i8_p102 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i8_p105 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i8_p117 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m10_i8_p120 ?_
  rfl

def c_m10_i9 : List (List CertTree) := [[],[L [0x2675c00080046ec0a1811f024543ba873500030004],L [0x150c08f81baa24543ba873500030004]],[],[],[L [0x2dd980008004]],[L [0x160a8bf500010004]]]
theorem th_m10_i9 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 84 [87,96,102,105,117,120] c_m10_i9 = true := rfl

def c_m10_i10 : List (List CertTree) := [[],[L [0x1af4ae6950ae955c0020004],L [0x35e95cd2a15c0018004],L [0xdd980008004]],[],[L [0x160aebf5c0010004],L [0x2c15c0008004]]]
theorem th_m10_i10 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 87 [96,102,105,117,120] c_m10_i10 = true := rfl

def c_m10_i11 : List (List CertTree) := [[],[L [0xef980008004],L [0xb5e95cc0af800018004]],[],[L [0x2e9e17fc35e069c0b980002800477ccafa40010004]]]
theorem th_m10_i11 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 96 [102,105,117,120] c_m10_i11 = true := rfl

def c_m10_i12 : List (List CertTree) := [[],[],[]]
theorem th_m10_i12 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 102 [105,117,120] c_m10_i12 = true := rfl

def c_m10_i13 : List (List CertTree) := [[L [0x2efd40008004]]]
theorem th_m10_i13 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 105 [117,120] c_m10_i13 = true := rfl

def c_m10_i14 : List (List CertTree) := [[]]
theorem th_m10_i14 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 117 [120] c_m10_i14 = true := rfl

def c_m10_i15 : List (List CertTree) := []
theorem th_m10_i15 : checkHp0Cert (-10) 0x1200241009200001240048001208000 hUAList 120 [] c_m10_i15 = true := rfl

end Gk05
