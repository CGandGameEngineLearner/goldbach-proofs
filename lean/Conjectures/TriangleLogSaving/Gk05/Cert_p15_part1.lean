import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

namespace Gk05
open CertTree

private def c_p15_i7_p42 : List CertTree := [L [0x47542a80001000450549aa929520aa335458a8755072a424034800050004,0x20a800008004515416800010004]]
private theorem th_p15_i7_p42 : checkPairCert (15) 0x48900000000 32 42 hUAList c_p15_i7_p42 = true := rfl
private def c_p15_i7_p44 : List CertTree := [L [0xac9c0008004],L [0x169c0008004],L [0x72b0cd6192c23588e810901b2027403c800048004],L [0x252a4a4e948c0018004],L [0x1a4e348c0010004]]
private theorem th_p15_i7_p44 : checkPairCert (15) 0x148900000000 32 44 hUAList c_p15_i7_p44 = true := rfl
private def c_p15_i7_p50 : List CertTree := [L [0xbea80008004],L [0x5c4e0aa80010004],L [0xb54169c0010004],L [0x5054229c0010004]]
private theorem th_p15_i7_p50 : checkPairCert (15) 0x4148900000000 32 50 hUAList c_p15_i7_p50 = true := rfl
private def c_p15_i7_p51 : List CertTree := [B [0x1719a533416664cc0020004] 50 (L [0x6064becd7d52fa7000800100018002]) (B [0x2b33236600080020003] 35 (B [0x1d40000800223b33946348cb100f20000a0010ed99b232746000c0020003,0x2433] 39 (L [0x1154000400228ac51460ab00018004604e0a9c0010004]) (L [0x181502a00258048c0020004])) (L [0x605400040020003])),B [0x2533416664cc0018004] 50 (L [0x2bb25758accd59385aa000a00100018002]) (B [0x236600040020003] 35 (L [0xb46000800223b33946348cb100f20000a0010ed99b232746000c0020003,0xea0000200112160001000822a8000800451400004002072a]) (L [0xb5400040020003])),B [0x4a6682ccc9980030008a28c0008004] 50 (L [0x4560001000800094562833504e000c0020003]) (L [0x515400040020003]),L [0x34a80008004],L [0x76a80008004]]
private theorem th_p15_i7_p51 : checkPairCert (15) 0xc148900000000 32 51 hUAList c_p15_i7_p51 = true := rfl
private def c_p15_i7_p57 : List CertTree := []
private theorem th_p15_i7_p57 : checkPairCert (15) 0x20c148900000000 32 57 hUAList c_p15_i7_p57 = true := rfl
private def c_p15_i7_p59 : List CertTree := [L [0x4001159d93a000040010c9da1203940668079000050008169c0008004,0x16a800080043676ae814500aa0000800117d985b2],L [0x2e335c641ca80018004],L [0x28335054349c0018004],L [0x3aa80008004]]
private theorem th_p15_i7_p59 : checkPairCert (15) 0xa0c148900000000 32 59 hUAList c_p15_i7_p59 = true := rfl
private def c_p15_i7_p65 : List CertTree := [L [0x6e54dc9c0010004],L [0xacc0008004],L [0x2fb95f66bea80018004],L [0x1599ab2a564e34ec0020004],L [0x4d769ab135526a7237246cc0030004]]
private theorem th_p15_i7_p65 : checkPairCert (15) 0x20a0c148900000000 32 65 hUAList c_p15_i7_p65 = true := rfl
private def c_p15_i7_p66 : List CertTree := [B [0x106100010008c08c0008004] 65 (L [0xc10581cafaa117600100022fa7000200100018002]) (L [0x605400040020003]),L [0x2bac1a7234a80018004],L [0x129ca52a27644eb00020004]]
private theorem th_p15_i7_p66 : checkPairCert (15) 0x60a0c148900000000 32 66 hUAList c_p15_i7_p66 = true := rfl
private def c_p15_i7_p71 : List CertTree := [L [0x3a2a744e05080018004],L [0x8a31c9e388c760408480e5019a0000e0011adcb5a70b8417040020004,0x16c82d50002],L [0x1719ae2a5c4e35040020004],L [0x94ccb1c96322c54589c0028004]]
private theorem th_p15_i7_p71 : checkPairCert (15) 0x860a0c148900000000 32 71 hUAList c_p15_i7_p71 = true := rfl
private def c_p15_i7_p72 : List CertTree := [L [0x758e04a80010004756405080010004],L [0x1a5db4b20e841ca80020004],L [0xa109419a82a27764ec80028004],L [0x418482cd0551b3b36586c8c0030004]]
private theorem th_p15_i7_p72 : checkPairCert (15) 0x1860a0c148900000000 32 72 hUAList c_p15_i7_p72 = true := rfl
private def c_p15_i7_p77 : List CertTree := [L [0x77660ae40010004],L [0x372a0e841ce40018004],L [0xd6cc0008004],L [0x20011450242047408480e501b203340001c0022fb31d843ae40018004,0xeaa],L [0x506658a8001000448408e810901ca03340001400216422c72589c0018004,0x0],L [0x94e4ca119333254649c0028004]]
private theorem th_p15_i7_p77 : checkPairCert (15) 0x21860a0c148900000000 32 77 hUAList c_p15_i7_p77 = true := rfl
private def c_p15_i7_p80 : List CertTree := [B [0x6a834a060408480e5019a0000c0011d213a39744e17200020004] 35 (B [0xd9193a35640000c0020002] 77 (L [0x6b46ae8d21196231d402a8000500040b7600040023a2c000200100018002,0x1519a95351e68f4d]) (B [0x3] 71 (L [0xb8e16ec2d985aa000a0011ae82bc7518e231ced18f231546001c0020002,0x747]) (L [0xe541c802dd80030008e8b00008004]))) (L [0x3a2c0b5400080020003]),L [0x37336e54231c0018004],L [0x2e3b237246cc0018004],L [0x135ca6ac4d546520ca399423266649c0040004]]
private theorem th_p15_i7_p80 : checkPairCert (15) 0x121860a0c148900000000 32 80 hUAList c_p15_i7_p80 = true := rfl
private def c_p15_i7_p81 : List CertTree := [B [0x1aa22345a502120000c0011d5d85b90b4e000c0023aac0b9017040018004,0x400115a8b7205f40b88141024200e40001c0023acd0002001106891d1,0x59449e88ed100060011d5185b2] 80 (L [0x19d0000200100013ad074a200080020003]) (B [0x15d000010008eacc00080041e4000040021dd1324000080020003] 42 (L [0x80020b5400040020002]) (L [0x0])),L [0x3ba26544b28aba05640a08121021204140002400235b315762ae40018004,0x22ac80008004],L [0x4d909ae535919bb3358001400220d13ba29081090000400089a9c0008004,0x2668c0008004],L [0x52a42533369a6d04d9c9b3236586c8c0040004]]
private theorem th_p15_i7_p81 : checkPairCert (15) 0x321860a0c148900000000 32 81 hUAList c_p15_i7_p81 = true := rfl
private def c_p15_i7_p92 : List CertTree := [L [0x5640a28121023a042407280cd0000a0008dccdb990ed11d903b1c0028004,0x1d843ae47550003000865718102ba0],L [0x8000cb1380010008bf1cb2100020008bee57d9afb22ca259200028004,0x151409a8121023a042407280d900007],L [0x50647744ee41db93b6676a80030004]]
private theorem th_p15_i7_p92 : checkPairCert (15) 0x100321860a0c148900000000 32 92 hUAList c_p15_i7_p92 = true := rfl
private def c_p15_i7_p95 : List CertTree := [L [0x7466e8a80010004],L [0xd6edadc91c8238e47080028004],L [0x2e395c66b8b171519513284649c0038004],L [0x9b1d359a0d14190830905da0b94154829c0048004]]
private theorem th_p15_i7_p95 : checkPairCert (15) 0x900321860a0c148900000000 32 95 hUAList c_p15_i7_p95 = true := rfl
private def c_p15_i7_p102 : List CertTree := [B [0x1433256641cc77995d02b2051408480004000477823d200010004] 39 (L [0x23d1c7a10f3b000600100018002]) (B [0x8e8000080041e8e00040020003] 42 (L [0x8002]) (B [0x3] 57 (L [0x8002]) (L [0x23cec0008004778400040020003]))),L [0x47408480cd0000b00084f049d900020008dd09b9993d127a04f1c0028004,0x150cc95990731de66040ae8159028a0],B [0x6040ae8159028a0424066800050004698ed2cda5916512ca059200030004,0x5908000800450cc95990731de6] 39 (L [0x4b2080010008000d7d3a3a7000400100018002]) (B [0xb2080010008d2ec0008004474000040020003] 42 (L [0x4001164d2c5400080020002]) (L [0x2d3700008004])),L [0x368e0014002256647cc8398ef32ba05640a28109000080008becc0008004,0x4da41b4136646c8c00200045fa2bf097ddafac]]
private theorem th_p15_i7_p102 : checkPairCert (15) 0x40900321860a0c148900000000 32 102 hUAList c_p15_i7_p102 = true := rfl
def c_p15_i7 : List (List CertTree) := [c_p15_i7_p42,c_p15_i7_p44,c_p15_i7_p50,c_p15_i7_p51,c_p15_i7_p57,c_p15_i7_p59,c_p15_i7_p65,c_p15_i7_p66,c_p15_i7_p71,c_p15_i7_p72,c_p15_i7_p77,c_p15_i7_p80,c_p15_i7_p81,c_p15_i7_p92,c_p15_i7_p95,c_p15_i7_p102]
theorem th_p15_i7 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 32 [35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] c_p15_i7 = true := by
  unfold c_p15_i7
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p42 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p72 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p92 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i7_p102 ?_
  rfl

private def c_p15_i8_p42 : List CertTree := []
private theorem th_p15_i8_p42 : checkPairCert (15) 0x48800000000 35 42 hUAList c_p15_i8_p42 = true := rfl
private def c_p15_i8_p44 : List CertTree := [L [0x242c395840b11d1a1233646668c9d18f231a462a8c0058004]]
private theorem th_p15_i8_p44 : checkPairCert (15) 0x148800000000 35 44 hUAList c_p15_i8_p44 = true := rfl
private def c_p15_i8_p51 : List CertTree := [B [0x20b33b6634cd351a5232746408c0038004] 42 (L [0x80020e5400040020002]) (L [0x0]),L [0xa0b33b464e8c0018004]]
private theorem th_p15_i8_p51 : checkPairCert (15) 0xc148800000000 35 51 hUAList c_p15_i8_p51 = true := rfl
private def c_p15_i8_p57 : List CertTree := []
private theorem th_p15_i8_p57 : checkPairCert (15) 0x20c148800000000 35 57 hUAList c_p15_i8_p57 = true := rfl
private def c_p15_i8_p59 : List CertTree := [L [0x1adcb5a7026604a80020004],L [0x1ca80008004],L [0x116622a80010004],L [0xa0cc0008004],L [0x206640a80010004],L [0x416658a80010004]]
private theorem th_p15_i8_p59 : checkPairCert (15) 0xa0c148800000000 35 59 hUAList c_p15_i8_p59 = true := rfl
private def c_p15_i8_p65 : List CertTree := [L [0xab00008004],L [0xaccc0008004],L [0x23b32c7258a80018004]]
private theorem th_p15_i8_p65 : checkPairCert (15) 0x20a0c148800000000 35 65 hUAList c_p15_i8_p65 = true := rfl
private def c_p15_i8_p66 : List CertTree := [B [0x284247845f088210d425c466c8c0038004] 42 (L [0x8002]) (L [0x0]),B [0x50848f08be110424a466c8c0030004] 42 (L [0x40010aac000200100018002]) (L [0x0]),B [0xa1091e117c22084948cd91800600083a9c0008004] 65 (L [0x5684768c75c8eaa000800100012bc1000200100018002]) (L [0x1]),B [0xbe1252347466c8c0020004] 42 (L [0x40010f2c000200100018002]) (L [0x0]),B [0x3646000400200034882589c0010004] 42 (L [0x80022c5400040020002]) (L [0x0])]
private theorem th_p15_i8_p66 : checkPairCert (15) 0x60a0c148800000000 35 66 hUAList c_p15_i8_p66 = true := rfl
private def c_p15_i8_p71 : List CertTree := [L [0x777204cc0010004],L [0x3a2a05760ae40018004],L [0x1b96372a0b8216cc0020004],L [0x1ca800080046b581ce40010004],L [0x2fbb5f72beb17d50d421a8234cc0038004],L [0xb909719ae2c5c543b040028004],L [0x58a8000800400069b0935da6b32c8258e40028004],L [0x5ea8bd38002000894cd29617c22f825ee40028004]]
private theorem th_p15_i8_p71 : checkPairCert (15) 0x860a0c148800000000 35 71 hUAList c_p15_i8_p71 = true := rfl
private def c_p15_i8_p72 : List CertTree := [B [0x8000dd241dc82c903b202e413a32046001c00202c205760a9c0018004,0x1ad1afa35646a28d2918005] 42 (L [0x200090a09b4115829aa839520a3000c00100018002]) (L [0x0]),L [0x2c9041207642fa35146a08d2919b232746002c00234bb118422cc0018004,0x1115800040022b230002001000188a7000200113641dc8],L [0x2c903b21451a82336464e8c811800b0008c0ed8160d421a66349c0028004,0x2c11c00080044d909520ee417c8],L [0x6001079d80010008000d5a41dc82f905921451a8234a46848c0040004,0x29a8cd9193a3],L [0xa3c2477666b00018004]]
private theorem th_p15_i8_p72 : checkPairCert (15) 0x1860a0c148800000000 35 72 hUAList c_p15_i8_p72 = true := rfl
private def c_p15_i8_p77 : List CertTree := [L [0x7484e8e5d163a2a0b8216cc0030004],L [0xdca846388c2117222cc0028004],L [0x2fbb5f5841088209039206640a80038004],L [0x17aa0002001141617c82f845ee40020004]]
private theorem th_p15_i8_p77 : checkPairCert (15) 0x21860a0c148800000000 35 77 hUAList c_p15_i8_p77 = true := rfl
private def c_p15_i8_p80 : List CertTree := [L [0x1dd53ba70b9016cc0020004],B [0x1da03541a51b0235146668c9d19023001400103a407420e761ce40020004,0x4a4600040021b502fa0b88d211a123000a00113681cd0] 42 (L [0x5560aa30e54000c0020003]) (L [0x0]),L [0x5684acec001000439a09a8d291a123364600140022b332c9058e40018004,0x58a80008004]]
private theorem th_p15_i8_p80 : checkPairCert (15) 0x121860a0c148800000000 35 80 hUAList c_p15_i8_p80 = true := rfl
private def c_p15_i8_p81 : List CertTree := [B [0xbe890511da223440020004] 80 (L [0x74a21d343a4072a000800100013ad0758eeaedd1cba27000a00100018002]) (B [0x47a200040020003] 39 (B [0xbe9c00080040e8e00040022e514da23d35ad3ab27000a00100018002] 42 (L [0x75582b3439d872a000800100018002]) (L [0x0])) (B [0x3] 42 (L [0x758eeaedd56072a000800100018002]) (L [0x0]))),L [0x2b1c0008004],L [0xd2a80008004],B [0x47a25f440010004] 80 (L [0x593400080040004af1d5a8ab27000600100018002]) (B [0x3] 39 (B [0x2c8e000400226a7000200100018002] 42 (L [0xaeeccd1962a000600100018002]) (L [0x0])) (B [0x3] 42 (L [0xaeeccd1962a000600100018002]) (L [0x0]))),L [0x8f440008004],L [0x48a076a80010004]]
private theorem th_p15_i8_p81 : checkPairCert (15) 0x321860a0c148800000000 35 81 hUAList c_p15_i8_p81 = true := rfl
private def c_p15_i8_p92 : List CertTree := [L [0x3a417472e8cdd163a2a1aa035080038004],L [0x3646668c9d1800e0008dcedb96105120a041208211041207240cc0048004,0x29570b2e30235746ac8d451a8234846848ced19ca3],L [0x2f5400040022fc75f66beb0be897c82f845ee40038004]]
private theorem th_p15_i8_p92 : checkPairCert (15) 0x100321860a0c148800000000 35 92 hUAList c_p15_i8_p92 = true := rfl
private def c_p15_i8_p95 : List CertTree := [B [0x20011de43bb37758000c0021b5f27be417dad18004000835080008004,0x3023] 92 (L [0x1ddcba2a000400100018002]) (L [0xeea80008004]),L [0x3a421d903ae40018004],L [0x2b5156667734ee41dc23b7276a80038004],L [0x283341a2832106120b94154829c0038004]]
private theorem th_p15_i8_p95 : checkPairCert (15) 0x900321860a0c148800000000 35 95 hUAList c_p15_i8_p95 = true := rfl
private def c_p15_i8_p102 : List CertTree := [B [0x69b8d33400100044acc7799811ae233646001400234b369585f440018004,0x9a8c0008004] 39 (L [0x2001000134c869726740cd180040008d309a5519df338e00100020003,0x19c1]) (B [0x3] 42 (B [0x18002] 59 (L [0x51768f2109d80030008000c00123a32f7600080020003]) (L [0x1])) (B [0x3] 57 (B [0x117c1000200100018002] 59 (L [0x145d80010008000c00123a32f7600080020003]) (L [0x1])) (B [0x3] 59 (L [0x8f2109d80020008000c00123a32f7600080020003]) (L [0x1])))),B [0x9a8c0008004399a00040022fb339b872ec0018004] 44 (L [0x2566000200100012fc8395800080020003]) (B [0x3] 65 (L [0x8002]) (L [0x2bf200008004])),B [0x137300010008aeec0008004] 42 (B [0x20dc419a82a8001800457a0aeb000100044a5400040020002] 51 (L [0x518ea28d068a0b3000800100018002]) (B [] 81 (L [0xaf450afa0c7000600100018002]) (L [0x1]))) (B [] 95 (L [0x4a8e948d06e20d14166001400200030004af7d426a0b9000600100018002]) (B [0x833400080040006948c0008004] 51 (L [0x11d980010008a31d451a0d1000600100018002]) (B [] 81 (L [0x56a2000400200030004af450b320c7000600100018002]) (L [0x1])))),L [0xa3b34758000800228dc519aa2ec0018004]]
private theorem th_p15_i8_p102 : checkPairCert (15) 0x40900321860a0c148800000000 35 102 hUAList c_p15_i8_p102 = true := rfl
def c_p15_i8 : List (List CertTree) := [c_p15_i8_p42,c_p15_i8_p44,c_p15_i8_p51,c_p15_i8_p57,c_p15_i8_p59,c_p15_i8_p65,c_p15_i8_p66,c_p15_i8_p71,c_p15_i8_p72,c_p15_i8_p77,c_p15_i8_p80,c_p15_i8_p81,c_p15_i8_p92,c_p15_i8_p95,c_p15_i8_p102]
theorem th_p15_i8 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 35 [39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] c_p15_i8 = true := by
  unfold c_p15_i8
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p42 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p44 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p72 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p92 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i8_p102 ?_
  rfl

private def c_p15_i9_p42 : List CertTree := []
private theorem th_p15_i9_p42 : checkPairCert (15) 0x48000000000 39 42 hUAList c_p15_i9_p42 = true := rfl
private def c_p15_i9_p44 : List CertTree := []
private theorem th_p15_i9_p44 : checkPairCert (15) 0x148000000000 39 44 hUAList c_p15_i9_p44 = true := rfl
private def c_p15_i9_p50 : List CertTree := [L [0x3cb00008004],L [0x485840a80010004]]
private theorem th_p15_i9_p50 : checkPairCert (15) 0x4148000000000 39 50 hUAList c_p15_i9_p50 = true := rfl
private def c_p15_i9_p51 : List CertTree := []
private theorem th_p15_i9_p51 : checkPairCert (15) 0xc148000000000 39 51 hUAList c_p15_i9_p51 = true := rfl
private def c_p15_i9_p57 : List CertTree := []
private theorem th_p15_i9_p57 : checkPairCert (15) 0x20c148000000000 39 57 hUAList c_p15_i9_p57 = true := rfl
private def c_p15_i9_p59 : List CertTree := [L [0xc0c80008004],L [0x34a80008004576434cc0010004],L [0x28b2206640a80018004],L [0x42645ea80010004]]
private theorem th_p15_i9_p59 : checkPairCert (15) 0xa0c148000000000 39 59 hUAList c_p15_i9_p59 = true := rfl
private def c_p15_i9_p65 : List CertTree := [L [0xeab009d8139026604a80028004],L [0x7330e54000800234ac0e761ce40018004],L [0xaeed5d61039206640a80028004],L [0x121da42c2f665ea80020004]]
private theorem th_p15_i9_p65 : checkPairCert (15) 0x20a0c148000000000 39 65 hUAList c_p15_i9_p65 = true := rfl
private def c_p15_i9_p66 : List CertTree := []
private theorem th_p15_i9_p66 : checkPairCert (15) 0x60a0c148000000000 39 66 hUAList c_p15_i9_p66 = true := rfl
private def c_p15_i9_p71 : List CertTree := [L [0x6082c0c875c8eaa000800115e3a4475c4ea09d353a0a7324e469c0040004,0x0],L [0x2fb95f643d040018004],L [0x58a800080044d4e909d0539ca7324e001400228b22c8258e40018004]]
private theorem th_p15_i9_p71 : checkPairCert (15) 0x860a0c148000000000 39 71 hUAList c_p15_i9_p71 = true := rfl
private def c_p15_i9_p72 : List CertTree := [L [0x1a5db4b315842b040020004],L [0x88520ee417c82c904121713ab27504e9a9d1d3a0a7324e469c0068004,0x608ec0ed819b03260583d047950007]]
private theorem th_p15_i9_p72 : checkPairCert (15) 0x1860a0c148000000000 39 72 hUAList c_p15_i9_p72 = true := rfl
private def c_p15_i9_p77 : List CertTree := [B [0x3d35ad3afa7564e8e9c753800600081d1c0008004] 42 (L [0x1d5608c8118422cc456072a000c00100018002]) (L [0x0]),L [0x2b1c0008004],L [0x641347a6afa7564e8e9c75380060008351c0008004],L [0x8e9c0008004],B [0x8e9c0008004] 42 (L [0x15dd97c22f765eccbd9162a000c00100018002]) (L [0x0]),L [0x8e9c0008004],B [] 71 (L [0x0]) (L [0x0])]
private theorem th_p15_i9_p77 : checkPairCert (15) 0x21860a0c148000000000 39 77 hUAList c_p15_i9_p77 = true := rfl
private def c_p15_i9_p80 : List CertTree := [L [0x5d5d88c2117222cc0020004],L [0x180011a638eb300040011a5d8ec21d72000c00234b269583b200018004,0x160a0a3412a821503ba059408e82e27564e8e9ccd39027],L [0x4aa08540ee823a7334e00180022bc75776aec95d617c22f725ecc0038004,0x5213a0a7324e000c00228d0]]
private theorem th_p15_i9_p80 : checkPairCert (15) 0x121860a0c148000000000 39 80 hUAList c_p15_i9_p80 = true := rfl
private def c_p15_i9_p81 : List CertTree := [L [0x698ed2e5a59b4b21e903d040030004]]
private theorem th_p15_i9_p81 : checkPairCert (15) 0x321860a0c148000000000 39 81 hUAList c_p15_i9_p81 = true := rfl
private def c_p15_i9_p92 : List CertTree := [B [0x17dc6e4eac9d1d391a7000a001075c80010008eab00008004] 42 (L [0x758eeb05d5dbab220a2410881d8eaa001000100018002]) (L [0x0]),L [0xe8e40008004],L [0x8e9c0008004],L [0x76e40008004],L [0x428e84e40010004]]
private theorem th_p15_i9_p92 : checkPairCert (15) 0x100321860a0c148000000000 39 92 hUAList c_p15_i9_p92 = true := rfl
private def c_p15_i9_p95 : List CertTree := [B [0x51be857dad3ab27474e00140023bc11e8e00080023bc87766eec80018004,0x414e5e9c00100041e763cb00010004] 42 (B [0x6054aea92951daa3254a09ccd3800700080009de10f4d000400100018002,0x0] 81 (L [0x2ca200040023bd1695400080020003]) (L [0x1])) (L [0x0]),L [0x2f4e00280023ac1209040cc0018004758eeaedd593aac20a241080030004,0x57bea09d0539927234e0014002305f51be957d0af9ddf33bed69d593a3a7,0x1],L [0x474e5e9c0050004698e590800100046982d2eda59b4b22ca259200030004,0xabdf504e829c001800460bea37d2afa15f3bbe677ccafab27]]
private theorem th_p15_i9_p95 : checkPairCert (15) 0x900321860a0c148000000000 39 95 hUAList c_p15_i9_p95 = true := rfl
private def c_p15_i9_p102 : List CertTree := [L [0x4d4e8e9c005000433a267040010004699ad31da6134b9696467400030004,0xb4dc6990d2ec001800450cc9599233216641ccb89d5d3ab27]]
private theorem th_p15_i9_p102 : checkPairCert (15) 0x40900321860a0c148000000000 39 102 hUAList c_p15_i9_p102 = true := rfl
def c_p15_i9 : List (List CertTree) := [c_p15_i9_p42,c_p15_i9_p44,c_p15_i9_p50,c_p15_i9_p51,c_p15_i9_p57,c_p15_i9_p59,c_p15_i9_p65,c_p15_i9_p66,c_p15_i9_p71,c_p15_i9_p72,c_p15_i9_p77,c_p15_i9_p80,c_p15_i9_p81,c_p15_i9_p92,c_p15_i9_p95,c_p15_i9_p102]
theorem th_p15_i9 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 39 [42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] c_p15_i9 = true := by
  unfold c_p15_i9
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p42 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p72 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p92 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i9_p102 ?_
  rfl

private def c_p15_i10_p44 : List CertTree := []
private theorem th_p15_i10_p44 : checkPairCert (15) 0x140000000000 42 44 hUAList c_p15_i10_p44 = true := rfl
private def c_p15_i10_p50 : List CertTree := [L [0x1476484c8d9917b24a5476a8cd5162a275440a80050004]]
private theorem th_p15_i10_p50 : checkPairCert (15) 0x4140000000000 42 50 hUAList c_p15_i10_p50 = true := rfl
private def c_p15_i10_p51 : List CertTree := [L [0x505494a91d520aa3b5464a8bd5162a275440a8755000e0008aeb00008004,0x55d9000100089acd2198d33]]
private theorem th_p15_i10_p51 : checkPairCert (15) 0xc140000000000 42 51 hUAList c_p15_i10_p51 = true := rfl
private def c_p15_i10_p59 : List CertTree := [B [0x6ced41523aa2f5440a80028004] 50 (B [0x212a335400080020002] 51 (L [0x1]) (L [0x576400040020eaa156400080020003])) (B [] 51 (L [0xeb3000200117d9abbb000400100018002]) (L [0x1])),L [0x136765ea80010004]]
private theorem th_p15_i10_p59 : checkPairCert (15) 0xa0c140000000000 42 59 hUAList c_p15_i10_p59 = true := rfl
private def c_p15_i10_p65 : List CertTree := [L [0x20acc0008004],L [0x222cc0008004],L [0x234cc0008004],L [0x3682a2a935517aa2c544ea800300040006ad050a0a52a3b5440a80028004,0x1],L [0x1577646cc0010004],L [0x1487664cc0010004]]
private theorem th_p15_i10_p65 : checkPairCert (15) 0x20a0c140000000000 42 65 hUAList c_p15_i10_p65 = true := rfl
private def c_p15_i10_p66 : List CertTree := [L [0x5220a43b336466b00020004]]
private theorem th_p15_i10_p66 : checkPairCert (15) 0x60a0c140000000000 42 66 hUAList c_p15_i10_p66 = true := rfl
private def c_p15_i10_p71 : List CertTree := [L [0x2eaec0008004],L [0x238ebea9715282a425482a8ed5192a2c544ea8755000d0008d6ec0008004,0x479500010008000d5e3a447],L [0x536126bb338266c80020004]]
private theorem th_p15_i10_p71 : checkPairCert (15) 0x860a0c140000000000 42 71 hUAList c_p15_i10_p71 = true := rfl
private def c_p15_i10_p72 : List CertTree := []
private theorem th_p15_i10_p72 : checkPairCert (15) 0x1860a0c140000000000 42 72 hUAList c_p15_i10_p72 = true := rfl
private def c_p15_i10_p77 : List CertTree := [L [0x5d6088c2117622cc0020004],L [0x2beed7d993c227824ec80028004],L [0x1578e5f08be097bb2f665ec80030004],L [0xa84736760008002283336846cc80018004]]
private theorem th_p15_i10_p77 : checkPairCert (15) 0x21860a0c140000000000 42 77 hUAList c_p15_i10_p77 = true := rfl
private def c_p15_i10_p80 : List CertTree := [B [0x89b40da817d023a0b8a8ed5162a27543aa8004800415842aec0010004,0xa2a92950002] 50 (B [0xc0c95d9242a000600100018002] 51 (L [0x8002156600040020002]) (L [0x2e91c0008004])) (B [0x3] 51 (B [0x2b2a475400080020002] 71 (L [0x1]) (L [0xd6cc00080041e5400040020003])) (B [0xc1400008004] 71 (L [0xf4700020011d23b5d0000400100018002]) (L [0x1]))),B [0x1295000100086d40b2811d05c5476a800280041e9a3d080010004] 44 (L [0x34ac00020010819902a000400100010f2c000200100018002]) (B [] 50 (L [0x93aa0002001136417c86064a2c95d5242a000c00100018002]) (B [0x3] 51 (L [0x2d6cd45513aa0006001079d80010008ad4135997b3475400100020002]) (L [0x545526aa2f54000c0020003]))),B [0x515494a800100044da06d40be82e2a3b5458a80030004697641080010004,0x0] 50 (L [0x2c0c95d5242a000600100018002]) (B [0x3] 51 (L [0x8002]) (L [0x2d31c0008004])),L [0xa6d04a5476a80018004577665080010004],L [0xa6aa4a5476a800180045684acec0010004]]
private theorem th_p15_i10_p80 : checkPairCert (15) 0x121860a0c140000000000 42 80 hUAList c_p15_i10_p80 = true := rfl
private def c_p15_i10_p81 : List CertTree := [B [0x56a29b4506891d120a2dca94151daa2f5434a8005000475582b340010004,0x4a543ca800100046ba28f44da896516954b8a89d5000700082b040008004,0x0] 80 (L [0x2b1c00080040004eb1dd288abb000600100018002]) (B [0x65440008004158e00040020003] 50 (L [0x1d598eaa1564000c0020003]) (L [0x1])),L [0x2af0400080040006af1c00080040006af415dd99cd336466b00028004],L [0xa450429a851d0a0a13b426484b00038004]]
private theorem th_p15_i10_p81 : checkPairCert (15) 0x321860a0c140000000000 42 81 hUAList c_p15_i10_p81 = true := rfl
private def c_p15_i10_p92 : List CertTree := [B [0x32b84771d15302a505494a8ed500090008ef45de43bc177643d1c0028004,0x15d528aa4154000c0020f50000200110ae19dc] 44 (L [0x1d560001000841088150f33000600100018002]) (B [0x2b2a0002001079980010008eeec000800447545ea80010004] 66 (L [0x1042000200100019b2a1e8400080020003]) (L [0x1])),L [0x175a0eb1c8241042208240ec0030004],L [0x93b200020011b9db73327a24f409e413c727844f040040004],L [0x2bf1cda41b4236826cec0028004],L [0x29b4536826c24d829acd3592447487690b00048004]]
private theorem th_p15_i10_p92 : checkPairCert (15) 0x100321860a0c140000000000 42 92 hUAList c_p15_i10_p92 = true := rfl
private def c_p15_i10_p95 : List CertTree := [L [0x26d7ccef995f6b54c0a97151daa2c5400200023abb23a247340018004],B [0x9aa929500020008d3340008004] 65 (B [0x242a000200100018002] 66 (L [0x400117c2000200100018002]) (L [0x2d31c0008004])) (B [0x3] 66 (L [0x400117c2000200100018002]) (L [0x2d31c0008004])),L [0x29aa92950002000883340008004577683440010004],L [0xa6aa4a5400080022b51567685340018004],L [0x28ecc0008004519aa2ec0010004],L [0x150b890c800100040006a145226a43b486690b00028004]]
private theorem th_p15_i10_p95 : checkPairCert (15) 0x900321860a0c140000000000 42 95 hUAList c_p15_i10_p95 = true := rfl
private def c_p15_i10_p102 : List CertTree := [L [0x4a548ea909520aa00140010da080010008d335a63b4c236a26d400028004,0x57f326e65c54aca9455282a],L [0x578eaf09228a450488290cd21900080008000d5ee244d487690b00020004,0xabdf]]
private theorem th_p15_i10_p102 : checkPairCert (15) 0x40900321860a0c140000000000 42 102 hUAList c_p15_i10_p102 = true := rfl
def c_p15_i10 : List (List CertTree) := [c_p15_i10_p44,c_p15_i10_p50,c_p15_i10_p51,c_p15_i10_p59,c_p15_i10_p65,c_p15_i10_p66,c_p15_i10_p71,c_p15_i10_p72,c_p15_i10_p77,c_p15_i10_p80,c_p15_i10_p81,c_p15_i10_p92,c_p15_i10_p95,c_p15_i10_p102]
theorem th_p15_i10 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 42 [44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] c_p15_i10 = true := by
  unfold c_p15_i10
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p51 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p72 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p81 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p92 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i10_p102 ?_
  rfl

private def c_p15_i11_p102 : List CertTree := [B [0x26e65c5890b000180046e7267700010004] 50 (L [0x2566000200100011cac000200100018002]) (L [0x1]),B [0x4dcc000400235c8369a6d1c0018004] 51 (L [0x1566600040021b50000200100018002]) (B [0x3] 65 (L [0x8002]) (L [0x2d7440008004])),B [0x182400010008000d5b326e64858000c0023047607283340018004] 51 (L [0xb050000200100018002]) (B [0x3] 66 (L [0xa0c2000200100018002]) (L [0x2c1400008004])),B [0xd59626ac4858000c0022147000200117e42fb942b885340020004] 65 (L [0xa141000200100018002]) (L [0x2bf440008004]),B [0x95712a6a5474a7294c80028004] 51 (L [0xa5504a6600080020002]) (L [0x2af7c0008004])]
private theorem th_p15_i11_p102 : checkPairCert (15) 0x40900321860a0c100000000000 44 102 hUAList c_p15_i11_p102 = true := rfl
def c_p15_i11 : List (List CertTree) := [c_p15_i11_p102]
theorem th_p15_i11 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 44 [50,51,57,59,65,66,71,72,77,80,81,92,95,102] c_p15_i11 = true := by
  unfold c_p15_i11
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i11_p102 ?_
  rfl

private def c_p15_i12_p102 : List CertTree := [B [0x4accb8c93590003000867340008004] 57 (L [0x400119d0000200100018002]) (B [0x3] 71 (L [0x400119c7000200100018002]) (L [0x2e9440008004])),L [0x5ba11cdc399a72ec0020004],L [0x28eed1d980020008c1711e100020008c1340008004],L [0x57e6afc248b890ec0020004],B [0x15ee2bbb509aa1080020004] 51 (L [0x15998001000800095efa8b25066000c0020003]) (L [0x1])]
private theorem th_p15_i12_p102 : checkPairCert (15) 0x40900321860a0c000000000000 50 102 hUAList c_p15_i12_p102 = true := rfl
def c_p15_i12 : List (List CertTree) := [c_p15_i12_p102]
theorem th_p15_i12 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 50 [51,57,59,65,66,71,72,77,80,81,92,95,102] c_p15_i12 = true := by
  unfold c_p15_i12
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i12_p102 ?_
  rfl

private def c_p15_i13_p102 : List CertTree := [L [0x160b89141226a447488290ec0030004]]
private theorem th_p15_i13_p102 : checkPairCert (15) 0x40900321860a08000000000000 51 102 hUAList c_p15_i13_p102 = true := rfl
def c_p15_i13 : List (List CertTree) := [c_p15_i13_p102]
theorem th_p15_i13 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 51 [57,59,65,66,71,72,77,80,81,92,95,102] c_p15_i13 = true := by
  unfold c_p15_i13
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i13_p102 ?_
  rfl

private def c_p15_i14_p102 : List CertTree := []
private theorem th_p15_i14_p102 : checkPairCert (15) 0x40900321860a00000000000000 57 102 hUAList c_p15_i14_p102 = true := rfl
def c_p15_i14 : List (List CertTree) := [c_p15_i14_p102]
theorem th_p15_i14 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 57 [59,65,66,71,72,77,80,81,92,95,102] c_p15_i14 = true := by
  unfold c_p15_i14
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i14_p102 ?_
  rfl

private def c_p15_i15_p102 : List CertTree := [L [0x15c76aeed59da43b00080011ba4374742b885340020004],B [0x5776acec001000469b8d3340010004] 65 (L [0x47be000400200024d849aed1e8a3c1000800100018002]) (L [0x1]),L [0xabbb0002001142e284d5090a11c0020004],L [0x2a371466a8c8518ea3040028004]]
private theorem th_p15_i15_p102 : checkPairCert (15) 0x40900321860800000000000000 59 102 hUAList c_p15_i15_p102 = true := rfl
def c_p15_i15 : List (List CertTree) := [c_p15_i15_p102]
theorem th_p15_i15 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 59 [65,66,71,72,77,80,81,92,95,102] c_p15_i15 = true := by
  unfold c_p15_i15
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i15_p102 ?_
  rfl

private def c_p15_i16_p102 : List CertTree := [L [0x50a3800100089599ae0ae41518200100023a51749a85700018004],L [0x169b89b440010004],L [0x2ad08000800460b8ad340010004]]
private theorem th_p15_i16_p102 : checkPairCert (15) 0x40900321860000000000000000 65 102 hUAList c_p15_i16_p102 = true := rfl
def c_p15_i16 : List (List CertTree) := [c_p15_i16_p102]
theorem th_p15_i16 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 65 [66,71,72,77,80,81,92,95,102] c_p15_i16 = true := by
  unfold c_p15_i16
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i16_p102 ?_
  rfl

private def c_p15_i17_p102 : List CertTree := []
private theorem th_p15_i17_p102 : checkPairCert (15) 0x40900321840000000000000000 66 102 hUAList c_p15_i17_p102 = true := rfl
def c_p15_i17 : List (List CertTree) := [c_p15_i17_p102]
theorem th_p15_i17 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 66 [71,72,77,80,81,92,95,102] c_p15_i17 = true := by
  unfold c_p15_i17
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i17_p102 ?_
  rfl

private def c_p15_i18_p102 : List CertTree := [L [0x291400008004],L [0xa8df51a0a3340018004]]
private theorem th_p15_i18_p102 : checkPairCert (15) 0x40900321800000000000000000 71 102 hUAList c_p15_i18_p102 = true := rfl
def c_p15_i18 : List (List CertTree) := [c_p15_i18_p102]
theorem th_p15_i18 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 71 [72,77,80,81,92,95,102] c_p15_i18 = true := by
  unfold c_p15_i18
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p15_i18_p102 ?_
  rfl

def c_p15_i19 : List (List CertTree) := [[]]
theorem th_p15_i19 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 72 [77,80,81,92,95,102] c_p15_i19 = true := rfl

def c_p15_i20 : List (List CertTree) := [[]]
theorem th_p15_i20 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 77 [80,81,92,95,102] c_p15_i20 = true := rfl

def c_p15_i21 : List (List CertTree) := [[]]
theorem th_p15_i21 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 80 [81,92,95,102] c_p15_i21 = true := rfl

def c_p15_i22 : List (List CertTree) := [[]]
theorem th_p15_i22 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 81 [92,95,102] c_p15_i22 = true := rfl

def c_p15_i23 : List (List CertTree) := [[]]
theorem th_p15_i23 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 92 [95,102] c_p15_i23 = true := rfl

def c_p15_i24 : List (List CertTree) := [[]]
theorem th_p15_i24 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 95 [102] c_p15_i24 = true := rfl

def c_p15_i25 : List (List CertTree) := []
theorem th_p15_i25 : checkHp0Cert (15) 0x40900321860a0c14892102c804 hUAList 102 [] c_p15_i25 = true := rfl

end Gk05
