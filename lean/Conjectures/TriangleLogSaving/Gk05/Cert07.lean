import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

namespace Gk05
open CertTree

private def c_p21_i0_p5 : List CertTree := []
private theorem th_p21_i0_p5 : checkPairCert (21) 0x21 0 5 hUAList c_p21_i0_p5 = true := rfl
private def c_p21_i0_p9 : List CertTree := []
private theorem th_p21_i0_p9 : checkPairCert (21) 0x221 0 9 hUAList c_p21_i0_p9 = true := rfl
private def c_p21_i0_p11 : List CertTree := []
private theorem th_p21_i0_p11 : checkPairCert (21) 0xa21 0 11 hUAList c_p21_i0_p11 = true := rfl
private def c_p21_i0_p14 : List CertTree := []
private theorem th_p21_i0_p14 : checkPairCert (21) 0x4a21 0 14 hUAList c_p21_i0_p14 = true := rfl
private def c_p21_i0_p26 : List CertTree := []
private theorem th_p21_i0_p26 : checkPairCert (21) 0x4004a21 0 26 hUAList c_p21_i0_p26 = true := rfl
private def c_p21_i0_p29 : List CertTree := []
private theorem th_p21_i0_p29 : checkPairCert (21) 0x24004a21 0 29 hUAList c_p21_i0_p29 = true := rfl
private def c_p21_i0_p30 : List CertTree := []
private theorem th_p21_i0_p30 : checkPairCert (21) 0x64004a21 0 30 hUAList c_p21_i0_p30 = true := rfl
private def c_p21_i0_p44 : List CertTree := [B [0x40007400002000816680008004] 14 (B [0xf00000200100018002] 29 (L [0x7b82dd040010006271c00040020003]) (L [0x1])) (L [0x1363a00040020003]),L [0x939d271634240018004]]
private theorem th_p21_i0_p44 : checkPairCert (21) 0x100064004a21 0 44 hUAList c_p21_i0_p44 = true := rfl
private def c_p21_i0_p50 : List CertTree := [L [0x829e05120008002211a421c842c0018004],L [0x272b0e4d1c8b0e3c1c240028004],L [0x888900020010d8d1b0e361622780020004]]
private theorem th_p21_i0_p50 : checkPairCert (21) 0x4100064004a21 0 50 hUAList c_p21_i0_p50 = true := rfl
private def c_p21_i0_p51 : List CertTree := []
private theorem th_p21_i0_p51 : checkPairCert (21) 0xc100064004a21 0 51 hUAList c_p21_i0_p51 = true := rfl
private def c_p21_i0_p59 : List CertTree := [B [0x2f00580000100044234842c0010004] 9 (L [0x20009096071d000400100018002]) (B [0xce5d93bb237640ec0020004] 44 (L [0x212c337600080020003]) (L [0x1])),L [0x4b0013802300000c0021b2c361c6c2c0018004],L [0x132583ccc78d0f0e1e163c140030004]]
private theorem th_p21_i0_p59 : checkPairCert (21) 0x80c100064004a21 0 59 hUAList c_p21_i0_p59 = true := rfl
private def c_p21_i0_p60 : List CertTree := [L [0x4cdd99ac1e643c7478d0f0e1e163c140040004]]
private theorem th_p21_i0_p60 : checkPairCert (21) 0x180c100064004a21 0 60 hUAList c_p21_i0_p60 = true := rfl
private def c_p21_i0_p65 : List CertTree := [B [0x83d04460a38042007600c8016001a00002000228b2513aa22c0018004,0x29e0002001144d0001] 9 (L [0x144707000512000c0020003]) (L [0x1]),L [0x148641c7838d00030008000d21da41d481690240020004],L [0x139763a24001000439643a780010004],L [0x9b32203c40680018004]]
private theorem th_p21_i0_p65 : checkPairCert (21) 0x2180c100064004a21 0 65 hUAList c_p21_i0_p65 = true := rfl
private def c_p21_i0_p66 : List CertTree := [L [0x47828001000872f0e5d9cb339583cc878e8f1a1e1c3c2c0048004]]
private theorem th_p21_i0_p66 : checkPairCert (21) 0x6180c100064004a21 0 66 hUAList c_p21_i0_p66 = true := rfl
private def c_p21_i0_p71 : List CertTree := [B [0x110000440020289000200115ceab9a05660ab00020004571c0aec0010004,0x488e6d1cce397c7278e411c7a38ec70e8ea001340250041007600c801600,0xaf040008004] 11 (B [0x18002] 30 (L [0x33c15c7e7d040018006423c34780010004053c00040020003]) (L [0x1])) (L [0x1053c00040020003]),L [0x26d1c9e3998032005e00b000006000816780008004],L [0x1368e4f1ccc019002f0058000030004421c34240010004],L [0x4e609cbb395872748d9919e233446240040004]]
private theorem th_p21_i0_p71 : checkPairCert (21) 0x86180c100064004a21 0 71 hUAList c_p21_i0_p71 = true := rfl
private def c_p21_i0_p74 : List CertTree := [B [0x11ca1a948e00ec000040008a2c944ea89a51161ccc0028004] 9 (L [0x2000945da8ac000400100018002]) (B [0x32947200d8017802700400000300040006a3040008004] 59 (L [0x1c5fa9c100040018001071e0002001000128bb429400080020003]) (B [] 30 (L [0x4001071e000200100018002]) (L [0x2a2b00008004]))),B [0x32946c0000100044234842c0010004] 9 (L [0x1427684c87598eac000800100018002]) (B [0x5e0000080041d660004002000342823ac80010004] 14 (B [0x3] 59 (L [0x213b331c00080020003]) (L [0x1])) (B [0x3] 59 (L [0x213b339400080020003]) (L [0x1]))),B [0x2f00000800200031e0a000400220c2417682cc7990f1d1e343c2c0038004,0x1900] 14 (L [0x23c380008004]) (L [0x282f00008004])]
private theorem th_p21_i0_p74 : checkPairCert (21) 0x486180c100064004a21 0 74 hUAList c_p21_i0_p74 = true := rfl
private def c_p21_i0_p84 : List CertTree := [L [0x2c000014002214142768469087210927944f1c9d913ac273c4e740058004,0x13b007200c801780]]
private theorem th_p21_i0_p84 : checkPairCert (21) 0x100486180c100064004a21 0 84 hUAList c_p21_i0_p84 = true := rfl
private def c_p21_i0_p86 : List CertTree := [B [0x3b005e00b0000100008d2740a100020008d239a45814a028e04780028004,0x26400080021b5633ac415876b08d60eacbe017002b80500094011c02080,0x42000004002013b] 9 (L [0x16b02c00109000600100018002]) (L [0x1]),L [0x47008200ec017802c004000740000d0008c0742e105bb0b6616c80028004,0x2c11c2d6059e000600110ab1b5633ac4f594002500],L [0x518ea2ed4560d421a66347468480070008a2c944f288e511635280028004,0x1],L [0x88358ceb238042007600d801780270000200020f471e643c2c0018004,0xa6c24d769ab07a50f331e3a3c387828008],L [0x48d9118900040011223a43b4858907520591ca238446780040004]]
private theorem th_p21_i0_p86 : checkPairCert (21) 0x500486180c100064004a21 0 86 hUAList c_p21_i0_p86 = true := rfl
private def c_p21_i0_p95 : List CertTree := [B [0x5c00a001280238000100011a6385bc0b64000c002349a691c16ec0018004,0x36be5f7c82f8d5f] 9 (L [0x8002]) (L [0x2d3580008004]),B [0x3af00008004] 9 (B [0x80018002] 11 (B [0x3] 59 (L [0x15d920bb00040010001198b000200100018002]) (L [0x1])) (B [0x3] 59 (L [0x15dd99d6000400100018002]) (L [0x1]))) (B [0x3] 11 (B [0x3] 30 (B [0x15d92bac000400100018002] 65 (L [0x1]) (L [0xedd9d801d3c000c0020003])) (B [] 65 (L [0x2bc139163aec7598eb2000a00100018002]) (B [] 59 (L [0x105d800100080008cd9198b000400100018002]) (L [0x1])))) (B [0x3] 30 (L [0x474f00010008aeed5d92bac000600100018002]) (B [] 65 (L [0x2bc139be3aec7598eb2000a00100018002]) (B [] 59 (L [0xaeeccef99b2000600100018002]) (L [0x1]))))),B [0x56763c14001000436bea00128023802f0000140022b1a1e8e3cc80018004,0x0] 11 (B [0x3] 14 (L [0xacf0b000f0e000600100018002]) (B [] 29 (B [0xf1d000200100018002] 60 (L [0x159e198b000400100018002]) (L [0x1])) (B [0xad080008004] 60 (L [0x159e198b000400100018002]) (L [0x1])))) (B [0x3] 14 (L [0xacf0b000f0e000600100018002]) (B [] 29 (B [0xf1d000200100018002] 60 (L [0x159e19c2000400100018002]) (L [0x1])) (B [0xad080008004] 60 (L [0x159e19df000400100018002]) (L [0x1])))),B [0x46ec000800436be5f7d1c000030008a2c80008004] 9 (B [0x46680008004518200040020002] 86 (B [] 11 (B [0x3] 71 (L [0x9e380010008000c00128c7391600080020003]) (L [0x1])) (B [0x3] 71 (L [0x9e380010008000c00128c739be00080020003]) (L [0x1]))) (L [0x4812000400200022c0000040020003])) (B [] 86 (L [0x28d648be911c8cf119a000a00100018002]) (B [] 11 (B [0x3] 71 (L [0x4f1c0008004000600094639c9a3916000c0020003]) (B [0x3] 29 (B [0x18002] 30 (L [0x8002]) (L [0x2a3040008004])) (B [0x3] 30 (L [0x8002]) (L [0x2a3040008004])))) (B [0x513400040020003] 71 (L [0x9e380010008000c00128c739be00080020003]) (B [] 29 (B [0x18002] 30 (L [0x8002]) (L [0x2a3040008004])) (B [0x3] 30 (L [0x8002]) (L [0x2a3040008004])))))),B [0x9aec9c7138500060010daf97df4700000c00226bc278e4ec80018004] 9 (B [0x13c1000200100018002] 11 (B [] 84 (B [] 26 (L [0x1059a0802734000c0020003]) (L [0x1])) (L [0x210b00020010001191a321200080020003])) (B [] 84 (L [0x32a80004002000242ac00040020003]) (B [] 26 (L [0x1059a0802734000c0020003]) (L [0x1])))) (B [0x3] 11 (B [] 84 (B [] 26 (L [0x1359a0802734000c0020003]) (L [0x1])) (L [0x210b00020010001191a320000080020003])) (B [] 84 (L [0x32a80004002000242be00040020003]) (B [] 26 (L [0x1359a0802734000c0020003]) (L [0x1])))),B [0x2147421c64ec0018004] 9 (L [0x9941321200080020002]) (L [0x285580008004])]
private theorem th_p21_i0_p95 : checkPairCert (21) 0x80500486180c100064004a21 0 95 hUAList c_p21_i0_p95 = true := rfl
private def c_p21_i0_p96 : List CertTree := [L [0xe00109f028004a008e00bc01000000c00115c58f471e823cc80020004,0x2c00001c0022bca57763ccc00180040006af7d5eb2bac57343d5078e8f05,0x55de00010008000d20020803b007200d801900],L [0x42ac855109e211d42168414ce519c7338266eccd919ac333466380070004,0x142be66240010004]]
private theorem th_p21_i0_p96 : checkPairCert (21) 0x180500486180c100064004a21 0 96 hUAList c_p21_i0_p96 = true := rfl
private def c_p21_i0 : List (List CertTree) := [c_p21_i0_p5,c_p21_i0_p9,c_p21_i0_p11,c_p21_i0_p14,c_p21_i0_p26,c_p21_i0_p29,c_p21_i0_p30,c_p21_i0_p44,c_p21_i0_p50,c_p21_i0_p51,c_p21_i0_p59,c_p21_i0_p60,c_p21_i0_p65,c_p21_i0_p66,c_p21_i0_p71,c_p21_i0_p74,c_p21_i0_p84,c_p21_i0_p86,c_p21_i0_p95,c_p21_i0_p96]
private theorem th_p21_i0 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 0 [5,9,11,14,26,29,30,44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i0 = true := by
  unfold c_p21_i0
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p5 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p9 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p11 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p14 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p30 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i0_p96 ?_
  rfl

private def c_p21_i1_p9 : List CertTree := []
private theorem th_p21_i1_p9 : checkPairCert (21) 0x220 5 9 hUAList c_p21_i1_p9 = true := rfl
private def c_p21_i1_p11 : List CertTree := []
private theorem th_p21_i1_p11 : checkPairCert (21) 0xa20 5 11 hUAList c_p21_i1_p11 = true := rfl
private def c_p21_i1_p14 : List CertTree := []
private theorem th_p21_i1_p14 : checkPairCert (21) 0x4a20 5 14 hUAList c_p21_i1_p14 = true := rfl
private def c_p21_i1_p29 : List CertTree := []
private theorem th_p21_i1_p29 : checkPairCert (21) 0x24004a20 5 29 hUAList c_p21_i1_p29 = true := rfl
private def c_p21_i1_p30 : List CertTree := []
private theorem th_p21_i1_p30 : checkPairCert (21) 0x64004a20 5 30 hUAList c_p21_i1_p30 = true := rfl
private def c_p21_i1_p44 : List CertTree := []
private theorem th_p21_i1_p44 : checkPairCert (21) 0x100064004a20 5 44 hUAList c_p21_i1_p44 = true := rfl
private def c_p21_i1_p50 : List CertTree := [L [0x27642ac83991c85330a3c140030004],L [0x1d9e3b1c22240018004],L [0x1d3c3a380010004]]
private theorem th_p21_i1_p50 : checkPairCert (21) 0x4100064004a20 5 50 hUAList c_p21_i1_p50 = true := rfl
private def c_p21_i1_p51 : List CertTree := [L [0x2132421c16240018004]]
private theorem th_p21_i1_p51 : checkPairCert (21) 0xc100064004a20 5 51 hUAList c_p21_i1_p51 = true := rfl
private def c_p21_i1_p59 : List CertTree := [L [0x4a3c16b00010004],L [0x1c780008004],L [0x118900020010c9611b3233c462c0020004]]
private theorem th_p21_i1_p59 : checkPairCert (21) 0x80c100064004a20 5 59 hUAList c_p21_i1_p59 = true := rfl
private def c_p21_i1_p60 : List CertTree := [L [0x477864f0b1e08bc420a3c1400300040e3c0004002241d48161cb00018004,0x1],B [0x19052c0a0008002209e15642a740018004] 14 (L [0x8002151c00040020002]) (L [0x1]),B [0x19052c0a00080021cb239583a780018004] 11 (L [0xe8b000200100018002]) (L [0x1]),L [0x9b32365840780018004],L [0x246240008004000666eccd919ac333a662c0028004]]
private theorem th_p21_i1_p60 : checkPairCert (21) 0x180c100064004a20 5 60 hUAList c_p21_i1_p60 = true := rfl
private def c_p21_i1_p65 : List CertTree := [L [0xb6416780010004],L [0x26bc0e661cc80018004],L [0x128f250e117822240020004],L [0x136824f04cc2990500080010ed99db23b1c40780020004]]
private theorem th_p21_i1_p65 : checkPairCert (21) 0x2180c100064004a20 5 65 hUAList c_p21_i1_p65 = true := rfl
private def c_p21_i1_p66 : List CertTree := [L [0x1459288e0b6616240020004],L [0x2c0a3c140048004151c000400223b3153a0008002239e15762ab00018004,0x28308da113c220843b08ec29905],L [0x2f0a58140020004000646240008004397672c8e561c9d236646780030004,0x4ce11905]]
private theorem th_p21_i1_p66 : checkPairCert (21) 0x6180c100064004a20 5 66 hUAList c_p21_i1_p66 = true := rfl
private def c_p21_i1_p71 : List CertTree := [L [0x2f9d027804ec0018004],L [0x2b1e561c16f00018004],L [0x480a8414e429b05330a4e147428a850014001140f280e118422f00020004,0xa07445980020008000c8e38f47],L [0x82f104e903b206640780028004]]
private theorem th_p21_i1_p71 : checkPairCert (21) 0x86180c100064004a20 5 71 hUAList c_p21_i1_p71 = true := rfl
private def c_p21_i1_p74 : List CertTree := [L [0x69128e6519ca2f94592882521053b0a3c1400480040e661cb00010004,0x56761c780010004],L [0x60010e6519ca2f944f28ec29b05000c00111dda3b31d843a780020004,0x8eb075e0e8b],L [0x27328ec29b05330a5e14b029385000e001105e208b236646780020004]]
private theorem th_p21_i1_p74 : checkPairCert (21) 0x486180c100064004a20 5 74 hUAList c_p21_i1_p74 = true := rfl
private def c_p21_i1_p84 : List CertTree := [B [0x8000d5aa20d432a85f508ea10544a0a001c00207470e841ccc0018004,0x245439a86c1400180040006c1043990002] 29 (B [0x302c000200100018002] 30 (B [0x1d85000200100018002] 59 (L [0x1]) (L [0x473c000400213850e3c00080020003])) (B [] 59 (L [0x13bb0002001181da39d000400100018002]) (L [0x1]))) (B [0x605800040020003] 30 (L [0x4001071e000200100018002]) (L [0x2c0ec0008004])),B [0x85f51282a405390a6c1400280041d843b040010004518ea2380010004,0xcaa208500040010001a8ac1d663ac87458004] 74 (L [0x9e500010008000c00128ca47a800080020003]) (L [0x1]),L [0x2fa88214e429b05320a0014002284250663d287a38f411e643cb00038004,0x23c380008004],L [0x4b0580010008851d099210e2c9459040028004]]
private theorem th_p21_i1_p84 : checkPairCert (21) 0x100486180c100064004a20 5 84 hUAList c_p21_i1_p84 = true := rfl
private def c_p21_i1_p86 : List CertTree := [L [0xdc780a50142027804cc0028004],L [0x270a3c1454280100008be7446108b3000600117cf2f8e5f1622f00020004,0x800100019dd632ac595876b2b85510a9415202a385420a7214d829985,0x5f8e22ec45908ac],L [0x1423a83c5058a0748211033206440780040004],L [0xe0010e6b1956480a8e150829d85360a581400400044d3c9a2c0010004,0x4d9446748c4800300089af135926ac238e47088dd91b3],L [0x27614e429b05330a001000217c22f760008002208e41165ef00018004]]
private theorem th_p21_i1_p86 : checkPairCert (21) 0x500486180c100064004a20 5 86 hUAList c_p21_i1_p86 = true := rfl
private def c_p21_i1_p95 : List CertTree := [L [0x773c05500a10141027804cc0030004],L [0x6e3c16f00010004],L [0x8000daea073300040010e6f99df20be3d7d5c2800500081d080008004,0xd6f0000800400061cb038f00020008a215402a105410a7614d828006],L [0x5ca8b8787610ebc1d660014002215f39be677c9efa805480a6c140038004,0x0],B [0x8737d442a805480a84150429d85360a00200022b54563cac2c0018004,0x47088d98002] 9 (L [0x1789000200100012b3b563a4f1c9d91385231200180020003]) (L [0x3]),L [0x5950b1e1633000600110af99df390a6c1400200044d849a780010004],L [0x420a7614e429b05330a001400217c10002001128f250b2fa85ef00020004,0x17c22f6600080020003],L [0x5082a0853b0a7214d82800500088f511c59942327864ec0028004]]
private theorem th_p21_i1_p95 : checkPairCert (21) 0x80500486180c100064004a20 5 95 hUAList c_p21_i1_p95 = true := rfl
private def c_p21_i1_p96 : List CertTree := [B [0x560aa2150829b050014001046100010008d2b1a4eb48e691622f00028004,0xbe1534280020008d359a6508c1000600112b01de02fc059808300ee0] 9 (L [0xa85000200100018002]) (L [0x0]),L [0x4a0a8414ec29b052c0a00240022e545c843d587a50f411e763cb00038004,0x49c280010008b87400080042fc0a215402a685],B [0x4dc05f80b302885500a8414ec29b05001200108ea00010008ae2c0008004,0x20010001a505270a00080022bca5776ae748eb11c1000a0010001ab60,0x2bac] 30 (L [0x8002]) (L [0x577800040020003]),L [0x50829d85360a000c002245f48a89129220a40b327864ec0038004],L [0x47a88f091de239d33ac6728ce099bb335866380050004]]
private theorem th_p21_i1_p96 : checkPairCert (21) 0x180500486180c100064004a20 5 96 hUAList c_p21_i1_p96 = true := rfl
private def c_p21_i1 : List (List CertTree) := [c_p21_i1_p9,c_p21_i1_p11,c_p21_i1_p14,c_p21_i1_p29,c_p21_i1_p30,c_p21_i1_p44,c_p21_i1_p50,c_p21_i1_p51,c_p21_i1_p59,c_p21_i1_p60,c_p21_i1_p65,c_p21_i1_p66,c_p21_i1_p71,c_p21_i1_p74,c_p21_i1_p84,c_p21_i1_p86,c_p21_i1_p95,c_p21_i1_p96]
private theorem th_p21_i1 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 5 [9,11,14,26,29,30,44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i1 = true := by
  unfold c_p21_i1
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p9 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p11 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p14 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p30 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i1_p96 ?_
  rfl

private def c_p21_i2_p11 : List CertTree := []
private theorem th_p21_i2_p11 : checkPairCert (21) 0xa00 9 11 hUAList c_p21_i2_p11 = true := rfl
private def c_p21_i2_p14 : List CertTree := []
private theorem th_p21_i2_p14 : checkPairCert (21) 0x4a00 9 14 hUAList c_p21_i2_p14 = true := rfl
private def c_p21_i2_p26 : List CertTree := []
private theorem th_p21_i2_p26 : checkPairCert (21) 0x4004a00 9 26 hUAList c_p21_i2_p26 = true := rfl
private def c_p21_i2_p29 : List CertTree := [L [0x1393472380010004],L [0x136346c380010004]]
private theorem th_p21_i2_p29 : checkPairCert (21) 0x24004a00 9 29 hUAList c_p21_i2_p29 = true := rfl
private def c_p21_i2_p44 : List CertTree := [L [0x1483a90680010004]]
private theorem th_p21_i2_p44 : checkPairCert (21) 0x100064004a00 9 44 hUAList c_p21_i2_p44 = true := rfl
private def c_p21_i2_p50 : List CertTree := [L [0x9d9a15582a380018004]]
private theorem th_p21_i2_p50 : checkPairCert (21) 0x4100064004a00 9 50 hUAList c_p21_i2_p50 = true := rfl
private def c_p21_i2_p51 : List CertTree := []
private theorem th_p21_i2_p51 : checkPairCert (21) 0xc100064004a00 9 51 hUAList c_p21_i2_p51 = true := rfl
private def c_p21_i2_p59 : List CertTree := [L [0xabac573aae680018004],L [0xa42c483422740018004],L [0x9b2c233a46680018004],L [0x49d993ac27344e380020004]]
private theorem th_p21_i2_p59 : checkPairCert (21) 0x80c100064004a00 9 59 hUAList c_p21_i2_p59 = true := rfl
private def c_p21_i2_p60 : List CertTree := [L [0x99bb27644eb09ce939a271c4e2c0038004]]
private theorem th_p21_i2_p60 : checkPairCert (21) 0x180c100064004a00 9 60 hUAList c_p21_i2_p60 = true := rfl
private def c_p21_i2_p65 : List CertTree := [L [0xa8b251341c740018004],L [0x3b826d049e09c8932125e248c490090010001128d0abb15662a740020004,0x4684800100082ac80008004],L [0x1426484680010004]]
private theorem th_p21_i2_p65 : checkPairCert (21) 0x2180c100064004a00 9 65 hUAList c_p21_i2_p65 = true := rfl
private def c_p21_i2_p66 : List CertTree := [L [0x1271c00040021cbc397672cc9d913ac273a4e680038004]]
private theorem th_p21_i2_p66 : checkPairCert (21) 0x6180c100064004a00 9 66 hUAList c_p21_i2_p66 = true := rfl
private def c_p21_i2_p71 : List CertTree := [L [0x546393c74d128224ec490091a12001c0022b9a0e781cec0018004],B [0x281a000200109e3a0893b124024684800500082ab00008004] 14 (L [0x50a3a542000400100018002]) (B [0x157800040020003] 65 (L [0x54e80010008000940ea5474a66000c0020003]) (L [0x1])),L [0x1488290ec0010004],L [0xa13b235846680018004],L [0x1398272ec0010004]]
private theorem th_p21_i2_p71 : checkPairCert (21) 0x86180c100064004a00 9 71 hUAList c_p21_i2_p71 = true := rfl
private def c_p21_i2_p74 : List CertTree := [L [0x15776aeb15ceab9a116622c80030004],L [0x290ed219241d483440b00028004],L [0x1271c000400220c2417882ed059a09a27644e740038004],L [0x1398e7308e5d9cb339587274e4717c12f785ec80050004]]
private theorem th_p21_i2_p74 : checkPairCert (21) 0x486180c100064004a00 9 74 hUAList c_p21_i2_p74 = true := rfl
private def c_p21_i2_p84 : List CertTree := []
private theorem th_p21_i2_p84 : checkPairCert (21) 0x100486180c100064004a00 9 84 hUAList c_p21_i2_p84 = true := rfl
private def c_p21_i2_p86 : List CertTree := [L [0x2001055e000100086d58beb25094712402400280045f342aec0010004,0x150ac00040022fb2000200100018d09],B [0x3578e3af00010004] 11 (B [0x3] 44 (L [0x8002]) (L [0x1576400040020003])) (B [0x3] 44 (L [0x8002]) (L [0x1576400040020003])),B [0x8dd800100086d580008004516446680010004] 11 (B [0x3] 71 (L [0x28c7421600080020003]) (L [0x1])) (B [0x3] 71 (L [0x28c742ac00080020003]) (L [0x1])),B [0x138e00020010dab17d64712000c00226bc278e4ec80018004] 11 (B [0x3] 74 (L [0x339400040020002411600040020003]) (B [0x4d7600040020003] 29 (L [0x939d000200100018002]) (L [0x29b080008004]))) (B [0x3] 74 (L [0xcdd80010008000936520d64134000c0020003]) (B [0x4d7600040020003] 29 (L [0x939d000200100018002]) (L [0x29b080008004]))),L [0x2911d21e243b2c6458680028004],L [0x1428e64ec0010004]]
private theorem th_p21_i2_p86 : checkPairCert (21) 0x500486180c100064004a00 9 86 hUAList c_p21_i2_p86 = true := rfl
private def c_p21_i2_p95 : List CertTree := [L [0x41be737ccaf97df501200200020ebb00020011819301a1da83b080020004,0x160823acc00100040006af7d36fa45f],B [0x32bea025344a40941127224bc480070008ad515a12b1a278e4ec80028004,0x13bb27664e380018004] 29 (L [0x6c7400080040006000959e1d89273a000c0020003]) (B [] 44 (L [0x93ac000200100018002]) (L [0x2acf00008004])),L [0x5460963b2c66000c002000351aca31d44ea89a2ca858c80030004],B [0xd2ab254233a8671cce099bb336466680040004] 29 (L [0xd8e80010008000d1de2389333a000c0020003]) (L [0x1]),L [0x9b1a361c000800223d447846d58da09b3b36666c740038004]]
private theorem th_p21_i2_p95 : checkPairCert (21) 0x80500486180c100064004a00 9 95 hUAList c_p21_i2_p95 = true := rfl
private def c_p21_i2_p96 : List CertTree := [L [0x5c12ac25444a68947128224804800d0008d359a4eb49a15942aec0028004,0x2c12001400234c76984d3045598aac000a00110b019602fc047807702f89,0xb4b215782a38001800433c0a0252849c89],L [0x57344f509c7000400086780bf02809000600115c593c727824ec80020004,0x8000d370216041c07380cb025094712001c0022bbb00020010001abdf,0x49e513bc27664eb09ce8005],L [0x36580008002000348be90f0dab1b4a368e6d04d9d9b32363a6c2c0050004,0x1361c00040022454363400080022442]]
private theorem th_p21_i2_p96 : checkPairCert (21) 0x180500486180c100064004a00 9 96 hUAList c_p21_i2_p96 = true := rfl
private def c_p21_i2 : List (List CertTree) := [c_p21_i2_p11,c_p21_i2_p14,c_p21_i2_p26,c_p21_i2_p29,c_p21_i2_p44,c_p21_i2_p50,c_p21_i2_p51,c_p21_i2_p59,c_p21_i2_p60,c_p21_i2_p65,c_p21_i2_p66,c_p21_i2_p71,c_p21_i2_p74,c_p21_i2_p84,c_p21_i2_p86,c_p21_i2_p95,c_p21_i2_p96]
private theorem th_p21_i2 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 9 [11,14,26,29,30,44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i2 = true := by
  unfold c_p21_i2
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p11 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p14 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p29 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p50 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p51 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i2_p96 ?_
  rfl

private def c_p21_i3_p60 : List CertTree := [L [0x1e163a2c0068004573c000400200035776aeb15ceab9a571c0acc0030004,0x29af0bde08bc4a16902cec59b0b3316642cb05938b],L [0x1153c2a740010004],B [0x2c16000c0020d321a583438001800432785ef09de1d8b33163c2c0030004,0x1b0b0002001108f00010008000d05e0ebc] 51 (L [0x236600040021cbc393a00080020003]) (L [0x1]),L [0x272c88d6119e233a46680028004]]
private theorem th_p21_i3_p60 : checkPairCert (21) 0x180c100064004800 11 60 hUAList c_p21_i3_p60 = true := rfl
private def c_p21_i3_p65 : List CertTree := [L [0x2fb3027804780018004],L [0x5116942d2059d8b3616662c9c58f0b001a001170f2e1d05760acc0020004,0x1085960b00040010001abc139823b045608741],L [0x22780008004],L [0x39824f048e09d8b3616662c0030004000634380008004473c34ec0010004,0x23bc1a6634740018004]]
private theorem th_p21_i3_p65 : checkPairCert (21) 0x2180c100064004800 11 65 hUAList c_p21_i3_p65 = true := rfl
private def c_p21_i3_p66 : List CertTree := [L [0x3041027804780018004],L [0x23843b09045990b1e16001c0020a9d0002001134f0abb15642ab00020004,0x51e11cc2],L [0x487634f00010004],L [0x9d913ac273c4e740020004],L [0x6cf0d9d96322c3c58740028004],L [0x338266eccd6199d2f785ec80030004]]
private theorem th_p21_i3_p66 : checkPairCert (21) 0x6180c100064004800 11 66 hUAList c_p21_i3_p66 = true := rfl
private def c_p21_i3_p71 : List CertTree := [L [0x2b1a117822780018004],L [0x9af00008004],L [0x25334a583a780018004],L [0x76f0ed996412c3c58740028004]]
private theorem th_p21_i3_p71 : checkPairCert (21) 0x86180c100064004800 11 71 hUAList c_p21_i3_p71 = true := rfl
private def c_p21_i3_p74 : List CertTree := [L [0x170f2e1d0e661cc80020004],L [0x1a8434cc001000448947328da519ca2794822c78580070008a0780008004,0x69e0001000885280008004],L [0x1d643a780010004],L [0x23bc23580008002239d236646780018004],L [0x1dc23b8276cced91d9e3b3a5ef00038004]]
private theorem th_p21_i3_p74 : checkPairCert (21) 0x486180c100064004800 11 74 hUAList c_p21_i3_p74 = true := rfl
private def c_p21_i3_p84 : List CertTree := [B [0x2af0000800447a8942c001000415762ac80010004] 29 (B [0x1b1d00020010bea210b000400100018002] 66 (L [0x1]) (L [0xc58788cf289d483a00100021d8b00020010001139e153a00080020003,0x6682a6fd0608003])) (B [0x5f500008004] 66 (L [0xc001000126b34d3c722c56080040008000c0012fc2000200100018002,0x199fa9c10004001946a24542c844708da0990b]) (B [] 30 (L [0x8aac000200100018002]) (B [0x3] 44 (L [0x8aac000200100018002]) (L [0x1])))),B [0x8f50bea000200083af00008004] 74 (L [0x2794000400200024d66762c7608003000800095e50ec7000400100018002]) (B [] 71 (L [0x578eae692aa251e000800100018002]) (B [0x3] 26 (L [0x6906908d139a4116762c00280040004ac68e4d199a1e3400100020003,0x582c0008004]) (L [0x1]))),B [0x23760004002000347a85f5000100045164471c0010004] 26 (L [0x4e68000800400060009460990b2334000c0020003]) (B [] 29 (L [0x9b1d000200100018002]) (L [0x1361600040020003])),B [0x26bc27764ec80018004] 26 (L [0x26b336826c78d8e9b0b273400180020003]) (B [0x3] 29 (B [0x139d000200100018002] 30 (L [0x93ac000200100018002]) (B [0x3] 44 (L [0x8002]) (L [0x29acc0008004]))) (B [0x9b080008004] 30 (L [0x93ac000200100018002]) (B [0x3] 44 (L [0x8002]) (L [0x29acc0008004])))),B [0x244a487658680018004] 14 (L [0x39165e78bc59632000a001000124422c1c000800217bc2f3a00080020003,0x209e]) (B [0x3] 71 (L [0x398e000400200030004911d21e1dd4000600100018002]) (L [0x1])),B [0x64ec0008004] 26 (L [0x105e208b3234000c0020003]) (L [0x1]),L [0xa0bc3394671ccdd99b2333466380038004]]
private theorem th_p21_i3_p84 : checkPairCert (21) 0x100486180c100064004800 11 84 hUAList c_p21_i3_p84 = true := rfl
private def c_p21_i3_p86 : List CertTree := [L [0x42ac6d589eb0ad60eacdc2da45af8b1e1600280023a33029404780018004,0x27800040022456],L [0x6001122b1cd636ac67589eb11d65716a22c78580090008b8780008004,0xb8f06a10d33],L [0x60010001a45642ac7358dab19d6000a0010b190001000894780008004,0x5908b1e1633],L [0x23ca47848eed1d9a3ac2f785e780038004]]
private theorem th_p21_i3_p86 : checkPairCert (21) 0x500486180c100064004800 11 86 hUAList c_p21_i3_p86 = true := rfl
private def c_p21_i3_p95 : List CertTree := [L [0x3732117822780018004],L [0x3bbe737ccefa50b48168e2cd8580070008470800080045c66b8740010004,0x2e545c82b8c97162e1e237846ec0038004],L [0x2f845eccbd9179e000a0010e6f99df4a16902cd85800500085ef00008004,0x17d4],L [0x4da89b05359a6ac4d3c651cca1193c327664680050004]]
private theorem th_p21_i3_p95 : checkPairCert (21) 0x80500486180c100064004800 11 95 hUAList c_p21_i3_p95 = true := rfl
private def c_p21_i3_p96 : List CertTree := [L [0x15582a7400200040006d751ae135b36b64d679acd0aca158e2aec0048004,0x1ade0ac1],L [0x51645f5000100043bc0902c0010004],L [0x4d8466b0001000400069af0ceb19ca338e6704cdd99b2333466380048004,0x4da866740010004],L [0x89508d960002000894f128f1b56368e6d04d9d9b3336646c740048004,0x9550d8d0002]]
private theorem th_p21_i3_p96 : checkPairCert (21) 0x180500486180c100064004800 11 96 hUAList c_p21_i3_p96 = true := rfl
private def c_p21_i3 : List (List CertTree) := [c_p21_i3_p60,c_p21_i3_p65,c_p21_i3_p66,c_p21_i3_p71,c_p21_i3_p74,c_p21_i3_p84,c_p21_i3_p86,c_p21_i3_p95,c_p21_i3_p96]
private theorem th_p21_i3 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 11 [14,26,29,30,44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i3 = true := by
  unfold c_p21_i3
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i3_p96 ?_
  rfl

private def c_p21_i4_p60 : List CertTree := [L [0x5299a51d15642a680020004],B [0x32786c3800180044234000400217bc277840f0ec7000400083ac80008004,0x1d6600040021cbc] 59 (L [0x213b417800080020003]) (L [0x1]),L [0x4cdd96322c3a58680020004]]
private theorem th_p21_i4_p60 : checkPairCert (21) 0x180c100064004000 14 60 hUAList c_p21_i4_p60 = true := rfl
private def c_p21_i4_p65 : List CertTree := [L [0xbecc0008004],L [0x94780008004],L [0x11de239a1d763a780020004]]
private theorem th_p21_i4_p65 : checkPairCert (21) 0x2180c100064004000 14 65 hUAList c_p21_i4_p65 = true := rfl
private def c_p21_i4_p66 : List CertTree := [L [0x1820b02c05780aec0020004],B [0x27844108ec7000300082a680008004] 60 (L [0x2ab000080040004a0f12a125334a3a00100020003]) (L [0x0]),L [0x243b48343af00018004],L [0x4778000400213c23b1c00080020f3b1e583c680018004],B [0x72ec0008004] 60 (L [0x193c2c3400080020002338400040020003]) (L [0x0])]
private theorem th_p21_i4_p66 : checkPairCert (21) 0x6180c100064004000 14 66 hUAList c_p21_i4_p66 = true := rfl
private def c_p21_i4_p71 : List CertTree := [L [0x5f3c16cc0010004],L [0xa07940e8d3c1a6634b00028004],L [0x26bc4d3c3b040018004],L [0x40780008004],L [0x1dc23b6676b0ece97c12f785e780038004]]
private theorem th_p21_i4_p71 : checkPairCert (21) 0x86180c100064004000 14 71 hUAList c_p21_i4_p71 = true := rfl
private def c_p21_i4_p74 : List CertTree := [L [0x133026404780018004],L [0x8bc116622780018004],L [0x400112251cca36946728be513ca000c001075900010008a0780008004,0x1d780004002214a000200107610eb3],L [0x207840780010004],L [0x1061209e413458f00020004]]
private theorem th_p21_i4_p74 : checkPairCert (21) 0x486180c100064004000 14 74 hUAList c_p21_i4_p74 = true := rfl
private def c_p21_i4_p84 : List CertTree := [B [0x200010001baca026600080023ab27534051c0a10141027804780038004,0x32a8595076a300e5f1cac39447250e471c8438ec71c8e331c3c386870a8e,0x0] 29 (L [0x136a0001000804ec08e80020008b95120ea09d273a00100020003]) (B [0x3] 59 (B [0x82ecd9d938e00060011d5dae54000400100018002] 44 (L [0x24203d00000054007600b000700040010aeb000080045c5804b00010004,0x5682990d1e0973f000c0081d1fadbf568299051e09741000c0008003002f,0x567e99051e09741000c0135d20adbf567e98fd1df9741000c0121d1fadbf,0x568299051e0973f000c01d5d1fadbf568299051df9741000c0171d1fadbf,0x1d1fadbf]) (L [0x40010017812101e8000002a003b001c000c0042bbb20769a380018004,0x747eb6fd1df974200080171d20adbf477e000c0243a3f5b7e8f04ba10004,0x3a3f5b7e8f040018075])) (B [0x3] 44 (L [0x50584eb0d8700040008903800080044da80004002012c000200100018002,0x797eacfc0010048797eb70559f8003005e9904b9f800200400010003abac,0xacfc000804d]) (L [0x1]))),B [0x86551287238e421c7238cc700060008af1d5d92bac207840780028004,0x2c1c00040022bb3207600080020003579400040021d8e000200115e08001,0x3] 29 (L [0x907400080042f1c00040020003]) (L [0x1]),L [0x49cd00010008a0f1419a81e278e4f089e093b227584e740048004],L [0x1488490ecbe097bc2f645eb00030004]]
private theorem th_p21_i4_p84 : checkPairCert (21) 0x100486180c100064004000 14 84 hUAList c_p21_i4_p84 = true := rfl
private def c_p21_i4_p86 : List CertTree := [B [0x804f0099800200086d587ab0ad6691cc0380028004028404780010004,0xaf589eb288e421c7238cc70006] 84 (B [0x3b1c00380022447483a9038001800477a8eb59d653ab2753400140020003,0x3a546ea8bf511ea20d432a8595076a0d5411a8175016a280e] 59 (B [0x4ec0008004] 44 (L [0x1000bc09080f40000015802a003b0058003800280085c5804b00010004,0x2c7e0010024393f5b7e9508ba0963f000a0081c9fadbf2e8259040020002,0x5b7eacf8ba09641000a0135ca0adc1597c5cfcb2080050094e5056df9741,0x801ddc9fadbf2e7e59040020075727eb6fd1df17412c82001402e393f,0x727eb6fcba0963f]) (L [0x40018017812101e8000002b00540076003800200084d1c40380010004,0x597c5cfcb2080050094e5056df97412c7e0010024393f5b7e5d04b208004,0xeee4fd6df973f2c82001003ab93f5b7e8ef8ba09641000a0171ca0adc1,0x393f5b7e5d04b1f8004])) (B [0xb8380008004] 44 (L [0x90e5056e0963f000600bd2a0963f0004008000300072f5804b00010004,0x5cfc0008075567e0004026b9415b82b2fcb1f80040094e504b1f8002]) (L [0x94e504b1f80020090e5056e0963f000600bc00200074d1c40380010004,0x2e7e000403ab9415b82b2fcb1f8004]))) (L [0x0]),L [0x3a2c05780aec0018004],L [0x1b99b71e0b8416f00020004],L [0x5f3c350869e0d3b1a6634b00030004],L [0x5c78b8780010004],L [0x136126b34d3c58f00020004],L [0x25544a3c5ef00018004]]
private theorem th_p21_i4_p86 : checkPairCert (21) 0x500486180c100064004000 14 86 hUAList c_p21_i4_p86 = true := rfl
private def c_p21_i4_p95 : List CertTree := [L [0xb7800040023b9e773417500018004],L [0xacf158f16472c8458cc0028004],L [0x50666550ca39942327864680030004]]
private theorem th_p21_i4_p95 : checkPairCert (21) 0x80500486180c100064004000 14 95 hUAList c_p21_i4_p95 = true := rfl
private def c_p21_i4_p96 : List CertTree := [B [0x11c7000100082b040008004] 26 (B [0x18002] 44 (B [0x10aac000200100018002] 50 (L [0x8ab2000200100018002]) (L [0x2dcf00008004])) (B [0xdd080008004] 50 (L [0x8ab2000200100018002]) (L [0x2dcf00008004]))) (B [0x3] 44 (B [0x10aac000200100018002] 50 (L [0x8ab2000200100018002]) (L [0xdcf00008004])) (B [0xdd080008004] 50 (L [0x8ab2000200100018002]) (L [0xdcf00008004]))),B [0x238e00020011a6380010008000da6b349e693a35280020004] 44 (L [0x8002]) (B [0x3] 65 (L [0x2533398272f0da080040008000da60a560000400100018002]) (L [0x1])),B [0x11c7000100084f0400080045c3c4f280010004] 26 (B [] 84 (B [] 29 (B [0x2842333a82680018004000600089de139d000400100018002] 44 (B [] 51 (L [0x18a0ab3f4782000c0031cb34a3a00080020002366600040020002]) (L [0x6282acfd1e08003000c4eec0008004])) (L [0x567e8f04001800639669474001000400044eec00080040004b9080008004,0x3141])) (L [0x1])) (L [0x6638000800400047780cb016605734a26940d241a413400200020003])) (B [] 84 (L [0x286000020010001800242a87750cea19542ca800140020003]) (B [] 29 (L [0x9de139d000400100018002]) (L [0x1]))),B [0x5f800008004] 95 (L [0x57bead8158f0003000800095cd2b54000400100018002]) (B [0x3] 86 (L [0x9b812b023e048ac8558e6b1b5633ac0020002269e000200100018002]) (B [0x1641000200111c700010008ae780008004] 26 (B [0x3] 29 (L [0x398e72f0e4e80030008000d225241d000400100011d8e000200100018002,0x2c3a00040020003]) (B [] 74 (L [0x10004af2904d1647000600100018002]) (B [0x3] 50 (B [0x18002] 60 (L [0x1]) (L [0xcd900010008000c001280e2c6400080020003])) (B [] 60 (L [0x9af00008004000600095de199a000400100018002]) (B [] 51 (B [0x18002] 59 (L [0x1]) (L [0x193300020010001a88e2c6600080020003])) (B [] 59 (L [0xd9d80010008000d5dd991a000400100018002]) (L [0x1]))))))) (B [0x3] 29 (L [0x489490f120e800300080008ee39d8e000400100018002]) (B [0x591c0008004] 74 (L [0x200095e520e0000400100018002]) (B [] 50 (B [0x18002] 60 (L [0x1]) (L [0x0])) (B [] 60 (L [0x9af00008004000600095de19e0000400100018002]) (L [0x0]))))))),B [] 95 (L [0x28600002001000128df000200100018002]) (B [] 86 (L [0x51348f811ea23c2000800100018002]) (B [0x518200040020003] 26 (B [0x3] 30 (L [0x428e84ed087191e000800100018002]) (B [0x651c0008004] 74 (L [0x244a000200100011dd4000200100018002]) (B [] 44 (B [0x18002] 66 (L [0x1]) (L [0x335800040020002501c00040020003])) (B [] 66 (L [0x284200020010001199a000200100018002]) (L [0x1]))))) (L [0x3]))),B [0x19ca338e67040018004] 26 (B [0x3] 29 (L [0xcce80010008000941e210e000400100018002]) (L [0x1])) (B [0x3] 29 (L [0x141e210e000400100018002]) (L [0x1])),B [0x9a78da51b4736826c740028004] 26 (B [] 84 (L [0x1]) (L [0x1361210e3634000c0020003])) (B [] 84 (L [0x26d441c000080020003]) (L [0x1])),B [0x730400080044a8e94780010004] 26 (B [0x3] 29 (L [0x687eb6fd6608003000c9108000800400060008e5e1c9d000400100018002,0x0]) (L [0x1])) (B [0x3] 29 (L [0xe5e1c9d000400100018002]) (L [0x1])),L [0xa45f4894911d220a41e483a77580038004]]
private theorem th_p21_i4_p96 : checkPairCert (21) 0x180500486180c100064004000 14 96 hUAList c_p21_i4_p96 = true := rfl
private def c_p21_i4 : List (List CertTree) := [c_p21_i4_p60,c_p21_i4_p65,c_p21_i4_p66,c_p21_i4_p71,c_p21_i4_p74,c_p21_i4_p84,c_p21_i4_p86,c_p21_i4_p95,c_p21_i4_p96]
private theorem th_p21_i4 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 14 [26,29,30,44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i4 = true := by
  unfold c_p21_i4
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i4_p96 ?_
  rfl

private def c_p21_i5_p60 : List CertTree := [L [0x5f34b86908d00070008d2c80008004207822f0ccd0003000804780008004,0x5734a068d8d139a1d341c680038004696604b000100044a7882f0ede163c,0x10534000400223bc],B [0x4a340004002103c117866680018004] 59 (L [0x5f78becd7cf05ac000800100018002]) (B [0x882f0b1e2e1a57348e6908d1b1a273400200023033603c00080020003,0x16b000080045078766874d00030008000c2ce8001] 50 (L [0xab2000200118192b3c000400100018002]) (L [0x1])),L [0xab3315642ab00018004],L [0x2846904d1d9a36346668b0d139a000e0010001a43b485890740018004]]
private theorem th_p21_i5_p60 : checkPairCert (21) 0x180c100064000000 26 60 hUAList c_p21_i5_p60 = true := rfl
private def c_p21_i5_p65 : List CertTree := [L [0x160011b99b732000400114608ac10e821704ccd0005000804780008004,0x9e00010008d304ee09cc11e823b0580d2e1a57348468d8d139a],L [0x5734a26928d241a47348468ecd1c9a36346668c8d139a1e342a680070004,0x0],L [0xbecd7d908bc117622780028004],L [0x103c206440780018004],L [0x48827304ca0a39a42347668d8d199a2c344e6800500044d7646cc0010004,0x1]]
private theorem th_p21_i5_p65 : checkPairCert (21) 0x2180c100064000000 26 65 hUAList c_p21_i5_p65 = true := rfl
private def c_p21_i5_p66 : List CertTree := [L [0xc105819301d117822780028004],L [0xb8f17198abb15642ab00028004],L [0x253327644eb00018004]]
private theorem th_p21_i5_p66 : checkPairCert (21) 0x6180c100064000000 26 66 hUAList c_p21_i5_p66 = true := rfl
private def c_p21_i5_p71 : List CertTree := [L [0x8d31d823a8c7368e4f1c7a38ac7118e66680048004028404780010004,0x4f00998002],L [0xd6f1ad9b59e0b8417040028004],L [0x207840780010004]]
private theorem th_p21_i5_p71 : checkPairCert (21) 0x86180c100064000000 26 71 hUAList c_p21_i5_p71 = true := rfl
private def c_p21_i5_p74 : List CertTree := [L [0x39943d285652b9a51348468d8d199a273400280023bb3028404780018004,0x77780004002244a],L [0x2bc000200112251cca1594d268ccd000500080aec0008004],L [0x1594d2695cd211a33344e6800480040b82000400237336e3c16ec0018004,0xdcf02e1000200089128e650f4a],L [0x1ade359e0e841d040020004],L [0x2e3b5c583acc0018004],L [0x47088de11b3233c0010002244a3994a26940d211a413466680038004],L [0x2732908d209a3b346c680028004328464ec0010004]]
private theorem th_p21_i5_p74 : checkPairCert (21) 0x486180c100064000000 26 74 hUAList c_p21_i5_p74 = true := rfl
private def c_p21_i5_p84 : List CertTree := [B [0xad511ea0f541da8be680028004753c1d040010004] 29 (L [0x7576230845980040008a3508ea301d0006001046388bc000400100018002,0x41a87750b2a371d5c3aae7528ea41d423a66749ce8a9d6b3400340023aca,0x22680008004]) (B [0xe8e00040020003] 74 (L [0x1d0800080040004eb29d5935bc000600100018002]) (B [0x3] 44 (B [0x2154573400080020002] 66 (B [0x3] 50 (B [0x289a000200100018002] 51 (L [0x80020e6600040020002]) (L [0x2eaec0008004])) (B [0x3] 51 (L [0x80020e6600040020002]) (L [0x2eaec0008004]))) (L [0x100010eea00010008406839600020008eaec81e1033206400100020003,0x39340008002252c27580008002000332a8475181628ac50586cb0cd60aac,0x797ec4fc0010048797ecf0589f800300769904e9f800200400010003ae1a,0xc4fc000804d])) (B [0x3] 50 (B [0x289a000200100018002] 51 (L [0x80020e6600040020002]) (L [0x2eaec0008004])) (B [0x3] 51 (L [0x80020e6600040020002]) (L [0x2eaec0008004]))))),B [0xad511ea000200082b040008004] 44 (L [0x8002155800040020002]) (L [0x2dd080008004]),B [0x4728000800456a88f500010004] 30 (L [0x42a87350b2a2e1e573c947904f281a001000109e391bb000400100018002,0x4e680008004]) (B [0x3] 44 (B [0x211a000200100018002] 50 (B [0x18002] 60 (L [0x1]) (L [0x19b2000200100018002236400040020003])) (B [] 60 (L [0x141e00010008000c001303c000200100018002]) (L [0x1]))) (B [0x3] 65 (L [0x2001182080010008000d42a1954518267049e0a11a000c00100018002,0x39820004002251a]) (B [] 50 (B [0x18002] 60 (L [0x1]) (L [0x3033236400080020003])) (B [] 60 (L [0x8dd80010008000c001303c000200100018002]) (L [0x1]))))),B [0x11cd000100084f040008004] 44 (B [0x211a000200100018002] 66 (L [0x1]) (L [0xd9600010008000c0012e33275800080020003])) (B [] 66 (L [0x136100010008000c0012e42000200100018002]) (L [0x1])),B [0x11ea0001000859040008004] 74 (L [0x76680008004000600095e51647000400100018002]) (B [] 71 (L [0xaf1d2aa163c000600100018002]) (L [0x1])),B [0xa304ca5000200088f500008004] 30 (L [0x6d1cd9d991e000600100018002]) (L [0x1]),B [0x4734000400219ca338e67040018004] 29 (L [0x2842333a00080021b3c000200100018002]) (L [0x1]),B [0xd34f1b4736826c740020004] 44 (L [0x9b2c000200100018002]) (L [0x29b080008004])]
private theorem th_p21_i5_p84 : checkPairCert (21) 0x100486180c100064000000 26 84 hUAList c_p21_i5_p84 = true := rfl
private def c_p21_i5_p86 : List CertTree := [B [0x8eef000080041eac3b5856b349a5f3400140023bb2773c1d1c0018004,0x400115eb20d632aca0691cd00050008eeec3a5000200086759b8d0002,0xa35970d000200084f5908d161a00060010399871d] 84 (B [0x20010e6b11d674a823500020004483400040023bd475ac00080020003,0x1b56603400080022542] 44 (L [0x90e5059e09c3f000600ed2a09c3f0004008000300073b581cb00010004,0x74fc0008075627e0004026b9416782cafce1f80040094e504e1f8002]) (L [0x94e504e1f80020090e5059e09c3f000600ec00200074d3440680010004,0x3a7e000403ab9416782cafce1f8004])) (L [0x0]),L [0xe91dd1988ca117822ec0028004],L [0x95512a3a5424a7894c92961db33b3c76740048004]]
private theorem th_p21_i5_p86 : checkPairCert (21) 0x500486180c100064000000 26 86 hUAList c_p21_i5_p86 = true := rfl
private def c_p21_i5_p95 : List CertTree := [L [0x371e20a840f00018004],L [0x6b7600080021cdf33be597d58d00040008470800080046b66d6b00010004,0x23780004002000348bec0695cd289a5034946908d1b1a2734002400235d4,0x0],L [0x5c66b8b0cab194132786478003000442be777ce6fab9a5634a0680030004,0x172a19423276000c0020003]]
private theorem th_p21_i5_p95 : checkPairCert (21) 0x80500486180c100064000000 26 95 hUAList c_p21_i5_p95 = true := rfl
private def c_p21_i5_p96 : List CertTree := [L [0x172a19ac333a000c0022e425c78b8c8ceb19ca338266ec0038004],L [0x2ad5159dab32565873280028004]]
private theorem th_p21_i5_p96 : checkPairCert (21) 0x180500486180c100064000000 26 96 hUAList c_p21_i5_p96 = true := rfl
private def c_p21_i5 : List (List CertTree) := [c_p21_i5_p60,c_p21_i5_p65,c_p21_i5_p66,c_p21_i5_p71,c_p21_i5_p74,c_p21_i5_p84,c_p21_i5_p86,c_p21_i5_p95,c_p21_i5_p96]
private theorem th_p21_i5 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 26 [29,30,44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i5 = true := by
  unfold c_p21_i5
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i5_p96 ?_
  rfl

private def c_p21_i6_p60 : List CertTree := [L [0x5f78b8f135e20bc2f7840f069e0abc1178ac7520e800b00080ab00008004,0x2d2cc0008004],L [0x5c789af105e17bc237840f069e0abc1178ac7520e800c0008c0b00008004,0x1606600040022fbc],L [0x150663cb00010004],L [0x24eb00008004],L [0x139786c74001000441785ef00010004]]
private theorem th_p21_i6_p60 : checkPairCert (21) 0x180c100060000000 29 60 hUAList c_p21_i6_p60 = true := rfl
private def c_p21_i6_p65 : List CertTree := [L [0x373c6e660aec0018004],L [0x1d9d363a66740018004],L [0x477858ec0010004]]
private theorem th_p21_i6_p65 : checkPairCert (21) 0x2180c100060000000 29 65 hUAList c_p21_i6_p65 = true := rfl
private def c_p21_i6_p66 : List CertTree := [L [0x208494740010004],L [0x2f8494740010004],B [0x6c74000800447845f0928e800300083cec0008004] 60 (L [0x3cb000080040004acb14212833000600100018002]) (L [0x0]),L [0x9af00008004],L [0x487658f00010004],L [0x417866ec0010004]]
private theorem th_p21_i6_p66 : checkPairCert (21) 0x6180c100060000000 29 66 hUAList c_p21_i6_p66 = true := rfl
private def c_p21_i6_p71 : List CertTree := [L [0x4cc0008004],L [0x3b8e6d1cce390471e8e2b1d44ea41d273a2274005000405760ab00010004,0x7478e8cc0010004],L [0x1b9985c10b7816ec0020004],L [0x35bc6b66d6b00018004],L [0x565846f00010004],L [0x26c24d7859040018004]]
private theorem th_p21_i6_p71 : checkPairCert (21) 0x86180c100060000000 29 71 hUAList c_p21_i6_p71 = true := rfl
private def c_p21_i6_p74 : List CertTree := [L [0x33943d282e52b9d513a9074e4e9b1d1a3a2a74006800477660b080010004,0x15e00010008d3291e5214a],L [0x47947328ce511ca1e942b29a4ea89d483a347400500040e841d040010004,0x37476e78dccc0018004],L [0x22cc0008004],L [0x40cc0008004],L [0x1423a83c2c845904b198005000891291e51cca369467280028004]]
private theorem th_p21_i6_p74 : checkPairCert (21) 0x486180c100060000000 29 74 hUAList c_p21_i6_p74 = true := rfl
private def c_p21_i6_p84 : List CertTree := [B [0x513a90751cea11d333a003000200037594231c46108c1117822cc0030004,0x955106a1dd42ca8475180eab1d] 44 (B [0x17ce9b1d000400115d6282c2758000c0020003] 59 (L [0xe5d80010008b9500008004757622ec0010004]) (L [0xbea0001000840740008004])) (L [0x15ca800040020003]),L [0x49d600010008bf097de2fb327824eec0028004],L [0x3ba8947520ea39d423a001800217bb000200115e3abac2f825ef00020004,0xabca5766000800220d4]]
private theorem th_p21_i6_p84 : checkPairCert (21) 0x100486180c100060000000 29 84 hUAList c_p21_i6_p84 = true := rfl
private def c_p21_i6_p86 : List CertTree := [L [0x693ac07544ea41d423a667478e8a9d001c001046508c2117822cc0020004,0x3bd4000200115eb1cd636ac4f588eb3a1d],L [0x6a10d3c1a7634cc0020004],L [0x5c84b8f00010004],L [0x13651dc23b7876cc0020004],L [0x23bb4766835106520c2417882780038004]]
private theorem th_p21_i6_p86 : checkPairCert (21) 0x500486180c100060000000 29 86 hUAList c_p21_i6_p86 = true := rfl
private def c_p21_i6_p95 : List CertTree := [L [0x3bac1aa834f00018004],L [0x46f00008004],L [0x771cee11dbc3b6676b00028004],L [0x50ac8351063a0c2417882cc0030004],L [0x23d647a88f091de23b347588e780038004]]
private theorem th_p21_i6_p95 : checkPairCert (21) 0x80500486180c100060000000 29 95 hUAList c_p21_i6_p95 = true := rfl
private def c_p21_i6_p96 : List CertTree := [L [0xab604dc08f800018004],B [0x2b604dc08f80e70000400084f1c0008004] 30 (B [0x9aea13ca000400100018002] 44 (L [0xd6f0da113ac000600100018002]) (L [0x1])) (B [0x3] 84 (L [0x6ba800040020003]) (B [] 44 (L [0x9de13ac000400100018002]) (L [0x1]))),B [0x9a751ce80020008671c0008004] 44 (L [0x17de211d000400100018002]) (B [] 59 (L [0x99bb000200100018002]) (L [0x2bf080008004])),B [0x8f8134e80020008b8b00008004] 30 (B [0x1b4a000200100018002] 84 (L [0x2e54503c00080020003]) (L [0x1])) (B [0x3] 84 (L [0x42a80004002000250c000040020003]) (L [0x1])),B [0x3b8e0004002000356c09b811f00003000877500008004] 30 (B [0x2bca000200100018002] 44 (L [0x94f128e9dac000600100018002]) (L [0x1])) (B [0x3] 44 (L [0x129e251d000400100018002]) (B [] 51 (L [0x9db3000200100018002]) (L [0x2af280008004]))),L [0x41a8831c0010004]]
private theorem th_p21_i6_p96 : checkPairCert (21) 0x180500486180c100060000000 29 96 hUAList c_p21_i6_p96 = true := rfl
private def c_p21_i6 : List (List CertTree) := [c_p21_i6_p60,c_p21_i6_p65,c_p21_i6_p66,c_p21_i6_p71,c_p21_i6_p74,c_p21_i6_p84,c_p21_i6_p86,c_p21_i6_p95,c_p21_i6_p96]
private theorem th_p21_i6 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 29 [30,44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i6 = true := by
  unfold c_p21_i6
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i6_p96 ?_
  rfl

private def c_p21_i7_p60 : List CertTree := [L [0xa43b27644eb00018004]]
private theorem th_p21_i7_p60 : checkPairCert (21) 0x180c100040000000 30 60 hUAList c_p21_i7_p60 = true := rfl
private def c_p21_i7_p65 : List CertTree := [L [0xbec80008004],L [0x5776aec80010004],L [0x26bc4d764ec80018004],L [0x487690c80010004]]
private theorem th_p21_i7_p65 : checkPairCert (21) 0x2180c100040000000 30 65 hUAList c_p21_i7_p65 = true := rfl
private def c_p21_i7_p66 : List CertTree := [L [0x1820b03215782aec0020004]]
private theorem th_p21_i7_p66 : checkPairCert (21) 0x6180c100040000000 30 66 hUAList c_p21_i7_p66 = true := rfl
private def c_p21_i7_p71 : List CertTree := [L [0x75760ab00010004],L [0x15e0abac237846ec0020004],L [0x1220a42c327864ec0020004]]
private theorem th_p21_i7_p71 : checkPairCert (21) 0x86180c100040000000 30 71 hUAList c_p21_i7_p71 = true := rfl
private def c_p21_i7_p74 : List CertTree := [B [0x4d3c0004002000357949128e65194a503c8278bcf00070008c0c80008004,0x0] 44 (L [0x4001303b000200100018002]) (L [0x607600040020003]),B [0x4894732904f000300084ec80008004] 44 (B [0x18002] 59 (L [0x3d3f6c82bb040018006423c000400223ac000200100018002]) (L [0x1])) (L [0x567600040020003])]
private theorem th_p21_i7_p74 : checkPairCert (21) 0x486180c100040000000 30 74 hUAList c_p21_i7_p74 = true := rfl
private def c_p21_i7_p84 : List CertTree := [L [0x42a87750e6a1954503c947904f000b0008c0ed81613c727844ec80028004,0x156a89b5122a23d4],L [0xa8ca368e6d08da09b3b36646cb00038004]]
private theorem th_p21_i7_p84 : checkPairCert (21) 0x100486180c100040000000 30 84 hUAList c_p21_i7_p84 = true := rfl
private def c_p21_i7_p86 : List CertTree := [L [0xac715782aec0018004],L [0x2bc7327864ec0018004],L [0x2847397872b00018004]]
private theorem th_p21_i7_p86 : checkPairCert (21) 0x500486180c100040000000 30 86 hUAList c_p21_i7_p86 = true := rfl
private def c_p21_i7_p95 : List CertTree := [B [0x26df47beac780018004] 59 (L [0x50afabbb000400100018002]) (B [0x3] 60 (L [0x80021d7800040020002]) (L [0x0])),B [0x35d40002001136fa3df39beac7800200046b584f1c0010004] 50 (L [0x3664000400200030004d6f0ecf13b2000600100018002]) (L [0x1]),B [0x3056000200111efab1e4d3c000c0023047605865500018004] 59 (L [0x8002]) (B [0x3] 60 (L [0x993c000200100018002]) (L [0x0])),B [0xd99000100089a791cf00020008b8b00008004] 84 (L [0x106a00010008000c0012e5451be00080020003]) (L [0x1]),L [0x146b28b241a8831c0020004]]
private theorem th_p21_i7_p95 : checkPairCert (21) 0x80500486180c100040000000 30 95 hUAList c_p21_i7_p95 = true := rfl
private def c_p21_i7_p96 : List CertTree := [L [0xa37d46b21544294851d0a0a13b426484b00048004]]
private theorem th_p21_i7_p96 : checkPairCert (21) 0x180500486180c100040000000 30 96 hUAList c_p21_i7_p96 = true := rfl
private def c_p21_i7 : List (List CertTree) := [c_p21_i7_p60,c_p21_i7_p65,c_p21_i7_p66,c_p21_i7_p71,c_p21_i7_p74,c_p21_i7_p84,c_p21_i7_p86,c_p21_i7_p95,c_p21_i7_p96]
private theorem th_p21_i7 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 30 [44,50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i7 = true := by
  unfold c_p21_i7
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i7_p96 ?_
  rfl

private def c_p21_i8_p60 : List CertTree := [B [0x2e2c00020010c9e17bc207890b00020004] 59 (L [0xc0ed7de2fb3000600100018002]) (B [0x57589ab0e5600030008c0cc0008004] 50 (L [0x4ec80008004567800040020eb2000200100018002]) (L [0x1])),L [0x266c80008004]]
private theorem th_p21_i8_p60 : checkPairCert (21) 0x180c100000000000 44 60 hUAList c_p21_i8_p60 = true := rfl
private def c_p21_i8_p66 : List CertTree := [B [0x23c22f84d6b00018004] 50 (B [0x81e28b2000400100018002] 51 (L [0x80020e6600040020002]) (B [0x5f783cc80010004] 59 (L [0xabb00020011d5db732000400100018002]) (L [0x1]))) (L [0x15a110421e84000c0020003]),B [0x23c22f84beb00018004] 50 (B [0x516400040020002] 60 (L [0x1]) (L [0x0])) (L [0x1]),B [0x47845f080010004] 50 (L [0x8002]) (L [0xb8f00008004]),B [0x8f080008004] 50 (L [0x266c80008004]) (L [0xa0f00008004]),L [0x28f080008004]]
private theorem th_p21_i8_p66 : checkPairCert (21) 0x6180c100000000000 44 66 hUAList c_p21_i8_p66 = true := rfl
private def c_p21_i8_p71 : List CertTree := [L [0x508e5f1c8e3b4ac6058aeb1456242c425872b0d9619ac27583cb00078004,0x2fc7],L [0x37426e6634f00018004],L [0x6b78d6ec0010004],L [0x567664f00010004],L [0x26c24d7876cc0018004]]
private theorem th_p21_i8_p71 : checkPairCert (21) 0x86180c100000000000 44 71 hUAList c_p21_i8_p71 = true := rfl
private def c_p21_i8_p74 : List CertTree := [L [0x373c6e663b080018004],L [0x1042207840cc0018004],L [0x17c22f785ecc0018004],L [0x29b290a5242c475800100022842506476cc0018004]]
private theorem th_p21_i8_p74 : checkPairCert (21) 0x486180c100000000000 44 74 hUAList c_p21_i8_p74 = true := rfl
private def c_p21_i8_p84 : List CertTree := [B [0x5658a2b141623ac425866b000580040006eb288239042207840cc0028004,0x25543ba865518162bac] 59 (L [0x20010001afbb39764eec00180044da8000400217ac207600080020003,0x4c7e000c026c1bf7482cafd31f80040090b70531f8002005e00100039b2c,0x32bf000201720dfadc1]) (L [0x1]),L [0xb7426e784eec0018004],L [0x2bf080008004],L [0xae42397872ec0018004]]
private theorem th_p21_i8_p84 : checkPairCert (21) 0x100486180c100000000000 44 84 hUAList c_p21_i8_p84 = true := rfl
private def c_p21_i8_p86 : List CertTree := [B [0x6058aeb1456212c33580028002104200020011dd9104a207840cc0020004,0x5f580004002375639ac6d589eb34ac] 84 (B [0x50a88f50eea195423a800180022447485800080023bd475ac00080020003,0x3a54] 59 (L [0x40129ca0a53f00040121660a53f000400bc00300074d7640ec0010004,0x4c7e000403ab2bf00020171da0ba3f7282cb05660a53f000c0135da0a63f]) (L [0x60135da0a63f00040129ca0a53f0004012000200075c585eb00010004,0x131f800100eaed05d1fb941])) (L [0x0]),L [0x46f00008004],L [0x5c7876cc0010004]]
private theorem th_p21_i8_p86 : checkPairCert (21) 0x500486180c100000000000 44 86 hUAList c_p21_i8_p86 = true := rfl
private def c_p21_i8_p95 : List CertTree := [L [0x1b9d995632a864f00020004]]
private theorem th_p21_i8_p95 : checkPairCert (21) 0x80500486180c100000000000 44 95 hUAList c_p21_i8_p95 = true := rfl
private def c_p21_i8_p96 : List CertTree := [L [0x1ba3b73c33ac67500020004],L [0xd75000080044dc091817162b2c4758001400235bc6b766d1c0018004],L [0x5f8ebef17d9a15642a884c80030004],L [0x57a894ec00100040006af7d5eb2bc74a7894cc0028004]]
private theorem th_p21_i8_p96 : checkPairCert (21) 0x180500486180c100000000000 44 96 hUAList c_p21_i8_p96 = true := rfl
private def c_p21_i8 : List (List CertTree) := [c_p21_i8_p60,c_p21_i8_p66,c_p21_i8_p71,c_p21_i8_p74,c_p21_i8_p84,c_p21_i8_p86,c_p21_i8_p95,c_p21_i8_p96]
private theorem th_p21_i8 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 44 [50,51,59,60,65,66,71,74,84,86,95,96] c_p21_i8 = true := by
  unfold c_p21_i8
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p60 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i8_p96 ?_
  rfl

private def c_p21_i9_p60 : List CertTree := [L [0xba3c6b78bef0bde0ebc117840c80038004],L [0x15f785ef00010004],B [0x5ef00008004] 51 (L [0x8002]) (L [0x2aeec0008004])]
private theorem th_p21_i9_p60 : checkPairCert (21) 0x180c000000000000 50 60 hUAList c_p21_i9_p60 = true := rfl
private def c_p21_i9_p65 : List CertTree := [L [0x6e7834ec0010004],L [0xebc1d763acc0018004],B [0x1220a532000400114209cc13382a2c90990005000858ec0008004] 60 (L [0x400edd60b5bf000400d80020007366400040022e3c578200080020003,0x1c1f800100aeff05e9fbac100060135fe0b83f]) (L [0x0]),L [0x9af00008004]]
private theorem th_p21_i9_p65 : checkPairCert (21) 0x2180c000000000000 50 65 hUAList c_p21_i9_p65 = true := rfl
private def c_p21_i9_p66 : List CertTree := [L [0xb7424d847708b2111c21d84a2c80038004],L [0x567866ec0010004],L [0xa0f00008004]]
private theorem th_p21_i9_p66 : checkPairCert (21) 0x6180c000000000000 50 66 hUAList c_p21_i9_p66 = true := rfl
private def c_p21_i9_p74 : List CertTree := [L [0xeef00008004],L [0xec21d783acc0018004],L [0xdcf00008004],L [0x2842507882cc0018004]]
private theorem th_p21_i9_p74 : checkPairCert (21) 0x486180c000000000000 50 74 hUAList c_p21_i9_p74 = true := rfl
private def c_p21_i9_p84 : List CertTree := [L [0x127844f040010004],L [0x13b8200040022b544da891514190004000877080008004]]
private theorem th_p21_i9_p84 : checkPairCert (21) 0x100486180c000000000000 50 84 hUAList c_p21_i9_p84 = true := rfl
private def c_p21_i9_p86 : List CertTree := [L [0x17ca2f845ef00018004],L [0x5c7883500010004]]
private theorem th_p21_i9_p86 : checkPairCert (21) 0x500486180c000000000000 50 86 hUAList c_p21_i9_p86 = true := rfl
private def c_p21_i9_p95 : List CertTree := [L [0x1de13bc12fa85ef00020004],L [0x6ba877080010004],L [0x142a28425078a0cc0020004]]
private theorem th_p21_i9_p95 : checkPairCert (21) 0x80500486180c000000000000 50 95 hUAList c_p21_i9_p95 = true := rfl
private def c_p21_i9_p96 : List CertTree := [L [0xa6e04ac0b8c909900040008e9280008004],B [0xd73026e04ac084c8002000439a873280010004] 51 (L [0x8002]) (L [0x2730400080046e8400040020003]),L [0x1488200040022fc248a890ec0018004],B [0x2bca5782a1500018004] 51 (L [0x2a0cc0008004]) (L [0x2af7c0008004])]
private theorem th_p21_i9_p96 : checkPairCert (21) 0x180500486180c000000000000 50 96 hUAList c_p21_i9_p96 = true := rfl
private def c_p21_i9 : List (List CertTree) := [c_p21_i9_p60,c_p21_i9_p65,c_p21_i9_p66,c_p21_i9_p74,c_p21_i9_p84,c_p21_i9_p86,c_p21_i9_p95,c_p21_i9_p96]
private theorem th_p21_i9 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 50 [51,59,60,65,66,71,74,84,86,95,96] c_p21_i9 = true := by
  unfold c_p21_i9
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p66 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i9_p96 ?_
  rfl

private def c_p21_i10_p60 : List CertTree := []
private theorem th_p21_i10_p60 : checkPairCert (21) 0x1808000000000000 51 60 hUAList c_p21_i10_p60 = true := rfl
private def c_p21_i10_p65 : List CertTree := [L [0xc105720a8c136824f057d99db32f663acc0048004],L [0xaeec0008004]]
private theorem th_p21_i10_p65 : checkPairCert (21) 0x21808000000000000 51 65 hUAList c_p21_i10_p65 = true := rfl
private def c_p21_i10_p66 : List CertTree := [L [0x2af00008004]]
private theorem th_p21_i10_p66 : checkPairCert (21) 0x61808000000000000 51 66 hUAList c_p21_i10_p66 = true := rfl
private def c_p21_i10_p71 : List CertTree := [L [0x34f00008004],L [0x568472f00010004]]
private theorem th_p21_i10_p71 : checkPairCert (21) 0x861808000000000000 51 71 hUAList c_p21_i10_p71 = true := rfl
private def c_p21_i10_p74 : List CertTree := [B [0x8f28e6534b356665ecc0028004] 59 (B [0x579485293611642000800100018002] 60 (L [0x80021e7800040020002]) (L [0x0])) (B [0x26b32c6600080020003] 60 (L [0x80021e7800040020002]) (L [0x0])),L [0x51e51cca56665ecc0020004],B [0x4794accc0010004] 59 (L [0x285293612bbb000600100018002]) (B [0x4d6600040020003] 60 (L [0x8002327800040020002]) (L [0x0])),L [0x14d948f280010004]]
private theorem th_p21_i10_p74 : checkPairCert (21) 0x4861808000000000000 51 74 hUAList c_p21_i10_p74 = true := rfl
private def c_p21_i10_p84 : List CertTree := [L [0x6066becd5d9ab3350668ecced997b300220011d653ac175784f1c0020004,0x93c200020010001ae5451a89b512aa215441a87350caa35b3]]
private theorem th_p21_i10_p84 : checkPairCert (21) 0x1004861808000000000000 51 84 hUAList c_p21_i10_p84 = true := rfl
private def c_p21_i10_p86 : List CertTree := [L [0x32ac5959d19b7336966becd4199db3001400109e500010008eef00008004,0x3bd40002001106b1cd6],L [0xb8f00008004]]
private theorem th_p21_i10_p86 : checkPairCert (21) 0x5004861808000000000000 51 86 hUAList c_p21_i10_p86 = true := rfl
private def c_p21_i10_p95 : List CertTree := [L [0x536fb5b3696694cd0599db3000c0011d63bac132a865080020004],B [0xce5d80010008957c00080046e8473500010004] 60 (L [0x9cc7000200100018002397800040020002]) (L [0x0]),B [0x8f08000800460828f500010004] 60 (L [0x8002477800040020002]) (L [0x0])]
private theorem th_p21_i10_p95 : checkPairCert (21) 0x805004861808000000000000 51 95 hUAList c_p21_i10_p95 = true := rfl
private def c_p21_i10_p96 : List CertTree := [L [0x2bdf51aca35146528c75182a2ec0038004]]
private theorem th_p21_i10_p96 : checkPairCert (21) 0x1805004861808000000000000 51 96 hUAList c_p21_i10_p96 = true := rfl
private def c_p21_i10 : List (List CertTree) := [c_p21_i10_p60,c_p21_i10_p65,c_p21_i10_p66,c_p21_i10_p71,c_p21_i10_p74,c_p21_i10_p84,c_p21_i10_p86,c_p21_i10_p95,c_p21_i10_p96]
private theorem th_p21_i10 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 51 [59,60,65,66,71,74,84,86,95,96] c_p21_i10 = true := by
  unfold c_p21_i10
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i10_p96 ?_
  rfl

private def c_p21_i11_p60 : List CertTree := []
private theorem th_p21_i11_p60 : checkPairCert (21) 0x1800000000000000 59 60 hUAList c_p21_i11_p60 = true := rfl
private def c_p21_i11_p65 : List CertTree := [L [0x3af00008004],L [0x64f00008004],L [0x8ef00008004]]
private theorem th_p21_i11_p65 : checkPairCert (21) 0x21800000000000000 59 65 hUAList c_p21_i11_p65 = true := rfl
private def c_p21_i11_p66 : List CertTree := [B [0x6e84ad08b2110424d7672ec0030004] 60 (L [0x80021d7800040020002]) (L [0x0]),B [0x2b424d7672ec0018004] 60 (L [0x8002327800040020002]) (L [0x0])]
private theorem th_p21_i11_p66 : checkPairCert (21) 0x61800000000000000 59 66 hUAList c_p21_i11_p66 = true := rfl
private def c_p21_i11_p71 : List CertTree := [L [0x1ba3afc76976c0ed5dda8bb487684ece5d9b3b33765eec0060004],L [0xbf1d81dabbb517690ed09d9cbb367666ec0048004],L [0x82f00008004]]
private theorem th_p21_i11_p71 : checkPairCert (21) 0x861800000000000000 59 71 hUAList c_p21_i11_p71 = true := rfl
private def c_p21_i11_p74 : List CertTree := [L [0x778247080010004],L [0x59080008004],L [0x5f080008004]]
private theorem th_p21_i11_p74 : checkPairCert (21) 0x4861800000000000000 59 74 hUAList c_p21_i11_p74 = true := rfl
private def c_p21_i11_p84 : List CertTree := [L [0xbaca2f8e5f080018004],L [0x26d1c0008004]]
private theorem th_p21_i11_p84 : checkPairCert (21) 0x1004861800000000000000 59 84 hUAList c_p21_i11_p84 = true := rfl
private def c_p21_i11_p86 : List CertTree := [B [0x6e7600040022bd636acd2ed81da8bb427672eccdd800800085f080008004,0x0] 84 (L [0x47a88350caa26bb000c001121d80010008ef51d6b3aca758e00100020003,0x747ee504001805c7682b6fc001004a7282b2fc00100480008001dd2a2fd4,0x5b7e000403abb41]) (L [0x0]),L [0xe908c9e000200088558dab373b6976aeece5d8006000865500008004],L [0x23d447848ef00018004],L [0x95080008004]]
private theorem th_p21_i11_p86 : checkPairCert (21) 0x5004861800000000000000 59 86 hUAList c_p21_i11_p86 = true := rfl
private def c_p21_i11_p95 : List CertTree := [L [0x8ad7d46fa55f6b76d2ed81dae3b57768eec004800441ac83500010004,0x418e830905e0003]]
private theorem th_p21_i11_p95 : checkPairCert (21) 0x805004861800000000000000 59 95 hUAList c_p21_i11_p95 = true := rfl
private def c_p21_i11_p96 : List CertTree := [B [0x243b000200117302be04dc0958159d8005000873280008004] 60 (L [0x5ade2fbb000400100018002]) (B [0x3] 71 (L [0x8002]) (L [0xef500008004])),L [0xa156429485040018004],L [0x8d309a6080020008958171dabbb56769aec002800469ac8f280010004,0x521d8001],L [0xa8d65184a3040018004]]
private theorem th_p21_i11_p96 : checkPairCert (21) 0x1805004861800000000000000 59 96 hUAList c_p21_i11_p96 = true := rfl
private def c_p21_i11 : List (List CertTree) := [c_p21_i11_p60,c_p21_i11_p65,c_p21_i11_p66,c_p21_i11_p71,c_p21_i11_p74,c_p21_i11_p84,c_p21_i11_p86,c_p21_i11_p95,c_p21_i11_p96]
private theorem th_p21_i11 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 59 [60,65,66,71,74,84,86,95,96] c_p21_i11 = true := by
  unfold c_p21_i11
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i11_p96 ?_
  rfl

private def c_p21_i12_p65 : List CertTree := []
private theorem th_p21_i12_p65 : checkPairCert (21) 0x21000000000000000 60 65 hUAList c_p21_i12_p65 = true := rfl
private def c_p21_i12_p66 : List CertTree := [L [0x2784dcf1a5e2b3c50789af11de20bc3b7872f0bde163c237840f000b0004,0x17484d7097e12e424a849108da11942],L [0x2c1040008004]]
private theorem th_p21_i12_p66 : checkPairCert (21) 0x61000000000000000 60 66 hUAList c_p21_i12_p66 = true := rfl
private def c_p21_i12_p71 : List CertTree := []
private theorem th_p21_i12_p71 : checkPairCert (21) 0x861000000000000000 60 71 hUAList c_p21_i12_p71 = true := rfl
private def c_p21_i12_p74 : List CertTree := [L [0x3694dcf159e26bc48788ef105e1cbc33785ef0b1e000f00084f080008004,0x16b94b9295e5214a],L [0x277080008004]]
private theorem th_p21_i12_p74 : checkPairCert (21) 0x4861000000000000000 60 74 hUAList c_p21_i12_p74 = true := rfl
private def c_p21_i12_p84 : List CertTree := []
private theorem th_p21_i12_p84 : checkPairCert (21) 0x1004861000000000000000 60 84 hUAList c_p21_i12_p84 = true := rfl
private def c_p21_i12_p86 : List CertTree := [L [0x2eb280008004],B [0xe92800080043bacd2f171e26bc4a7884f105e00070008671c0008004] 66 (L [0x374200020010e5e19c2000400100018002]) (L [0x1]),L [0x147948f080010004]]
private theorem th_p21_i12_p86 : checkPairCert (21) 0x5004861000000000000000 60 86 hUAList c_p21_i12_p86 = true := rfl
private def c_p21_i12_p95 : List CertTree := [B [0x2bdf56be917dade2e3c4d7894f00038004] 86 (L [0x10ab00010008000c0013bd66ebe00080020003]) (L [0x1]),L [0x13bac77080010004],B [0xad7d2afa45f5c78aef135e0006000885580008004] 65 (L [0x34c10002001000123bc428200080020003]) (L [0x1]),L [0x169ac8f080010004],L [0x160aca1080010004]]
private theorem th_p21_i12_p95 : checkPairCert (21) 0x805004861000000000000000 60 95 hUAList c_p21_i12_p95 = true := rfl
private def c_p21_i12_p96 : List CertTree := [L [0xa44100020011a6b34c7698491280020004]]
private theorem th_p21_i12_p96 : checkPairCert (21) 0x1805004861000000000000000 60 96 hUAList c_p21_i12_p96 = true := rfl
private def c_p21_i12 : List (List CertTree) := [c_p21_i12_p65,c_p21_i12_p66,c_p21_i12_p71,c_p21_i12_p74,c_p21_i12_p84,c_p21_i12_p86,c_p21_i12_p95,c_p21_i12_p96]
private theorem th_p21_i12 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 60 [65,66,71,74,84,86,95,96] c_p21_i12 = true := by
  unfold c_p21_i12
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p65 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p66 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p71 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p86 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i12_p96 ?_
  rfl

private def c_p21_i13_p84 : List CertTree := [L [0x13394671c0010004],L [0x2951c0008004]]
private theorem th_p21_i13_p84 : checkPairCert (21) 0x1004860000000000000000 65 84 hUAList c_p21_i13_p84 = true := rfl
private def c_p21_i13_p95 : List CertTree := [L [0x8f500008004],L [0x6ba8951c0010004]]
private theorem th_p21_i13_p95 : checkPairCert (21) 0x805004860000000000000000 65 95 hUAList c_p21_i13_p95 = true := rfl
private def c_p21_i13_p96 : List CertTree := [L [0x74a885280010004],L [0x48a891280010004]]
private theorem th_p21_i13_p96 : checkPairCert (21) 0x1805004860000000000000000 65 96 hUAList c_p21_i13_p96 = true := rfl
private def c_p21_i13 : List (List CertTree) := [c_p21_i13_p84,c_p21_i13_p95,c_p21_i13_p96]
private theorem th_p21_i13 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 65 [66,71,74,84,86,95,96] c_p21_i13 = true := by
  unfold c_p21_i13
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i13_p84 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i13_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p21_i13_p96 ?_
  rfl

private def c_p21_i14 : List (List CertTree) := [[L [0x175946d1c0010004]],[L [0x2eb59ba134c25f84a1092a123c241847708004800436946d1c0010004],L [0x73280008004]],[L [0x48ac91500010004]],[]]
private theorem th_p21_i14 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 66 [71,74,84,86,95,96] c_p21_i14 = true := rfl

private def c_p21_i15 : List (List CertTree) := [[],[L [0x2eb5942b2156748ed31d5e3a6c74a8e911d063800a0008ef280008004]],[L [0xd7500008004]],[L [0xd7500008004]]]
private theorem th_p21_i15 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 71 [74,84,86,95,96] c_p21_i15 = true := rfl

private def c_p21_i16 : List (List CertTree) := [[],[],[]]
private theorem th_p21_i16 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 74 [84,86,95,96] c_p21_i16 = true := rfl

private def c_p21_i17 : List (List CertTree) := [[],[],[]]
private theorem th_p21_i17 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 84 [86,95,96] c_p21_i17 = true := rfl

private def c_p21_i18 : List (List CertTree) := []
private theorem th_p21_i18 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 86 [95,96] c_p21_i18 = true := rfl

private def c_p21_i19 : List (List CertTree) := []
private theorem th_p21_i19 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 95 [96] c_p21_i19 = true := rfl

private def c_p21_i20 : List (List CertTree) := []
private theorem th_p21_i20 : checkHp0Cert (21) 0x180500486180c100064004a21 hUAList 96 [] c_p21_i20 = true := rfl

theorem verify_hs_p21 : ∃ c, checkForSCert (21) c = true := by
  refine ⟨[c_p21_i0,c_p21_i1,c_p21_i2,c_p21_i3,c_p21_i4,c_p21_i5,c_p21_i6,c_p21_i7,c_p21_i8,c_p21_i9,c_p21_i10,c_p21_i11,c_p21_i12,c_p21_i13,c_p21_i14,c_p21_i15,c_p21_i16,c_p21_i17,c_p21_i18,c_p21_i19,c_p21_i20], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(21))) = 0x180500486180c100064004a21 := rfl
  have hA : (Nat.land 0x180500486180c100064004a21 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x180500486180c100064004a21 = [0,5,9,11,14,26,29,30,44,50,51,59,60,65,66,71,74,84,86,95,96] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_p21_i0 ?_
  refine checkForSCertLoop_cons th_p21_i1 ?_
  refine checkForSCertLoop_cons th_p21_i2 ?_
  refine checkForSCertLoop_cons th_p21_i3 ?_
  refine checkForSCertLoop_cons th_p21_i4 ?_
  refine checkForSCertLoop_cons th_p21_i5 ?_
  refine checkForSCertLoop_cons th_p21_i6 ?_
  refine checkForSCertLoop_cons th_p21_i7 ?_
  refine checkForSCertLoop_cons th_p21_i8 ?_
  refine checkForSCertLoop_cons th_p21_i9 ?_
  refine checkForSCertLoop_cons th_p21_i10 ?_
  refine checkForSCertLoop_cons th_p21_i11 ?_
  refine checkForSCertLoop_cons th_p21_i12 ?_
  refine checkForSCertLoop_cons th_p21_i13 ?_
  refine checkForSCertLoop_cons th_p21_i14 ?_
  refine checkForSCertLoop_cons th_p21_i15 ?_
  refine checkForSCertLoop_cons th_p21_i16 ?_
  refine checkForSCertLoop_cons th_p21_i17 ?_
  refine checkForSCertLoop_cons th_p21_i18 ?_
  refine checkForSCertLoop_cons th_p21_i19 ?_
  refine checkForSCertLoop_cons th_p21_i20 ?_
  rfl

private def c_p48_i0_p9 : List CertTree := []
private theorem th_p48_i0_p9 : checkPairCert (48) 0x204 2 9 hUAList c_p48_i0_p9 = true := rfl
private def c_p48_i0_p11 : List CertTree := []
private theorem th_p48_i0_p11 : checkPairCert (48) 0xa04 2 11 hUAList c_p48_i0_p11 = true := rfl
private def c_p48_i0_p17 : List CertTree := []
private theorem th_p48_i0_p17 : checkPairCert (48) 0x20a04 2 17 hUAList c_p48_i0_p17 = true := rfl
private def c_p48_i0_p24 : List CertTree := [B [0x10181d305e080018004] 11 (L [0x797e000800d0004000e4e0800080042c303c2c0010004111600040020003,0x433f000200b251fc33f0004009e51fc5c1867e000c011c141]) (L [0x1]),L [0x23c2c0008004]]
private theorem th_p48_i0_p24 : checkPairCert (48) 0x1020a04 2 24 hUAList c_p48_i0_p24 = true := rfl
private def c_p48_i0_p26 : List CertTree := [L [0x39046c08cc113821e042a080030004],L [0x272688cd0f1a360466085410006000822240008004]]
private theorem th_p48_i0_p26 : checkPairCert (48) 0x5020a04 2 26 hUAList c_p48_i0_p26 = true := rfl
private def c_p48_i0_p29 : List CertTree := [L [0xa440008004],L [0x38480010008822c0008004],L [0x178b203040240018004]]
private theorem th_p48_i0_p29 : checkPairCert (48) 0x25020a04 2 29 hUAList c_p48_i0_p29 = true := rfl
private def c_p48_i0_p32 : List CertTree := [L [0x4d120a600010004],L [0xb3016240010004],B [0xf201d406c08cc10004000882240008004] 26 (L [0x44c000100087268b01000200088268ed01d8b000600100018002]) (B [0x3] 24 (B [0x270400040022098394000080020003] 11 (L [0x4f17061e0b8bf0006008dea0b8bf0004006800300073916222c0010004,0xf2fc00080398b830f060dfb8bf000800be19f800100590f05c5f8002]) (L [0x5f0f05c5f8002004f17061e0b8bf0006008c00200071a3058080010004,0x797e000401cc5c1878306fdc5f8004])) (L [0x0])),L [0x8c4800100084e0800080042f3046680010004]]
private theorem th_p48_i0_p32 : checkPairCert (48) 0x125020a04 2 32 hUAList c_p48_i0_p32 = true := rfl
private def c_p48_i0_p39 : List CertTree := [B [0x1d4e66080010004483422740010004] 9 (L [0x12f1258246849002000800100018002]) (L [0x0]),L [0x9c9d00020010b138001000872680008004],L [0x12c0400040021b1d00020010bd38001000846680008004]]
private theorem th_p48_i0_p39 : checkPairCert (48) 0x8125020a04 2 39 hUAList c_p48_i0_p39 = true := rfl
private def c_p48_i0_p44 : List CertTree := [L [0x1a5890091c1210239046c08cc1138215040028002281a50161c600018004,0x18f2c],B [0x1a580004002088b000200108160f2c47048408cc1000500089a240008004,0x0] 39 (L [0x4d4e90b120d2418000800100018002]) (B [0x360400040020003] 32 (B [0x3] 26 (L [0x1d300004002269a413422680018004]) (B [0x7608000800441583a800010004] 24 (L [0x657e0008013c1c1657e00080118006000e72800008004233022600010004,0x8382eefd95f80030076f2fc00080398f82f6fde5fbbc1717e0014017bdc1,0xe2fc0008041]) (L [0x0]))) (B [0x9a680008004] 24 (L [0x657e000c0118004000e8260bcc0e9800060010001a698395800080020003,0x11705ee0bbbf657e001001dbcbf000200e5ee0b2bf0004009e2e0bdc1]) (L [0x0]))),L [0x769ced01d983b1246680028004]]
private theorem th_p48_i0_p44 : checkPairCert (48) 0x108125020a04 2 44 hUAList c_p48_i0_p44 = true := rfl
private def c_p48_i0_p47 : List CertTree := [L [0xa600008004],L [0xb3a16600010004],L [0x485e0004002088900020010797a5024204660854100050008a0680008004,0x44c0001000872bcd8100020008229c0008004],L [0x473034740010004],L [0x4e579b02330458089c100050008406000080044134822c0010004]]
private theorem th_p48_i0_p47 : checkPairCert (48) 0x908125020a04 2 47 hUAList c_p48_i0_p47 = true := rfl
private def c_p48_i0_p57 : List CertTree := [L [0x605ec0802d605a70b3a16600030004],L [0x1593ab1a56302abc5560aa0153a2a440040004],L [0x5158a29d45028911a3a34600030004],L [0x1353a6984d223cbc7960f201e343c2c0040004]]
private theorem th_p48_i0_p57 : checkPairCert (48) 0x200908125020a04 2 57 hUAList c_p48_i0_p57 = true := rfl
private def c_p48_i0_p59 : List CertTree := [L [0x1a76ae09581288248048e090811b0233042a0800580045f341c9c0010004,0x718000200100018f3b],B [0xf3b47048408cc10004000822680008004] 47 (L [0x1717a502114e227400200040004a0ed2178eaf000600100018002]) (B [] 39 (L [0xb89d70c243b000600100018002]) (B [0x360400040020003] 24 (B [0x140c26982c30406074c00050008000c9ce93821130000c0020003] 32 (L [0x5ed90559f8002004efcfde5fb4410006008c0030007234022800010004,0x3f3f797e000802538bf00020105e5f80010072e90559f8002]) (L [0x72d90559f8002004efcfde5fb4410006008c002000741045e080010004,0x1f9fbcbf00040129e5f8001])) (L [0x0]))),L [0x281a1d4e3a600018004],B [0x640240008004420466080010004] 47 (L [0x413458bc80c00030008000905da0a7000400100018002]) (B [0x9a680008004] 17 (B [0x18002] 44 (B [0x3] 39 (L [0x400d9f20bdc1657e000c0118004000e000d34c1cac3922000c0020003,0xf905ee0b43f657e00100253cbf000200e5ee0b2bf]) (L [0x203000040020003])) (L [0x2f0400040020003])) (L [0x26a7203000080020003])),L [0xa5394a1246bc0018004],L [0x826904c162f2c4e58240028004]]
private theorem th_p48_i0_p59 : checkPairCert (48) 0xa00908125020a04 2 59 hUAList c_p48_i0_p59 = true := rfl
private def c_p48_i0_p71 : List CertTree := [L [0xe861d0882bb05720a9c0028004],L [0x6e30169c0010004],L [0x510490090811c82360466089c10a8200180011acc358b0e721c9c0020004,0x3208e3d1d8012b82],L [0x5f3034440010004],L [0x75c8ea71d303a440020004],L [0x159c91a72330000c0021b4742047208cc100040008ac440008004],L [0x589cb10161800060010001a68b2c7258240018004],L [0x3b047208d81000500085e9c00080044a40946128897bb2f725e2c0030004,0x50812082]]
private theorem th_p48_i0_p71 : checkPairCert (48) 0x800a00908125020a04 2 71 hUAList c_p48_i0_p71 = true := rfl
private def c_p48_i0 : List (List CertTree) := [c_p48_i0_p9,c_p48_i0_p11,c_p48_i0_p17,c_p48_i0_p24,c_p48_i0_p26,c_p48_i0_p29,c_p48_i0_p32,c_p48_i0_p39,c_p48_i0_p44,c_p48_i0_p47,c_p48_i0_p57,c_p48_i0_p59,c_p48_i0_p71]
private theorem th_p48_i0 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 2 [9,11,17,24,26,29,32,39,44,47,57,59,71] c_p48_i0 = true := by
  unfold c_p48_i0
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p9 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p11 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p17 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p24 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p32 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p39 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p47 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i0_p71 ?_
  rfl

private def c_p48_i1_p11 : List CertTree := []
private theorem th_p48_i1_p11 : checkPairCert (48) 0xa00 9 11 hUAList c_p48_i1_p11 = true := rfl
private def c_p48_i1_p17 : List CertTree := [L [0x23c2c0008004]]
private theorem th_p48_i1_p17 : checkPairCert (48) 0x20a00 9 17 hUAList c_p48_i1_p17 = true := rfl
private def c_p48_i1_p24 : List CertTree := [L [0x133223c2c0010004]]
private theorem th_p48_i1_p24 : checkPairCert (48) 0x1020a00 9 24 hUAList c_p48_i1_p24 = true := rfl
private def c_p48_i1_p26 : List CertTree := []
private theorem th_p48_i1_p26 : checkPairCert (48) 0x5020a00 9 26 hUAList c_p48_i1_p26 = true := rfl
private def c_p48_i1_p29 : List CertTree := [L [0x9b1a362240600018004],L [0x979a27304e440018004]]
private theorem th_p48_i1_p29 : checkPairCert (48) 0x25020a00 9 29 hUAList c_p48_i1_p29 = true := rfl
private def c_p48_i1_p32 : List CertTree := [L [0x51408480cd016201d401681344a50947128224bc48d0915121c240070004,0x1],L [0x290680008004],L [0x99a02c405e240018004],L [0x26680b048002000846680008004],L [0x264749cd0002000858800008004]]
private theorem th_p48_i1_p32 : checkPairCert (48) 0x125020a00 9 32 hUAList c_p48_i1_p32 = true := rfl
private def c_p48_i1_p39 : List CertTree := [L [0x99a732125e240018004000684810888f1d1e343c2c0028004]]
private theorem th_p48_i1_p39 : checkPairCert (48) 0x8125020a00 9 39 hUAList c_p48_i1_p39 = true := rfl
private def c_p48_i1_p44 : List CertTree := [B [0x4eb081626894a127624684800600080a680008004] 24 (L [0x8002]) (L [0x2c0740008004]),B [0x275840b0ec4800300081c680008004] 24 (L [0x80020e3000040020002]) (L [0x2ae740008004]),B [0x13ac3b120008002000315342a440010004] 24 (L [0x8002]) (L [0x2a0740008004]),L [0x28e9d1d023911e343c2c0028004],B [0x424046680010004] 24 (L [0x246600008004]) (L [0x284740008004])]
private theorem th_p48_i1_p44 : checkPairCert (48) 0x108125020a00 9 44 hUAList c_p48_i1_p44 = true := rfl
private def c_p48_i1_p47 : List CertTree := [B [0x3b5e66bc8d7a389421258240030004573422740010004] 24 (L [0x8002113000040020002]) (L [0x2ae800008004]),B [0x212f335e58bc8d7800400083c2c0008004] 44 (L [0x4eb0000800441123c7400100044a5894611d3a3a0472200140020003]) (L [0x276bc00080041e3a00040020003]),L [0x290740008004],B [0x273a4e680010004] 24 (L [0x24e600008004]) (L [0x282800008004])]
private theorem th_p48_i1_p47 : checkPairCert (48) 0x908125020a00 9 47 hUAList c_p48_i1_p47 = true := rfl
private def c_p48_i1_p59 : List CertTree := [L [0x4bdd903b4a12342400200046940d2680010004],B [0x1b0900020010bdda50900040010001af9a15402a440018004] 24 (L [0x8002]) (L [0x2beb00008004]),B [0x6c24000800447765eec00100045740ae680010004] 24 (L [0x80021d3000040020002]) (L [0x2aeb00008004]),B [0x3612000400217bb00020010001ab2f56403c680018004] 24 (B [0x18002] 29 (L [0x8f1d000200100018002]) (L [0x2ac9c0008004])) (B [] 44 (L [0x3c740008004000600091dda3a7000400100018002]) (B [0x3] 29 (L [0x8f1d000200100018002]) (L [0x2ac9c0008004]))),B [0x6c2400080045140a2680010004] 24 (B [0x18002] 44 (L [0x1]) (L [0x11705ddfb44100060018001289d233000080020003])) (B [] 44 (L [0x8b7eef05a208003000c469c000800400060009456213b000400100018002,0x0]) (L [0x1])),B [] 17 (L [0x269a2f305e249d79391000a00100018002]) (B [0x3] 47 (L [0x417664ed217a12f335e58bc0030004413400040020003]) (L [0x26c2400080044d409a680010004])),B [0x423464800010004] 24 (B [] 44 (L [0x1]) (L [0x219fbc3f7782000c003209d323000080020003])) (B [] 44 (L [0x8682f1040010006324e0004002212c337600080020003]) (L [0x1]))]
private theorem th_p48_i1_p59 : checkPairCert (48) 0xa00908125020a00 9 59 hUAList c_p48_i1_p59 = true := rfl
private def c_p48_i1_p71 : List CertTree := [L [0x17576169c2cc00030008eab1d503a9d753416bc0028004],L [0xb5ac154e000800200036b3ad669acc0aaf15402a440030004],L [0x480c00010008c0bd813b01d603440b00028004],L [0x151585e9c0010004],L [0x2831c0008004000666bccd399a0333466440028004]]
private theorem th_p48_i1_p71 : checkPairCert (48) 0x800a00908125020a00 9 71 hUAList c_p48_i1_p71 = true := rfl
private def c_p48_i1 : List (List CertTree) := [c_p48_i1_p11,c_p48_i1_p17,c_p48_i1_p24,c_p48_i1_p26,c_p48_i1_p29,c_p48_i1_p32,c_p48_i1_p39,c_p48_i1_p44,c_p48_i1_p47,c_p48_i1_p59,c_p48_i1_p71]
private theorem th_p48_i1 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 9 [11,17,24,26,29,32,39,44,47,57,59,71] c_p48_i1 = true := by
  unfold c_p48_i1
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p11 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p17 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p24 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p32 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p39 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p47 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i1_p71 ?_
  rfl

private def c_p48_i2_p24 : List CertTree := [B [0x5e600008004] 17 (L [0x8000ccc88e91000400109c580010008646000080041a2200040020003,0x600b255fc7c1897f04fc0020027888304fc00100200008001c8c88001,0x225f800100652afe220c13f]) (L [0x1]),L [0x4748800100085e600008004]]
private theorem th_p48_i2_p24 : checkPairCert (48) 0x1020800 11 24 hUAList c_p48_i2_p24 = true := rfl
private def c_p48_i2_p26 : List CertTree := []
private theorem th_p48_i2_p26 : checkPairCert (48) 0x5020800 11 26 hUAList c_p48_i2_p26 = true := rfl
private def c_p48_i2_p29 : List CertTree := [L [0x5630ac440010004],L [0x11cc0001000866749ce901d1a3a822cd85990b2f163c2c0048004]]
private theorem th_p48_i2_p29 : checkPairCert (48) 0x25020800 11 29 hUAList c_p48_i2_p29 = true := rfl
private def c_p48_i2_p32 : List CertTree := [L [0x1c600008004],L [0x51d0212036403a80cc5990b1e162a2c0040004],B [0x8d01b0b3316642c0020004] 24 (L [0x600b21e0bd3f0004009c0020007271600040022098394000080020003,0x827e000401cca418c7f0f05e9f8004005f29061e0bd3f]) (L [0x0])]
private theorem th_p48_i2_p32 : checkPairCert (48) 0x125020800 11 32 hUAList c_p48_i2_p32 = true := rfl
private def c_p48_i2_p39 : List CertTree := [L [0x2c0740008004],L [0x51d38ea741163c2c00200040006a2800008004],L [0x26c800008004]]
private theorem th_p48_i2_p39 : checkPairCert (48) 0x8125020800 11 39 hUAList c_p48_i2_p39 = true := rfl
private def c_p48_i2_p44 : List CertTree := [L [0x1593ab1800040011216280b27163c2c0020004],L [0x4d300004002000348584e2c0010004],L [0x4a303a800010004],L [0x23a747308e440018004]]
private theorem th_p48_i2_p44 : checkPairCert (48) 0x108125020800 11 44 hUAList c_p48_i2_p44 = true := rfl
private def c_p48_i2_p47 : List CertTree := [L [0x240b4216722cd85998b27163c2c0038004],L [0x20010e579b2f000400106938001000890bd09799af41163c2c0028004,0xd18],L [0x1d3000080021b2f335e4ebd205a10b4116722c00380041d4e3a440010004,0x26ac],L [0x94600008004],L [0x3616662c0010004]]
private theorem th_p48_i2_p47 : checkPairCert (48) 0x908125020800 11 47 hUAList c_p48_i2_p47 = true := rfl
private def c_p48_i2_p57 : List CertTree := [B [0x94e51c5800200082a800008004] 24 (B [0xb1c97ac000400100018002] 29 (L [0x40010a9d000200100018002]) (L [0x2be9c0008004])) (L [0x0]),B [0x1d22000400225392f72a02c0018004] 47 (L [0xcd780010008822c0008004575e00040020003]) (B [0x8e2c0008004] 24 (L [0x475000010008000cd96162c000400100018002]) (L [0x0])),L [0x23c800008004],B [0xbdc80010008a2800008004] 47 (L [0xa2b144ea3a7473000100020003]) (B [0x3] 24 (B [0x1b0b000200100018002] 26 (L [0x822c00080044234000400219180002001134d199a2734000c0020003]) (L [0x1])) (L [0x0])),L [0x14d404e680010004],B [0x64800008004] 24 (B [0x3] 26 (L [0x66680008004411600040020003]) (L [0x1])) (L [0x0])]
private theorem th_p48_i2_p57 : checkPairCert (48) 0x200908125020800 11 57 hUAList c_p48_i2_p57 = true := rfl
private def c_p48_i2_p71 : List CertTree := [L [0xe581c9c0010004],L [0x2fa75f40be740018004],L [0xace4b1796202c3058440028004563aac680010004],L [0xa0e5413a81d325e64b00028004]]
private theorem th_p48_i2_p71 : checkPairCert (48) 0x800a00908125020800 11 71 hUAList c_p48_i2_p71 = true := rfl
private def c_p48_i2 : List (List CertTree) := [c_p48_i2_p24,c_p48_i2_p26,c_p48_i2_p29,c_p48_i2_p32,c_p48_i2_p39,c_p48_i2_p44,c_p48_i2_p47,c_p48_i2_p57,c_p48_i2_p71]
private theorem th_p48_i2 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 11 [17,24,26,29,32,39,44,47,57,59,71] c_p48_i2 = true := by
  unfold c_p48_i2
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p24 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p32 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p39 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p47 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p57 ?_
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i2_p71 ?_
  rfl

private def c_p48_i3_p24 : List CertTree := []
private theorem th_p48_i3_p24 : checkPairCert (48) 0x1020000 17 24 hUAList c_p48_i3_p24 = true := rfl
private def c_p48_i3_p26 : List CertTree := [L [0x9c9a233466440018004]]
private theorem th_p48_i3_p26 : checkPairCert (48) 0x5020000 17 26 hUAList c_p48_i3_p26 = true := rfl
private def c_p48_i3_p29 : List CertTree := [L [0xb8600008004],L [0x76600008004]]
private theorem th_p48_i3_p29 : checkPairCert (48) 0x25020000 17 29 hUAList c_p48_i3_p29 = true := rfl
private def c_p48_i3_p32 : List CertTree := [L [0x5f3004680010004],L [0xa600008004]]
private theorem th_p48_i3_p32 : checkPairCert (48) 0x125020000 17 32 hUAList c_p48_i3_p32 = true := rfl
private def c_p48_i3_p39 : List CertTree := [B [0x393a5e680010004] 24 (L [0x25e600008004]) (L [0x0])]
private theorem th_p48_i3_p39 : checkPairCert (48) 0x8125020000 17 39 hUAList c_p48_i3_p39 = true := rfl
private def c_p48_i3_p44 : List CertTree := [L [0x4680008004],L [0x8000cd960f2c5722ac45448a4114222664454880090008be680008004,0x72449c88002],B [0x17ac47228444cc8800400089a680008004] 39 (L [0x9a9d2162418000600100018002]) (B [0x365800040020003] 24 (L [0x4009c00200074a3046600010004325800040021391203000080020003,0x235fc43f000400ee21f800100731afe21fc341000600c9ee0ba3f]) (L [0x0])),L [0x1c91362266440018004]]
private theorem th_p48_i3_p44 : checkPairCert (48) 0x108125020000 17 44 hUAList c_p48_i3_p44 = true := rfl
private def c_p48_i3_p47 : List CertTree := [L [0x6e30049c0010004],L [0xa740008004],L [0x42227644e489b11332258440030004],L [0x395e6cbc0010004204e0004002242f47228444cc880040008a0680008004,0x40600008004],L [0x694bced79b2f275e90451c8a11139226644b08800a0008469c0008004,0x64440008004]]
private theorem th_p48_i3_p47 : checkPairCert (48) 0x908125020000 17 47 hUAList c_p48_i3_p47 = true := rfl
private def c_p48_i3_p57 : List CertTree := [L [0x1d5002ac054e0a740020004],L [0xc0bd810301d1a58349c0028004],L [0xb89c7978f201e3a3c680028004],L [0x575eaeb00010004]]
private theorem th_p48_i3_p57 : checkPairCert (48) 0x200908125020000 17 57 hUAList c_p48_i3_p57 = true := rfl
private def c_p48_i3_p59 : List CertTree := [L [0x77300a9c0010004],L [0x646ed808ab915122904508899911e222a4400480046e341c9c0010004,0x1c9136224e440018004],L [0x3a9c0008004],B [0x289147228444cc880040008b8680008004] 24 (L [0x2c306c440028004395e64ec0010004273a4e448139018000800100018002,0x200e621fbf3f7782000c0193641657e00080138004000ea06134c1798,0x443f7e7e0008025443f]) (L [0x0]),L [0xa41147228444cc880040008a0680008004],B [0x1088800100089a680008004] 24 (L [0x400da21fbf3f7782000c0190004000e000d3501b112f30000c0020003,0x443f7e7e0008025443f000200e5ee0ba3f]) (L [0x0]),L [0x1422272440010004000694e40008004]]
private theorem th_p48_i3_p59 : checkPairCert (48) 0xa00908125020000 17 59 hUAList c_p48_i3_p59 = true := rfl
private def c_p48_i3_p71 : List CertTree := [L [0x349c0008004],L [0xeaf1d4e3a800018004],L [0x200100019b47512290450889c91332200180022e1a2c7258800018004,0x1627],L [0x2b39565e649c001800400068444e4880020008ac800008004],L [0x4d3476e4ed79da73b4076600030004]]
private theorem th_p48_i3_p71 : checkPairCert (48) 0x800a00908125020000 17 71 hUAList c_p48_i3_p71 = true := rfl
private def c_p48_i3 : List (List CertTree) := [c_p48_i3_p24,c_p48_i3_p26,c_p48_i3_p29,c_p48_i3_p32,c_p48_i3_p39,c_p48_i3_p44,c_p48_i3_p47,c_p48_i3_p57,c_p48_i3_p59,c_p48_i3_p71]
private theorem th_p48_i3 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 17 [24,26,29,32,39,44,47,57,59,71] c_p48_i3 = true := by
  unfold c_p48_i3
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p24 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p32 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p39 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p47 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i3_p71 ?_
  rfl

private def c_p48_i4_p26 : List CertTree := []
private theorem th_p48_i4_p26 : checkPairCert (48) 0x5000000 24 26 hUAList c_p48_i4_p26 = true := rfl
private def c_p48_i4_p29 : List CertTree := [L [0x23c680008004]]
private theorem th_p48_i4_p29 : checkPairCert (48) 0x25000000 24 29 hUAList c_p48_i4_p29 = true := rfl
private def c_p48_i4_p32 : List CertTree := [L [0x51d02120334076600020004],L [0x272740008004]]
private theorem th_p48_i4_p32 : checkPairCert (48) 0x125000000 24 32 hUAList c_p48_i4_p32 = true := rfl
private def c_p48_i4_p39 : List CertTree := [L [0x200111d399a72f4e589d28c20983b30001c002000351403c680010004,0x8f1d]]
private theorem th_p48_i4_p39 : checkPairCert (48) 0x8125000000 24 39 hUAList c_p48_i4_p39 = true := rfl
private def c_p48_i4_p44 : List CertTree := [L [0x97ac4a30406068c000400082a800008004],B [0xbd628184a30000c002000356403c680010004] 29 (B [0x1b1d273a00080020002] 39 (L [0x1]) (L [0xe46600008004475866b144ea09d3b3a727400300041e3a00040020003,0x8b7eef05c9f8003008516fe1a0c0bf727e00100193bc1727e00080118004,0x102fc0008047])) (L [0x2ac9c0008004]),B [0x6cb00008004] 32 (L [0x5e0010003a120334064800018004395800040021798274000080020003,0x10efc0008041957f0efc001003b957f1b061df800300730705edf8002]) (L [0x1]),L [0x266800008004]]
private theorem th_p48_i4_p44 : checkPairCert (48) 0x108125000000 24 44 hUAList c_p48_i4_p44 = true := rfl
private def c_p48_i4_p47 : List CertTree := [L [0x876600008004425e72bccd7992f4a308e60b0c000700084e740008004,0x54160001],L [0x26c740008004]]
private theorem th_p48_i4_p47 : checkPairCert (48) 0x908125000000 24 47 hUAList c_p48_i4_p47 = true := rfl
private def c_p48_i4_p57 : List CertTree := []
private theorem th_p48_i4_p57 : checkPairCert (48) 0x200908125000000 24 57 hUAList c_p48_i4_p57 = true := rfl
private def c_p48_i4_p59 : List CertTree := [B [0x56300004002103b1e768e600018004] 26 (L [0x11d72d2697cd1c9a000800100018002]) (B [0x5e600008004755e00040020003] 39 (L [0x80020e4e00040020002]) (L [0x1])),B [0xbddab184730000c002103b1e763aec0018004155e2a800010004] 26 (L [0x57cd1c9a000400100018002]) (B [0x3] 29 (L [0x693a00040020d18000200100018002]) (B [] 39 (L [0x8002]) (L [0x2beec0008004]))),B [0x8e600008004] 26 (B [0x1c9a000200100018002] 39 (L [0x91a7000200100018002]) (L [0x2c0b00008004])) (B [0x3] 39 (L [0x91a7000200100018002]) (L [0x2c0b00008004])),B [0x8e60000800400064e740008004] 26 (B [0xcbdc9c9a000400100018002] 47 (L [0x19af00020010001ae2f503400080020003]) (L [0x1])) (B [0x3] 32 (L [0x4d408480b10199800100010e5d800100085e609d793a0000600100018002,0x830efe19fbf41000600e5d20b63f000400bc0020007367664ed5d028a0,0x21dfc33f0004012a1df8001]) (B [0x3] 47 (L [0x515e000400200035c5e00040020003]) (L [0x1]))),B [] 26 (B [0x18002] 39 (L [0x2649c0008004]) (L [0x2a2b00008004])) (B [0x3] 39 (L [0x2649c0008004]) (L [0x2a2b00008004])),B [] 26 (B [0x18002] 39 (L [0x2669c0008004]) (L [0x2a0b00008004])) (B [0x3] 39 (L [0x2669c0008004]) (L [0x2a0b00008004])),B [] 26 (B [0x18002] 47 (L [0x84bc0008004413400040020003]) (L [0x1])) (B [0x3] 47 (L [0x84bc0008004417600040020003]) (L [0x1])),L [0x1395e72800010004]]
private theorem th_p48_i4_p59 : checkPairCert (48) 0xa00908125000000 24 59 hUAList c_p48_i4_p59 = true := rfl
private def c_p48_i4_p71 : List CertTree := [L [0x2eaedd563aa71a7234bc0028004],L [0x5423a547418e000c0020003334000040022e39335e669c0018004],L [0x1567672bce5600030008000d593ab1d394072680020004]]
private theorem th_p48_i4_p71 : checkPairCert (48) 0x800a00908125000000 24 71 hUAList c_p48_i4_p71 = true := rfl
private def c_p48_i4 : List (List CertTree) := [c_p48_i4_p26,c_p48_i4_p29,c_p48_i4_p32,c_p48_i4_p39,c_p48_i4_p44,c_p48_i4_p47,c_p48_i4_p57,c_p48_i4_p59,c_p48_i4_p71]
private theorem th_p48_i4 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 24 [26,29,32,39,44,47,57,59,71] c_p48_i4 = true := by
  unfold c_p48_i4
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p26 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p29 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p32 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p39 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p44 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p47 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p57 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p59 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_p48_i4_p71 ?_
  rfl

private def c_p48_i5 : List (List CertTree) := []
private theorem th_p48_i5 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 26 [29,32,39,44,47,57,59,71] c_p48_i5 = true := by
  unfold c_p48_i5
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rfl

private def c_p48_i6 : List (List CertTree) := []
private theorem th_p48_i6 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 29 [32,39,44,47,57,59,71] c_p48_i6 = true := by
  unfold c_p48_i6
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rfl

private def c_p48_i7 : List (List CertTree) := []
private theorem th_p48_i7 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 32 [39,44,47,57,59,71] c_p48_i7 = true := rfl

private def c_p48_i8 : List (List CertTree) := []
private theorem th_p48_i8 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 39 [44,47,57,59,71] c_p48_i8 = true := rfl

private def c_p48_i9 : List (List CertTree) := []
private theorem th_p48_i9 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 44 [47,57,59,71] c_p48_i9 = true := rfl

private def c_p48_i10 : List (List CertTree) := []
private theorem th_p48_i10 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 47 [57,59,71] c_p48_i10 = true := rfl

private def c_p48_i11 : List (List CertTree) := []
private theorem th_p48_i11 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 57 [59,71] c_p48_i11 = true := rfl

private def c_p48_i12 : List (List CertTree) := []
private theorem th_p48_i12 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 59 [71] c_p48_i12 = true := rfl

private def c_p48_i13 : List (List CertTree) := []
private theorem th_p48_i13 : checkHp0Cert (48) 0x800a00908125020a04 hUAList 71 [] c_p48_i13 = true := rfl

theorem verify_hs_p48 : ∃ c, checkForSCert (48) c = true := by
  refine ⟨[c_p48_i0,c_p48_i1,c_p48_i2,c_p48_i3,c_p48_i4,c_p48_i5,c_p48_i6,c_p48_i7,c_p48_i8,c_p48_i9,c_p48_i10,c_p48_i11,c_p48_i12,c_p48_i13], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(48))) = 0x800a00908125020a04 := rfl
  have hA : (Nat.land 0x800a00908125020a04 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x800a00908125020a04 = [2,9,11,17,24,26,29,32,39,44,47,57,59,71] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_p48_i0 ?_
  refine checkForSCertLoop_cons th_p48_i1 ?_
  refine checkForSCertLoop_cons th_p48_i2 ?_
  refine checkForSCertLoop_cons th_p48_i3 ?_
  refine checkForSCertLoop_cons th_p48_i4 ?_
  refine checkForSCertLoop_cons th_p48_i5 ?_
  refine checkForSCertLoop_cons th_p48_i6 ?_
  refine checkForSCertLoop_cons th_p48_i7 ?_
  refine checkForSCertLoop_cons th_p48_i8 ?_
  refine checkForSCertLoop_cons th_p48_i9 ?_
  refine checkForSCertLoop_cons th_p48_i10 ?_
  refine checkForSCertLoop_cons th_p48_i11 ?_
  refine checkForSCertLoop_cons th_p48_i12 ?_
  refine checkForSCertLoop_cons th_p48_i13 ?_
  rfl

private def c_p104_i0 : List (List CertTree) := []
private theorem th_p104_i0 : checkHp0Cert (104) 0x8000 hUAList 15 [] c_p104_i0 = true := rfl

theorem verify_hs_p104 : ∃ c, checkForSCert (104) c = true := by
  refine ⟨[c_p104_i0], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(104))) = 0x8000 := rfl
  have hA : (Nat.land 0x8000 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x8000 = [15] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_p104_i0 ?_
  rfl

end Gk05
