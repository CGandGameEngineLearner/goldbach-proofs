import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

namespace Gk05
open CertTree

private def c_m3_i8_p60 : List CertTree := [L [0x2aed80008004],L [0xa13c3b7866bc0018004],L [0x282d80008004]]
private theorem th_m3_i8_p60 : checkPairCert (-3) 0x1244800000000000 47 60 hUAList c_m3_i8_p60 = true := rfl
private def c_m3_i8_p74 : List CertTree := [L [0xb7816e40010004],L [0x34f00008004],L [0x567840e40010004]]
private theorem th_m3_i8_p74 : checkPairCert (-3) 0x4001244800000000000 47 74 hUAList c_m3_i8_p74 = true := rfl
private def c_m3_i8_p77 : List CertTree := [L [0xb7816e40010004],L [0x35b90e781cd80018004],L [0x34f00008004],L [0x3af00008004],L [0x193c327264d80018004]]
private theorem th_m3_i8_p77 : checkPairCert (-3) 0x24001244800000000000 47 77 hUAList c_m3_i8_p77 = true := rfl
private def c_m3_i8_p80 : List CertTree := [L [0x37390e781cd80018004],B [0x6d409e82b2f515e8ebd0979caf335e46bc0048004] 60 (L [0x841417de2e3c3b783af000280044aa000040020f2f117800080020003,0x94defd8a0aabf417e00100192741417e000800f0004000e90bd0578002,0xaafc00080576f7e9d0505f8003]) (L [0x0]),L [0x3af00008004],B [0xda828af475e72bccd78005000840e40008004] 74 (L [0xb9295a82b3c000600100018002]) (L [0x5c7800040020003]),L [0x193c327264d80018004]]
private theorem th_m3_i8_p80 : checkPairCert (-3) 0x124001244800000000000 47 80 hUAList c_m3_i8_p80 = true := rfl
private def c_m3_i8_p84 : List CertTree := [B [0x8dd517ea285441a865508ea0f541da83551a57800a000816f00008004,0x2b5442a8b8bd2178004] 54 (L [0x40013aca000200100018002]) (B [0x2baf275e00080020003] 57 (L [0x80020b7200040020002]) (L [0x2eb280008004])),B [0x15aa1954575ea0bd21780050008c0f00008004] 80 (L [0x2e54000200100018002]) (B [0x2154415e00080020003] 54 (L [0x4001104a206c00080020002]) (L [0x1]))]
private theorem th_m3_i8_p84 : checkPairCert (-3) 0x1124001244800000000000 47 84 hUAList c_m3_i8_p84 = true := rfl
private def c_m3_i8_p95 : List CertTree := [L [0x3b507680ecd1d943af00028004],L [0x89b7d1ef9cdf36be677d5d7a8af485e002000235bc6b7241400018004,0xd751ae68002],L [0x1485e8ebd0978003000877340008004507277500010004]]
private theorem th_m3_i8_p95 : checkPairCert (-3) 0x801124001244800000000000 47 95 hUAList c_m3_i8_p95 = true := rfl
private def c_m3_i8_p99 : List CertTree := [L [0x2eb35d650d541aa034f00028004],L [0x572a19d0339a67280020004],L [0x55aa1cd0399a73280020004]]
private theorem th_m3_i8_p99 : checkPairCert (-3) 0x8801124001244800000000000 47 99 hUAList c_m3_i8_p99 = true := rfl
private def c_m3_i8_p110 : List CertTree := [L [0x56dcaebd457a42f475e84bc0030004],L [0xabaf565ea2bd217a3af425e00180022fb93bc677500018004]]
private theorem th_m3_i8_p110 : checkPairCert (-3) 0x4008801124001244800000000000 47 110 hUAList c_m3_i8_p110 = true := rfl
private def c_m3_i8_p119 : List CertTree := [L [0x5ca08f8d1ea23cd47788ee40030004]]
private theorem th_m3_i8_p119 : checkPairCert (-3) 0x804008801124001244800000000000 47 119 hUAList c_m3_i8_p119 = true := rfl
private def c_m3_i8_p120 : List CertTree := [L [0x9b5000020010001b754369a6d280018004],L [0x16bc6737ce6a1cd0399a73280030004],L [0x8000d7fc28784af0c0bd597a8af475e84bc0040004699a778c0010004,0x13ba076f000100046994777ceea0003],L [0xab78515ea0bc00180044dc69b7d36a26ca4d789ad80030004]]
private theorem th_m3_i8_p120 : checkPairCert (-3) 0x1804008801124001244800000000000 47 120 hUAList c_m3_i8_p120 = true := rfl
def c_m3_i8 : List (List CertTree) := [c_m3_i8_p60,c_m3_i8_p74,c_m3_i8_p77,c_m3_i8_p80,c_m3_i8_p84,c_m3_i8_p95,c_m3_i8_p99,c_m3_i8_p110,c_m3_i8_p119,c_m3_i8_p120]
theorem th_m3_i8 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 47 [50,54,57,60,74,77,80,84,95,99,110,119,120] c_m3_i8 = true := by
  unfold c_m3_i8
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p110 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p119 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i8_p120 ?_
  rfl

private def c_m3_i9_p60 : List CertTree := [L [0x234d80008004],L [0xa13c416476c8d9919b22c644ec80038004]]
private theorem th_m3_i9_p60 : checkPairCert (-3) 0x1244000000000000 50 60 hUAList c_m3_i9_p60 = true := rfl
private def c_m3_i9_p74 : List CertTree := [B [0xa32922520ca20943d295d92832426476c8e591b3233644ec80068004] 60 (L [0x5c789af0b1e0ebc1a781cf00040004569400040020ab20b7800080020003,0x601598dfacc14f7e82fc00200234b8282fc00100150008001dade2fbc,0x13df800100c0c6fd2e0a0bf]) (L [0x0]),L [0xe781ce40010004],L [0x2fbc1a7234d80018004],L [0x3af00008004],L [0x567846e40010004],L [0x2c7858e40010004]]
private theorem th_m3_i9_p74 : checkPairCert (-3) 0x4001244000000000000 50 74 hUAList c_m3_i9_p74 = true := rfl
private def c_m3_i9_p77 : List CertTree := [L [0xe781ce40010004],L [0x35b9117822d80018004],L [0x3af00008004],L [0x40f00008004],L [0x2c7858e40010004]]
private theorem th_m3_i9_p77 : checkPairCert (-3) 0x24001244000000000000 50 77 hUAList c_m3_i9_p77 = true := rfl
private def c_m3_i9_p80 : List CertTree := [L [0x6964aec929921323b6472c8d9919b22c644ec87990010000816e40008004,0xb780004002305051a03b406a835b2],L [0x1b9c88ca117822d80020004],L [0x40f00008004],L [0x39a059415d928b24a648ec90591db2366466c89d9000e000846e40008004,0x2ad412282150]]
private theorem th_m3_i9_p80 : checkPairCert (-3) 0x124001244000000000000 50 80 hUAList c_m3_i9_p80 = true := rfl
private def c_m3_i9_p84 : List CertTree := [B [0x20a83b500010004] 54 (L [0x156a88f507a835b6000800100013acd000200100018002]) (B [0x2fd41ea800080020003] 57 (L [0x40013aca0e7200080020002]) (L [0x16ba8ad511ea00030008eb340008004])),B [0x41500008004] 54 (L [0x156a8bed91db00030008000c0010d4d1a6c00080020002]) (L [0x15fa800040020003]),B [0x8ec80008004] 54 (B [0x2b544d6ca0c80018004239a00040020002] 80 (L [0x1]) (L [0x5c6c000400213b2236c00080020003])) (B [] 80 (L [0x9e800010008c14172a11b9000600100018002]) (B [] 57 (L [0x100049b3559ca532000600100018002]) (L [0x156a800040020003]))),B [0x8ec80008004] 54 (L [0x40012bcd000200100018002]) (B [0x3] 57 (L [0x40012bca2c7200080020002]) (B [0xaf340008004] 60 (L [0x80022c7800040020002]) (L [0x2af280008004]))),B [] 54 (L [0xa44d000200100018002]) (B [0x3] 57 (L [0x9dca3b7200080020002]) (L [0x291340008004]))]
private theorem th_m3_i9_p84 : checkPairCert (-3) 0x1124001244000000000000 50 84 hUAList c_m3_i9_p84 = true := rfl
private def c_m3_i9_p95 : List CertTree := [L [0x1d2a3a501a9a352800200047478e8e40010004],L [0x82a1050209a40f00020004],L [0x6737cdaf99df2cbea2c89d900060008473400080046b78d6e40010004,0x6ba847400010004]]
private theorem th_m3_i9_p95 : checkPairCert (-3) 0x801124001244000000000000 50 95 hUAList c_m3_i9_p95 = true := rfl
private def c_m3_i9_p99 : List CertTree := [L [0x8ebc00020011d66baca1da83b400020004],B [0x1371a3e3566472c80020004] 54 (L [0x8002]) (L [0x11e9400040020003]),B [0x2794000400226e347c6738d599000400084f340008004] 54 (L [0x400135d4000200100018002]) (L [0xb5d427a000080020003]),L [0x57ea19d0339a67280020004],L [0x572a1b50369a6d280020004],B [0x3b7200040022bcd00020011371a3e300040010ede00010008af280008004,0x0] 54 (B [0x3] 84 (L [0x6782cb040010006000600095ea245f000400100018002]) (L [0x1])) (L [0xabd43ba000080020003]),L [0xa6e347c6000800220bc4172000800228d0519aa3280018004]]
private theorem th_m3_i9_p99 : checkPairCert (-3) 0x8801124001244000000000000 50 99 hUAList c_m3_i9_p99 = true := rfl
private def c_m3_i9_p110 : List CertTree := [L [0x547700010008000d7252e3c41a882e40020004]]
private theorem th_m3_i9_p110 : checkPairCert (-3) 0x4008801124001244000000000000 50 110 hUAList c_m3_i9_p110 = true := rfl
private def c_m3_i9_p119 : List CertTree := [L [0x8000cedc8001000891dd81928b24d64001000235d46ba0d6f00018004,0x1af18001],L [0x17e6a3e347a88ef00020004],L [0x4adc958d2aa25504a7894e40030004]]
private theorem th_m3_i9_p119 : checkPairCert (-3) 0x804008801124001244000000000000 50 119 hUAList c_m3_i9_p119 = true := rfl
private def c_m3_i9_p120 : List CertTree := [B [0x6e98dd2a3a4a33be67340028004] 60 (B [0x18002] 80 (L [0x5e7eb2fcee08003000c8fe18282fd048a0001000219d0000200100018002,0x0]) (L [0x1])) (L [0x133a000040020003]),L [0x2737ce6a1cd0399a73280028004],B [0xb9e137c25780006001182fa3d400040011828304d47728ed80020004] 119 (L [0x48ee000400230775ff000080020003]) (B [] 60 (L [0x28ef00008004]) (L [0x2c1b80008004])),L [0x55fbabdf5794aed9431a854509aa0e40040004]]
private theorem th_m3_i9_p120 : checkPairCert (-3) 0x1804008801124001244000000000000 50 120 hUAList c_m3_i9_p120 = true := rfl
def c_m3_i9 : List (List CertTree) := [c_m3_i9_p60,c_m3_i9_p74,c_m3_i9_p77,c_m3_i9_p80,c_m3_i9_p84,c_m3_i9_p95,c_m3_i9_p99,c_m3_i9_p110,c_m3_i9_p119,c_m3_i9_p120]
theorem th_m3_i9 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 50 [54,57,60,74,77,80,84,95,99,110,119,120] c_m3_i9 = true := by
  unfold c_m3_i9
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p110 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p119 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i9_p120 ?_
  rfl

private def c_m3_i10_p60 : List CertTree := []
private theorem th_m3_i10_p60 : checkPairCert (-3) 0x1240000000000000 54 60 hUAList c_m3_i10_p60 = true := rfl
private def c_m3_i10_p74 : List CertTree := [L [0x3af00008004],L [0x58f00008004]]
private theorem th_m3_i10_p74 : checkPairCert (-3) 0x4001240000000000000 54 74 hUAList c_m3_i10_p74 = true := rfl
private def c_m3_i10_p77 : List CertTree := [L [0x16f00008004]]
private theorem th_m3_i10_p77 : checkPairCert (-3) 0x24001240000000000000 54 77 hUAList c_m3_i10_p77 = true := rfl
private def c_m3_i10_p80 : List CertTree := [L [0x57db23b62f6c40d80020004],B [0x476c5ed80010004] 60 (L [0x8002]) (L [0x0]),B [0x8ed80008004] 60 (L [0x80022c7800040020002]) (L [0x0]),B [] 60 (L [0x276f00008004]) (L [0x0])]
private theorem th_m3_i10_p80 : checkPairCert (-3) 0x124001240000000000000 54 80 hUAList c_m3_i10_p80 = true := rfl
private def c_m3_i10_p84 : List CertTree := [L [0x56a8855171b2bb6506c9ad929b2436476c82d8e5b19362f6c58d80078004,0xafd4],L [0x56a891510aa1cd42ca8a0d935b23b6326c5ed8005800460784f340010004,0xae54]]
private theorem th_m3_i10_p84 : checkPairCert (-3) 0x1124001240000000000000 54 84 hUAList c_m3_i10_p84 = true := rfl
private def c_m3_i10_p95 : List CertTree := [L [0xebc00020011d66baca1da83b400020004],L [0x1d2a0f501e9a3d280020004],L [0x35d427a04f340018004],L [0x3050329a65280018004],L [0x1dbc000200115e82bca3ba877340020004],L [0x4178000400228d0519483340018004],L [0x10aa214d429484f00020004]]
private theorem th_m3_i10_p95 : checkPairCert (-3) 0x801124001240000000000000 54 95 hUAList c_m3_i10_p95 = true := rfl
private def c_m3_i10_p99 : List CertTree := []
private theorem th_m3_i10_p99 : checkPairCert (-3) 0x8801124001240000000000000 54 99 hUAList c_m3_i10_p99 = true := rfl
private def c_m3_i10_p110 : List CertTree := [L [0x963c00020011d6516632cbe59340020004],B [0x1ab364d6c8ed80018004609ac1280010004] 95 (L [0x182fa8ee000400100018002]) (L [0x1]),L [0x50b1a14d429484f00020004],L [0xa5634abe94f00018004]]
private theorem th_m3_i10_p110 : checkPairCert (-3) 0x4008801124001240000000000000 54 110 hUAList c_m3_i10_p110 = true := rfl
private def c_m3_i10_p119 : List CertTree := [L [0x80010001abf751ee91dd7db2e36566c9ad91db00080008d3340008004,0x169dcd351a6820df],L [0xc1b982a30504abe94f00028004]]
private theorem th_m3_i10_p119 : checkPairCert (-3) 0x804008801124001240000000000000 54 119 hUAList c_m3_i10_p119 = true := rfl
private def c_m3_i10_p120 : List CertTree := [L [0x5c6caed959b26b6000e0010001a13c00020011a6fb4cd42c685280020004,0x2bfe147c2878]]
private theorem th_m3_i10_p120 : checkPairCert (-3) 0x1804008801124001240000000000000 54 120 hUAList c_m3_i10_p120 = true := rfl
def c_m3_i10 : List (List CertTree) := [c_m3_i10_p60,c_m3_i10_p74,c_m3_i10_p77,c_m3_i10_p80,c_m3_i10_p84,c_m3_i10_p95,c_m3_i10_p99,c_m3_i10_p110,c_m3_i10_p119,c_m3_i10_p120]
theorem th_m3_i10 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 54 [57,60,74,77,80,84,95,99,110,119,120] c_m3_i10 = true := by
  unfold c_m3_i10
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p60 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p110 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p119 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i10_p120 ?_
  rfl

private def c_m3_i11_p74 : List CertTree := []
private theorem th_m3_i11_p74 : checkPairCert (-3) 0x4001200000000000000 57 74 hUAList c_m3_i11_p74 = true := rfl
private def c_m3_i11_p77 : List CertTree := []
private theorem th_m3_i11_p77 : checkPairCert (-3) 0x24001200000000000000 57 77 hUAList c_m3_i11_p77 = true := rfl
private def c_m3_i11_p80 : List CertTree := []
private theorem th_m3_i11_p80 : checkPairCert (-3) 0x124001200000000000000 57 80 hUAList c_m3_i11_p80 = true := rfl
private def c_m3_i11_p84 : List CertTree := [L [0x1759aeb280010004],L [0x2a15106a1dd44d7294e51dc80060008af280008004]]
private theorem th_m3_i11_p84 : checkPairCert (-3) 0x1124001200000000000000 57 84 hUAList c_m3_i11_p84 = true := rfl
private def c_m3_i11_p95 : List CertTree := [L [0x1e9a3d280010004],L [0xd3340008004]]
private theorem th_m3_i11_p95 : checkPairCert (-3) 0x801124001200000000000000 57 95 hUAList c_m3_i11_p95 = true := rfl
private def c_m3_i11_p99 : List CertTree := [L [0x55ea2150429a85280020004],L [0x546fa450489a91280020004]]
private theorem th_m3_i11_p99 : checkPairCert (-3) 0x8801124001200000000000000 57 99 hUAList c_m3_i11_p99 = true := rfl
private def c_m3_i11_p110 : List CertTree := []
private theorem th_m3_i11_p110 : checkPairCert (-3) 0x4008801124001200000000000000 57 110 hUAList c_m3_i11_p110 = true := rfl
private def c_m3_i11_p119 : List CertTree := [B [0x35d442be85400018004] 77 (L [0xa14d000200100018002]) (L [0xd78c0008004]),L [0x183726df4da89b280020004]]
private theorem th_m3_i11_p119 : checkPairCert (-3) 0x804008801124001200000000000000 57 119 hUAList c_m3_i11_p119 = true := rfl
private def c_m3_i11_p120 : List CertTree := []
private theorem th_m3_i11_p120 : checkPairCert (-3) 0x1804008801124001200000000000000 57 120 hUAList c_m3_i11_p120 = true := rfl
def c_m3_i11 : List (List CertTree) := [c_m3_i11_p74,c_m3_i11_p77,c_m3_i11_p80,c_m3_i11_p84,c_m3_i11_p95,c_m3_i11_p99,c_m3_i11_p110,c_m3_i11_p119,c_m3_i11_p120]
theorem th_m3_i11 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 57 [60,74,77,80,84,95,99,110,119,120] c_m3_i11 = true := by
  unfold c_m3_i11
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p110 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p119 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i11_p120 ?_
  rfl

private def c_m3_i12_p74 : List CertTree := []
private theorem th_m3_i12_p74 : checkPairCert (-3) 0x4001000000000000000 60 74 hUAList c_m3_i12_p74 = true := rfl
private def c_m3_i12_p77 : List CertTree := []
private theorem th_m3_i12_p77 : checkPairCert (-3) 0x24001000000000000000 60 77 hUAList c_m3_i12_p77 = true := rfl
private def c_m3_i12_p80 : List CertTree := [L [0x2dd4182828d027a0bef129e1b3c2f783af00048004],L [0x2af280008004],L [0x291280008004]]
private theorem th_m3_i12_p80 : checkPairCert (-3) 0x124001000000000000000 60 80 hUAList c_m3_i12_p80 = true := rfl
private def c_m3_i12_p84 : List CertTree := [L [0x150a89af129e243c477884f105e00070008af280008004]]
private theorem th_m3_i12_p84 : checkPairCert (-3) 0x1124001000000000000000 60 84 hUAList c_m3_i12_p84 = true := rfl
private def c_m3_i12_p95 : List CertTree := [L [0x157a0af340010004],B [0x429a85280010004] 80 (L [0x51a0000400223df000200100018002]) (L [0x1])]
private theorem th_m3_i12_p95 : checkPairCert (-3) 0x801124001000000000000000 60 95 hUAList c_m3_i12_p95 = true := rfl
private def c_m3_i12_p99 : List CertTree := [L [0x400115b1a86348c6858d5de28bc4d7894f0004000433a867340010004,0x4ce819ca]]
private theorem th_m3_i12_p99 : checkPairCert (-3) 0x8801124001000000000000000 60 99 hUAList c_m3_i12_p99 = true := rfl
private def c_m3_i12_p110 : List CertTree := [L [0x265500008004],B [0x216e5c789af129e00040008000dd3199df33a867340020004] 74 (L [0xe94105e19ca000600100018002]) (B [0x3] 80 (L [0x3050000200111de19d0000400100018002]) (L [0x1])),L [0x160be8f50001000460a0c1340010004],L [0x57ea2fcd48a091280020004]]
private theorem th_m3_i12_p110 : checkPairCert (-3) 0x4008801124001000000000000000 60 110 hUAList c_m3_i12_p110 = true := rfl
private def c_m3_i12_p119 : List CertTree := [B [0x5778000400200036e9a85280010004] 80 (B [0x18002] 99 (L [0x1]) (L [0x1bafab545678000c0020003])) (L [0x1]),B [0xd3b8000800457eeaddd71e00030008d3340008004] 80 (B [0x18002] 84 (L [0x8002]) (L [0x2d37c0008004])) (B [0x3] 84 (L [0x8002]) (L [0x2d37c0008004]))]
private theorem th_m3_i12_p119 : checkPairCert (-3) 0x804008801124001000000000000000 60 119 hUAList c_m3_i12_p119 = true := rfl
private def c_m3_i12_p120 : List CertTree := [L [0x2d3b922a00020008d335231a45f48a091280028004],L [0x160eec1b946fa8d0519aa3280030004]]
private theorem th_m3_i12_p120 : checkPairCert (-3) 0x1804008801124001000000000000000 60 120 hUAList c_m3_i12_p120 = true := rfl
def c_m3_i12 : List (List CertTree) := [c_m3_i12_p74,c_m3_i12_p77,c_m3_i12_p80,c_m3_i12_p84,c_m3_i12_p95,c_m3_i12_p99,c_m3_i12_p110,c_m3_i12_p119,c_m3_i12_p120]
theorem th_m3_i12 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 60 [74,77,80,84,95,99,110,119,120] c_m3_i12 = true := by
  unfold c_m3_i12
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p74 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p77 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p80 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p110 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p119 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i12_p120 ?_
  rfl

private def c_m3_i13_p84 : List CertTree := [L [0xae5456a8a1515e526ca489485280038004]]
private theorem th_m3_i13_p84 : checkPairCert (-3) 0x1124000000000000000000 74 84 hUAList c_m3_i13_p84 = true := rfl
private def c_m3_i13_p95 : List CertTree := [L [0x5f500008004],L [0x6ba877400010004]]
private theorem th_m3_i13_p95 : checkPairCert (-3) 0x801124000000000000000000 74 95 hUAList c_m3_i13_p95 = true := rfl
private def c_m3_i13_p99 : List CertTree := [L [0x4ce800010008ef500008004]]
private theorem th_m3_i13_p99 : checkPairCert (-3) 0x8801124000000000000000000 74 99 hUAList c_m3_i13_p99 = true := rfl
private def c_m3_i13_p110 : List CertTree := [L [0x74c6837c0010004]]
private theorem th_m3_i13_p110 : checkPairCert (-3) 0x4008801124000000000000000000 74 110 hUAList c_m3_i13_p110 = true := rfl
private def c_m3_i13_p119 : List CertTree := []
private theorem th_m3_i13_p119 : checkPairCert (-3) 0x804008801124000000000000000000 74 119 hUAList c_m3_i13_p119 = true := rfl
private def c_m3_i13_p120 : List CertTree := [L [0x15c94af280010004],B [0x6b9280008004] 84 (L [0x2ad500008004]) (L [0x2d3b80008004])]
private theorem th_m3_i13_p120 : checkPairCert (-3) 0x1804008801124000000000000000000 74 120 hUAList c_m3_i13_p120 = true := rfl
def c_m3_i13 : List (List CertTree) := [c_m3_i13_p84,c_m3_i13_p95,c_m3_i13_p99,c_m3_i13_p110,c_m3_i13_p119,c_m3_i13_p120]
theorem th_m3_i13 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 74 [77,80,84,95,99,110,119,120] c_m3_i13 = true := by
  unfold c_m3_i13
  rw [checkHp0Cert_skip_shift (by rfl)]
  rw [checkHp0Cert_skip_A (by rfl) (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i13_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i13_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i13_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i13_p110 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i13_p119 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i13_p120 ?_
  rfl

private def c_m3_i14_p84 : List CertTree := []
private theorem th_m3_i14_p84 : checkPairCert (-3) 0x1120000000000000000000 77 84 hUAList c_m3_i14_p84 = true := rfl
private def c_m3_i14_p95 : List CertTree := [L [0x65500008004],L [0x77500008004]]
private theorem th_m3_i14_p95 : checkPairCert (-3) 0x801120000000000000000000 77 95 hUAList c_m3_i14_p95 = true := rfl
private def c_m3_i14_p99 : List CertTree := []
private theorem th_m3_i14_p99 : checkPairCert (-3) 0x8801120000000000000000000 77 99 hUAList c_m3_i14_p99 = true := rfl
private def c_m3_i14_p110 : List CertTree := [L [0x20e341be83500018004]]
private theorem th_m3_i14_p110 : checkPairCert (-3) 0x4008801120000000000000000000 77 110 hUAList c_m3_i14_p110 = true := rfl
private def c_m3_i14_p119 : List CertTree := []
private theorem th_m3_i14_p119 : checkPairCert (-3) 0x804008801120000000000000000000 77 119 hUAList c_m3_i14_p119 = true := rfl
private def c_m3_i14_p120 : List CertTree := []
private theorem th_m3_i14_p120 : checkPairCert (-3) 0x1804008801120000000000000000000 77 120 hUAList c_m3_i14_p120 = true := rfl
def c_m3_i14 : List (List CertTree) := [c_m3_i14_p84,c_m3_i14_p95,c_m3_i14_p99,c_m3_i14_p110,c_m3_i14_p119,c_m3_i14_p120]
theorem th_m3_i14 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 77 [80,84,95,99,110,119,120] c_m3_i14 = true := by
  unfold c_m3_i14
  rw [checkHp0Cert_skip_shift (by rfl)]
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i14_p84 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i14_p95 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i14_p99 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i14_p110 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i14_p119 ?_
  refine checkHp0Cert_cons (by rfl) (by rfl) th_m3_i14_p120 ?_
  rfl

def c_m3_i15 : List (List CertTree) := [[],[],[],[L [0xe98c0008004]],[],[L [0x546f80010008e98c0008004],L [0xae6e5cc6b9500018004]]]
theorem th_m3_i15 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 80 [84,95,99,110,119,120] c_m3_i15 = true := rfl

def c_m3_i16 : List (List CertTree) := [[],[],[],[],[]]
theorem th_m3_i16 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 84 [95,99,110,119,120] c_m3_i16 = true := rfl

def c_m3_i17 : List (List CertTree) := [[],[],[],[]]
theorem th_m3_i17 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 95 [99,110,119,120] c_m3_i17 = true := rfl

def c_m3_i18 : List (List CertTree) := [[],[],[]]
theorem th_m3_i18 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 99 [110,119,120] c_m3_i18 = true := rfl

def c_m3_i19 : List (List CertTree) := [[]]
theorem th_m3_i19 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 110 [119,120] c_m3_i19 = true := rfl

def c_m3_i20 : List (List CertTree) := [[]]
theorem th_m3_i20 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 119 [120] c_m3_i20 = true := rfl

def c_m3_i21 : List (List CertTree) := []
theorem th_m3_i21 : checkHp0Cert (-3) 0x1804008801124001244840921024020 hUAList 120 [] c_m3_i21 = true := rfl

end Gk05
