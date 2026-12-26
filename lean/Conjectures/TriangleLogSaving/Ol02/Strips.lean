import Conjectures.TriangleLogSaving.Ol02.Lists

/- A surviving coset of weight four has to meet the other support
   whenever that support has weight two. Restrict both possible positions
   on the two sheets. Use bisection followed by individual bit tests. A lookup
   only chooses a position. Nonzero bits must all be cleared.
   The interval certificate below covers each pair of slots in order. -/
namespace Paired
open Finset Slice OE

def stepData : ℕ := 0x180000000401e7e01800001818000d7001ede52800c02fc80059573faa00011c0064f400000000002d10000000000000040c00000000001b08000009b1e9400226001d280000076e00204a7614a003bb00000155ee50004025576daacfe60032241f0000027f80032a002dd04ef41830002b7551644b8978001a0800000a3bf3400734808a54000dda7c000fa80000011b4500000177000702000f0dcc2bb001ef6c3000344ebc00000000b7255800000dd000000000000000000004d79047d0000000028ec0e00219000000633a0800000fe3be8000010ec0008c00000000000584000006580005b40059b000000000001b1e240000074bb972e000000000006cac4fab8002300019d400000694000006f8000000f321a00018084122f701b000610000000a28000121b800635cef6a40078b94c50c001b00000000017f6ec000003c50000014b800001838000002ae3a262f4c39400000000000fd021000c05ed8007a4aac003e65db5b60021d000d5a17ed40007e61780041500000000000488f501480003e000000000007908a000000002a68001fe000002d300105a67be9b2dbd800052000c2fb48003740000000089e00000000740d23e1387418bd1630000000003c800d700000044bd539cc0000032200000000ae400243000af2003f1800000000005be50526b750000014a800000000001ad00023bb234f12e79bca4000000000000036c668914000c000800000000d2c337acf0f000738769ed9bcf540063d27db8c57800001eac00000bed99c000000000a800456000000000bc88e0000022c515cc11100000000188000000000003173b82c4002f9001d40006a06040800000000000000199f89b4800000f3327c8b000d78000007ed0005af9700077a0000000030c003290d20000010a000b46000001c4f610d2078190013240039a0000000027c0000005d000dba0005b00015600000000000001ca6d700000000000eeb3f800689001c7fbe000000794000000010e4140000001e2428000003b00022100045728800001dec00503a6d57400000640002820a00fa002e800000000000000001588480000000029b950d1e002b3c5a40e000000000000004c00006456eaf4fa00000392af000000370800b1a00000782682590002b200153800000000000003ddff257c000006fa00000518000002778000011ecf5800076003255e80000019080091a40126c250000000000000144c0000000000000000000001ef800d8600065d110000da1f800000002828004b00000002e00000000000adc3ece300000000050800336b52f7b190000005f423000001a961c0012d03f130000002e00009b20019948b712000000540000000042d00105d34800f4ceb4000005ca000d97d84b984ae8800001340790000016100064800000000000000cac002bd594fa86f80044eae49600055c2700000000000000000c6365c000000000008d8004eb078bb80000000000657001bdc0017ee977680000000000000000001c380022b5f000000018001a2000000000003c0800bce00000000c3614feb800000000000008c29939cc62a1200000067a46000007077714f1407f78dbf4c002650013aeb1800420c3000000000a4c00000000001fe73aa8c000489ab001daa38e6b814003f08008dec9800463000a6c0000046a000007614ee000002b035249c0050a000b9c000e37166efc800014c002b833fa880000000000020c0003db62003fddfa00163c000000009c0fd8000000029c5d6b0000000000eee000006df001bcbd9068000efca8beef8c0011f1de00013224aee00000000524d30d9b483cf0011414200000064f5b00041c04c000000000000010f00000000000ab0000001599d37880000018a002b42ce698000003a7b9790962096000003a2f080000022d800000002a0000000aa9c2800fea003b8bb9886f2504000000e84002a44047fdcf20576dfc953d3d000000002c1748d24000002ad5540000000082cc8281799a54004463b7f0dde7afdb9dd000535000002c67f80740000056d000e217200055a9d0000008c11b00046e35150c0000000083674000fe8ed4000008bf178007d40017900000002abd785800001d237a0000009c8000000000004c929000b1d94000c8a00266dcefaab89d52668540000032f00000258b4f8400016889e0015ac00000000000198c8000000000000000007eb1ebca0e23c4eca2ade8ae000000000b08000000000055b0000000056429a002af8000001e800000a00000890000000021b0000000027d800da8000000b30000000000002deb40021119e60c0072bfd5ae64e00032c0000e8005ec7640030d000a1c000008a6003320000004ede90eae19a4c000006d20039369b00000293ee7b760000048300063b3800000000178fbf0011300076609f64e09800000000f080000090400000001aa8007c9f437fdf8800e9255305a94784dcc00000f119d035942c1bed42e9e3dead1f39000d8e00371000000000b50000000021c77a000000000008f400000000000001d6583570002ece870014ed49000000002c7000096648006415527faaa7734e6ed3a3800000000000000000009d000b257fbda0000007f6febfd001ff800000000000005b42e4ff8203920000000073b10c003c1800000000000002f200000000000000005477c66d1a10730015ce4a354001ffce40a900110400000001e4cb2e4c37c0000038ed0600073000134000000925d4cec0000000121e86bd9000000000b8254e0e089ac00000159800000000000000000000027a000003b2000eb6000000000015eb76238a3c000000005900000076b53c002a7800a5e002334e2f9c000004c76520000047200051c004f5001f90e9e5e0016d40040d001d0f3766c0011d000588eda000fb800e6a5ccd71c2c8c25240c0b001d54005499820039e9f180affe525a1001726dc8000012a8000000000008380052c106d380099c000007e26b20000000061e00000213000e4c00650b9f59b920009dc931ef000bdd6fd340f11bc00000000fac00000470001e3ffd00047aa0c00000a7e000003bb5c739f85327960000b000000126f31d26000000351697560009c80000124c0050c001bae329d23edcf0830004ce00331464000000002530000000000000021d0c00085643400000001f69bf0f60ac0000061e000000007970000000029c0012e4005ea97b4ac0000008fe10006d0000044eb8000016b400617c5a0012a000d1600000000661ad00d800c460028ccd4000000002fb0000011700000000000236e22000000000000000071300000312b00000003f40000019ec00000e300000035fbba0000074e964d90c080000000278000df4d6c000000000032d0006a000000762000000000005400000075de065e800315842bb0002780018e4003e5000478446fe0000006b000000000000000000023e000b35b250ce34788000000005a400000000000dacf6000001a7c000d17320000022013e53e7cab1a2e000000000004be160005780032b22a000198001aa0003881e5d57daf38872cd00000160445ad80000012865c31c00000001ca80069af7c00000000000000000000001cb25800000000004f4b0f520000000000000050b4a43d6f4e169a600000000000f900000000175000000c2a9780025f000003ed8003466d4005f4000000a5ae800003400000b8a001bf800760d0cc57a90689b80000001e9b1912608340007b8000001d2180ad192000000e400062000000f36db42b8000000014663b0017e00038c00000247000cfacd4000000015d0004dc0016bc001bc97770c80fdc000918000005bb254999cc000205bc79196e02d270000000030f800958d54007570000023b000000526131a40003040000000000000000000cf58e0a7f2b7c8001b65ae0140019e000000000020002900000000068400000000000000086ea7256d2431fc6e400571000000005f5512003cc1850002a80000063e00018b406f8000000000000000025b00000000000bcd4200054500000000000001a5c000c4001108003cb07269c000008520028a14c00033800368000001e0ec68f20000000010af88002e9001d694e800000000003589da0025780000000000000c45c400000000000000000a2c001968004a38500000e0000025d4b6001e50000006f6002140840009400000020673c0049026c598004982bac9170000000000000000003baf5a49e4393400000001f7e6583e208000005c69427ba5f7528fc6ff990000019a4005b23a13c80000000137e960000000028dd770000000000000000000380000f5800338000003400002c4000007fc9221c1f000000000000000000e3cb7800000fe8005fb26e000003b1aa38f82400051fa115a800000000000002ce003623440b44ffc2b70c10003cf6a700000000590001ef00018b001b900000000039c00000000c2979800933ca0667aa0002c3688008660027e877ab9584000002bc002890351f40000000000026e0e80000098fe900064a4980026fde2000095e1000003f8a0a0011ae2ea715c35a81b800001eb0ec69231a000a9b460014e9d99fc0000022000070400000000e8424ee4000aca0027300000043000010d6600000363000bac0000029c1940000000174c0026d0017ded7080000cf0519b800141cd300000000000323fbd9a0000007f200000309ac098a35539000192832610000030c000efc00000000000000005d70019500041b23000317000000001123e7000000005811de0012c800000000000000012226b0000f786400000bd8000000f80000ad2a80087943b6000000000000000494000000003d000000000000f680054b001dfec5000e453dc1780000115f4600011a00000000a0200299f78c9c8780007504a0000071c000000000000000036d000000e5c004310000000000000000000000226003e0800001a74000ae0000000072d0002e400027000000006e00007a8000ca0002f5988000004ac8d0000000013f800fc0002b78000011235a800586e11ce800000000006f3998b407e0002220000e3d1001049f805c86f762a9fb307e000e38e5000000000000006b651da60000000006920a85c000000008b712000cb20006a8000019555f8000000000018985ea2c00132000000002d9000000003c000000000000001cc68d67f2dcad3ce8009f9073f8152b8e0005100000088e6aebf00000000000000465ce3ef9443500079c000000006a2b3800000000daa001517c73dfbf0ce36ee3400000000000000000000018bc0000097e0016a8580460000030500000351800000001e3a3fea78def8000438c457e6cc000002cecc3168003b79df8fe0018d000a62000000000000000000000000000000380c4c00000000000000001b2000000000008940004de67c040028d11600117921f1400000000000fa00044a0000005fe3c8aa000007ec0009ef6b0000000022caef0000021200005ac60000000000000017d02e00383000cd5d80005f90007740000074c00151800f5c00000000000d38000000002c800000dcdd97e414100160b20000b66001a9b8d7b00011bce1cba000f80004243c0005253a20030e800000beb8935e001d737ee331a0001666999e60000000000000000000000000ce80730896861b670000025ac8f491d4400337000001b7800000002f0691000d883f800000000000000000038d800e58000003d000000098e7ed7da8400304d9600000120fd6000000009c0d7400336000c0c00000c515ec00000d7400000451a5bc580000000008400000d5fbb40000093a000002850019e6e08000000038a6290008e40000000000000000001f98000000000000057c46347c0000032f22400000000bfa6d575000000000000000000000000135c00194a380000000000000313000cec000006ac03c002276b7af000199cdd00000180ebb000000000000001f347000000002460004ae66800000000b27180005ef86a9120f0008d1c55b0afff1400000696000003a33b40000001400000000000001b4ff4c520000000078700000025000000000001bd0000000052e001db26000061d7b51e0000000002acbcc5800000717df2a7c00599000001f6000001348005c4833e6b3e0000000016b0005100000000000188400102001280000000015402c8000003e778000703ac8007dd00045c000003ce0001200000000000110000002170000000038c8224374c00008a8a80b0000007ae00000247001af4000000000000000000095abf0000018ae0c000000000000000c319d833f6cca000000006736ad350000c4001b06b021338c0073f0010f4fc800000754002de8d1fbaef6ee247f3c0000000143c00559001b3bd3c9660e00000000f7200352605279b0400000d02115d71347ee5b0000000da000000007a6000000000014a4001cdccdcbfa7c9e0013200071e1d60000015a2c60000000000000259800c22ca800000e1a000004ea000a6973082000ef9b2800000001e4000d28002a15e300000000379000000c12860000012037200000000000ffa000d9f926740000000028d1cfaa4a900092fc7000924003eccb8b580000067a0000031c0006d4000708c60e23d12e80c4d661c005c2014522f89a0000000000007c200309a4f000002788000de000007bbe4e00092d6900042ee90000c794c000000013d90eb96d387a4002cf0008580000000034f7d800c6c00189700000003afb4d000000000006c2001ae715cf1f957e8000000011980000000268e20d620000062ab5475366844a500014c800000000798002148540000000197c001f3dd0000003a8001980004ad9c80000023af18000000dbb78f6c005cc720000003560016900000094f6dacf402000002046432e07d2c2800e800032d800288002627cb001533b42c5001ba400758000000000000010385a800908000478970000032480087c715a880036200000176001e039c0007f6000000003f5ec400000001d13b82a631f62c00000000ea4004770010d4000000019bcf060ace200148f46bf800000000001043b18000019b6405b8001c8c00709271984000003ac068007e7300000000000013e0000000000000014a000000000006ef1d58d8000000c0000000012b9964275bf32800000000000000005e4003e8c5c765394001a58d200000000001626996d9f800013f000aa40015f000fdee6d5080078ddb80000000116382800c7e001658c2bbe000000000000000000089ba36908000928edf5800dde0000057d0007e00000000000000541001e3470000248003af23253000000407ece23b9b80052000000000fa09f782520001cd8000000a000000000d0a00114000000000bd8000005d000000b28000002ab56c3715d00000000000000c1e6bc007a382800028b860016f4968000002ed8b19800070c0000000140800000000f7000000a200021148a00191c00000000000007f600000157b3e001b79768002b0254002040014d0000000017344eb1dab4000000001d3208000003c5de743772000e44000a80002dd3c80098d030e0da000193c003ba2d000000796d9e000002ffe9a0018a00000087d14c44000000005f3f502b31d4db397d5800001484000003cad8ad5c0000092e00000576000000006a60001d80020968a000001b7610001f300000152800000000098000000b7694002d80000000000000130800000000000be000280003190060000008f80000000000000d56000003a2f0c002cc000000000448007ebcf800604001c74000006e32a00019ff74e577f8000867c86d401f94000baaa5c136dc00000001b600000000101800000f440000020300167c00000d4a00000000c0700000000

def stepKey (x : ℕ) :=
  let b := x ^^^ (x &&& (x-1))
  (stepData >>> (11*(b % 4099))) % 2048

def hop (test : ℕ → Bool) (u : ℕ) : ℕ → ℕ → Bool
| 0,x => x == 0
| n+1,x =>
  if x == 0 then true else
    let j := stepKey x
    test (u+j) && hop test u n (x ^^^ beacon j)

lemma hop_good {test : ℕ → Bool} {d u x j : ℕ} (h : hop test u d x = true)
    (hs : seen x j) : test (u+j) = true := by
  induction d generalizing x with
  | zero =>
    simp only [hop,beq_iff_eq] at h
    rw [h,seen,Nat.zero_testBit] at hs
    contradiction
  | succ n ih =>
    have nz : x ≠ 0 := by intro he;rw [he,seen,Nat.zero_testBit] at hs;contradiction
    simp only [hop,beq_iff_eq,nz,ite_false,Bool.and_eq_true] at h
    by_cases e : stepKey x = j
    · rw [← e];exact h.1
    have hn : (beacon (stepKey x)).testBit (dot j) = false :=
      Bool.eq_false_iff.mpr (mt seen_beacon.mp e)
    apply ih h.2
    rw [seen,Nat.testBit_xor,hn]
    unfold seen at hs
    rw [hs];rfl


def walk (test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
| 0, u, x => x == 0 || test u
| d+1, u, x =>
  if x == 0 then true else
  if d ≤ 10 then hop test u 2048 x else
  let n := 1 <<< d
  walk test d u (x % (1 <<< (4*n))) && walk test d (u+n) (x >>> (4*n))

lemma walk_good {test : ℕ → Bool} {d u x j : ℕ} (h : walk test d u x = true)
    (hi : j < 2^d) (hs : seen x j) : test (u+j) = true := by
  induction d generalizing u x j with
  | zero =>
    have nz : x ≠ 0 := by intro e;rw [e,seen,Nat.zero_testBit] at hs;contradiction
    have : j = 0 := by rw [pow_zero] at hi;omega
    simp only [walk,beq_iff_eq,Bool.or_eq_true,nz,false_or] at h
    simpa only [this,Nat.add_zero] using h
  | succ d ih =>
    have nz : x ≠ 0 := by intro e;rw [e,seen,Nat.zero_testBit] at hs;contradiction
    simp only [walk,beq_iff_eq,nz,ite_false,Nat.shiftLeft_eq,one_mul] at h
    split at h
    · exact hop_good h hs
    rw [Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hj : j < 2^d
    · apply ih h.1 hj
      rw [seen,Nat.testBit_mod_two_pow,Bool.and_eq_true]
      exact ⟨decide_eq_true (by unfold dot;omega),hs⟩
    rw [show u+j=u+2^d+(j-2^d) by omega]
    apply ih h.2 (by omega)
    rw [seen,Nat.testBit_shiftRight,show 4*2^d+dot (j-2^d)=dot j by unfold dot;omega]
    exact hs

end Paired

namespace Paired
abbrev Part := Frame × ℕ × ℕ × ℕ

def choices : List Part := [
  ((1, 2, 1, 2),4,1453379,8),
  ((1, 2, 1, 2),4,1453379,12),
  ((1, 2, 1, 2),4,1506319,8),
  ((1, 2, 1, 2),4,1506319,12),
  ((1, 2, 1, 2),8,13769256,4),
  ((1, 2, 1, 2),8,13769256,12),
  ((1, 2, 1, 2),12,5572127,4),
  ((1, 2, 1, 2),12,5572127,8),
  ((1, 4, 1, 4),2,7744835,8),
  ((1, 4, 1, 4),2,7744835,10),
  ((1, 4, 1, 4),10,10899252,2),
  ((1, 4, 1, 4),10,10899252,8),
  ((1, 4, 1, 8),10,6464384,2),
  ((1, 4, 1, 8),10,6464384,8),
  ((1, 4, 1, 8),10,16183631,2),
  ((1, 4, 1, 8),10,16183631,8),
  ((1, 4, 10, 4),2,2167256,8),
  ((1, 4, 10, 4),2,2167256,10),
  ((1, 4, 10, 4),2,2338988,8),
  ((1, 4, 10, 4),2,2338988,10),
  ((1, 4, 10, 4),8,14043563,2),
  ((1, 4, 10, 4),8,14043563,10),
  ((1, 4, 10, 4),10,11706760,2),
  ((1, 4, 10, 4),10,11706760,8),
  ((1, 4, 10, 4),10,15908168,2),
  ((1, 4, 10, 4),10,15908168,8),
  ((1, 4, 10, 4),10,1061399,2),
  ((1, 4, 10, 4),10,1061399,8),
  ((1, 4, 10, 4),10,5740703,2),
  ((1, 4, 10, 4),10,5740703,8),
  ((1, 6, 1, 6),2,7744835,8),
  ((1, 6, 1, 6),2,7744835,10),
  ((1, 6, 1, 6),10,16034331,2),
  ((1, 6, 1, 6),10,16034331,8),
  ((1, 8, 1, 4),2,7546840,4),
  ((1, 8, 1, 4),2,7546840,6),
  ((1, 8, 10, 4),2,8409712,4),
  ((1, 8, 10, 4),2,8409712,6),
  ((1, 8, 10, 4),4,14043563,2),
  ((1, 8, 10, 4),4,14043563,6),
  ((1, 8, 10, 4),6,11544248,2),
  ((1, 8, 10, 4),6,11544248,4),
  ((1, 10, 1, 10),2,11817968,4),
  ((1, 10, 1, 10),2,11817968,6),
  ((1, 10, 1, 10),6,11754500,2),
  ((1, 10, 1, 10),6,11754500,4),
  ((1, 12, 1, 12),6,7436464,2),
  ((1, 12, 1, 12),6,7436464,4),
  ((1, 12, 1, 12),6,6623731,2),
  ((1, 12, 1, 12),6,6623731,4),
  ((1, 12, 1, 12),6,11667812,2),
  ((1, 12, 1, 12),6,11667812,4),
  ((1, 12, 1, 12),6,7437831,2),
  ((1, 12, 1, 12),6,7437831,4),
  ((1, 14, 1, 14),2,10633275,4),
  ((1, 14, 1, 14),2,10633275,6),
  ((1, 14, 1, 14),2,14937724,4),
  ((1, 14, 1, 14),2,14937724,6),
  ((1, 14, 1, 14),6,10659328,2),
  ((1, 14, 1, 14),6,10659328,4),
  ((1, 14, 10, 5),2,2460531,4),
  ((1, 14, 10, 5),2,2460531,6),
  ((1, 14, 10, 5),2,1305227,4),
  ((1, 14, 10, 5),2,1305227,6),
  ((1, 14, 10, 5),2,5249420,4),
  ((1, 14, 10, 5),2,5249420,6),
  ((1, 14, 10, 5),4,3353736,2),
  ((1, 14, 10, 5),4,3353736,6),
  ((1, 14, 10, 5),4,7697108,2),
  ((1, 14, 10, 5),4,7697108,6),
  ((1, 14, 10, 5),4,7353605,2),
  ((1, 14, 10, 5),4,7353605,6),
  ((2, 4, 2, 4),8,13957260,1),
  ((2, 4, 2, 4),8,13957260,9),
  ((2, 5, 2, 5),1,1320340,8),
  ((2, 5, 2, 5),1,1320340,9),
  ((2, 5, 2, 5),8,13633947,1),
  ((2, 5, 2, 5),8,13633947,9),
  ((2, 5, 2, 5),8,13696164,1),
  ((2, 5, 2, 5),8,13696164,9),
  ((2, 8, 2, 8),4,10732387,1),
  ((2, 8, 2, 8),4,10732387,5),
  ((2, 9, 2, 9),4,15855580,1),
  ((2, 9, 2, 9),4,15855580,5),
  ((2, 9, 2, 9),5,7624120,1),
  ((2, 9, 2, 9),5,7624120,4),
  ((2, 12, 2, 12),1,1261144,4),
  ((2, 12, 2, 12),1,1261144,5),
  ((2, 12, 2, 12),1,1214027,4),
  ((2, 12, 2, 12),1,1214027,5),
  ((2, 12, 2, 12),4,8439524,1),
  ((2, 12, 2, 12),4,8439524,5),
  ((2, 12, 2, 12),5,7416395,1),
  ((2, 12, 2, 12),5,7416395,4),
  ((2, 12, 2, 12),5,11739020,1),
  ((2, 12, 2, 12),5,11739020,4),
  ((2, 13, 2, 13),1,10886868,4),
  ((2, 13, 2, 13),1,10886868,5),
  ((2, 13, 2, 13),1,1467572,4),
  ((2, 13, 2, 13),1,1467572,5),
  ((2, 13, 2, 13),5,5497736,1),
  ((2, 13, 2, 13),5,5497736,4),
  ((2, 13, 2, 13),5,5278280,1),
  ((2, 13, 2, 13),5,5278280,4),
  ((2, 13, 2, 13),5,9785660,1),
  ((2, 13, 2, 13),5,9785660,4),
  ((2, 13, 2, 13),5,14777863,1),
  ((2, 13, 2, 13),5,14777863,4),
  ((3, 4, 3, 4),1,4221904,8),
  ((3, 4, 3, 4),1,4221904,9),
  ((3, 4, 3, 4),8,2318975,1),
  ((3, 4, 3, 4),8,2318975,9),
  ((3, 5, 3, 5),9,10525515,1),
  ((3, 5, 3, 5),9,10525515,8),
  ((3, 5, 3, 6),8,7402024,1),
  ((3, 5, 3, 6),8,7402024,9),
  ((3, 8, 3, 8),5,10511126,1),
  ((3, 8, 3, 8),5,10511126,4),
  ((3, 12, 3, 12),1,13804180,4),
  ((3, 12, 3, 12),1,13804180,5),
  ((3, 12, 3, 12),5,6617572,1),
  ((3, 12, 3, 12),5,6617572,4),
  ((3, 13, 3, 13),4,8413523,1),
  ((3, 13, 3, 13),4,8413523,5),
  ((3, 13, 3, 13),5,5595203,1),
  ((3, 13, 3, 13),5,5595203,4),
  ((3, 13, 3, 13),5,9780171,1),
  ((3, 13, 3, 13),5,9780171,4),
  ((3, 13, 3, 13),5,3550531,1),
  ((3, 13, 3, 13),5,3550531,4),
  ((4, 8, 4, 8),1,15754694,2),
  ((4, 8, 4, 8),1,15754694,3),
  ((4, 8, 4, 8),3,2207368,1),
  ((4, 8, 4, 8),3,2207368,2),
  ((4, 8, 8, 4),1,15754694,2),
  ((4, 8, 8, 4),1,15754694,3),
  ((4, 8, 8, 4),2,2193476,1),
  ((4, 8, 8, 4),2,2193476,3),
  ((4, 8, 8, 4),2,12827871,1),
  ((4, 8, 8, 4),2,12827871,3),
  ((4, 8, 8, 4),3,12773112,1),
  ((4, 8, 8, 4),3,12773112,2),
  ((4, 9, 4, 9),1,399987,2),
  ((4, 9, 4, 9),1,399987,3),
  ((4, 9, 4, 9),3,3352992,1),
  ((4, 9, 4, 9),3,3352992,2),
  ((4, 9, 8, 5),1,6387780,2),
  ((4, 9, 8, 5),1,6387780,3),
  ((4, 9, 8, 5),2,3217972,1),
  ((4, 9, 8, 5),2,3217972,3),
  ((4, 9, 13, 5),1,265687,2),
  ((4, 9, 13, 5),1,265687,3),
  ((4, 9, 13, 5),1,6561959,2),
  ((4, 9, 13, 5),1,6561959,3),
  ((4, 9, 13, 5),2,2439780,1),
  ((4, 9, 13, 5),2,2439780,3),
  ((4, 9, 13, 5),3,3749255,1),
  ((4, 9, 13, 5),3,3749255,2),
  ((4, 9, 13, 9),1,148891,2),
  ((4, 9, 13, 9),1,148891,3),
  ((4, 9, 13, 9),1,11600331,2),
  ((4, 9, 13, 9),1,11600331,3),
  ((4, 9, 13, 9),1,11885564,2),
  ((4, 9, 13, 9),1,11885564,3),
  ((4, 10, 4, 1),1,10899252,2),
  ((4, 10, 4, 1),1,10899252,3),
  ((4, 10, 4, 1),3,12679464,1),
  ((4, 10, 4, 1),3,12679464,2),
  ((4, 10, 4, 1),3,8637304,1),
  ((4, 10, 4, 1),3,8637304,2),
  ((4, 10, 4, 1),3,9700608,1),
  ((4, 10, 4, 1),3,9700608,2),
  ((4, 10, 4, 10),1,11706760,2),
  ((4, 10, 4, 10),1,11706760,3),
  ((4, 10, 4, 10),1,15908168,2),
  ((4, 10, 4, 10),1,15908168,3),
  ((4, 10, 4, 10),1,1061399,2),
  ((4, 10, 4, 10),1,1061399,3),
  ((4, 10, 4, 10),1,5740703,2),
  ((4, 10, 4, 10),1,5740703,3),
  ((4, 10, 8, 1),1,6464384,2),
  ((4, 10, 8, 1),1,6464384,3),
  ((4, 10, 8, 1),1,16183631,2),
  ((4, 10, 8, 1),1,16183631,3),
  ((4, 10, 8, 1),2,2193476,1),
  ((4, 10, 8, 1),2,2193476,3),
  ((4, 11, 4, 11),1,1303432,2),
  ((4, 11, 4, 11),1,1303432,3),
  ((4, 11, 4, 11),1,10740616,2),
  ((4, 11, 4, 11),1,10740616,3),
  ((4, 11, 4, 11),2,14233983,1),
  ((4, 11, 4, 11),2,14233983,3),
  ((4, 11, 4, 15),3,9537980,1),
  ((4, 11, 4, 15),3,9537980,2),
  ((5, 8, 5, 8),1,6387780,2),
  ((5, 8, 5, 8),1,6387780,3),
  ((5, 8, 5, 8),2,2204440,1),
  ((5, 8, 5, 8),2,2204440,3),
  ((5, 8, 5, 8),2,3556124,1),
  ((5, 8, 5, 8),2,3556124,3),
  ((5, 8, 5, 13),1,265687,2),
  ((5, 8, 5, 13),1,265687,3),
  ((5, 8, 5, 13),1,6561959,2),
  ((5, 8, 5, 13),1,6561959,3),
  ((5, 8, 9, 4),1,399987,2),
  ((5, 8, 9, 4),1,399987,3),
  ((5, 8, 9, 4),3,2415356,1),
  ((5, 8, 9, 4),3,2415356,2),
  ((5, 8, 9, 13),1,148891,2),
  ((5, 8, 9, 13),1,148891,3),
  ((5, 8, 9, 13),1,11600331,2),
  ((5, 8, 9, 13),1,11600331,3),
  ((5, 8, 9, 13),1,11885564,2),
  ((5, 8, 9, 13),1,11885564,3),
  ((5, 8, 9, 13),2,9719672,1),
  ((5, 8, 9, 13),2,9719672,3),
  ((5, 8, 9, 13),2,3447420,1),
  ((5, 8, 9, 13),2,3447420,3),
  ((5, 9, 5, 9),3,1103800,1),
  ((5, 9, 5, 9),3,1103800,2),
  ((5, 9, 5, 9),3,138120,1),
  ((5, 9, 5, 9),3,138120,2),
  ((5, 9, 9, 5),3,214147,1),
  ((5, 9, 9, 5),3,214147,2),
  ((5, 10, 5, 10),1,6499464,2),
  ((5, 10, 5, 10),1,6499464,3),
  ((5, 10, 5, 10),1,2454228,2),
  ((5, 10, 5, 10),1,2454228,3),
  ((5, 10, 5, 10),1,2110725,2),
  ((5, 10, 5, 10),1,2110725,3),
  ((5, 10, 5, 10),3,3360936,1),
  ((5, 10, 5, 10),3,3360936,2),
  ((5, 10, 5, 10),3,4297251,1),
  ((5, 10, 5, 10),3,4297251,2),
  ((5, 10, 5, 10),3,7605719,1),
  ((5, 10, 5, 10),3,7605719,2),
  ((5, 11, 5, 11),1,1076100,2),
  ((5, 11, 5, 11),1,1076100,3),
  ((5, 11, 5, 11),3,5497811,1),
  ((5, 11, 5, 11),3,5497811,2),
  ((5, 11, 5, 11),3,1403588,1),
  ((5, 11, 5, 11),3,1403588,2),
  ((5, 11, 6, 15),2,403427,1),
  ((5, 11, 6, 15),2,403427,3),
  ((5, 11, 9, 15),2,8521328,1),
  ((5, 11, 9, 15),2,8521328,3),
  ((5, 11, 9, 15),2,8611180,1),
  ((5, 11, 9, 15),2,8611180,3),
  ((5, 11, 9, 15),3,1340115,1),
  ((5, 11, 9, 15),3,1340115,2),
  ((5, 11, 9, 15),3,11047143,1),
  ((5, 11, 9, 15),3,11047143,2),
  ((5, 11, 14, 11),1,10513284,2),
  ((5, 11, 14, 11),1,10513284,3),
  ((5, 11, 14, 11),2,6583339,1),
  ((5, 11, 14, 11),2,6583339,3),
  ((5, 11, 14, 11),2,4281379,1),
  ((5, 11, 14, 11),2,4281379,3),
  ((5, 11, 14, 11),2,2229940,1),
  ((5, 11, 14, 11),2,2229940,3),
  ((6, 8, 14, 8),2,11586523,1),
  ((6, 8, 14, 8),2,11586523,3),
  ((6, 8, 14, 8),2,5338271,1),
  ((6, 8, 14, 8),2,5338271,3),
  ((6, 8, 14, 8),3,13016831,1),
  ((6, 8, 14, 8),3,13016831,2),
  ((6, 8, 14, 8),3,4312487,1),
  ((6, 8, 14, 8),3,4312487,2),
  ((6, 9, 5, 14),1,8657240,2),
  ((6, 9, 5, 14),1,8657240,3),
  ((6, 9, 5, 14),2,10546996,1),
  ((6, 9, 5, 14),2,10546996,3),
  ((6, 9, 5, 14),3,6683139,1),
  ((6, 9, 5, 14),3,6683139,2),
  ((6, 9, 5, 14),3,2657503,1),
  ((6, 9, 5, 14),3,2657503,2),
  ((6, 9, 6, 9),1,1303432,2),
  ((6, 9, 6, 9),1,1303432,3),
  ((6, 9, 6, 9),2,1085579,1),
  ((6, 9, 6, 9),2,1085579,3),
  ((6, 9, 9, 6),1,5373920,2),
  ((6, 9, 9, 6),1,5373920,3),
  ((6, 9, 9, 6),1,5329228,2),
  ((6, 9, 9, 6),1,5329228,3),
  ((6, 9, 9, 6),2,14716188,1),
  ((6, 9, 9, 6),2,14716188,3),
  ((6, 9, 9, 6),3,8462528,1),
  ((6, 9, 9, 6),3,8462528,2),
  ((6, 9, 14, 5),1,7374496,2),
  ((6, 9, 14, 5),1,7374496,3),
  ((6, 9, 14, 5),2,7666803,1),
  ((6, 9, 14, 5),2,7666803,3),
  ((6, 9, 14, 5),3,2341767,1),
  ((6, 9, 14, 5),3,2341767,2),
  ((6, 10, 6, 10),2,2298247,1),
  ((6, 10, 6, 10),2,2298247,3),
  ((6, 10, 6, 10),3,14917699,1),
  ((6, 10, 6, 10),3,14917699,2),
  ((6, 10, 6, 12),2,7670931,1),
  ((6, 10, 6, 12),2,7670931,3),
  ((6, 11, 6, 11),3,5581739,1),
  ((6, 11, 6, 11),3,5581739,2),
  ((7, 8, 7, 8),1,9526808,2),
  ((7, 8, 7, 8),1,9526808,3),
  ((7, 8, 7, 8),2,2221136,1),
  ((7, 8, 7, 8),2,2221136,3),
  ((7, 8, 7, 8),2,2345848,1),
  ((7, 8, 7, 8),2,2345848,3),
  ((7, 8, 7, 8),3,11563112,1),
  ((7, 8, 7, 8),3,11563112,2),
  ((7, 8, 7, 8),3,4483956,1),
  ((7, 8, 7, 8),3,4483956,2),
  ((7, 9, 7, 9),1,1179736,2),
  ((7, 9, 7, 9),1,1179736,3),
  ((7, 9, 7, 9),1,9656539,2),
  ((7, 9, 7, 9),1,9656539,3),
  ((7, 9, 7, 9),1,9613660,2),
  ((7, 9, 7, 9),1,9613660,3),
  ((7, 9, 7, 9),3,11730008,1),
  ((7, 9, 7, 9),3,11730008,2),
  ((7, 9, 7, 9),3,9485348,1),
  ((7, 9, 7, 9),3,9485348,2),
  ((7, 9, 7, 9),3,9644620,1),
  ((7, 9, 7, 9),3,9644620,2),
  ((7, 9, 7, 14),2,193152,1),
  ((7, 9, 7, 14),2,193152,3),
  ((7, 11, 7, 11),3,14693920,1),
  ((7, 11, 7, 11),3,14693920,2)]

def direct (p : Plan) := p.2.flatMap fun c => c.2.flatMap fun r =>
  if (loc r).1 = 0 then
    (p.2.filter fun d => d.1 != c.1).map fun d => (p.1,c.1,r,d.1)
  else []

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma choices_ok : plans.flatMap direct = choices := by decide +kernel
end Paired

namespace Paired
open Slice Finset

def begins : List ℕ := [0xa4ba2ea129f79dd9c49ac99597f96a9569439319209109018f38e68da8cf8c58bc8b48ad8a78a289e89b89989889889388f88c88a88988988488087d87b87a87a8578358147f47d57b779a77e7637497307187016eb6d66c26af69d68c67c66d65f65264663b63162862061961360e60a6076056046045e25c15a158256454752b5104f64dd4c54ae49848346f45c44a43942941a40c3ff3f33e83de3d53cd3c63c03bb3b73b43b23b13b13ab3a63a239f39d39c39c39639138d38a38838738735d33430c2e52bf29a2762532312101f01d11b319617a15f14512c1140fd0e70d20be0ab09908807806905b04e04203702d02401c01500f00a006003001000000,0x3ae3a83a239c39639038a38437e37837236c36636035a35434e34834233c33633032a32431e31831230c3063002fa2fa2fa2fa2fa2fa2fa2d62b228e26a24622222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221b21420d2061ff1f81f11ea1e31dc1d51ce1c71c01b91b21ab1a419d19618f18818117a17316c16515e15715014914213b13412d12d12d12d12d12d12d12d1020d70ac08105602b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3ae3a83a239c39639038a38437e37837236c36636035a35434e34834233c33633032a32431e31831230c3063002fa2d62b228e26a24622222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221b21420d2061ff1f81f11ea1e31dc1d51ce1c71c01b91b21ab1a419d19618f18818117a17316c16515e15715014914213b13412d1020d70ac08105602b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa6ea4aa26a029de9ba99697294e92a9068e28be89a87685282e80a7e67c279e77a75673270e6ea6c66a267e65a63663062a62461e6186126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126126125e75bc59156653b5104e54ba48f46443940e3e33b838d36233730c2e12b628b26023520a1df1b418915e1331080dd0b208705c03102a02301c01500e007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def startAt (z i : ℕ) :=
  if z < 4 then (begins.getD z 0 >>> (12*i)) % 4096 else lead false z i

set_option maxRecDepth 4096 in
lemma begin_check : ∀ z ∈ range 4, ∀ i ∈ range 171, startAt z i = lead false z i :=
  by decide +kernel

lemma start_eq {i : ℕ} (hi : i < 171) (z : ℕ) : startAt z i = lead false z i := by
  by_cases hz : z < 4
  · exact begin_check z (mem_range.mpr hz) i (mem_range.mpr hi)
  rw [startAt,ite_eq_right hz]

end Paired

namespace Paired
open Finset Slice OE

def pin (z i : ℕ) :=
  let c := z ^^^ tag i
  join (fun j =>
    let a := min i j
    let b := max i j
    beacon (startAt z b + (a-lo false (tag a))))
    (List.range' (lo false c) (top false c - lo false c))

def notch (x a m : ℕ) := (x >>> (4*a)) % (1 <<< (4*m))
def slice4 (z a m b n r : ℕ) :=
  let l := loc r
  if l.2.1 < 2 then duty m n (pad m n)
  else
    let f := pin z l.2.1 ||| pin z l.2.2
    let d := pad m n
    ((notch f a m * tile 4 m d) &&& duty m n d) ||| (notch f b n * tile 4 d m)

def flatten (z p : ℕ) :=
  let w := undo z p
  liftX w.1 ^^^ liftX w.2
def value4 (z a m b n u : ℕ) :=
  flatten z (a + u % m) ^^^ flatten z (b + u % pad m n)
def grid4 (z a m b n : ℕ) :=
  meet (board false z) a m (board false z) b (pad m n)
def panel4 (z a m b n : ℕ) := panel (grid4 z a m b n) ((m*pad m n+1)/2)

def check4 (z a m b n : ℕ) (d : Panel) (c : Part) : Bool :=
  let g := c.1
  let t := c.2.1
  let r := c.2.2.1
  let v := c.2.2.2
  let e := slice4 z a m b n r
  e == 0 || (options g v).all fun f =>
    let h := need d g v f &&& e
    h == 0 || walk (fun u =>
      paired g t (raw r) v (value4 z a m b n u ^^^ lab f)) 20 0 h

def pass4 (z a m b n : ℕ) :=
  (m.gcd (pad m n) == 1 && decide (m * pad m n ≤ 2^20)) &&
    choices.all (check4 z a m b n (panel4 z a m b n))

end Paired

namespace Paired
open Finset Slice OE

variable {i j k l z p q a b m n u x y : ℕ}

lemma pin_ok (hi : i < j) (hj : j < 171) (hz : z = tag i ^^^ tag j)
    (hx : x = i ∨ x = j) : seen (pin z x) (slot false i j) := by
  have get (t : ℕ) (ht : t < 171) :
      t ∈ List.range' (lo false (tag t)) (top false (tag t) - lo false (tag t)) := by
    have h : lo false (tag t) ≤ t ∧ t < top false (tag t) := side ht false
    rw [List.mem_range'_1];omega
  apply seen_join.mpr
  rcases hx with rfl|rfl
  · refine ⟨j,by rw [show z ^^^ tag x = tag j by simp [hz]];exact get _ hj,?_⟩
    dsimp only
    rw [min_eq_left hi.le,max_eq_right hi.le,start_eq hj,seen_beacon,hz];rfl
  refine ⟨i,by rw [show z ^^^ tag x = tag i by simp [hz]];exact get _ (hi.trans hj),?_⟩
  dsimp only
  rw [min_eq_right hi.le,max_eq_left hi.le,start_eq hj,seen_beacon,hz];rfl

lemma tile_seen (hu : u < m*n) (hp : u % m = p) (hs : seen x p)
    (hb : x < (2^4)^m) : seen (x * tile 4 m n) u := by
  have hm : 0 < m := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)
  have h := congrArg (fun y : ℕ => y.testBit 3) (dTile (by decide) hm hb hu)
  rw [hp] at h
  unfold seen dot at hs ⊢
  simpa only [bit,show decide (3 < 4) = true from rfl,Bool.true_and,hs] using h

lemma notch_seen (hp : p < m) (hx : seen x (a+p)) :
    seen (notch x a m) p := by
  rw [notch,seen,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    show 4*a+dot p = dot (a+p) by unfold dot;omega,Bool.and_eq_true]
  exact ⟨decide_eq_true (by unfold dot;omega),hx⟩

lemma notch_lt (x a m : ℕ) : notch x a m < (2^4)^m := by
  rw [notch,Nat.shiftLeft_eq,one_mul,pow_mul]
  exact Nat.mod_lt _ (by positivity)

lemma high_pin {r} (hu : u < m * pad m n) (hp : u % m = p) (hq : u % pad m n = q)
    (hq' : q < n)
    (hs : (loc r).2.1 < 2 ∨
      seen (pin z (loc r).2.1 ||| pin z (loc r).2.2) (a+p) ∨
      seen (pin z (loc r).2.1 ||| pin z (loc r).2.2) (b+q)) :
    seen (slice4 z a m b n r) u := by
  have e := mark_bit (dutyD (pad_ge m n) hu (hq ▸ hq'))
  rw [slice4]
  split
  · exact e
  next h =>
    rw [seen_or,seen_and]
    rcases hs.resolve_left h with f|f
    · have hb : p < m := by
        rw [← hp]
        exact Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hu))
      exact Or.inl ⟨tile_seen hu hp (notch_seen hb f) (notch_lt ..),e⟩
    exact Or.inr (tile_seen (by rwa [mul_comm]) hq (notch_seen hq' f)
      ((notch_lt ..).trans_le (Nat.pow_le_pow_right (by decide) (pad_ge m n))))

end Paired

namespace Paired
open Finset Slice OE

abbrev Job4 := ℕ × ℕ × ℕ × ℕ × ℕ
def valid4 (w : Job4) := pass4 w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 = true
def inside (z p q : ℕ) (w : Job4) : Prop :=
  w.1 = z ∧ w.2.1 ≤ p ∧ p < w.2.1 + w.2.2.1 ∧ w.2.2.2.1 ≤ q ∧ q < w.2.2.2.1 + w.2.2.2.2

variable {i j k l z a b m n u p q : ℕ}

lemma pair_read (hi : i < j) (hj : j < 171) (hz : z = tag i ^^^ tag j)
    (p : ℕ) (he : p = slot false i j) :
    flatten z p = liftX i ^^^ liftX j ∧
    ∀ t < 171, atD 4 (W*t+p) (board false z) = atD 1 t (liftX i ^^^ liftX j) := by
  refine ⟨by simp only [flatten,he,undo_pair hi hj hz],fun t ht => ?_⟩
  rw [he,hz]
  exact (pair_cell false hi hj (le_refl 171) ht).2

lemma rect4 (hi : i < j) (hj : j < 171) (hk : k < l) (hl : l < 171)
    (hz : z = tag i ^^^ tag j) (hw : z = tag k ^^^ tag l)
    (hc : m.Coprime (pad m n))
    (hp : a ≤ slot false i j) (hp' : slot false i j < a+m)
    (hq : b ≤ slot false k l) (hq' : slot false k l < b+n) :
    ∃ u < m*pad m n, u % pad m n < n ∧
      a+u % m = slot false i j ∧ b+u % pad m n = slot false k l ∧
      value4 z a m b n u = (liftX i ^^^ liftX j) ^^^ (liftX k ^^^ liftX l) ∧
      Holds (grid4 z a m b n) u (value4 z a m b n u) := by
  obtain ⟨u,hu,hp2,hq2⟩ := cross hc (show slot false i j - a < m by omega)
    ((show slot false k l - b < n by omega).trans_le (pad_ge m n))
  have ep : a + u % m = slot false i j := by omega
  have eq : b + u % pad m n = slot false k l := by omega
  obtain ⟨p1,p2⟩ := pair_read hi hj hz _ ep
  obtain ⟨q1,q2⟩ := pair_read hk hl hw _ eq
  have e : value4 z a m b n u = (liftX i ^^^ liftX j) ^^^ (liftX k ^^^ liftX l) := by
    rw [value4,p1,q1]
  refine ⟨u,hu,by omega,ep,eq,e,?_⟩
  rw [e]
  exact read_meet hu rfl rfl p2 q2

end Paired

namespace Paired
open Finset Slice OE

def front (z c : ℕ) := lead false z (lo false c)
def back (z c : ℕ) := lead false z (top false c)

def strips (z e l t : ℕ) : ℕ → List Job4 → Bool
  | p, [] => decide (e ≤ p)
  | p, w :: s =>
    let valid := (w.1 == z && decide (w.2.1 ≤ p) && decide (w.2.2.2.1 ≤ max p l) &&
      decide (t ≤ w.2.2.2.1 + w.2.2.2.2))
    strips z e l t (if valid then max p (w.2.1+w.2.2.1) else p) s

def covers4 (s : List Job4) := ∀ z ∈ range 8, ∀ c ∈ range 8, ∀ d ∈ range 8,
  z ^^^ c ≤ c → c ≤ z ^^^ d → z ^^^ d ≤ d →
  strips z (back z c) (front z d) (back z d) (front z c) s = true

lemma strips_ok {p q t e l z k : ℕ} {s : List Job4}
    (hc : strips z e l t k s = true) (h1 : k ≤ p) (h2 : p < e)
    (h3 : l ≤ q) (h4 : q < t) (hle : p ≤ q) : ∃ w ∈ s, inside z p q w := by
  induction s generalizing k with
  | nil => rw [strips,decide_eq_true_eq] at hc;omega
  | cons w s ih =>
    rw [strips] at hc
    by_cases h : inside z p q w
    · exact ⟨w,List.mem_cons_self,h⟩
    have hstep : ∃ v ∈ s, inside z p q v := by
      apply ih hc
      split
      next he =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
        by_contra hh
        exact h ⟨he.1.1.1,by omega,by omega,by omega,by omega⟩
      exact h1
    obtain ⟨v,hv,eq⟩ := hstep
    exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩

set_option maxRecDepth 4096 in
lemma tags_sorted : ∀ i ∈ range 170, tag i ≤ tag (i+1) := by decide +kernel

lemma tags_step {i j} (hi : i ≤ j) (hj : j < 171) : tag i ≤ tag j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ j ih =>
    rcases eq_or_lt_of_le hi with rfl|g
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (tags_sorted j (mem_range.mpr (by omega)))

lemma pair_zone {i j z : ℕ} (hi : i < j) (hj : j < 171) (hz : z = tag i ^^^ tag j) :
    front z (tag j) ≤ slot false i j ∧ slot false i j < back z (tag j) := by
  have e := side hj false
  constructor
  · apply le_trans (monotone false z e.1)
    rw [hz]
    exact Nat.le_add_right _ _
  have l : slot false i j < lead false z (j+1) := by
    rw [hz]
    exact (pair_cell false hi (Nat.lt_succ_self _) hj (by decide : 0 < 171)).1
  exact l.trans_le (monotone false z e.2)

lemma covered {i j k l z : ℕ} {s : List Job4} (hc : covers4 s)
    (hi : i < j) (hj : j < k) (hk : k < l) (hl : l < 171)
    (hz : z = tag i ^^^ tag j) (hw : z = tag k ^^^ tag l) :
    ∃ w ∈ s, inside z (slot false i j) (slot false k l) w := by
  have h8 (x : ℕ) : tag x < 8 := Nat.mod_lt _ (by decide)
  have hb : z < 8 := by rw [hz];exact Nat.xor_lt_two_pow (n:=3) (h8 i) (h8 j)
  have h := hc z (mem_range.mpr hb) _ (mem_range.mpr (h8 j)) _ (mem_range.mpr (h8 l))
  rw [show z ^^^ tag j = tag i by simp [hz],show z ^^^ tag l = tag k by simp [hw]] at h
  have a := pair_zone hi (by omega) hz
  have b := pair_zone hk hl hw
  refine strips_ok (h (tags_step hi.le (by omega)) (tags_step hj.le (by omega))
    (tags_step hk.le hl)) a.1 a.2 b.1 b.2 ?_
  have t : slot false i j < lead false z l := by
    rw [hz]
    exact (pair_cell false hi (by omega : j < l) hl.le (by decide : 0 < 171)).1
  apply t.le.trans
  rw [hw]
  exact Nat.le_add_right _ _

end Paired

namespace Paired
open Finset Slice OE

variable {U : ℕ → ℕ} {g : Frame} {cs : List Group} {l s : List ℕ} {t v f r : ℕ}

lemma ready (a : scanned) (h : Profile U) (hg : Along U g)
    (hp : (g,cs) ∈ plans) (hc : (t,l) ∈ cs) (hd : (v,s) ∈ cs) (ht : t < 16)
    (hdiff : v ≠ t) (hl : 1 ≤ (edges (U t)).card) (hu : (edges (U t)).card ≤ 2) :
    ∃ r, (g,t,r,v) ∈ choices ∧ Small U t r ∧ (loc r).1 = 0 := by
  obtain ⟨r,hr,hq⟩ := get_small a h hg hp hc ht hl (by omega)
  have h0 := hq.2.2 hu
  refine ⟨r,?_,hq,h0⟩
  rw [← choices_ok]
  refine List.mem_flatMap.mpr ⟨_,hp,List.mem_flatMap.mpr ⟨_,hc,
    List.mem_flatMap.mpr ⟨_,hr,?_⟩⟩⟩
  simp only [h0,ite_true]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hd,bne_iff_ne.mpr hdiff⟩,rfl⟩

variable {z a m b n u : ℕ}
lemma nonzero_seen {x : ℕ} (hs : seen x u) : (x == 0) ≠ true := by
  intro he
  rw [seen,eq_of_beq he,Nat.zero_testBit] at hs
  contradiction

lemma report (h : Profile U) (hg : Along U g)
    (hp : pass4 z a m b n = true) (hd : (g,t,r,v) ∈ choices) (hr : Small U t r)
    (hu : u < m * pad m n) (hs : seen (slice4 z a m b n r) u)
    (hc : Holds (grid4 z a m b n) u (value4 z a m b n u))
    (hx : perp (value4 z a m b n u))
    (hf : Track U (value4 z a m b n u) v f) : named U := by
  obtain ⟨hp,hp'⟩ := Bool.and_eq_true_iff.mp hp
  have hlim : m * pad m n ≤ 2^20 := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
  have ht := List.all_eq_true.mp hp' _ hd
  unfold check4 at ht
  have e := (Bool.or_eq_true_iff.mp ht).resolve_left (nonzero_seen hs)
  have k := List.all_eq_true.mp e _ (options_at h hg hf hx)
  have y : seen (need (panel4 z a m b n) g v f &&& slice4 z a m b n r) u :=
    seen_and.mpr ⟨need_at h (by omega) hc hg hf,hs⟩
  have ok := walk_good ((Bool.or_eq_true_iff.mp k).resolve_left (nonzero_seen y))
    (hu.trans_le hlim) y
  rw [zero_add] at ok
  exact paired_good h hg hr.1 (r:=v) ⟨hf.1,hf.2.2⟩ ok

end Paired

namespace Paired
open Finset Slice OE

variable {U : ℕ → ℕ} {g : Frame} {t v r i j k l z a m b n u f : ℕ}

def Four (U : ℕ → ℕ) (v i j k l : ℕ) :=
  i < j ∧ j < k ∧ k < l ∧ l < 171 ∧ tag i ^^^ tag j = tag k ^^^ tag l ∧
  edges (U v) = {i,j,k,l} ∧ perp (liftX i ^^^ liftX j ^^^ (liftX k ^^^ liftX l)) ∧
    ∃ a, Track U (liftX i ^^^ liftX j ^^^ (liftX k ^^^ liftX l)) v a

lemma four_of (h : Profile U) (hv : v < 16) (he : (edges (U v)).card = 4) :
    ∃ i j k l, Four U v i j k l := by
  let s := (edges (U v)).sort (· ≤ ·)
  have hl : s.length = 4 := (length_sort _).trans he
  have hn : s.Nodup := sort_nodup _ _
  have hs : s.toFinset = edges (U v) := sort_toFinset _ _
  have ho : s.SortedLT := sortedLT_sort _
  have ht : ∀ i ∈ s, i < 171 := fun i hi =>
    (mem_Ico.mp (mem_filter.mp ((mem_sort _).mp hi)).1).2
  obtain ⟨e,f,hf,eq⟩ := decode h hv hn hs
  have hx := orth ht
  obtain ⟨i,j,k,l,hq⟩ := List.length_eq_four.mp hl
  rw [hq] at e hs ho hx eq ht
  simp only [List.sortedLT_cons,List.mem_cons,forall_eq_or_imp] at ho
  simp only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] at e hx eq
  rw [← Nat.xor_assoc,Nat.xor_eq_zero_iff] at e
  rw [← Nat.xor_assoc] at hx eq
  exact ⟨i,j,k,l,by tauto,by tauto,by tauto,ht l (by simp),e,by simpa using hs.symm,
    hx,f,hv,hf,eq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma split2 : choices.all (fun c => decide ((loc c.2.2.1).2.1 < (loc c.2.2.1).2.2)) =
    true := by decide +kernel

lemma touching {j k : ℕ} (h : ¬j < 2) (d : j < k) (hu : (trail U).card ≤ 5)
    (ht : t < 16) (hv : v < 16) (h4 : (edges (U v)).card = 4)
    (eq : edges (U t) = shown (0,j,k)) :
    j ∈ edges (U v) ∨ k ∈ edges (U v) := by
  have hc : 2 ≤ (edges (U t)).card := by
    have hb : ({j,k} : Finset ℕ) ⊆ edges (U t) := by
      rw [eq]
      intro x hx
      simp only [shown,mem_filter,mem_insert,mem_singleton] at hx ⊢
      exact ⟨Or.inr hx,by omega⟩
    simpa only [card_pair d.ne] using card_le_card hb
  have h1 := card_le_card (union_subset (subset_trail (U:=U) (t:=t) ht)
    (subset_trail (U:=U) hv))
  have h2 := card_union_add_card_inter (edges (U t)) (edges (U v))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (edges (U t) ∩ edges (U v)).card by omega)
  obtain ⟨hxt,hxv⟩ := mem_inter.mp hx
  rw [eq] at hxt
  simp only [shown,mem_filter,mem_insert,mem_singleton] at hxt
  rcases hxt.1 with hx|rfl|rfl
  · omega
  · exact Or.inl hxv
  exact Or.inr hxv

lemma overlap (hu : (trail U).card ≤ 5) (hr : Small U t r) (h0 : (loc r).1 = 0)
    (hd : (g,t,r,v) ∈ choices)
    (hv : v < 16) (h4 : (edges (U v)).card = 4) :
    (loc r).2.1 < 2 ∨ (loc r).2.1 ∈ edges (U v) ∨ (loc r).2.2 ∈ edges (U v) := by
  by_cases h : (loc r).2.1 < 2
  · exact Or.inl h
  right
  have d := List.all_eq_true.mp split2 (g,t,r,v) hd
  rw [decide_eq_true_eq] at d
  have he : loc r = (0,(loc r).2.1,(loc r).2.2) :=
    Prod.ext h0 rfl
  exact touching (t:=t) h d hu hr.1.1 hv h4
    (hr.2.1.trans (congrArg shown he))
end Paired

namespace Paired
open Finset Slice OE

def allLong := ∃ s, covers4 s ∧ ∀ w ∈ s, valid4 w

variable {U : ℕ → ℕ} {g : Frame} {cs : List Group} {l s : List ℕ} {t v r : ℕ}
lemma pins4 {i j k m z x : ℕ} (hi : i < j) (hj : j < k) (hk : k < m) (hm : m < 171)
    (hz : z = tag i ^^^ tag j) (hw : z = tag k ^^^ tag m)
    (hx : x ∈ ({i,j,k,m} : Finset ℕ)) :
    seen (pin z x) (slot false i j) ∨ seen (pin z x) (slot false k m) := by
  simp only [mem_insert,mem_singleton] at hx
  rcases (or_assoc.mpr hx) with ha|ha
  · exact Or.inl (pin_ok hi (by omega) hz ha)
  exact Or.inr (pin_ok hk hm hw ha)

set_option maxHeartbeats 400000 in
lemma large (a : scanned) (o : allLong) (h : Profile U) (hg : Along U g)
    (hp : (g,cs) ∈ plans) (hc : (t,l) ∈ cs) (hd : (v,s) ∈ cs) (ht : t < 16)
    (hv : v < 16) (hdiff : v ≠ t) (hlim : (trail U).card ≤ 5)
    (hl : 1 ≤ (edges (U t)).card) (hu : (edges (U t)).card ≤ 2)
    (h4 : (edges (U v)).card = 4) : named U := by
  obtain ⟨r,hd',hr,h0⟩ := ready a h hg hp hc hd ht hdiff hl hu
  have hov := overlap hlim hr h0 hd' hv h4
  obtain ⟨i,j,k,m,hi,hj,hk,hm,hw,he,hx,f,hf⟩ := four_of h hv h4
  rw [he] at hov
  obtain ⟨jobs,cov,ok⟩ := o
  obtain ⟨⟨z,α,w,β,n⟩,hjob,hb⟩ := covered cov hi hj hk hm rfl hw
  have hpass := ok _ hjob
  change pass4 z α w β n = true at hpass
  obtain ⟨hz,hp1,hp2,hq1,hq2⟩ := hb
  have hw' : z = tag k ^^^ tag m := hz.trans hw
  have hcop := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpass).1).1
  change w.Coprime (pad w n) at hcop
  obtain ⟨u,hu',hun,ep,eq,y,hc'⟩ := rect4 hi (by omega) hk hm hz hw' hcop hp1 hp2 hq1 hq2
  rw [← y] at hx hf
  refine report h hg hpass hd' hr hu' ?_ hc' hx hf
  apply high_pin hu' rfl rfl hun
  rw [ep,eq,seen_or,seen_or]
  rcases hov with b|b|b
  · exact Or.inl b
  · rcases pins4 hi hj hk hm hz hw' b with d|d
    · exact Or.inr (Or.inl (Or.inl d))
    exact Or.inr (Or.inr (Or.inl d))
  rcases pins4 hi hj hk hm hz hw' b with d|d
  · exact Or.inr (Or.inl (Or.inr d))
  exact Or.inr (Or.inr (Or.inr d))

end Paired

namespace Paired
def slabs : List Job4 := [(0, 0, 58, 0, 2665),(0, 58, 59, 58, 2607),(0, 117, 61, 117, 2548),(0, 178, 62, 178, 2487),(0, 240, 64, 240, 2425),(0, 304, 66, 304, 2361),(0, 370, 67, 370, 2295),(0, 437, 70, 437, 2228),(0, 507, 72, 507, 2158),(0, 579, 74, 579, 2086),(0, 653, 77, 653, 2012),(0, 730, 80, 730, 1935),(0, 810, 84, 810, 1855),(0, 894, 88, 894, 1771),(0, 982, 92, 982, 1683),(0, 1074, 98, 1074, 1591),(0, 1172, 104, 1172, 1493),(0, 1276, 112, 1276, 1389),(0, 1388, 122, 1388, 1277),(0, 1510, 135, 1510, 1155),(0, 1645, 152, 1645, 1020),(0, 1797, 179, 1797, 868),(0, 1976, 226, 1976, 689),(0, 2202, 336, 2202, 463),(0, 2538, 127, 2538, 127),(1, 0, 241, 301, 647),(1, 241, 60, 301, 647),(1, 301, 245, 546, 402),(1, 546, 216, 762, 186),(2, 0, 388, 546, 402),(2, 388, 158, 546, 402),(3, 0, 135, 1554, 1152),(3, 135, 135, 1554, 1152),(3, 270, 135, 1554, 1152),(3, 405, 135, 1554, 1152),(3, 540, 135, 1554, 1152),(3, 675, 135, 1554, 1152),(3, 810, 135, 1554, 1152),(3, 945, 135, 1554, 1152),(3, 1080, 135, 1554, 1152),(3, 1215, 135, 1554, 1152),(3, 1350, 135, 1554, 1152),(3, 1485, 69, 1554, 1152)]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
lemma slabs_ok : covers4 slabs := by unfold covers4; decide +kernel
end Paired
