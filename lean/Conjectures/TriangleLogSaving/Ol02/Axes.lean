import Conjectures.TriangleLogSaving.Ol02.Quotient

/- For an injective image with at most five active coordinates,
   projecting away a coordinate whose singleton is absent is bijective
   onto the power set of the remaining four coordinates. Hence every
   coordinate there gives a singleton or a pair through the omitted
   coordinate. Verify compatibility of any such four words.
   The low-bit lookup is used only to choose a bit to remove. The
   sweep lemmas verify that every set bit is examined. -/
namespace Four
open Finset Slice OE Paired Trip

abbrev Fan := ℕ × ℕ × ℕ
def count (p : Fan) := p.2.1
def token (p : Fan) (i : ℕ) := (p.2.2 >>> (24*i)) % 16777216
def root (r : ℕ) := r / 65536
def vertex (r : ℕ) := (r >>> 8) % 256
def axis (r : ℕ) := r % 16
def ink (r : ℕ) := (r >>> 4) % 16
def column (r : ℕ) := lifted (root r) ^^^ lifted (vertex r) ^^^ lab (ink r)
def combineFans (p q : Fan) :=
  (p.1,count p + count q,p.2.2 % (1 <<< (24*count p)) ||| (q.2.2 <<< (24*count p)))
def labelAt (c j a t : ℕ) := c*65536+j*256+a*16+t

def aimData : ℕ := 0x4260000000080000140200000004000088000000211000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def lowData : ℕ := 0x1c0000000a00f3d00800001c0c0006b000f6d290006017e4002ca39fd500048e002278000000000036880000000000000a0600000000001d8400000cd8f4800513001e94000003b60010253b0a4003dd800000aaf728002002a9b6d567f20039120f0000013f8001940036ec27fa1c180015baa8b205c4bc001d040000051cf980079ac045280006ed3e0007d00000108fa2800001bb800781000786e615d000f7b618009a275c000000015b92a8000016e8000000000000000000026bc823e000000005476060030c800001319d00000017f1df0000008740044600000000000ac20000072c0002d8002cd000000000008d8f10000003a4dcb9700000000000765627d5c00518000ce800000b4a0000077c00000279d0d0010c242491fb90d800708000000510000090dc0031a676b50003c5ca6284004d8000000000bfb76000001e2000000a5800001c1c000001571d1317a69ca000000000017ea10800e03f6c007d2d56003f32ed2da0030e8006ac0bf6a0003f30bc0020a00000000000a457a80a00001e000000000013ca45000000001530000fe0000016900182d339f4d97dec00429000615da0009ba0000000044e00000000ba1693f09c3a0d5eab18000000001e000eb8000002256a8ce40000019000000000d7200321800578001f8800000000006dfa83937ba800001a5400000000002d680011dd93a7c973cce5000000000000005b6b344880046080400000000e96199d638700139c3b0f6cde7a80031e93edc42b800000f5400000df6ccc000000010540062b0000000045e44600000516a8be6288800000002c40000000000018b9dc1600017c001ea000750b0304000000000000000ccfc5da40000079893e45800ebc000003f60002d7cb8003bc0000000098600394c69000002850005a2000004e2fb18690380c000990005cd0000000053e0000022e8006dc0022d8000aa00000000000002e536b000000000007759fc00344000e3fdf0000003c8000000008720a0000010f1210000011d80011000022994000000ef400281d36ab800000b200034145007c0037400000000000000001ac6240000000014dca868e00159e2d20600000000000002260008322b757e7d000001c9578000001b800058c000007c13412c800559001a9c00000000000001ee7f82bc0000037c0000068c0000013b8000008f47a80003a00392ef4000000c800048d2009321200000000000000a240000000000000000000000f78006c200032a8800106d0f80000000141000a580000041700000000000d6e1f6718000000002800019b5a97b98c0000022fa11000002d4f0e00196a1fc98000003700004d8002cca453880000042a0000000021600082c9a000fa6758000002e40026cfeca5dc25740000019a23c800001b0800724000000000000006540015eacb7d4378002265724b000aaf1380000000000000000630b2c000000000004680027583c5d8000000000032b000dec004bf74bbb40000000000000000001e1c00115af80000040c001d1000000000001e00005e60000000061a0a5f5800000000000004614c9ce6315080000003352200000383bb9a7aa03fb46cfa4001320009d558800a116180000000052400000000002ff79dd46000240d5001ed51c335c0a001f800046f64c0023100053400000234000003b0276000005581a824c006850005cc0007138a377e40008a60035c19fd44000000000001040001e5b0001feefd000b1c000000014e07e8000000034e6ebd80000000007760000036f001de7ecc3400077c545f7fc60028fcef0010991257700000000692e996cfa41e70018a2a1000000327ad800a0e024000000000000008700000000000d58000000ac4e9bc4000000c40035a567b4c000001d35cbc86b144b000001d17840000011680000000350000001554e10007f4001dc1dc4427928200000074000552a023fee7902bb7fe4a9a9e00000000160ba469000000956aa80000000041664140bccd28006231daf86ef3d7eddee80029a000003637fc83a000002b6001712b90002ad4e800000c618d8006379a8a840000000041b3a000ff47680000045f8bc007ea001bc8000000145e9c2800001e93bd0000014e4000000000002609400058eca000644001336e77d55c6ead33c2a000001970000012c1a7c20000b444f000ad4000000000000cc64000000000000000003f58f5e50731e6765156f65700000000058000000000002ad000000006b214c001578000010f400000d00002448000000030d8000000013e800ed40000005900000000000816f58001080ce30400395fead732700099600007000af63b00018600050c0000045200399000000276f4c75f0cd2400000368003c9b4d00000149b735ba0000024100131f9c000000000bc3df001898007b304eb25048000000007800000048000000001d54003e47a0bfcfc0007492a982d4abc26e400000f89ce81aca160cf68170f16f468f9c8006c6003b88000000025a8000000030e7bd00000000000c7a00000000000002eb2c1ab800176343000a76a48000000036380004b324003202a93ff553b9273769d1800000000000000000024e800d93bffed0000003f97f1fe001ffc00000000000006da9737fe105c90000000039d886001e08000000000000017800000000000000002a33e336ad0839000ae7255aa000ffe7205400088000000000f24597269be000005c76820023980089a00000449aea6740000000090d431ec0000000045c92a705044d6000000ac800000000000000000000053d000003d900075a00000000001af7bb51cd1e00000000ac8000003b5a9e0015380052e00319e71fce000002633280000063900028c0027a001fc874f2f000b6800206000e879bf360018e8006c476c0007d8007342e66bce1e4712920205000ea8002a44c0001cf0f84047ff292d0000b916e0000019540000000000041800a9608169800cce000007f13580000000030e00000109000724007285cfacfc9000cef49af7800deeb7e9a0788de00000000fd600000638000f1ffe80023c5040000053e000001dd2e29cfc2993cb00025800000093598e930000021a8b43aa0004e00000092400686000dd5194e99f7e7a4180026600398e32000000001290000000000000010e8600042a21800000001fb6dfc7b8560000070f000000003cb0000000054e000970006f54bca5400000047f080076800002075800000b580030b62c0029500068a00000000b31d68068006220014666a0000000017d0000028b8000000000051b710000000000000000038900000189580000003fa000000cf400000f18000001af5dc000007a7cb36c8600000000033c000efa6b40000000000396800b50000007b100000000000aa0000003ae7032f40018a4215d80053c000c70001f200123e2277f00000235800000000000000000031f000d9ad908671abc400000000ad2000000000006d67b000000d3c000683980000051009e29d3e1585160000000000025f0b000abc00395d150010cc004d50011c60f2ea3ed79e43966000002b0222d6c00000494b2e18c00000001e540074dfbe00000000000000000000010e5928000000000067a587a900000000000000285a521e97a70b4d2000000000017c800000001ba8000006154bc0012f000001f68001a2368006fa00000052d74000018000005c4000df800bb068662bd48354dc0000000f4dac8d30c1a0003d8000010eb0c0560c8000004720013100000079a6d815800000002a331d001bf0005c60000032380067c66800000001ae80066e000b5c004de4bab84407ee00148c000002dc9284cce6000102de3c84b60169380000000187800cac6a8003ab0000031d80000029309cd2000180000000000000000000067ac7053795be4004db2d6008004cf00000000401001148000000003400000000000000404374392b69218fe370002b8000000002fa288003e60c20011540000031e0000c5a0b7c000000000000000012d00000000000de7a10002a200000000000000d2c00462001884001e503834c00000428003454a600119c005b4000000f0763478000000000857c400174001eb4a7000000000005ac4ec0012b80000000000000e23e200000000000000000d16000cb000251c28004070000032ee5b001f280000037a0030a4420014a00000010239c006489372cc0064c15d64ab8000000000000000011dd7a924720c9800000000fbd32c1f904000006e34a13df2ffa9c7e37fcc800000cd0006d99d19e4000000009bf4b00000000146abb00000000000000000005c00017ac0059c000003a0000962000007fe4910e2f80000000000000000071c5b8000017f4002fd136000001d8551c7e1200028fd08ad00000000000000166003b15a285a27de15b8e08003e7b53000000006c8001f78000c5001dc8000000001cc00000001614bc800499e52337d5001161b40004320013f03bd5cac00000095e0034481a8fa00000000000135070000004c7f480032524c001376f000204af0000001fc5050008d5171382e1ad40d800001f5a7674918c00054da3001a74eccfe00000310000b8200000000f421277200056400339800001218004086b2000001b10005d40000094e0c800000000ba400136000bef6bc4000167828cdc000a0e6980000000000191fdfcd0000003f800000184d614c71aa9c0010cb4193000000386000f7e00000000000000002eb001ca80020d9180038b800000002891f3000000002c00ee00096000000000000000019133580007ac3000000dec0000047c00005495000c3da1fb000000000000000a4a000000009e8000000000017b4002a5000eff62800f229ec0b8000008afa300008c000000005000014cfbce4f43c0003a0240000078e00000000000000003b680000072c002180000000000000000000000112001f0000000d38004570000000039600017000013000000007700013d400465000178cc000000256468000000009f800fe00015b800001891ad0002c3708e700000000000379ccd5a23f000110002071e8001826fc42e437bb154bd903e000718720000000000000035928ed30000000003410442c0000000045b8900065800035000000ca8af800000000000c442e514004990000000016c000000005e000000000000000e6346b3f96f569e7000cfd83bfc4a95c6002288000004453535f00000000000000232e71f7ca31a8007ce00000000751d9c000000006d4002a8be31efdfa675b7f1a0000000000000000000000c5c000004be000b542c02200000182000001a8800000000f191f752c6f7c000a1c622bf766000001672618b4001db8ef47e002c68005300000000000000000000000000000009c062400000000000000000d80000000000044800026732e000014608a0008b890f8a000000000017d0006250000002ff1e454000007f60004f7b5800000001161770000030900002d63000000000000000be016003c1800e6bec0002fc0003b800000ba6000a8800fae0000000000169c0000000116400000ee6ecbf20a0001b07900005b2000d49c6bd80008da7065c0027c000a131e0002921d0001870000015f7c4daf001eb9bf3198d0002b334c4f20000000000000000000000000670039854b4309b30000012d247a48ea00019b000000db800000003783480016c41f80000000000000000001c6800f2c000005e80000004c73febed40005826ca000004907ea00000000ce06b80059b00060400000e28af400000eba0000022852de2c00000000040000006aedd80000049c00000142000cf170000000003c53140004700000000000000000001fcc00000000000006be230a3c00000196910000000015ff36aba00000000000000000000000009ac004cad1c0000000000000389800e760000075681e00313b5bd78000cca6e000000c035d000000000000010fba380000000323000257334000000005938c0002f7c374890700146ae2ed857ef880000034a000001d19da0000040a00000000000000da5fa629000000003c300000212800000000000de00000000697001edb30000b0ebda8f0000000001565ee2c0000038b6f853c002cc000002fb0000019a4006e2419f379f000000002b5800a8800000000000c400048100194000000001aa0160000001f3bc000381d64003ee00022c000001e600209000000000004880000030b800000001c641121ba6000445c55058000003d600000123000d7800000000000000000014af5f800000c5706000000000000000608cec1dfb66400000000338b569a800862002d87581089c40039f0008787e0000003a80056fc69fdf77f77122f9c00000000a1c002ac001d9de9e4b306000000007b8003a930293cd800000068008aebc9a3f72d80000006c000000003d200000000000a50000e6e66e5dd3e4f0019900078f0ea000004ad162000000000000012c8006116540000070c00000675001536b9c4100177cd9000000002f2000e9400350af1000000001bc00000260d43000002905b9000000000007fc0006cfc9b3a000000009468e7d5254000497e3800c92001f665cdac0000073d0000038e000b6a000384630711e89740626a30c006e180b2917c4d0000000000003e0001849270000013c00006e000003dd726000492b400021774800062ca4000000019ec875cbe9c3d00016700142c000000001a5be800e36002c4f80000001d79a600000000000360002d738ae78fc8bf0000000008c800000001347106b000000715dab3a9b3422d28000a60000000003c80090a42800000000cbc000f9ee8000005d4001cc000256ce40000051df8c0000006ddbc7b4006e6b90000005ab001b48000004a7b6f67e01000003023219713e961000f4000196800944003313e5001a9bda162000dd0007ac0000000000000181c2d000c840002384b00000192000c3e388d40001b0000004bb001f03ce0003fa000000009faf6000000001e8bdc55318eb14000000007500023b00086800000000cde78705670000a47a3dfc00000000001821d8800000cdb206dc000e4400384938cc0000009d7034003f3980000000000019f000000000000004a5000000000003768e8c68000010600000000195ecb2132df9940000000000000000af2001f462ebb29c8000d246800000000000b134cb6cfc00029f800d52002af8007ee734a8000bc7edc000000018b1c100063e000b2c615de000000000000000000044cd1948000048474fa8006ee000002be0013f000000000000002a0000f1a38000924003d7d19a980000020376711dcd800a9000000000fd04fbc1690001e6c00000850000000006840028a0000000005e8000012e800000d9400000155ab71baae8000000000000060e35c003d1c14000145c3000b784b000000176c5ccc00038400000001a04000000017b800000d1000308e45000c8c00000000000007fb000000abd9f001dbcbb00095812800502001a6800000000b982718ed5a000000000e9904000009e2ef3a1fb90007200045400016c9e000cc7818706d0000c9c005dd968000007cb6ce0000017f74c002c500000043c8a622000000002f9fa915b8ea6d1cbeac00000a42000005e56c46ac00000496000006bb000000007530010ec00104344000000dbb08002f9800001a940000000104c0000005ab480056c00000000000001984000000000025f0009400038cc0300000047800000000000006aa000005d1f8600366000000000220003f5e7c00702000e3800000371950000cffba729bf8000433e636a00fca0005d152608b6c00000001db00000000180c00000fa200000101000b3c004006a40000000060380000000

def aim (w : ℕ) := (aimData >>> (16*w)) % 65536
def bitMap (p : Fan) :=
  let offset := (65536+256)*p.1
  join (fun i =>
    let r := token p i
    if offset ≤ r then 1 <<< (r-offset) else 0) (List.range (count p))
def checkFan (p : Fan) :=
  let m := bitMap p
  let c := p.1
  (List.range 171).all fun j => decide (j ≤ c) || tag c != tag j ||
    (List.range 16).all fun a =>
      let y := aim (pop (lifted c ^^^ lifted j ^^^ lab a))
      let v := m >>> (256*(j-c)+16*a)
      (v &&& y) == y

def findBit (x : ℕ) :=
  let b := x ^^^ (x &&& (x-1))
  (lowData >>> (11*(b % 4099))) % 2048
def highBit (i : ℕ) := 1 <<< (8*i+7)
def sweep (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,x => x == 0
  | n+1,x =>
    if x == 0 then true else
      let i := findBit x
      f i && sweep f n (x ^^^ highBit i)

def sizeF (p : Fan) := if count p % 23 = 0 then count p+1 else count p
def spreadF (p : Fan) :=
  let n := sizeF p
  storeN 184 ((List.range n).map (fun i => column (token p (spin n i))))
def expect (p : Fan) (u : ℕ) :=
  storeN 8 ((List.range (count p)).map (fun i => wgt (axis (token p i) ^^^ u)))
lemma axis_lt (r : ℕ) : axis r < 16 := Nat.mod_lt _ (by decide)

end Four

namespace Four
open Finset Slice OE Paired Trip

def axisList (p : Fan) := storeN 8 ((List.range (count p)).map fun i => axis (token p i))
def markAxis (p : Fan) (a : ℕ) :=
  same8 (count p) (axisList p ^^^ a * fill (count p)) >>> 7 &&& fill (count p)
def lookupF (p : Fan) (u : ℕ) :=
  join (fun i => markAxis p i * wgt (i ^^^ u)) (List.range 16)

variable {i j a x y n w : ℕ} {p : Fan}

lemma sm8 (hi : i < n) (hx : atD 8 i x < 16) :
    atD 8 i (same8 n x) = if atD 8 i x = 0 then 128 else 0 := by
  have h (j) (hj : j ≤ i) : atD 8 j (x &&& 127*fill n) + atD 8 j (127*fill n) < 2^8 := by
    rw [dAnd,fill,dFill (by decide) (by decide) (hj.trans_lt hi)]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right Nat.and_le_right _) (by decide : 127+127 < 2^8)
  have h' (v) (e : v ∈ range 16) :
      ((((v &&& 127) + 127) ||| v) &&& 128) ^^^ 128 = if v = 0 then 128 else 0 :=
    (show ∀ v ∈ range 16,
      ((((v &&& 127) + 127) ||| v) &&& 128) ^^^ 128 = if v = 0 then 128 else 0
      by decide +kernel) _ e
  rw [same8,dXor,dAnd,dOr,dAdd h,dAnd,fill,dFill (by decide) (by decide) hi,
    dFill (by decide) (by decide) hi,h' _ (mem_range.mpr hx)]

lemma extract7 (hi : i < n) (x) :
    atD 8 i (x >>> 7 &&& fill n) =
      if (atD 8 i x).testBit 7 then 1 else 0 := by
  rw [dAnd,read8 hi,show 1 = 2^1-1 by decide,digit,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2^1 ∣ 2^8),← Nat.shiftRight_add,bit,
    decide_eq_true (by decide : 7 < 8),Bool.true_and,Nat.add_comm 7,show 2^1-1 = (1 : ℕ) by decide]
  simpa only [digit,Nat.one_mul] using bitD x (8*i+7)

lemma axes_get (hi : i < count p) : atD 8 i (axisList p) = axis (token p i) := by
  have g (t) : axis (token p t) < 2^8 := (axis_lt _).trans (by decide)
  rw [axisList,store_map (f:=fun t => axis (token p t)) (fun j _ => g j)
    (show i < (List.range (count p)).length by simpa),List.getElem_range]

lemma mark_get (hi : i < count p) (ha : a < 16) :
    atD 8 i (markAxis p a) = if axis (token p i) = a then 1 else 0 := by
  have e : atD 8 i (axisList p ^^^ a * fill (count p)) = axis (token p i) ^^^ a := by
    rw [dXor,axes_get hi,fill,dFill (by decide) (ha.trans (by decide : 16 < 2^8)) hi]
  have h : atD 8 i (axisList p ^^^ a * fill (count p)) < 16 := by
    rw [e]
    exact Nat.xor_lt_two_pow (n:=4) (axis_lt _) ha
  rw [markAxis,extract7 hi,sm8 hi h,e]
  simp only [Nat.xor_eq_zero_iff]
  split <;> decide

end Four

namespace Four
open Finset Slice OE Paired Trip

variable {i k v : ℕ} {p : Fan}

lemma join_digit {l : List ℕ} {f : ℕ → ℕ}
    (h : ∀ a ∈ l, atD 8 i (f a) = if k = a then v else 0) :
    atD 8 i (join f l) = if k ∈ l then v else 0 := by
  induction l with
  | nil => simp [join,dZero]
  | cons a l ih =>
    change atD 8 i (f a ||| join f l) = _
    rw [dOr,h _ List.mem_cons_self,ih (fun _ b => h _ (List.mem_cons_of_mem _ b))]
    by_cases e : k = a
    · subst k;by_cases t : a ∈ l <;> simp [t]
    simp [e]

lemma book_get (hi : i < count p) (u : ℕ) :
    atD 8 i (lookupF p u) = wgt (axis (token p i) ^^^ u) := by
  let f (j : ℕ) := markAxis p j * wgt (j ^^^ u)
  have h (j : ℕ) (hj : j ∈ List.range 16) : atD 8 i (f j) =
      if axis (token p i) = j then wgt (axis (token p i) ^^^ u) else 0 := by
    have e := List.mem_range.mp hj
    have cap (r : ℕ) (hr : r ≤ i) :
        atD 8 r (markAxis p j) * wgt (j ^^^ u) < 2^8 := by
      rw [mark_get (hr.trans_lt hi) e]
      split
      · rw [Nat.one_mul];exact Nat.mod_lt _ (by decide)
      rw [Nat.zero_mul];decide
    unfold f
    rw [dMul cap,mark_get hi e]
    split
    next eq => rw [Nat.one_mul,eq]
    rw [Nat.zero_mul]
  exact (join_digit h).trans (ite_eq_left (List.mem_range.mpr (axis_lt _)))

end Four

namespace Four
open Finset Slice OE Paired Trip

def compatible (p : Fan) (a : ℕ) :=
  let n := sizeF p
  same8 n (compressF n (spreadF p) (column a) ^^^ lookupF p (axis a)) % (1 <<< (8*count p))
def future (a i : ℕ) :=
  let t := 8*(i+1)
  (a >>> t) <<< t
def graphs (p : Fan) (m : ℕ) :=
  storeN (8*count p) ((List.range m).map fun i => future (compatible p (token p i)) i)
def friends (p : Fan) (m i : ℕ) :=
  (graphs p m >>> (8*count p*i)) % (1 <<< (8*count p))

end Four

namespace Four
open Finset Slice OE Paired Trip

def doubles (f : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0,x => x == 0
  | n+1,x =>
    if x == 0 then true else
      let i := findBit x
      let y := x ^^^ highBit i
      y == 0 || (f i y && doubles f n y)

def pairOK (a b : ℕ) := pop (column a ^^^ column b) == wgt (axis a ^^^ axis b)
def trio (a b c : ℕ) :=
  pop (column a ^^^ column b ^^^ column c) == wgt (axis a ^^^ axis b ^^^ axis c)
def four (a b c d : ℕ) :=
  pop (column a ^^^ column b ^^^ column c ^^^ column d) ==
    wgt (axis a ^^^ axis b ^^^ axis c ^^^ axis d)
def lastOK (a b c d : ℕ) := trio a b d && trio a c d && trio b c d && four a b c d
def distinct (a b c : ℕ) := vertex c != vertex a && vertex c != vertex b
def preclude (a b c d : ℕ) :=
  !(distinct a b d && vertex c != vertex d && pairOK c d && lastOK a b c d)
def twoMore (p : Fan) (a b i y : ℕ) :=
  let c := token p i
  !distinct a b c || !trio a b c || sweep (fun j => preclude a b c (token p j)) 256 y
def testPair (p : Fan) (m i j : ℕ) :=
  let a := token p i
  let b := token p j
  let y := friends p m i &&& friends p m j
  vertex a == vertex b || y == 0 || doubles (twoMore p a b) 256 y
def testFan (p : Fan) (m : ℕ) :=
  (List.range m).all fun i =>
    sweep (testPair p m i) 256 (friends p m i % (1 <<< (8*m)))
def pairedFans (p q : Fan) := testFan (combineFans p q) (count p)

end Four

namespace Four
open Finset Slice OE Paired Trip

def Lit (x i : ℕ) := x.testBit (8*i+7) = true
variable {x y i j k m n : ℕ} {f : ℕ → Bool}

lemma lit_zero : ¬Lit 0 i := by simp [Lit]
lemma lit_or (h : Lit x i) : Lit (x ||| y) i := by
  rw [Lit,Nat.testBit_or,Bool.or_eq_true];exact Or.inl h
lemma lit_both (a : Lit x i) (b : Lit y i) : Lit (x &&& y) i := by
  rw [Lit,Nat.testBit_and,Bool.and_eq_true];exact ⟨a,b⟩
lemma lit_xor (a : Lit x i) (b : i ≠ j) : Lit (x ^^^ highBit j) i := by
  unfold Lit at *
  rw [highBit,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
    decide_eq_false (show 8*j+7 ≠ 8*i+7 by omega),a]
  rfl
lemma lit_low (a : Lit x i) (h : i < n) : Lit (x % (1 <<< (8*n))) i := by
  rw [Lit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega),a⟩

lemma sweep_all (p : sweep f n x = true) (h : Lit x i) : f i = true := by
  induction n generalizing x with
  | zero =>
    simp only [sweep,beq_iff_eq] at p
    exact (lit_zero (p ▸ h)).elim
  | succ n ih =>
    have ne : x ≠ 0 := by intro e;subst x;exact lit_zero h
    simp only [sweep,beq_iff_eq,ne,ite_false,Bool.and_eq_true] at p
    by_cases e : i = findBit x
    · rw [e];exact p.1
    exact ih p.2 (lit_xor h e)

lemma doubles_all {g : ℕ → ℕ → Bool} (p : doubles g n x = true)
    (hi : Lit x i) (hj : Lit x j) (ne : i ≠ j) :
    (∃ u, Lit u j ∧ g i u = true) ∨ (∃ u, Lit u i ∧ g j u = true) := by
  induction n generalizing x with
  | zero =>
    simp only [doubles,beq_iff_eq] at p
    exact (lit_zero (p ▸ hi)).elim
  | succ n ih =>
    have nz : x ≠ 0 := by intro e;subst x;exact lit_zero hi
    simp only [doubles,beq_iff_eq,nz,ite_false,Bool.or_eq_true,Bool.and_eq_true] at p
    by_cases a : i = findBit x
    · have b := lit_xor hj (show j ≠ findBit x by rw [← a];exact ne.symm)
      have e := p.resolve_left (fun k => lit_zero (k ▸ b))
      exact Or.inl ⟨_,b,by rw [a];exact e.1⟩
    have b := lit_xor hi a
    have e := p.resolve_left (fun k => lit_zero (k ▸ b))
    by_cases c : j = findBit x
    · exact Or.inr ⟨_,b,by rw [c];exact e.1⟩
    exact ih e.2 b (lit_xor hj c)

end Four

namespace Four
open Finset Slice OE Paired Trip

variable {p q : Fan} {i j m v n x a b : ℕ} {U : ℕ → ℕ}

lemma lifted_lt (x : ℕ) : lifted x < 2^171 := Nat.mod_lt _ (by decide)

lemma ink_lt (r : ℕ) : ink r < 16 := Nat.mod_lt _ (by decide)
lemma column_lt (r : ℕ) : column r < 2^171 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (lifted_lt _) (lifted_lt _)) (lab_cap (ink_lt r))

lemma hit_column (hi : i < sizeF p) :
    atD 184 i (spreadF p) = column (token p (spin (sizeF p) i)) := by
  rw [spreadF,store_map (fun j _ => upsize (column_lt _))
    (show i < (List.range (sizeF p)).length by simpa),List.getElem_range]

lemma expected (hi : i < count p) (v : ℕ) :
    atD 8 i (expect p v) = wgt (axis (token p i) ^^^ v) := by
  have h8 (j : ℕ) : wgt j < 2^8 := Nat.mod_lt _ (by decide)
  rw [expect,store_map (fun j _ => h8 _)
    (show i < (List.range (count p)).length by simpa),List.getElem_range]

lemma at_rank (p : Fan) : count p ≤ sizeF p ∧ (sizeF p).Coprime 23 := by
  have h : Nat.Prime 23 := by decide
  refine ⟨by unfold sizeF;split <;> omega,?_⟩
  rw [Nat.coprime_comm,h.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
  unfold sizeF
  split <;> omega

def Fits (U : ℕ → ℕ) (x : ℕ) := Follows U (axis x,column x)
lemma at_pair (h : Profile U) (x : Fits U a) (y : Fits U b) :
    wt (column a ^^^ column b) = wgt (axis a ^^^ axis b) := by
  have f := count_at h (sum_ok h x y)
  rw [pop_eq] at f
  exact f

lemma near (h : Profile U) (hi : i < count p) (ha : Fits U a)
    (hb : Fits U (token p i)) : Lit (compatible p a) i := by
  obtain ⟨hl,hc⟩ := at_rank p
  have hn := hi.trans_le hl
  obtain ⟨f,_,g⟩ := spin_inv (by omega : 0 < sizeF p) hc
  obtain ⟨e,d⟩ := g _ hn
  have hv := hit_column e
  rw [d] at hv
  have sc := sw_get hc e (upsize (column_lt a)) hv rfl
    (Nat.xor_lt_two_pow (column_lt _) (column_lt a))
  rw [d,at_pair h hb ha] at sc
  have eq : atD 8 i (compressF (sizeF p) (spreadF p) (column a) ^^^ lookupF p (axis a)) = 0 := by
    rw [compress_eq,dXor,sc,book_get hi,Nat.xor_self]
  have f' := congrArg (fun x : ℕ => x.testBit 7) (good8 hn eq)
  apply lit_low _ hi
  simpa only [Lit,bit,show decide (7 < 8) = true from rfl,Bool.true_and,
    show (128 : ℕ).testBit 7 = true from rfl] using f'

end Four

namespace Four
open Finset Slice OE Paired Trip

variable {p q : Fan} {i j k m n x y : ℕ} {U : ℕ → ℕ}
lemma future_bound (h : x < 2^m) (i : ℕ) : future x i < 2^m := by
  dsimp only [future]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) h

lemma further (h : Lit x j) (lt : i < j) : Lit (future x i) j := by
  rw [Lit,future,Nat.testBit_shiftLeft,decide_eq_true (show 8*(i+1) ≤ 8*j+7 by omega),
    Bool.true_and,Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
  exact h

lemma graph_at (hi : i < m) (p : Fan) :
    friends p m i = future (compatible p (token p i)) i := by
  have w (j : ℕ) : future (compatible p (token p j)) j < 2^(8*count p) := by
    apply future_bound
    rw [compatible,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.mod_lt _ (by positivity)
  rw [friends,Nat.shiftLeft_eq,Nat.one_mul,← digit,graphs,store_map
    (f:=fun j => future (compatible p (token p j)) j) (fun j _ => w j)
    (show i < (List.range m).length by simpa),List.getElem_range]

lemma lit_friend (h : Profile U) (hi : i < m) (hj : j < count p)
    (lt : i < j) (a : Fits U (token p i)) (b : Fits U (token p j)) :
    Lit (friends p m i) j := by
  rw [graph_at hi]
  exact further (near h hj a b) lt

lemma count_sum (p q : Fan) : count (combineFans p q) = count p + count q := rfl

lemma token_d (p : Fan) (i : ℕ) : token p i = atD 24 i p.2.2 := by rw [digit];rfl

lemma first_token (hi : i < count p) (q : Fan) :
    token (combineFans p q) i = token p i := by
  rw [token_d,token_d]
  change atD 24 i (_ ||| _) = _
  rw [dOr,dLow hi]
  have e : atD 24 i (q.2.2 <<< (24*count p)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [bit,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases e : j < 24
    · rw [decide_eq_false (show ¬24*count p ≤ 24*i+j by omega),Bool.false_and,Bool.and_false]
    rw [decide_eq_false e,Bool.false_and]
  rw [e,Nat.or_zero]

lemma second_token (p q : Fan) (i : ℕ) :
    token (combineFans p q) (count p+i) = token q i := by
  rw [token_d,token_d]
  change atD 24 _ (_ ||| _) = _
  rw [Nat.or_comm]
  have h : p.2.2 % (1 <<< (24*count p)) < 2^(24*count p) := by
    rw [Nat.shiftLeft_eq,Nat.one_mul];exact Nat.mod_lt _ (by positivity)
  rw [← Nat.shiftLeft_add_eq_or_of_lt h,Nat.shiftLeft_eq,Nat.add_comm (q.2.2 * _),Nat.mul_comm q.2.2, pow_mul]
  exact dNext (by rwa [← pow_mul]) q.2.2 i

end Four

namespace Four
open Finset Slice OE Paired Trip

variable {a b c d i j k m x y : ℕ} {U : ℕ → ℕ} {p : Fan}

lemma fits_pair (h : Profile U) (ha : Fits U a) (hb : Fits U b) : pairOK a b = true := by
  rw [pairOK,pop_eq,at_pair h ha hb,beq_self_eq_true]

lemma fits_three (h : Profile U) (ha : Fits U a) (hb : Fits U b)
    (hc : Fits U c) : trio a b c = true := by
  have f := count_at h (sum_ok h (sum_ok h ha hb) hc)
  simp only [plus] at f
  rw [trio,f,beq_self_eq_true]

lemma fits_four (h : Profile U) (ha : Fits U a) (hb : Fits U b)
    (hc : Fits U c) (hd : Fits U d) : four a b c d = true := by
  have f := count_at h (sum_ok h (sum_ok h (sum_ok h ha hb) hc) hd)
  simp only [plus] at f
  rw [four,f,beq_self_eq_true]

lemma fits_last (h : Profile U) (ha : Fits U a) (hb : Fits U b)
    (hc : Fits U c) (hd : Fits U d) : lastOK a b c d = true := by
  rw [lastOK,fits_three h ha hb hd,fits_three h ha hc hd,fits_three h hb hc hd,
    fits_four h ha hb hc hd];rfl

lemma ruled_out (h : Profile U) (ha : Fits U a) (hb : Fits U b)
    (hc : Fits U c) (hd : Fits U d) (ne : vertex c ≠ vertex d)
    (hy : distinct a b d = true) (e : preclude a b c d = true) : False := by
  rw [preclude,hy,bne_iff_ne.mpr ne,fits_pair h hc hd,fits_last h ha hb hc hd] at e
  contradiction

lemma second_out (h : Profile U) (ha : Fits U a) (hb : Fits U b)
    (hc : Fits U (token p i)) (hd : Fits U (token p j)) (ne : vertex (token p i) ≠ vertex (token p j))
    (hx : distinct a b (token p i) = true) (hy : distinct a b (token p j) = true)
    (e : ∃ u, Lit u j ∧ twoMore p a b i u = true) : False := by
  obtain ⟨u,hu,hv⟩ := e
  simp only [twoMore,hx,fits_three h ha hb hc,Bool.not_true,Bool.false_or] at hv
  have ht := sweep_all hv hu
  exact ruled_out h ha hb hc hd ne hy ht

lemma both_out {l : ℕ} (h : Profile U) (hi : i < m) (hj : j < m) (hm : m ≤ count p)
    (o : i < j) (a : Fits U (token p i)) (b : Fits U (token p j))
    (hne : vertex (token p i) ≠ vertex (token p j))
    (hk : j < k) (hl : j < l) (hk' : k < count p) (hl' : l < count p)
    (c : Fits U (token p k)) (d : Fits U (token p l))
    (ne : vertex (token p k) ≠ vertex (token p l))
    (hx : distinct (token p i) (token p j) (token p k) = true)
    (hy : distinct (token p i) (token p j) (token p l) = true)
    (test : testFan p m = true) : False := by
  have hit := lit_low (lit_friend h hi (hj.trans_le hm) o a b) hj
  have r := sweep_all (List.all_eq_true.mp test i (List.mem_range.mpr hi)) hit
  have p1 := lit_both (lit_friend h hi hk' (o.trans hk) a c) (lit_friend h hj hk' hk b c)
  have p2 := lit_both (lit_friend h hi hl' (o.trans hl) a d) (lit_friend h hj hl' hl b d)
  simp only [testPair,Bool.or_eq_true,beq_iff_eq,hne,false_or] at r
  have e := r.resolve_left (fun f => lit_zero (f ▸ p1))
  rcases doubles_all e p1 p2 (by intro f;subst k;exact ne rfl) with w|w
  · exact second_out h a b c d ne hx hy w
  exact second_out h a b d c ne.symm hy hx w

end Four

namespace Four
open Finset Slice OE Paired Trip

variable {U : ℕ → ℕ} {p : Fan} {i j a t w x n c : ℕ}

lemma target : ∀ u ∈ Ico 1 16, (aim (wgt u)).testBit u = true := by decide +kernel

lemma unpacked_label (hj : j < 171) (ha : a < 16) (ht : t < 16) :
    root (labelAt c j a t) = c ∧ vertex (labelAt c j a t) = j ∧
    ink (labelAt c j a t) = a ∧ axis (labelAt c j a t) = t := by
  simp only [root,vertex,ink,axis,labelAt,Nat.shiftRight_eq_div_pow]
  omega

lemma good_label (hi : i < 171) (hj : j < 171) (h : Track U (liftX i ^^^ liftX j) t a) :
    Fits U (labelAt i j a t) := by
  obtain ⟨h1,h2,h3,h4⟩ := unpacked_label (c:=i) hj h.2.1 h.1
  rw [Fits,column,h1,h2,h3,h4,lift_val hi,lift_val hj]
  exact ⟨h.1,h.2.2⟩

lemma joined_bit {l : List ℕ} {f : ℕ → ℕ} (h : (join f l).testBit n = true) :
    ∃ i ∈ l, (f i).testBit n = true := by
  induction l with
  | nil => simp [join] at h
  | cons a l ih =>
    change (f a ||| join f l).testBit n = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with g | g
    · exact ⟨_,List.mem_cons_self,g⟩
    obtain ⟨v,hv,e⟩ := ih g
    exact ⟨_,List.mem_cons_of_mem _ hv,e⟩

lemma bit_map (hb : (bitMap p).testBit n = true) :
    ∃ i < count p, token p i = (65536+256)*p.1+n := by
  obtain ⟨i,hi,he⟩ := joined_bit hb
  refine ⟨i,List.mem_range.mp hi,?_⟩
  dsimp only at he
  split at he
  next h =>
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at he
    omega
  simp at he

lemma from_fan (hc : p.1 = c) (v : Profile U) (hp : checkFan p = true)
    (hi : c < j) (hj : j < 171) (hz : tag c = tag j)
    (ht : 0 < t) (h : Track U (liftX c ^^^ liftX j) t a) :
    ∃ i < count p, token p i = labelAt c j a t := by
  have e := List.all_eq_true.mp hp j (List.mem_range.mpr hj)
  simp only [hc,not_le.mpr hi,decide_false,hz,bne_self_eq_false,Bool.false_or] at e
  have f := eq_of_beq (List.all_eq_true.mp e a (List.mem_range.mpr h.2.1))
  have w : pop (lifted c ^^^ lifted j ^^^ lab a) = wgt t := by
    rw [lift_val (hi.trans hj),lift_val hj,← h.2.2,pop_eq,uwt v h.1]
  rw [w] at f
  have b := congrArg (fun x : ℕ => x.testBit t) f
  have o := target t (mem_Ico.mpr ⟨ht,h.1⟩)
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,o,Bool.and_true] at b
  obtain ⟨i,he,hk⟩ := bit_map b
  refine ⟨i,he,?_⟩
  rw [hk,hc,labelAt];omega

end Four

namespace Four
open Finset Slice OE Paired Trip

abbrev Triple := ℕ × ℕ × ℕ
def triples (n x : ℕ) : List Triple :=
  (List.range n).map fun i =>
    let w := x >>> (48*i)
    (65536+w % 65536,65536+(w >>> 16) % 65536,65536+(w >>> 32) % 65536)
def includeThree (ls : List Triple) (a b c : ℕ) :=
  !distinct a b c || !trio a b c || ls.contains (a,b,c)
def findThree (p : Fan) (ls : List Triple) (i j : ℕ) :=
  let a := token p i
  let b := token p j
  let m := friends p (count p) i &&& friends p (count p) j
  vertex a == vertex b || m == 0 ||
    sweep (fun k => includeThree ls a b (token p k)) 256 m
def firstThree (p : Fan) (ls : List Triple) :=
  (List.range (count p)).all fun i =>
    sweep (findThree p ls i) 256 (friends p (count p) i)
def noNext (a b c d : ℕ) :=
  !(distinct a b d && vertex c != vertex d && lastOK a b c d)
def tryMore (p : Fan) (t : Triple) :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  let m := compatible p a &&& compatible p b &&& compatible p c
  m == 0 || sweep (fun i => noNext a b c (token p i)) 256 m
def noFourth (ls : List Triple) (p : Fan) := count p == 0 || ls.all (tryMore p)

variable {a b c i j k : ℕ} {U : ℕ → ℕ} {p : Fan} {ls : List Triple}

lemma sampled (h : Profile U) (hi : i < j) (hj : j < k) (hk : k < count p)
    (x : Fits U (token p i)) (y : Fits U (token p j)) (z : Fits U (token p k))
    (ne : vertex (token p i) ≠ vertex (token p j))
    (ds : distinct (token p i) (token p j) (token p k) = true)
    (test : firstThree p ls = true) :
    (token p i,token p j,token p k) ∈ ls := by
  have he := hi.trans (hj.trans hk)
  have r := sweep_all (List.all_eq_true.mp test i (List.mem_range.mpr he))
    (lit_friend h he (hj.trans hk) hi x y)
  have t := lit_both (lit_friend h he hk (hi.trans hj) x z)
    (lit_friend h (hj.trans hk) hk hj y z)
  simp only [findThree,Bool.or_eq_true,beq_iff_eq,ne,false_or] at r
  have e := sweep_all (r.resolve_left (fun b => lit_zero (b ▸ t))) t
  simpa only [includeThree,ds,fits_three h x y z,Bool.not_true,Bool.false_or,
    List.contains_iff_mem] using e

lemma none_last (h : Profile U) (x : Fits U a) (y : Fits U b) (z : Fits U c)
    (hi : i < count p) (w : Fits U (token p i)) (ne : vertex c ≠ vertex (token p i))
    (ds : distinct a b (token p i) = true)
    (hs : (a,b,c) ∈ ls) (test : noFourth ls p = true) : False := by
  have pos : count p ≠ 0 := by omega
  have e := List.all_eq_true.mp
    ((Bool.or_eq_true_iff.mp test).resolve_left (mt beq_iff_eq.mp pos)) _ hs
  have t := lit_both (lit_both (near h hi x w) (near h hi y w)) (near h hi z w)
  have u := (Bool.or_eq_true_iff.mp e).resolve_left (fun f => lit_zero ((beq_iff_eq.mp f) ▸ t))
  have f := sweep_all u t
  simp only [noNext,ds,bne_iff_ne.mpr ne,fits_last h x y z w,Bool.and_self,Bool.not_true] at f
  contradiction

end Four

namespace Four
open Finset Slice OE Paired Trip

open scoped symmDiff
def Reach (U : ℕ → ℕ) (A : Finset ℕ) := ∃ t < 16, yt U t = A
noncomputable def alone (U : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (trail U).filter fun c => Reach U {c}

structure Span (U : ℕ → ℕ) : Prop where
  profile : Profile U
  lim : (trail U).card ≤ 5
  full : Full U

variable {U : ℕ → ℕ} {A S : Finset ℕ} {i j c : ℕ}

lemma full_eq (p : Span U) (hi : i < 16) (hj : j < 16) (e : yt U i = yt U j) :
    i = j := by
  have h : ZeroAt U (i ^^^ j) :=
    ⟨Nat.xor_lt_two_pow (n:=4) hi hj,by rw [sym p.profile hi hj,symmDiff_eq_empty];exact e⟩
  exact Nat.xor_eq_zero_iff.mp (p.full _ h)

lemma minimum_dim (p : Span U) : 4 ≤ (trail U).card := by
  have h : (range 16).image (yt U) ⊆ (trail U).powerset :=
    image_subset_iff.mpr (fun v hv => mem_powerset.mpr (subset_trail (mem_range.mp hv)))
  have e := card_le_card h
  rw [card_image_iff.mpr (fun i hi j hj => full_eq p (mem_range.mp hi) (mem_range.mp hj)),
    card_range,card_powerset] at e
  by_contra! g
  have f := Nat.pow_le_pow_right (n:=2) (by decide) (show (trail U).card ≤ 3 by omega)
  omega

lemma projection (p : Span U) (hc : c ∈ trail U) (h : ¬Reach U {c}) :
    ((trail U).erase c).card = 4 ∧
    ∀ x ∈ (trail U).erase c, Reach U {x} ∨ Reach U {c,x} := by
  let f (i : ℕ) := (yt U i).erase c
  have inj : Set.InjOn f (↑(range 16) : Set ℕ) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    by_contra g
    have ne : yt U i ≠ yt U j := fun he => g (full_eq p a b he)
    have he : (yt U (i ^^^ j)).Nonempty := nonempty_iff_ne_empty.mpr
      (by rw [sym p.profile a b,Ne,symmDiff_eq_empty];exact ne)
    apply h
    refine ⟨i ^^^ j,Nat.xor_lt_two_pow (n:=4) a b,?_⟩
    have s : yt U (i ^^^ j) ⊆ {c} := by
      intro x hx
      rw [mem_singleton];by_contra hn
      have v : x ∈ yt U i ↔ x ∈ yt U j := by
        constructor
        · intro h
          have q : x ∈ f i := mem_erase.mpr ⟨hn,h⟩
          rw [e] at q
          exact (mem_erase.mp q).2
        intro h
        have q : x ∈ f j := mem_erase.mpr ⟨hn,h⟩
        rw [← e] at q
        exact (mem_erase.mp q).2
      rw [sym p.profile a b,mem_symmDiff] at hx
      exact hx.elim (fun u => u.2 (v.mp u.1)) (fun u => u.2 (v.mpr u.1))
    exact eq_of_subset_of_card_le s (by rw [card_singleton];exact card_pos.mpr he)
  have sub : (range 16).image f ⊆ ((trail U).erase c).powerset := by
    apply image_subset_iff.mpr
    intro i hi
    exact mem_powerset.mpr (erase_subset_erase c (subset_trail (mem_range.mp hi)))
  have ct : ((trail U).erase c).card ≤ 4 := by
    rw [card_erase_of_mem hc];have := p.lim;omega
  have re : ((range 16).image f).card = 16 := by rw [card_image_iff.mpr inj,card_range]
  have ee := eq_of_subset_of_card_le sub (by
    rw [card_powerset,re]
    exact Nat.pow_le_pow_right (n:=2) (by decide) ct)
  refine ⟨?_,?_⟩
  · rw [ee,card_powerset] at re
    interval_cases ((trail U).erase c).card <;> first | rfl | contradiction
  intro x hx
  have hx' : {x} ∈ (range 16).image f := by
    rw [ee,mem_powerset,singleton_subset_iff];exact hx
  obtain ⟨i,hi,e⟩ := mem_image.mp hx'
  unfold f at e
  by_cases hc : c ∈ yt U i
  · exact Or.inr ⟨_,mem_range.mp hi,by rw [← e,insert_erase hc]⟩
  exact Or.inl ⟨_,mem_range.mp hi,by rw [erase_eq_of_notMem hc] at e;exact e⟩

end Four

namespace Four
open Finset Slice OE Paired Trip
def foldedList (l : List Fan) : Fan := l.foldr combineFans (0,0,0)
def Enough (t : List Triple) (p : Fan) : Prop :=
  ∃ q : Fan, noFourth t q = true ∧ ∀ i < count p, ∃ j < count q, token q j = token p i

lemma locList {p : Fan} {l : List Fan} (a : p ∈ l) (i : ℕ) (hi : i < count p) :
    ∃ j < count (foldedList l), token (foldedList l) j = token p i := by
  induction l with
  | nil => simp at a
  | cons q l ih =>
    change ∃ j < count (combineFans q (foldedList l)), token (combineFans q (foldedList l)) j = _
    rw [count_sum]
    rcases List.mem_cons.mp a with rfl|b
    · exact ⟨i,by omega,first_token hi _⟩
    obtain ⟨j,hj,e⟩ := ih b
    exact ⟨count q + j,by omega,(second_token _ _ _).trans e⟩

lemma blockEnough {l : List Fan} {t : List Triple} (a : noFourth t (foldedList l) = true) :
    ∀ p ∈ l, Enough t p := fun _ h => ⟨_,a,locList h⟩

variable {a b c i : ℕ} {U : ℕ → ℕ} {p : Fan} {ls : List Triple}

lemma from_enough (h : Profile U) (x : Fits U a) (y : Fits U b) (z : Fits U c)
    (hi : i < count p) (w : Fits U (token p i)) (ne : vertex c ≠ vertex (token p i))
    (ds : distinct a b (token p i) = true)
    (hs : (a,b,c) ∈ ls) (test : Enough ls p) : False := by
  obtain ⟨q,hq,hg⟩ := test
  obtain ⟨j,hj,e⟩ := hg i hi
  rw [← e] at w ne ds
  exact none_last h x y z hj w ne ds hs hq
end Four

namespace Four
open Finset Slice OE Paired Trip

structure Catalogue (q : Fan) (l : List Fan) (ls : List Triple) : Prop where
  one : q.1 = 1
  base : checkFan q = true
  stars : ∀ i ∈ Ico 1 171, ∃ p ∈ l, p.1 = i
  checked : ∀ p ∈ l, checkFan p = true
  triangles : firstThree q ls = true
  singles : ∀ p ∈ l, Enough ls p
  side : ∀ p ∈ l, p.1 ≠ 1 → pairedFans p q = true

variable {U : ℕ → ℕ} {p q : Fan} {l : List Fan} {ls : List Triple}
variable {A : Finset ℕ} {i j v t a : ℕ}

lemma alone_info (h : i ∈ alone U) : i ∈ trail U ∧ Reach U {i} := by
  classical
  exact mem_filter.mp h
lemma alone_in (h : i ∈ trail U) (e : Reach U {i}) : i ∈ alone U := by
  classical
  exact mem_filter.mpr ⟨h,e⟩

lemma active_pos (s : Span U) (e : yt U t = A) (h : v ∈ A) : 0 < t := by
  apply Nat.pos_of_ne_zero
  intro eq;subst t
  rw [(origin s.profile).2] at e
  exact notMem_empty v (e.symm ▸ h)

lemma covered (s : Span U) (cp : checkFan p = true) (hp : p.1 = i) (hi : i < j)
    (hj : j < 171) (hz : tag i = tag j) (ht : 0 < t)
    (h : Track U (liftX i ^^^ liftX j) t a) :
    ∃ k < count p, Fits U (token p k) ∧ vertex (token p k) = j := by
  obtain ⟨k,hk,e⟩ := from_fan hp s.profile cp hi hj hz ht h
  refine ⟨k,hk,?_⟩
  rw [e]
  exact ⟨good_label (hi.trans hj) hj h,(unpacked_label hj h.2.1 h.1).2.1⟩

lemma access_single (s : Span U) (cp : checkFan p = true) (hp : p.1 = 1)
    (hi : v ∈ trail U) (e : Reach U {v}) :
    ∃ k < count p, Fits U (token p k) ∧ vertex (token p k) = v := by
  obtain ⟨t,ht,he⟩ := e
  have hv := mem_Ico.mp (in_keys hi)
  have f := active_pos s he (mem_singleton_self _)
  have eq : [v].toFinset = yt U t := by simp [he]
  obtain ⟨g,a,ha,h⟩ := decode s.profile ht (by simp : [v].Nodup) eq
  simp only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] at g h
  refine covered s cp hp hv.1 hv.2 ((show tag 1 = 0 by decide +kernel).trans g.symm) f
    (a:=a) ⟨ht,ha,?_⟩
  rw [show liftX 1 = 0 by decide +kernel,Nat.zero_xor,h]

lemma access_pair (s : Span U) (cp : checkFan p = true) (hp : p.1 = i)
    (hin : i < v) (hv : v ∈ trail U) (e : Reach U {i,v}) :
    ∃ k < count p, Fits U (token p k) ∧ vertex (token p k) = v := by
  obtain ⟨t,ht,he⟩ := e
  have f := active_pos s he (mem_insert_self ..)
  have eq : [i,v].toFinset = yt U t := by simp [he]
  obtain ⟨g,a,ha,h⟩ := decode s.profile ht (by simp [hin.ne] : [i,v].Nodup) eq
  simp only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,Nat.xor_eq_zero_iff] at g h
  exact covered s cp hp hin (mem_Ico.mp (in_keys hv)).2 g f (a:=a) ⟨ht,ha,h⟩

end Four

namespace Four
open Finset Slice OE Paired Trip

def cord (p : Fan) (i : ℕ) := vertex (token p i)

def Selected (U : ℕ → ℕ) (p : Fan) (A : Finset ℕ) (m : ℕ) (i : ℕ) :=
  i < count p ∧ Fits U (token p i) ∧ cord p i ∈ A ∧ (m ≤ i → cord p i ∈ alone U)

structure Placed (U : ℕ → ℕ) (p : Fan) (A : Finset ℕ) (m : ℕ) (R : Finset ℕ) : Prop where
  size : R.card = A.card
  good : ∀ i ∈ R, Selected U p A m i
  inj : Set.InjOn (cord p) (↑R : Set ℕ)

variable {U : ℕ → ℕ} {p q : Fan} {A R : Finset ℕ} {m i j k : ℕ}

lemma place (f : ∀ x ∈ A, ∃ i < count p, Fits U (token p i) ∧ cord p i = x ∧
    (m ≤ i → x ∈ alone U)) : ∃ R, Placed U p A m R := by
  classical
  choose! g hg using f
  have inj : Set.InjOn g (↑A : Set ℕ) := by
    intro x hx y hy e
    have h := (hg x hx).2.2.1
    rw [e] at h
    exact h.symm.trans (hg y hy).2.2.1
  refine ⟨A.image g,card_image_iff.mpr inj,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨h,f,e,n⟩ := hg _ hx
    exact ⟨h,f,by rw [e];exact hx,by rw [e];exact n⟩
  intro i hi j hj e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  rw [(hg _ hx).2.2.1,(hg _ hy).2.2.1] at e
  rw [e]

lemma diff (s : Placed U p A m R) (hi : i ∈ R) (hj : j ∈ R) (ne : i ≠ j) :
    vertex (token p i) ≠ vertex (token p j) :=
  fun e => ne (s.inj hi hj e)

lemma distinct_at (s : Placed U p A m R) (hi : i ∈ R) (hj : j ∈ R) (hk : k ∈ R)
    (a : i < k) (b : j < k) : distinct (token p i) (token p j) (token p k) = true :=
  Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (diff s hk hi a.ne'),bne_iff_ne.mpr (diff s hk hj b.ne')⟩

lemma ordered3 (h : R.card = 3) :
    ∃ i ∈ R, ∃ j ∈ R, ∃ k ∈ R, i < j ∧ j < k := by
  have he := sort_toFinset R (· ≤ ·)
  have ho : (R.sort (· ≤ ·)).SortedLT := sortedLT_sort _
  obtain ⟨i,j,k,eq⟩ := List.length_eq_three.mp (show (R.sort (· ≤ ·)).length = _ by rw [length_sort,h])
  rw [eq] at he ho
  simp at ho
  exact ⟨i,by rw [← he];simp,j,by rw [← he];simp,k,by rw [← he];simp,ho.1.1,ho.2.1⟩

lemma ordered4 (h : R.card = 4) :
    ∃ i ∈ R, ∃ j ∈ R, ∃ k ∈ R, ∃ d ∈ R, i < j ∧ j < k ∧ k < d := by
  have he := sort_toFinset R (· ≤ ·)
  have ho : (R.sort (· ≤ ·)).SortedLT := sortedLT_sort _
  obtain ⟨i,j,k,d,eq⟩ := List.length_eq_four.mp (show (R.sort (· ≤ ·)).length = _ by rw [length_sort,h])
  rw [eq] at he ho
  simp at ho
  exact ⟨i,by rw [← he];simp,j,by rw [← he];simp,k,by rw [← he];simp,d,by rw [← he];simp,
    ho.1.1,ho.2.1.1,ho.2.2.1⟩

end Four

namespace Four
open Finset Slice OE Paired Trip

variable {U : ℕ → ℕ} {p q : Fan} {A R : Finset ℕ} {m c : ℕ} {l : List Fan} {ls : List Triple}

lemma few_out (h : Profile U) (hp : Placed U p A m R) (hc : A.card = 4)
    (hm : m ≤ count p) (hs : (alone U).card ≤ 2) (test : testFan p m = true) : False := by
  obtain ⟨i,hi,j,hj,k,hk,d,hd,ij,jk,kd⟩ := ordered4 (hp.size.trans hc)
  have a := hp.good i hi
  have b := hp.good j hj
  have f := hp.good k hk
  have g := hp.good d hd
  have jd := jk.trans kd
  have lim : j < m := by
    by_contra! e
    exact (not_lt.mpr hs) (two_lt_card_iff.mpr
      ⟨_,_,_,b.2.2.2 e,f.2.2.2 (e.trans jk.le),g.2.2.2 (e.trans jd.le),diff hp hj hk jk.ne,
        diff hp hj hd jd.ne,diff hp hk hd kd.ne⟩)
  exact both_out h (ij.trans lim) lim hm ij a.2.1 b.2.1 (diff hp hi hj ij.ne)
    jk jd f.1 g.1 f.2.1 g.2.1 (diff hp hk hd kd.ne) (distinct_at hp hi hj hk (ij.trans jk) jk)
    (distinct_at hp hi hj hd (ij.trans jd) jd) test

lemma has_absent (p : Span U) (hs : (alone U).card ≤ 2) :
    ∃ c ∈ trail U, ¬Reach U {c} ∧ ∀ x ∈ trail U, x < c → Reach U {x} := by
  let f := trail U \ alone U
  have h : f.Nonempty := by
    by_contra! a
    have e := sdiff_eq_empty_iff_subset.mp a
    have b := (card_le_card e).trans hs
    exact (show ¬(4:ℕ) ≤ 2 by decide) ((minimum_dim p).trans b)
  have u := mem_sdiff.mp (min'_mem f h)
  refine ⟨f.min' h,u.1,fun a => u.2 (alone_in u.1 a),?_⟩
  intro x hx e
  by_contra b
  have hb : x ∈ f := mem_sdiff.mpr ⟨hx,fun i => b (alone_info i).2⟩
  exact e.not_ge (min'_le _ _ hb)

lemma small_case (s : Span U) (d : Catalogue q l ls) (hs : (alone U).card ≤ 2) : False := by
  obtain ⟨c,hc,hd,he⟩ := has_absent s hs
  obtain ⟨e,all⟩ := projection s hc hd
  have info := mem_Ico.mp (in_keys hc)
  obtain ⟨p,hp,hpc⟩ := d.stars c (mem_Ico.mpr ⟨by omega,info.2⟩)
  have hh := d.side _ hp (by rw [hpc];omega)
  have f : ∃ R, Placed U (combineFans p q) ((trail U).erase c) (count p) R := by
    apply place
    intro x hx
    have hv := mem_erase.mp hx
    by_cases h : Reach U {x}
    · obtain ⟨i,hi,v,m⟩ := access_single s d.base d.one hv.2 h
      refine ⟨count p+i,by rw [count_sum];omega,?_⟩
      rw [cord,second_token];exact ⟨v,m,fun _ => alone_in hv.2 h⟩
    have lt : c < x := lt_of_le_of_ne (le_of_not_gt fun w => h (he x hv.2 w)) hv.1.symm
    obtain ⟨i,hi,v,m⟩ := access_pair s (d.checked _ hp) hpc lt hv.2 ((all x hx).resolve_left h)
    refine ⟨i,by rw [count_sum];omega,?_⟩
    rw [cord,first_token hi];exact ⟨v,m,fun u => (not_le.mpr hi u).elim⟩
  obtain ⟨R,hr⟩ := f
  exact few_out s.profile hr e (by rw [count_sum];omega) hs hh

end Four

namespace Four
open Finset Slice OE Paired Trip

open scoped symmDiff
variable {U : ℕ → ℕ} {A : Finset ℕ} {q : Fan} {l : List Fan} {ls : List Triple} {i j : ℕ}

lemma beyond (s : Span U) (he : A.card = 3) (ha : A ⊆ trail U) :
    ∃ t < 16, (yt U t).Nonempty ∧ (yt U t).card ≤ 2 ∧ yt U t ⊆ trail U \ A := by
  let f (t : ℕ) := yt U t ∩ A
  have h : A.powerset.card < (range 16).card := by rw [card_powerset,he,card_range];decide
  obtain ⟨i,hi,j,hj,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h (f:=f)
    (fun i _ => mem_powerset.mpr inter_subset_right)
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  have nt := Nat.xor_lt_two_pow (n:=4) a b
  have eq := sym s.profile a b
  have sub : yt U (i ^^^ j) ⊆ trail U \ A := by
    intro x hx
    refine mem_sdiff.mpr ⟨subset_trail nt hx,?_⟩
    intro hv
    rw [eq,mem_symmDiff] at hx
    rcases hx with u|u
    · have g : x ∈ f i := mem_inter.mpr ⟨u.1,hv⟩
      rw [e] at g
      exact u.2 (mem_inter.mp g).1
    have g : x ∈ f j := mem_inter.mpr ⟨u.1,hv⟩
    rw [← e] at g
    exact u.2 (mem_inter.mp g).1
  refine ⟨i ^^^ j,nt,nonempty_iff_ne_empty.mpr ?_,(card_le_card sub).trans ?_,sub⟩
  · rw [eq,Ne,symmDiff_eq_empty];exact fun h => ne (full_eq s a b h)
  rw [card_sdiff_of_subset ha,he];have := s.lim;omega

lemma extra_pair (s : Span U) (d : Catalogue q l ls)
    (hx : i < j) (hi : i ∈ trail U) (hj : j ∈ trail U \ A) (e : Reach U {i,j}) :
    ∃ p ∈ l, ∃ k < count p, Fits U (token p k) ∧ cord p k ∉ A := by
  have ht := mem_Ico.mp (in_keys hi)
  obtain ⟨p,hp,hpc⟩ := d.stars i (mem_Ico.mpr ⟨by omega,ht.2⟩)
  have b := mem_sdiff.mp hj
  obtain ⟨k,hk,f,g⟩ := access_pair s (d.checked _ hp) hpc hx b.1 e
  exact ⟨p,hp,k,hk,f,by rw [cord,g];exact b.2⟩

lemma one_more (s : Span U) (d : Catalogue q l ls) (he : A.card = 3) (ha : A ⊆ trail U) :
    ∃ p ∈ l, ∃ k < count p, Fits U (token p k) ∧ cord p k ∉ A := by
  obtain ⟨t,ht,ne,ct,sub⟩ := beyond s he ha
  have lo := card_pos.mpr ne
  by_cases h : (yt U t).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    have b := mem_sdiff.mp (sub (show i ∈ yt U t by rw [hi];exact mem_singleton_self _))
    obtain ⟨p,hp,hpc⟩ := d.stars 1 (by decide)
    obtain ⟨k,hk,f,g⟩ := access_single s (d.checked _ hp) hpc b.1 ⟨t,ht,hi⟩
    exact ⟨p,hp,k,hk,f,by rw [cord,g];exact b.2⟩
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (show (yt U t).card = 2 by omega)
  rw [e] at sub
  have hi := sub (mem_insert_self ..)
  have hj := sub (mem_insert_of_mem (mem_singleton_self _))
  rcases lt_or_gt_of_ne ij with a|a
  · exact extra_pair s d a (mem_sdiff.mp hi).1 hj ⟨t,ht,e⟩
  exact extra_pair s d a (mem_sdiff.mp hj).1 hi ⟨t,ht,by rw [e,pair_comm]⟩

end Four

namespace Four
open Finset Slice OE Paired Trip

variable {U : ℕ → ℕ} {q : Fan} {l : List Fan} {ls : List Triple}

lemma many_case (s : Span U) (d : Catalogue q l ls) (hs : 3 ≤ (alone U).card) : False := by
  obtain ⟨A,hA,he⟩ := le_card_iff_exists_subset_card.mp hs
  have ha : A ⊆ trail U := fun _ hx => (alone_info (hA hx)).1
  obtain ⟨p,hp,m,hm,hf,ne⟩ := one_more s d he ha
  have f : ∃ R, Placed U q A (count q) R := by
    apply place
    intro x hx
    obtain ⟨u,v⟩ := alone_info (hA hx)
    obtain ⟨i,hi,a,b⟩ := access_single s d.base d.one u v
    exact ⟨i,hi,a,b,fun _ => hA hx⟩
  obtain ⟨R,r⟩ := f
  obtain ⟨i,hi,j,hj,k,hk,ij,jk⟩ := ordered3 (r.size.trans he)
  have a := r.good i hi
  have b := r.good j hj
  have c := r.good k hk
  have w := sampled s.profile ij jk c.1 a.2.1 b.2.1 c.2.1
    (diff r hi hj ij.ne) (distinct_at r hi hj hk (ij.trans jk) jk) d.triangles
  have n {v} (hv : v ∈ R) : vertex (token q v) ≠ vertex (token p m) := by
    intro e
    apply ne
    rw [cord,← e]
    exact (r.good v hv).2.2.1
  exact from_enough s.profile a.2.1 b.2.1 c.2.1 hm hf (n hk)
    (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (n hi).symm,bne_iff_ne.mpr (n hj).symm⟩)
    w (d.singles _ hp)

lemma rank_four (d : Catalogue q l ls) : lastCases := by
  intro U p _ lim f
  have s : Span U := ⟨p,lim,f⟩
  by_cases e : (alone U).card ≤ 2
  · exact (small_case s d e).elim
  exact (many_case s d (by omega)).elim

end Four

namespace Four
open Finset Slice OE Paired Trip

def accounted (ps : List Fan) := (List.range' 1 170).all fun i => ps.any fun p => p.1 == i
def spokeTest (q p : Fan) := p.1 == 1 || pairedFans p q

lemma conclude {q : Fan} {l : List Fan} {ts : List Triple} (one : q.1 = 1)
    (h : checkFan q = true) (c : accounted l = true)
    (x : l.all checkFan = true) (t : firstThree q ts = true)
    (w : ∀ p ∈ l, Enough ts p) (e : l.all (spokeTest q) = true) :
    Trip.lastCases := by
  refine rank_four (q:=q) (ls:=ts) (l:=l)
    ⟨one,h,?_,List.all_eq_true.mp x,t,w,?_⟩
  · intro i hi
    have m := List.all_eq_true.mp c i (List.mem_range'_1.mpr (mem_Ico.mp hi))
    simpa only [List.any_eq_true,beq_iff_eq] using m
  intro p hp ne
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp e p hp)).resolve_left
    (fun a => ne (eq_of_beq a))

lemma link_tests {l r : List Fan} {f : Fan → Bool} (a : l.all f = true)
    (b : r.all f = true) : (l++r).all f = true := by
  rw [List.all_append,a,b];rfl

end Four
