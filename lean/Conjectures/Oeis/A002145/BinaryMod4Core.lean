import Mathlib
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Certified

/- Adapted for mod-4 binary and ternary Goldbach from
   Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Reduction,
   Apache License 2.0 (Elliot Glazer, Charlie Reams, Harald Helfgott). -/

namespace A002145Bin

def Pair1 (m : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ % 4 = 1 ∧ p₂.Prime ∧ p₂ % 4 = 1 ∧ p₁ + p₂ = m

def Covered1 (lo hi : ℕ) : Prop :=
  ∀ m : ℕ, m % 4 = 2 → lo ≤ m → m < hi → Pair1 m

theorem Covered1.join {a b c : ℕ} (h : Covered1 a b) (g : Covered1 b c) : Covered1 a c := by
  intro m hm hl hu
  rcases lt_or_ge m b with hmb | hmb
  · exact h m hm hl hmb
  · exact g m hm hmb hu

def dup (b d : ℕ) : ℕ := b ||| (b <<< d)

def groupBits4 (b : ℕ) : ℕ := dup (dup b 210) 420

theorem dup_testBit {b d i : ℕ} (h : (dup b d).testBit i = true) :
    b.testBit i = true ∨ (d ≤ i ∧ b.testBit (i - d) = true) := by
  rw [dup, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
  rcases h with h | h
  · exact Or.inl h
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr h

theorem groupBits4_testBit {b i : ℕ} (h : (groupBits4 b).testBit i = true) :
    ∃ t : ℕ, t < 4 ∧ 210 * t ≤ i ∧ b.testBit (i - 210 * t) = true := by
  rcases dup_testBit h with h1 | ⟨hge, h1⟩
  · rcases dup_testBit h1 with h2 | ⟨hge2, h2⟩
    · exact ⟨0, by decide, by omega, by simpa using h2⟩
    · exact ⟨1, by decide, by omega, by simpa using h2⟩
  · rcases dup_testBit h1 with h2 | ⟨hge2, h2⟩
    · exact ⟨2, by decide, by omega, by simpa [show 210 * 2 = 420 by decide] using h2⟩
    · refine ⟨3, by decide, by omega, ?_⟩
      rwa [show i - 210 * 3 = i - 420 - 210 by omega]

def unrank4 (table r : ℕ) : ℕ :=
  r / 3024 * 15015 + ((table >>> (14 * (r % 3024))) &&& 16383)

def unpackGroup4 (table k mask z0 : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, rank, z =>
    if z ≤ 1 then [] else
      let tail := z >>> k
      let q := (tail ^^^ (tail + 1)).log2
      let v := rank - (1 + (z &&& mask) + (q <<< k))
      (z0 - unrank4 table v) :: unpackGroup4 table k mask z0 fuel v (z >>> (k + q + 1))

def unpackRow4 (table lo z : ℕ) : List ℕ :=
  let k := 6 + (z &&& 7)
  let z0 := (lo - 6) / 4
  unpackGroup4 table k ((1 <<< k) - 1) z0 300 ((z0 / 15015 + 1) * 3024) (z >>> 3)

def rankBits4 : ℕ := 0xea8baa1ea7fa96ea57a8cea1ba84e9fba7ae9bfa6ee9afa65e98fa60e953a48e91fa3ee8e7a38e8b7a2ce8a7a23e87ba1de847a06e817a02e7f39fae7df9f0e7af9dfe7739d5e7439cfe7279c6e7139c3e6ef9bae6d79b4e6bf9a8e677993e63b988e61f984e60b979e5db973e5b3967e59b961e58395de56f952e54794ce51b942e4ff93ae4df934e4ab925e47f91ee46f919e443903e4038fee3e38f4e3cb8e9e3a38dfe3778d9e3478cee3078b8e2db8b3e2cb8b0e29f89de26b897e23f88be20387fe1db874e1c7870e1ab865e16f858e13f84de12b849e10f83ee0d382ee0a7822e073817e05b80ee03780be023807e00b801dff37f5dfcb7eddf9b7e1df837dadf5f7d5df337cbdf037b9ded37b3debb7a5de9379fde67798de4f78ade2777ddde3771ddbb76cdd9b763dd8b757dd4f74bdd1773cdcef732dcc372fdcab721dc83714dc47705dc0f6fadbe76f0dbbb6eadb936e2db4f6d2db276c7db136bddae36b7daaf6a8da8f69cda5b691da43687da17682da0767cd9ef66cd9ab669d98365ed96f655d95364fd93b640d8eb633d8bb62dd8a3627d87f61ed873619d84f612d80f601d7df5f2d7b35ebd7a35e6d7975e0d7775d1d7175c4d6ff5b6d6d75aad6a75a6d66f59ad66358ed60f582d5ff57dd5df574d5a3564d573559d55b54dd533543d507540d4f7537d4cb531d497522d46b516d44350bd4074ffd3ef4f6d3cf4f0d3a74e4d38f4dad3634d5d3534cfd33b4c9d3234bfd2f34b4d2c74add29f4a2d26f498d25b48dd21f480d1f747bd1eb471d1bf46cd19b465d18345fd16b456d12f43ed0e7433d0c342fd0b7424d07b417d053412d033408cff73fccfdf3f1cfbb3edcf8b3d8cf573d0cf2b3c7cf1b3bbcedf3b1ceaf3a9ce7f394ce4f38ace23385ce13379cdd736fcdab363cd7b35dcd53352cd3b349cd23342ccdb32bcc8b321cc7331bcc57310cc1f306cc072facbd72f4cbbb2ebcba72e6cb832dfcb672d4cb432cdcb0b2b9cae32b3cacb2adcab32a7ca7b29dca63291ca3b28cca2f282ca03277c9db26bc99f25fc94324fc92b244c90723ec8d7234c8a3225c88f219c83b20dc82b204c80b1ffc7fb1e9c79f1e6c7771dbc7631ccc72f1c8c6f71bcc6c31a5c6931a1c67319bc667196c65718fc60317ec5ef174c5bf168c597163c58b15ac553153c53b147c50713cc4cf132c4b712cc49f126c48f118c45f115c44b10bc41b100c3ff0fcc3eb0f1c3af0e5c3870dec3670d6c34f0cac3270c4c2fb0bdc2eb0afc2bb0a2c27f09dc25f093c247088c1fb07cc1e3070c1b7061c183057c157052c147046c11703cc0e7036c0bb02ac07f01bc057013c03f004bfeaff8bfdefeebfb2fe9bfa2fe2bf76fdcbf4efcebf36fc8bf06fbbbedafadbeb2faabe9afa1be6ef94be46f8fbe32f85be02f7fbdeaf79bdd2f73bdaef6abd96f5fbd62f52bd36f44bd0ef38bcd2f32bca2f26bc72f17bc46f10bc2ef05bc0af01bbdaef2bb9eee4bb6eedabb46ecfbb2eec9bafeeb3bac2ea8ba8ae99ba62e8dba26e83b9fae72b9c6e68b99ae63b98ae5cb95ae4db92ae47b8fee35b8c2e2fb892e21b882e1bb86ae15b83ae0bb826e08b7fedfdb7eadf9b7d2df3b7b6de4b77edcdb732dc7b71adbeb6eedb8b6cadb1b6b2da5b68ada0b65ad91b62ed8ab61ed84b5fed7cb5eed64b58ed5eb562d55b526d48b516d43b4ead39b4ded2db48ad21b47ad16b44ed12b40ecfdb3eecf8b3d6cecb38ace0b37ecdcb346cd0b312cb9b2d6cafb2aaca9b282c9ab256c94b24ac8fb222c83b1e6c77b1cec6eb1a2c67b17ac5bb14ec50b132c47b11ac41b102c3ab0dec32b0b2c2bb09ac1fb072c1ab042c0eb016bffaffabf9afd6beaaf7abddaf62bd7af4abcfaf3abc3af0abbdaedabb3aec6babae9eb9cae62b96ae42b8cae06b77add6b74adbeb69ad9ab65ad6ab59ad5ab50ad2eb4aad22b3eacceb2faca6b27ac8eb18ac52b0eac32b09ac0aafdabf2af1abc2aedaba2ae7ab8aae1ab56acaab1aac1ab02abaaac6aafaa96aa3aa82a99aa52a93aa36a88aa16a7fa9faa79a9e2a73a9bea6ca992a61a962a57a946a4ca922a46a8f2a37a8c2a2da8aea2aa896a1fa85aa15a842a0aa81a9fba7be9eea78e9e0a77e9dda74e9caa71e9c4a70a9bca6b69aca6a69a1a67a99da64a988a61a985a5f297aa5de976a5aa967a58695ca56e944a50e940a4ee938a4d6934a4ba929a47e91da46a913a43a90da41e904a4068f9a3e28f3a3ca8e0a36e8d2a3328cba31a8c5a30a8c0a2de8b6a2d28b1a2aa8a5a29289fa27a89ba24288fa22a880a1e2875a1ca869a18e85da172859a15e84ea136841a0f2836a0ca827a09a81da05e80fa0328009fda7f49fc27ee9f967e49f6e7d89f367c99efa7bd9eea7b49ebe7ae9ea27a39e667979e3678b9e1e77c9dee7729db67679d8275a9d567549d3274b9d1a7459d0273f9cea7339cc272e9cae7249c7a7199c567139c4a7099c126fe9bde6f29bc66ec9b8e6e29b766d79b5a6d39b466c89b1e6c59aee6b09ab26aa9a926a09a566919a266869a0e67a99e666e99b666a99a265f997a652993e647990e64198de62e98b2628988a62098766119842605980a60197ee5f697d65ec97a65e697865de976a5d4973a5c5970e5c096fe5b996d25ad96aa5a8969e59c9666598964e592963658c960e57e95e257195b256b959655d957255a955e550952e544950653f94c252a94a65269492523947a51b946a50f940e50293de4f493ce4e793924e293664d8935a4c193024bd92ee4b592ca4b1929a49c926a497922e48a920647e91ee47591c246f91824589152449912243f90f643490ce43190ba427908a4219062413904a40d9032407901a3fd8fca3ef8fae3e68f823df8f663d68f523d18f2e3ca8f163be8ee63b88ebe3aa8e923a38e7a39d8e523898df63778dda3718db636b8d8a3618d723558d4234a8d1a33b8cea3378cd632c8cae3208c5a3148c3a3088c122f98be22f58bbe2ea8b9e2dd8b4a2d18b3a2c88b0e2c28ade2b38ab62ab8aa22a18a6e2928a4228f8a322868a0627489a6265898225f896a259894e250893a245891224288fe23888ca229889e2248876218884a20e882e20388021f787da1f187c21eb87aa1e787961dc876e1d6873e1cc87261c487021be86d21af86a61a5867619a863a18d862218285fe17e85f217385ca169859a163856e157852e148850a14084f613c84c612784961248466116845610a842610083ee0fa83ba0e2837e0da83660d783520d383360c882fa0bc82b60ac829a0a382860a08262097824a091823208581fe07181c206b81aa064818605f815a055814e044810e03e80f603a80e202f80ba029808e01c805e01480220078009ffb7fe1ff67fb5fec7f75fdb7f55fd17f3dfc67f15fbc7ee9fae7eadf9f7e79f957e41f8f7e35f847e0df7a7dd1f6c7da1f5d7d71f597d4df517d39f477d09f367cd5f2c7c9df267c81f1b7c69f117c31f0b7c19eff7bd1ef37ba9ee87b95edf7b79ed97b49ecd7b29ec37af9ebd7ae1eb77ad1eb27ac5ea97aa1ea37a75e967a45e8b7a05e7c79d9e7579c9e70799de647969e55793de4e792de497901e3f78d1e3078a1e257889e18783de0d7831e09781ddfe77c5dee7799de27781dd77759dcd772ddc77705dbf76f1daf7699da47685da07669d95762dd887615d8075f5d7975cdd6e75b5d647589d5f7579d597561d537531d497519d3d74edd3874ddd3174b1d22745dd10742dd0a7415d0473f1cfb73e5cf673c1cef73a9ce37381cd4733dcc87315cc372f5cba72e5cae7289ca17271c96724dc92721dc867205c7871ddc6b717dc5c7169c547145c507115c4170edc3970cdc2a70a5c207079c1d7051c0f7039c026ffdbf36fb5be86f9dbde6f71bd86f4dbd26f41bc16f01bb76ed5bb26eb1bab6e99ba56e65b916e29b856e11b7f6df9b786dd5b736dc1b6a6da5b5a6d61b576d39b4c6d25b436d09b3d6cf1b376ca1b1c6c6db166c55b0d6c31b0a6c05b006bc5aef6ba5ae56b69ad96b59ad46b39acb6afdab36ac9aad6a91aa36a61a976a51a8e6a25a886a19a7c69c5a7069b5a676995a626959a526929a476901a3b68e9a3168bda2e68ada266895a20687da136821a0467f99f967c99ef67b59e467859de675d9d267459cb67219c6670d9bd66f19b766d99b166b59aa668999f66559906629989661998465ed97565b996b65a5968658d95f6575954654d94e652194464f193964b1927648591e647591b6449908641590264018fa63d98eb63a98e1637d8dc636d8d063198c362e98b862d58b462a58a5627d8996235882620587961e187661cd87261b18676175858614584c612d845610984060dd83660c182b609181e6065810603d80a6025804600d7fe5fd57f45fbd7e85f8d7e25f717d95f5d7ce5f357c25ef97bb5ed97b05e9d7a65e8579b5e697955e3178b5dfd77c5de97705db97655d9175b5d657555d3573e5cf57345cc972f5cb17235c897165c4d7075bf16fb5be16f25bc16ed5bb16e65b5d6d55b516cb5b256c65afd6ba5ae56ab5aa96a55a796985a4d6925a296895a1d6845a0d67e59f566e59b1669598965d595d656594d6515941648590963c58d563058bd62a5885620586d61558516115819605580d5f957d15ee57b55ea57a15e2577d5d3573d5c757115c156e15b756b95ac56ad5a8567559c564158d561558155fd57655b156a559955e556d54f5539545550d54054fd53954d153354a9527549151f5471518544950d540d50153f54f853c94eb53a14e653954dc53694d753594d153414cb53294c152f14b652bd4a9529149b5269498523d489520947f51f547351b9468519d462518545c5165458513544050ed43550c943150994225081416505140a4ffd3fe4fe53f34fc13ef4f913e04f693d54f493c94f213bf4ef53b94ecd3ad4e8539e4e5938c4e1d3864ded3774dc93714db13654d8135f4d593544d453504d2d34a4d1133b4ce132d4c913234c7931d4c5d3124c3d3094c213034bf12f94bdd2f64bb52eb4ba12e24b852db4b592d24aed2ba4ad52b44abd2ac4aa52a04a7d29a4a4d2904a3928449e527849d526d49a92694951252494524c491924348dd23648cd228489d225486d210483d20c4819204480520047c51eb47a51e6477d1da47411ce47351ca47151bf46f91b2469d1a3467919d4661197464518e460d182460117d45d917145a9167459515c4559155454114c452514144f913544d112f44b912944a11254469119445110d442910844090fe43f10f343b50e7438d0db43610cc432d0c643010bd42f10b142c10a742910a1427d099425508a421908041f907a41bd065418d062416505741510534121047411103e40e503840b10214075018405d01540450063ff0ffa3fdcff03facfea3f90fdf3f78fd63f54fd03f3cfca3f0cfbd3ee0faf3eb8fa83e8cf9f3e74f933e44f8e3e1cf823e04f7c3decf763db4f6c3d9cf613d74f5a3d48f4f3d18f453ce8f363cd0f2a3c78f1b3c64f133c34f043c0cef83bd0ee93b74edc3b4ced13b38ecd3b2cec13ae0eb53ac8eaa3a6ce9a3a5ce8f3a30e8b3a14e8039d8e7439cce6a39a0e653990e5e3960e4f3928e4938dce3238c4e293898e233888e1d3870e173840e0d382ce083804dfc37ecdf637d4df237bcde73798de1373cdce3724dc036e8db436ccdb036b8da53690da23660d933634d8c3624d8135f8d7d35b8d66358cd60355cd4d352cd4a351cd4534f0d3b34bcd243480d153450d0b3414cff33f4cfa33b8ce43388cde334ccd23324cc632f8cbb32dccb132b0cab3288c9d3270c973258c913228c873214c7b31e4c7531c0c6a31a4c60316cc553138c493120c433108c3a30e4c3430b8c2d30a0c213078c1c3048c07300cc013000bfb2fdcbec2f80bdf2f68bd42f44bd02f14bc42f04bbf2ed8bb52eccba92e78b9a2e60b922e38b832dfcb792ddcb742dc4b682d9cb5c2d6cb582d48b4d2d30b402cf4b352cc4b2b2c94b1c2c68b162c40b0e2c2cb042bfcafe2bccaf02bbcaea2ba4ae42b8cada2b5cacf2b30ac82b0cac22af0ab32ac4aae2a9caa22a6ca982a58a952a28a872a04a8029eca7a29d4a712998a5a2964a532938a4b2928a4828f8a3928c8a2f28b4a272860a172850a122830a0928209fd27cc9f127c09e527889e127549d227309c727189c426bc9ae26ac9a3268099f265098a262098525f897925e096f25b09692590963257895d251894224f493724d893024b492b2488921247c91c2454910243c909241890123ec8fa23d48f423ac8e023748d423388cd23208c723108c222e48b822cc8ac229c8a6228489d2248891223088221e887721ac865217c85b2164850213c846210c83e20e083420a4828209481f2068819203880420087f81fd87f21f9c7e61f8c7dd1f607cb1f007bf1ef07b71ed87b11ec07aa1e9479b1e647961e3c7891e0077e1df47741dbc7691d8875c1d5c74e1d347481d1c7421d0473e1cf07331cc87301cb47261c8071b1c5c7151c2c7061c006fc1be46f41bc46ee1b946e41b7c6d91b606d51b4c6ca1b246bd1ae86b21ab86ac1a886991a5c6931a2c68819f067b19c066d19b066a1984660195c6541944649191463918d863018b862b18a8624187c615184c612181c604180c5fd17e05f717b85e917a05e317705d617405c8171c5c517085c116ec5b616bc5ac16a859b16685951650591163c58e1618585160057a15cc56e15b455f1578559154854f1534544150c54114c852c14ac5281498520147451c144450514084f613d44ec13a44e613904db13684cb130c4bf12f44b412cc4aa12a049e1270499123448c120c47e11f447711c847111a0462117445a115844b112844110fc43c10d843510c042910904231068415105040f103840910203ff0fe83f40fb43e80f883e10f603d60f4c3cd0f303c70f003bb0ec43ac0e983a50e883a00e7c3970e5838b0dfc3790dcc36f0d903630d8035e0d543520d2033d0cf03390cdc32e0cb43220c783180c583130c403060bf42fb0be82f70bc42ec0b7c2dc0b502d00b282c50b102bb0ae42b50ac02af0ab42aa0a8c29d0a502920a3c28e0a2028309e427609b826b099c262098425c096c25509482500934247091824108e823708d022b08a4226087c21a085021008141f907e01f307c81ed07a81e9079c1de07741d807441ce07181c206d81b306c41ab06a01a70670192064018f0628184060418005d417405ac1660594159053414a051014204fc13e04cc12f04a41270460117043810c042c10304080fd03f00f003840dc036c0d603540cf03300ca03040c002f80af02b80a802940a3028009a0264094024c08e021c07f01cc07201b406c01980630184058015c0480118045010003c00e803100c002b0094019005800a0024004

def groupPs4 (lo : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun a => let p := lo - (4 * a + 5); [p, p + 420, p + 840, p + 1260]

def evenMask (w : ℕ) : ℕ := FourPrime.lowMask (2 * w) &&& FourPrime.periodic 2 24

theorem evenMask_testBit {w j : ℕ} (hj : j < w) (hw : 2 * w ≤ 2 ^ 24) :
    (evenMask w).testBit (2 * j) = true := by
  rw [evenMask, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [FourPrime.low_bit]; simp; omega
  · exact FourPrime.periodic_hit 2 24 j (by omega)

def groupRow4Aux (gb lo : ℕ) (xs : List ℕ) : Bool :=
  let ps := groupPs4 lo xs
  xs.all (fun a => decide (315 ≤ a ∧ 4 * a + 5 < lo)) &&
  ps.all (fun p => decide (2 ≤ p ∧ p < (790571 + 1) ^ 2)) &&
  decide (Nat.gcd ps.prod ExactBinary.primeProduct = 1) &&
  decide ((ExactBinary.cover gb (xs.map fun a => 2 * a + 1) 0 &&&
    evenMask 7864320) = evenMask 7864320)

theorem groupRow4Aux_sound {lo : ℕ} {xs : List ℕ}
    (hlo : lo % 4 = 2) (hr : groupRow4Aux (groupBits4 ExactBinary.sieveBits) lo xs = true) :
    Covered1 lo (lo + 31457280) := by
  simp only [groupRow4Aux, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hab, hbd⟩, hgcd⟩, hcov⟩ := hr
  have hg := Nat.coprime_iff_gcd_eq_one.mpr hgcd
  have hpr := FourPrime.primes_of_coprime (ExactBinary.product_sound _ hg)
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp hbd p hp))
  intro m hm hml hmu
  let j := (m - lo) / 4
  have hj : j < 7864320 := by dsimp [j]; omega
  have hmeq : m = lo + 4 * j := by dsimp [j]; omega
  have hbit := congrArg (fun z : ℕ => z.testBit (2 * j)) hcov
  rw [Nat.testBit_and, evenMask_testBit hj (by decide), Bool.and_true] at hbit
  rcases ExactBinary.cover_hit hbit with h0 | ⟨a', ha', hhit⟩
  · simp at h0
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    have ⟨ha315, halt⟩ := of_decide_eq_true (List.all_eq_true.mp hab a ha)
    obtain ⟨t, ht4, _, hsb⟩ := groupBits4_testBit hhit
    have hq_prime : (2 * (2 * a + 1 + 2 * j - 210 * t) + 3).Prime := ExactBinary.sieve_sound _ hsb
    have hp_mem : lo - (4 * a + 5) + 420 * t ∈ groupPs4 lo xs := by
      unfold groupPs4
      apply List.mem_flatMap.mpr
      refine ⟨a, ha, ?_⟩
      interval_cases t <;> simp
    have hp_prime : (lo - (4 * a + 5) + 420 * t).Prime := hpr _ hp_mem
    refine ⟨lo - (4 * a + 5) + 420 * t, 2 * (2 * a + 1 + 2 * j - 210 * t) + 3,
      hp_prime, by omega, hq_prime, by omega, by omega⟩

def groupRun4Aux (table gb : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, rowCode :: cs =>
    groupRow4Aux gb lo (unpackRow4 table lo rowCode) && groupRun4Aux table gb (lo + 31457280) cs

def groupRun4 (table lo : ℕ) (cs : List ℕ) : Bool :=
  groupRun4Aux table (groupBits4 ExactBinary.sieveBits) lo cs

theorem groupRun4_sound {table lo : ℕ} {cs : List ℕ}
    (hlo : lo % 4 = 2) (hr : groupRun4 table lo cs = true) :
    Covered1 lo (lo + 31457280 * cs.length) := by
  change groupRun4Aux table (groupBits4 ExactBinary.sieveBits) lo cs = true at hr
  induction cs generalizing lo with
  | nil => intro m _ hl hu; simp at hu; omega
  | cons c cs ih =>
    rw [groupRun4Aux, Bool.and_eq_true] at hr
    have h1 := groupRow4Aux_sound hlo hr.1
    have h2 := ih (by omega) hr.2
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
    exact h1.join h2

inductive G4 : ℕ → ℕ → Prop where
  | g (i : ℕ) (cs : List ℕ)
      (h : groupRun4 rankBits4 (31457286 + 31457280 * i) cs = true) : G4 i (i + cs.length)
  | join {i j k : ℕ} (a : G4 i j) (b : G4 j k) : G4 i k

theorem G4.sound {i j : ℕ} (hg : G4 i j) :
    Covered1 (31457286 + 31457280 * i) (31457286 + 31457280 * j) := by
  induction hg with
  | g i cs h =>
    have := groupRun4_sound (by omega) h
    rwa [Nat.mul_add, ← Nat.add_assoc]
  | join _ _ ha hb => exact ha.join hb

end A002145Bin
