import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Expansion
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4A2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4A3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4A4
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4A5
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4A6
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4A7
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4C1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4C2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4C3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4C4
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4C5
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4C6
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4C7
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4X1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4X2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4X3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4X4
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4X5
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4X6
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.N4X7

section
namespace Bgp212.N4

private abbrev Strip := List (ℕ × ℕ × ℕ)

private def digit (rows : List Strip) (s t i : ℕ) : ℕ :=
  let h := ((rows.getD s []).getD t (0,0,0))
  h.2.1 * ((h.2.2 >>> (i*h.1)) % (1 <<< h.1))

private def tabA : List Strip := [[], A1, A2, A3, A4, A5, A6, A7]
private def tabC : List Strip := [[], C1, C2, C3, C4, C5, C6, C7]
private def tabX : List Strip := [[], X1, X2, X3, X4, X5, X6, X7]
private def tabU : List (List ℕ) := [[], U1, U2, U3, U4, U5, U6, U7]

private def A8 : List ℕ :=
  [
    0xa7028d76f38da48a3e1c7949aeba2d8a47fc31ae4f483d65b1e07ffa35081f41e8e272053a74580c95591c90c35a5a489686f2f1c4b8ceba2564eb5a521b709958742a561c94cfb709b3c4a849a50bcfdd000000000000,
    0x889f996a329e2ec7d87fd39363340985636bd1e2dc972f61c5119be4816d665ece833351c9c6497389d1c980613b55f222f637cf0643458f088bcd54e8db6cd2c74b1e5de928ab58395bf3028ebbfea3ffd000000000000,
    0x6d55fbd129342786311599aa78c7e79e92b1c371b9936c86f024b35d79a9fc02d3dff3da25ff07ff97af30e87a5565d2d18b4d5b96c0453b294623f92b0b6d00550ddabc8ba2491f4c82f9c7439e1958cf27800000000000,
    0x55a3017d5b2a8d414671f087392777cc3394155602b6886853ebb96c471f5a26fb0e636be286bb07d9deaa0d3c69b222bd50da350359ffc1bdf1d4afc15fc1f86e3151cad37ec4d8dae7f29dc652a3832d256800000000000,
    0x41ad58cf2395a2550fb162225f7fef8af0e3e707a169fd4803071ddf5fe10b793a8ab39512baa9705ac1c46ad1550f9df9dbacaea83cb07aeb57221d754dc5c2dc827dba8d88e3a24fe28dbc55c40b66ef9fb0180000000000,
    0x315774ade777ed38b8863e4c1bfdd44a03fecf331ed142876826faaffaa4d36532d69204910270465e4e4eaa5f39b33e3196fecb0d69ad1334121d38be54e0a79e7ad9e2aee72b041042b1aa8d7eb647c844b44b80000000000,
    0x2453e8c8ff37f9dab87eff2579ba8fd15fbdd7e9284a114d4b1504ba864be9b8447837aa66ec5afb7d1cda8eb763c301f33b02a1a84671aa9e564bea18ee7db8d97b16d1749cc1e9125f2ef77d4bb1157d5e1a808c0000000000,
    0x1a38cd5c60608fa476bd8cdfc1974a51cbb2212e41c98a9b3e09d68ce9180cc7d48f3ec4b959a9d445ea795d9a557fe57c6e0b9ffb082e48047c685d5deae428e0becee6dfc7bce88c51e19667ee2a2cb0239c8a9740000000000,
    0x1290364e02ff6f890b71e19353d1909cfb966955fa43e895e6b0320a863edf339ec919aaa6e86612e3f5119c6b1aae8ac4b40effb78f5474d468127fa2cb84993f1ac58cac933f45dbf3d0022b6bfd3dca3bac0d309d0000000000,
    0xce4c51d6e285cddadaf66a4378059e0f5fde7f4c647ec1d3fedb3a9b99efd720af7c1393f66da37fd2041aa87fa146706d062919d620b43dd3157b771faa4402d571f8d7b7d37b8ac656bf304328dc83368d7cdfdd750000000000,
    0x8ca2d7ca7d62eb71efefb0251b017587849d4f13c8107c6e722eeec4bdfa512c811c95a4925d1ccafd18b948cb27b89ca465ae63afe64b772f027f2181245e5d30ea6fdc8a0eb05e4ee9f3855873435d01566146d57d18000000000,
    0x5e215b7cc436dd017f23a0a9205477aec7040da7b67d121ede761a936464577ea908f349349503458966f2b480fe5e2ea96125e2b8eecb8755dd4eb0e5daf5d9b84dc9201ebb493f1f4a8d2cbdd1cd60de46e81743d6588000000000,
    0x3de0c8ff7220a2fefbdcd953bfd2f463bff817d5643f5c3293f3ec53bf6c3f3af9f999121f6c3ddd6ce51a673a82a432ac7cb80c2eb61e5d40289f716df4cb53fa956b5b1d58422659ff943b695a33ddad8bc123dd73799b000000000,
    0x27f681cfa45fbe9a02a94c5b6be2e8806bfae4b9d0be40e0aa38334b6ba09380c17132dbb44b3d49aba94bb800745f60ba108c3288d59e46e41a3c4e97036dfb91d5d55582f3aab8c4ca6511095f96d48014ecbc7f053e897000000000,
    0x195d4902f66598b2da8447e9792a39a32a0d4f8448133c7cf073ab975146beb92b5442c32b892235a7b635da06e8c20dab0f77e12d782286ecea07ee920e09f19a1422294efa1a6cff1c0bbba404ab97fa1eefa2ac34b53593800000000,
    0xfd36cbdc7d6b6536400a31b2a3e69edab529c30a33538fec4abf7cef49c24045922f2556f80ae90a9ff84dabf6df913eb00b3bf35972911793e7efba22e2ee1dd27236a966df2a858aa2d496a67cb9b4c9a5a664fc905ac8c0800000000,
    0x9b5b7c8b479de43b26c1fce44517e53273f37d43dbc1ef80b553e2c93696619115b0a8c6b1404b3f519d69413d99b3838735d372e7ae065a7747a2d0de78907e9051465655c8636c110f1a6e9047b967b884d54a39e44d0880c600000000,
    0x5dc170ab2290558977a6e79119f5809c9c88300def5fca80d2264bbf330a7d80bc90a4cdf0bd186d4b38700b4e5aeb8bf71af992b867b5ab940c8ae9970b61b119b757d30d79318200da29eb1de3f0ad051fe67ccb5487ab2a0a600000000,
    0x37aadae59c85b2c99f0b197e2769c45cfcf0dc884620e03c7cc6bcf9864e3a846ff5e1da46f04680e4a98286b685fbdb1ab8042f1d7d93dddfe7727ab1aec2012744dc254ffff565308188e399bf56e6bb0af0da18ba308da0f62900000000,
    0x208722f463d74427150f5fe97603a4c592c8ad8fa0d9d03bb9ac003353cfbe21322ee9d00d83c39c13d5d7b2c79afd120f5bc78632807d4268ac92e4a548e8ba121ed6fc67e388068e600204fe27ee760f53586b1f35f02e2f93e6b00000000,
    0x12b5badb126d91f37add17eb09219886a4adedd4dd4549065a8c2f1d85f53e1c981d7bfcebc60a438668c051954fe610a3558a83f08c680c72b5437e04122fdd06ec3d28aec19ffdc564b9295f3077e96850b09b9db3c66690ddd270bc000000,
    0xa98a525eaaecb072facf8216b5345e3e2ae51c599de9fc1e014cede42443efdfa94a3052605931aeb6237bfed6c8308ee3a0bbd6e63360124691e97dc65de8dab8d2d77c767423dc0c713343b144fba18dcf5be885456846d1f1adfd8c000000,
    0x5e904d754984807a5041cd2a3dcbff3b66f4a372f4714be51973e0cf01cda6853c3dfc6820e42c703c60e20242f30d821f729f12c5bb336748d0e65ac24749e0c88aeefa8309fdb2bc45ed521ec0e68869855ac744840bdbdd57871b3ce000000,
    0x33f5045984557565978f239772ab8bfef75fba4879693c1679356643e323dbbb5aa6d56dbfec2c79d893cc6acb78a5c0177cd40eda03c04d86561f0b2e1673d0c23ef668afa3d15cb6403636e94163eaf34a76e4693a3924810463c8fed2000000,
    0x1c20a478ee76bc064ac104ea3922fc7e7fccffe7b48cf84b399e15b71abab4d621c7f6d6009ae9f5ba30032248f98c8ddf89ee180a4280572531eab02b89cd493fbeca928e24af39039ac2ff2373a28fe60f9b2fe351a32b86c9333239022800000,
    0xf01a5a9548ea6a1f72fca463ca0cf855820272345322a7f52732e5e35e9a3b9a9acc550517b75dd4d4e0561d3eb2ac17d0eebc7b96a6f9a166510eb704593c8b3dd35d08218ac530e368277e360b51b261a69c04608139347ada975761126800000,
    0x7e44b76890a1ad4b82a467d2a65f0ca77b74f18b8467f08e68f50d77ccf36549c33c5eff3fe69a4270dd4a8b43f19e9de56b439431bdc0fe4017e27b38004cde41330a4bd1a3b89d9881844fdbf6ddef68d6eed928b1ac06cc7e625509ad90c00000,
    0x4177e9029c1dbe21f7cae03266efedff668bbb6f52d90bd2da0644810b640e6e953a1e533771076b0314fd691bca9277467ff3f0aaeab905a0c7e07839a7d151e2417315bbcb326cc0dfff6b356dbe567f258634a6738e9a0f6f800de4cae48400000,
    0x217916060043a6c47a7864d9c5131de82351aa46eb0687280707345bc19a0bd2c2f6d38136ca74e7615a82742f5204381844880e620dc9b5c4346a8bb108b105a4cacbf3c7597272b70ef8977b1855183973da2c40a8dc3e5300c93ffe16d8d6280000,
    0x10e139ca7a6f4418ff8349a6cdaeae6c83c8864e487dcffe0c4fb01a1b4602e4cdb6c565c34d1bd43e0668cc8ff8ebc57e35d8c66059cd63c55a6eb719eeaf2fc70bf711821dfbafc4340af2f6d772cd4fd24ffe34c55f48a267a11a5a36eb279c80000,
    0x865a9f02f806ea20ead33fd92dc4db05c5e594c909a435c6f349d714fbad408bdafe539c23ca116571252d631fff01961989ff240cbcf0a10a9be6dae69fb0a9419a0befae41ad3c31e36be7cf51fd014e5d002912bb3137c08bdc3cfe7dc5538040000,
    0x41f206cb7bdf8dcc51206f56c232c1b0b34486ae9f66257d2be4e21a4c99175c89fef71e5864acce2a186f3cd05842459ee1d037e18f15ae9e2ad0abded9e6b6103313f04f582130884606ab97e49dad3a4da5d6b8572fd67555b6faf386b147eb1c0000,
    0x1ff13b4a900048aef74bb5ee061095d196d5313c95357a28a142dd84bd1a2750d2d77fb2b2d0c3b3dc63d5e174eac019b8f560db11414e80949cbd133ff18bc02fd8bda8666eb0138201eb3b1d92bc5fe83d9c54014a3b2be0d584a18df53dded5e190000,
    0xf456830bcf2d648031c81fda3bb0bc8263d9cbbecbcaef93e22ab26bba74f0e542d42a92c589614f3219993e427eb3784af7e4e22a395f240665ce32d52db1fd461982dcee4b5d774cdcced824b58cfedfddee4d63a235a9680ad54b79bb012a358190000,
    0x735108ecc0c0b48f5fb32aee2cfddf8834755a9ec3df924cf94dff48962730df129dfaa82433ea073914b2600cebcc161b2d3333c3ed89d34232eb5e25055c69ca508d8e6c5c9836de53b2da1ccff0b28bb4d80ec7d7d674428a092dac1e34db82b0398000,
    0x35bc3de15c3fdf7ab54d9d8612f0a112b59bf357593f78a1086ca625ac0b604ac87901f74319004b0fdd4a3543973187dee440917028d0a106575289a449fde5f459ca10575af1dd9e489f4a7f3fae56707e31a40d535c701955ca5a5881ec7a8a77c9c8000,
    0x18ba05464d0c976f77071d7c4b83ed519bf7f62ccb449b4ee679feda88f7a2826972e1e7944681228a4cd3f2828092978590a1b61fcf94cd4beafb615632d9086a3d512e51cc0c7efaa29e1947c11a6c2cf6de714a21c255fba87a1d2c53c90463511f0d0800,
    0xb3cd68b9ab87cec23b98dfe37a7378285804c209acccf466d1771a6dfd419762218c1231fa269b37365ae8c0ab7aaeb2f12858b113901d95a024cb719f0c9bf47fca840b495080cabfb49d3c91ab93e333fff9053aa9a19400084ee0c7123d9e53c5fb12e800,
    0x50b81e09fccf814f009bd995898246eb1657fd5a965b3afcfcdd782866f69de984861a1ea1aab28f39c484fa65f551f0b924425a6c197a8cbb99e25b66095e355f9d0ff63cd0d2cb692f53db62f506e11ef447cb20c64ca2a322f3054ce1bff48aae89e2d4400,
    0x23cd08b24f29e9bcad923b4c8a4a2aa27bd6727d3090f1dfa0bae6d5c65767947c833036115777ad674edf384f88c1d623d987115b82d188d3fa08d41a8e9087dd7dc1dfe93d00f65cb96cb5ee02a6b6bcf536341dc3e7006c35dcbfd84482d2d253f75f663c00,
    0xfb08586861f214a7f1d3a5e4e20e24daf0874d73e9dff553dde195a41c772894384ebcb811faa5a475e90ae95241f9d462fe6cfcc1aa9ec27906eeaaae06201a32996adbf2aeccd7d96983696361d40770008b4ef54850b6c5ffc5c74aec9552738fcfb243b700,
    0x6cb821c54d0decb5e94c09ead81d171d5073d24bfd31bf24828a8b89858d34c63741b942eb2cbd92b5530bb0b8247ab140b5577bc5919c797e948217d94c1089d70b1a2365e72fae0be65afbc29215fdf35490a98979dc2e0711987aa4067620e29cf72097adf00,
    0x2e899bd9d9ba3d5313ad62c1bc22c71a80642eab51675736e24c0c79312ac4ea6d9b33f3e6870eea25cd6889f87f3e317471583cfb14d7422540af80297acaccdcfae44e0933849874597ce62f6123169087bbb0c1bb0bd47248170955779a610da7484b885e5c80,
    0x13b10803b843f41035c05a85d66932c69daecddcb8545ed59168a3705675975e0b6f76e704ab89ce1c22221e6d0258a927e4308e0866cba26cd1fdc1147e70a9715da79774d0190664b9ba2ea3dd25d5dea06bec72576bcf68fff990457387061fb54fb19d9063180,
    0x83cc8a019fde18d53938e9859e001c9448208a99aed79da6e76dd18fe598e0c400e7249010b651a09f35ea2e8dfb573da52e9670d552f00dafa06b26807132110552d8fe73ab04966dcf785542f3d19a60a046b74ec34eaf249a037716ab10778897bb392d2668b50]

private def room82 (s : ℕ) : ℕ := 1243 - 82*s

private def cut (s : ℕ) : ℕ := ([0,630,629,589,543,491,442,386] : List ℕ).getD s 0

private def unitAt (s t : ℕ) : ℕ := (tabU.getD s []).getD t 0

def alpha (s i j : ℕ) : ℤ :=
  if s = 8 then Int.ofNat (A8.getD (i+j) 0)
  else Int.ofNat (digit tabA s (i+j) i)

def corr (s i j : ℕ) : ℤ :=
  Int.ofNat (room82 s * unitAt s (i+j)) - Int.ofNat (digit tabC s (i+j) i)

private def xVal (s t i : ℕ) : ℤ :=
  (Int.ofNat ((45+t)*cut s) - Int.ofNat ((s+i)*room82 s)) * Int.ofNat (unitAt s t)
    + Int.ofNat (digit tabX s t i)

def beta (s i j : ℕ) : ℤ := corr s i j - xVal s (i+j) i

def right (s i j : ℕ) : ℤ := xVal s (i+j) (i+1)

end Bgp212.N4
end

section
namespace Bgp212.S4Fast
open N4
private abbrev Strip := List (ℕ × ℕ × ℕ)
private def tabA : List Strip := [[], A1, A2, A3, A4, A5, A6, A7]
private def tabC : List Strip := [[], C1, C2, C3, C4, C5, C6, C7]
private def tabX : List Strip := [[], X1, X2, X3, X4, X5, X6, X7]
private def tabU : List (List ℕ) := [[], U1, U2, U3, U4, U5, U6, U7]
private def room82 (s : ℕ) : ℕ := 1243 - 82*s
private def cut (s : ℕ) : ℕ := ([0,630,629,589,543,491,442,386] : List ℕ).getD s 0
private def coeff (h : ℕ × ℕ × ℕ) (i : ℕ) : ℕ :=
  h.2.1 * ((h.2.2 >>> (i*h.1)) % (1 <<< h.1))
abbrev Diags := List (ℕ → ℕ)
def aa (s : ℕ) : Diags :=
  if s = 8 then (List.range 45).map (fun t _ => (alpha 8 0 t).toNat)
  else (tabA.getD s []).map coeff
def cc (s : ℕ) : Diags :=
  List.zipWith (fun c u i => room82 s * u - coeff c i) (tabC.getD s []) (tabU.getD s [])
def rr (s : ℕ) : Diags :=
  ((List.range 45).zip ((tabX.getD s []).zip (tabU.getD s []))).map fun a i =>
    let t := a.1
    let u := a.2.2
    ((45+t)*cut s*u + coeff a.2.1 (i+1)) - ((s+i+1)*room82 s*u)
def bb (s : ℕ) : Diags :=
  ((List.range 45).zip (((tabX.getD s []).zip (tabU.getD s [])).zip (tabC.getD s []))).map fun a i =>
    let t := a.1
    let u := a.2.1.2
    ((45+t)*cut s*u + coeff a.2.1.1 i + coeff a.2.2 i) - ((s+i+1)*room82 s*u)
def across (k v : ℕ) : Diags → ℕ
  | [] => v
  | d::ds => across (k+1) ((v <<< 1632) + d k) ds
def down (j v : ℕ) : Diags → ℕ
  | [] => v
  | d::ds => down (j+1) ((v <<< 73440) + (across 0 0 (d::ds) <<< (1632*(j+1)))) ds
def embed (K : Diags) := down 0 0 K
def alphaPack (s : ℕ) : ℤ := Int.ofNat (embed (aa s))
def betaPack (s : ℕ) : ℤ := -Int.ofNat (embed (bb s))
def corrPack (s : ℕ) : ℤ := Int.ofNat (embed (cc s))
def rightPack (s : ℕ) : ℤ := Int.ofNat (embed (rr s))

end Bgp212.S4Fast
namespace Bgp212.R4
def deriv (d base : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | e+1 =>
    let t := deriv d base e
    ((e+1)*base*t.1 + d^(e+1),(e+1)*base*(t.1+t.2))

def cod (d b : ℕ) (q : Bool) (r : B2.Series) : ℤ :=
  (r.map fun p =>
    let t := deriv d b p.1
    p.2 * ((if q then t.2 else t.1 : ℕ) : ℤ)).sum

def codMass (d : ℕ) (q : Bool) (r : B2.Series) : ℕ :=
  (r.map fun p =>
    let t := deriv d 1 p.1
    p.2.natAbs * (if q then t.2 else t.1)).sum

end Bgp212.R4
namespace Bgp212.UV
def descend (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => (r+1)*b*descend b r + 82^(r+1)
def topDigit (d : ℕ) := (d+1)*(d+1)
def extract (b d : ℕ) (z : ℤ) : ℤ :=
  let R := ((b^(topDigit d):ℕ):ℤ)
  ((z+R/2)/R).bmod b
end Bgp212.UV
namespace Bgp212.UV.XC
open B2 (Row)
def Z : ℕ := 2^1632

inductive Channel | full | left | corr | right deriving DecidableEq
def power : Channel → ℕ
  | .right => 1
  | _ => 45
def cutAt : Channel → ℕ
  | .full => 80
  | _ => 82
def isDeriv : Channel → Bool
  | .corr => true
  | _ => false
def safeLimit (s : ℕ) : ℕ := 2^(936-10*s)
def source (ch : Channel) (s : ℕ) : ℤ :=
  match ch with
  | .full => S4Fast.alphaPack s
  | .left => S4Fast.betaPack s
  | .corr => S4Fast.corrPack s
  | .right => S4Fast.rightPack s

/-- Classify one occurrence of the head exponent as shifted or unshifted.
    Its multiplicity counts the possible marks on the same filled word. -/
def recY (b off : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | e::a,s,t =>
    let left := if s=0 then 0 else s * descend b (e+1) * recY b off a (s-1) t
    let right := if t=0 then 0 else (t * (e+1).factorial * recY b off a s (t-1)) <<< (off*(e+1))
    (left + right) / (a.count e + 1)

def fastY (s : ℕ) (a : List ℕ) := recY Z (1632*45) a s (44-s)
def fastYMass (s : ℕ) (a : List ℕ) := recY 1 0 a s (44-s)

def recRow (ch : Channel) (s : ℕ) (r : Row) : ℤ :=
  let u := fastY s r.1
  if u = 0 then 0 else
    R4.cod (cutAt ch) (Z^power ch) (isDeriv ch) r.2 * (u:ℤ)
def recMass (ch : Channel) (s : ℕ) (r : Row) : ℕ :=
  R4.codMass (cutAt ch) (isDeriv ch) r.2 * fastYMass s r.1

def recValue (ch : Channel) (s : ℕ) (rs : List Row) :=
  extract Z 44 ((rs.map (recRow ch s)).sum * source ch s)
def recCombined (s : ℕ) (rs : List Row) :=
  recValue .full s rs + if s < 8 then ((s:ℤ)+1) *
    (recValue .left s rs + recValue .corr s rs + recValue .right s rs) else 0
def recTest (ch : Channel) (s : ℕ) (rs : List Row) : Prop :=
  2 * ((rs.map (recMass ch s)).sum * safeLimit s) < Z
instance (ch : Channel) (s : ℕ) (rs : List Row) : Decidable (recTest ch s rs) := by
  unfold recTest; infer_instance

def checkRec (s : ℕ) (rs : List Row) (v : ℤ) : Prop :=
  recTest .full s rs ∧
  (s < 8 → recTest .left s rs ∧ recTest .corr s rs ∧ recTest .right s rs) ∧
  recCombined s rs = v

instance (s : ℕ) (rs : List Row) (v : ℤ) : Decidable (checkRec s rs v) := by
  unfold checkRec; infer_instance

abbrev Task := List Row × ℤ
end Bgp212.UV.XC
end
