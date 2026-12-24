import Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd.Index
import Conjectures.TriangleLogSaving.Jr11.Transport
import Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd.Rows

/- SPDX-License-Identifier: Apache-2.0
Adapted for KC02 from Conjectures.TriangleLogSaving.Jr11.Coding in goldbach-proofs.
Source SHA256 01792701959ac166a84209403cf8f91ddf626112ec8a571bc113eb52bf6838fa.
This certificate is for the new table in increasing endpoint order.
Each column checks all 175 equations at once.
-/

/- SPDX-License-Identifier: Apache-2.0
Explicit transposed encoding. Bits of the switch select the rows
represented by their complements. -/

namespace KC2Frame
open Finset
open Puncture (I mask mark)

def flips : ℕ := 0xd607da10f7c674fe1802b6f31095dcd87510bcd78fd
def entries : List (ℕ × ℕ) :=
  [
    (2,0x47d3b75626a7034239d18303a96954b0f1da9468e130),
    (3,0x0),
    (5,0x66acb4468a00f91092e6a0595e8934f1f79ce7def9ea),
    (7,0x67624fad82330a39eaaaf3ec3baeaa9763b612272665),
    (11,0x6e4820d909de16da6b33c7150a30e77272532f0d4e3d),
    (13,0x61d490bb74beddf68e5dd859600ecf8c37c31ec11f70),
    (17,0x37b95fba36c3f3c284acb799158c9c08017c2c7f1c1),
    (19,0x469afbc6966244f53b99b471bd1c854e39c137c9c949),
    (23,0x6586a63bbd165e413bc78b17086a242593d74b67a45e),
    (29,0x463eb93f115a992e7e0cd04c26a0be765337763b7f96),
    (31,0x40c71b24f4c10eef13e0599c3882a6146070483c90dc),
    (37,0x612d49b07cfef0aff6a330d81e57a1d8f2b7207705ee),
    (41,0xac92eca08279f9fd558a70f7896bc7561d87e350d53),
    (43,0x6e3d45ca1d3f9153408de1ba81143e3062732bf8f95a),
    (47,0x7fee3b828ae2c83396f13caaf9254c46701c5a97e9c9),
    (53,0x6ccd7f0fd41d4a612126ea2191b9015e3f55888ba887),
    (59,0x6d95542dd9aa565d52ea0dfc8a0520433413993db55c),
    (61,0x117d651f70fb057f59b5b827bfc75730f94a53cad10a),
    (67,0x1d1cec4a2b9f441f139eb889d6eb5669f2dc438f68c5),
    (71,0x1d00d820330d4c97359dbb05188bca7ec61e046777e2),
    (73,0x5a55d0ce1ddc6ff4e5913a0a56266fc9231cb0adf0dc),
    (79,0x7f2447193d65c85f9d7972050211987f41ea12edbe89),
    (83,0x3724b26a3c4904894ba932e8ed35d4ffcc5fd1a56cba),
    (89,0x7d28d01602e7285b219e553979d270d14c07190d48e3),
    (97,0x2963d90909cb850522749e8d7bf0c6bc9fa0a31a97db),
    (101,0xce518555bc69d085cd28f5632f0eb9e43dde4972293),
    (103,0x469be4d03103d370c7e967bd0717e1735c9df90f0d62),
    (107,0x67b18d7831304f21ec5528b6d16e5dd7a7c687936d2b),
    (109,0x3dced90e133eec5ef6698ceb53fde9c23989bfe21833),
    (113,0x221893ad85ea8c7ac9d5df182faf97ebda0c8de4fc13),
    (127,0xca07ff19e673a4cdca44d3035c6f0c2b0b8a6e6ee37),
    (131,0x46e26a89d2fd2cc4d1c557085beecda5c8f93ef4cffc),
    (137,0x5c15b2e34b8b2c936293d7a1c2b6b2d25ab0503467de),
    (139,0x519dd10fca1cd23a6bb0ada26de0535556b2015640d8),
    (149,0x1c6433652055b1b1cb4ab56e249636dae697edfd9be5),
    (151,0x55b3e2772406e4145a5890356e2a966cf06a3c579b12),
    (157,0x61801d9a1fa44bbd65a1f7ac6c863e859ef49d7b3cc2),
    (163,0x1e63aafdd9a01aae1647d8bc2396970f2611e2149d33),
    (167,0x204bbf3e6b92cb16ec6d0e1cdf9a32376e89664a167b),
    (173,0x6586c9dcb0ec97f2d12ab4dd30539e4a84dd5285c19e),
    (179,0x1358df031b5f0ba2daf5282b6069a6af73399702b957),
    (181,0x25e91d2ea7818041a9fdc1bda10aff41d2bfbd748614),
    (191,0x3f7378f65ac71be05d8567ad303abb0cdce002f18182),
    (193,0x5b799b51eb0744c21241594b3205f5c6f9efa1010347),
    (197,0x7be6a751156d7e2e200b295075c7d8104660172b2123),
    (199,0x4320b18afc4ed5eb3af2257c3ab97c672c760afe0e9),
    (211,0x2e558f53ebb427cd7d62c96486f48976957634c82983),
    (223,0x2bbb83f4a3c210ecc2970f6ee69086db36e19225289c),
    (227,0x22d61dfea0f0140d3ac61974702db7d32b48fd912be1),
    (229,0x17764faa0aa8d027ebdf1cd0930030975de12165aeee),
    (233,0x37dc58938481d4de8405cb4317c65a768492c020efd8),
    (239,0x380237de75024e35a9048ae933cc29e39cc8ac9a70c8),
    (241,0x64375a3177276b06da38e131538d032049c40e463e7c),
    (251,0x3d1a6938bec93dc89f57549c1e41c43aaa48eb0b9581),
    (257,0x710c8c2ff58a8f33548f048aa90468da974458d2bc28),
    (263,0x6efc55f348806e8a0e0d84eec1b26a1adb8643ca6d98),
    (269,0x84c7eaea32f02051fd36c6d555d0b3565f3ce1c341c),
    (271,0x4fad09928bb8d8dbab069815b61142f4ba1601540074),
    (277,0x2dc59ae17753ffd323c8a5af055278658fbfc4d78475),
    (281,0x3442c64b4811ab4a5d4cb38bb929a8b492e0ed1ea5c4),
    (283,0x72229e6c9364defbb733a8661cd5403011359376c625),
    (293,0x57bc8d29dc0dd6abdf24d4399a65054516bb69ce3cec),
    (307,0x3821cc41e17e7127b560d44b3397c174a1da7cafa600),
    (311,0x42a354fc6bc8a00eaeac047752fa760d257d5ecfdbb6),
    (313,0x5686bd717a8d962af5a4c17f7c4e81775108a2568f6),
    (317,0x419f56787cf51e0cbc3c19f46e348e494d1922d63df8),
    (331,0x675981e0add2b0e9a1059fd1783270816a77c74cd465),
    (337,0x4d3d2cb4582fee5d30de2f1ed134d4a85935532ea666),
    (347,0x60998ce49a9ed8e94319bb33e8ec24177d051e677025),
    (349,0x5ad89eaa86ccbc4a89a7610d8ef182a351cfec2c31a6),
    (353,0x29775d043208366e5fffc3800b3f673e11194a625352),
    (359,0x6450c62f3f2f42c8185de4c192eb03f1ad85c6b3a850),
    (367,0x5636cc07a2e7c2c06af3f8a83e5395873d1cb32de5e9),
    (373,0x23860a8ab3a8daa16eefc821e7f8cd656f0c6d366dd8),
    (379,0x5daa4c24a1ad6d910b08656f4a850fb4d686585a4a2d),
    (383,0xcac51e30788c1f338e112d133d5150eb908eed8fb59),
    (389,0x5549e3d029dd18c8ab13b9f2052aff85b6d7ac18c4fe),
    (397,0x4dc3a0e0d59ecc0783a135d5642b399828a2c3006d8c),
    (401,0x99fdeb8848613387d722121ab9ead102468e37dbec9),
    (409,0x513101026acc22e8541a081026313952bb4e624d8e25),
    (419,0x746d46d66af4534183397c60b38bcba50d1c8e1cb79f),
    (421,0x6662ddd9e4a2803c69fe1cd7c3cdb0d61f7c7540ed6),
    (431,0x5e546e3058aab09926a837c0c1872f1b2f085f321bfb),
    (433,0x425bb8434249e3058e827d6eede1cf71a20be0ee406d),
    (439,0x7c942e3aa98213849989a9cc4aa64b162ceb48295779),
    (443,0x7307936d2b9492379ee6fb9bbb8544364110a46e7392),
    (449,0x7dd9c52774247255c28e6573d3d6e7453f4b76f849c3),
    (457,0x78689aa684c6e3fe29dc86524deb5fa28e30450bd97d),
    (461,0x17b65d125c165efd2d298971271eed494ea581fa71a),
    (463,0x78433279840355bdb9a0cf3e9b889ca16abc430355af),
    (467,0x1c2bb2b12993d445da3195f8b0d578cac3f34e992518),
    (479,0x491a92d6eebde3dfb2852efcdf2918f3fb12eb82936),
    (487,0x3a13a6c48e00fb826a13648a2e677027ed311c148199),
    (491,0x4cdb67246020bef734bb6336f921394739e35cc8bf7d),
    (499,0x581a98701fc606716db088b03b6a9d35cf5190103aab),
    (503,0x663a256d462e822acbe713fd592194c438ee99571b2f),
    (509,0x5188de7c449e9eeb6ec2f2f317683821524b8654fd72),
    (521,0x38bf72056da866a8d99e48fca04e18cfe4b165be68d6),
    (523,0x6eace3411e4bd2aa06b667b1253adfc56d31bd3734d9),
    (541,0x6b3cf688b89c255202f5a17d9667cf0ae3d3bed6f642),
    (547,0x5d1a32410404e8c2ccafbdc8291ba408c8270ac97a7c),
    (557,0x15fba6e2861bbd2362467abed792731c2cfa122af30f),
    (563,0x704f88e39f78828447e9730ec80ab1fbdce7220289ab),
    (569,0x746b6d26927b7de98c82c826c790268d0637bcfbc2af),
    (571,0x19e1e224290e40f8b61a5b771b3f27b41f0dceea2ad6),
    (577,0x1230e79b663487df4a4d39a85f2f2c9bdcfee6778265),
    (587,0x34859175aa03eba46b22980b5a67b64beef6303f9c36),
    (593,0x3203fdf6e842097cbc472750d20e87ea3f27b9233cc),
    (599,0x25ee765926500e7034befd0a9f8d0032d9b8447bcc97),
    (601,0x32ba68b08b503113e9616d3c66322e7e0627d1870e6f),
    (607,0x5cf5d8c8e58bb4e3f5d54ed8f6f41b5c436abbda3275),
    (613,0x1ad173f5f548be2e1cd4f7e950ef121da26476ef36a7),
    (617,0x47cc29d79a54d171dda06f2ae0943b828742449cd476),
    (619,0x309678081b5b3ac0dc79b2bb178a3d02ae411fe60ada),
    (631,0x4eafd326138d8689003505360ae85d1daf4074b473bb),
    (641,0x77065bd0b217bfd04c81b893f0c9cfdf7fbb6d131d56),
    (643,0x6238b5b36cc3bcce8fa504b9e728eef0a5014c345aa7),
    (647,0x215d01c0ce5c24437575a8c00c50922470b287172035),
    (653,0x5c22059fa1eb8c110457340f4f044a7da144e404cb79),
    (659,0x6aa8807c6185f176c1d12d95fc53c0abe0a5a091a2f3),
    (661,0x499449a1559bad60dc633846a753e32f29397b027e4e),
    (673,0x7e29e83d659acb9ff201d8c35da03bd6cb3095466272),
    (677,0x4f16b7e53522df15986250f724413df9fefe35c5e38),
    (683,0xd9f35b5c48f93dbb8a05211f719e30924a5913add3d),
    (691,0x1d6a21188bb5c1226f638dea308764955ec2826fc968),
    (701,0x48e5480fcec0f33fe3838201a124721a8b6e5e4b3dd7),
    (709,0x6e2b780934501910cde7b977ee3480d075e2b4b8aa2a),
    (719,0x6494082c025bd974730e14dd9572a2fb5131febec80c),
    (727,0x556ba40ebe78fa987499d5fc241593e026d15f30d23f),
    (733,0x12be5b1ce1419cd906dbf5683a0146d4a5f48fc686c1),
    (739,0x241781b227f8b78fce4f3a1281f436d2fd5c4ec76574),
    (743,0x261f7491bae8272bc08f358d993b02953f368cf36ba),
    (751,0x41500b018d5eb436ea97c214f5420453ac9c5cad40c6),
    (757,0x3ad013454137866ef7c63a50c17d1e083c1e0348f1bc),
    (761,0x6d9deef9c68cd496344166313019961811823a13cdeb),
    (769,0x1438c9edf1379bd49ad861cba58ee1cf1677b4e48ba4),
    (773,0x5d31054dcfa3fe8ca8e3ca8d21d47a19107d6581c2b0),
    (787,0x61b0dafcbfdfd73bef5c7b43012ffcc1cda60b1d122c),
    (797,0x7fb8d8eada47d70f58953c5ac8eaa865f06001c2ad7a),
    (809,0x5be778884da7e1a49b3a711047106816f8094410ca42),
    (811,0x4ef987811cecb809860d57e4d8b129b0cdfc4b3714e4),
    (821,0x2788ad9e28fbe772d27b450934f0cccd3a4cf8c3450f),
    (823,0x31411f63a1283fc811966453bae6cd2611d74b776adf),
    (827,0x6504547b53bf7923ac43a21638c655a0df587fc7215d),
    (829,0x1fabf8630329000c16333778890fd72af825ccf52214),
    (839,0xd4460077625d75d268ce9de508a4866b579e24edfde),
    (853,0x1cdd9bab6134e9faee513b6762fb58d7695cd2718f78),
    (857,0x7ddeefe1cc4659b7745bb3ec8f9e2a0edb68f8fda26b),
    (859,0x6fce201b40f62f53307c35ed8e9d9a093b7afbb3c19d),
    (863,0x2f6ca1d41dc8f135c4e98a9c2e4eb6cfa6935c1017e3),
    (877,0x64e29deac2de8dc143d5321c04204f25c6045eb1b390),
    (881,0xb884f9f7f5db9cc63758f49372830b84920e4ccd328),
    (883,0x606e89cb57d897bbb7997d3b503f2e1c27118d1a173f),
    (887,0x6b1b1bcb111981447fcc8006d0840275988f8cb37914),
    (907,0x6dc93bb1e5f92bf9bde820d77af28da257baefeb58c),
    (911,0x526ef2a163c8b757304b90f111a47a16bd564474c70a),
    (919,0x854a73823202baba83b59de27b0c73bc6d6fd139c47),
    (929,0x7bdcfe90657855e70c08eaf8a7f1480a05c4985b1887),
    (937,0x2ca056eb51ba922ced3d132ffb43f25514842bf9b63f),
    (941,0x37e3b52db3293ab96f5d3a21bf5c19b560eefb6097af),
    (947,0x6ec4b0817bd58036e051eb4cfadb8b5c679fe8d979f1),
    (953,0x6d05fab2a1fe474e071ca03f643d04519e47a34e93fc),
    (967,0x319183ef6cf7ce41baad85b664372f2743e74da37cc0),
    (971,0x331d037dccb51db5cb52e92b91d87a8cd5bd1c2d228d),
    (977,0x98b7ded2ffd40fd6e9a5eca94edd3a006bb8dd98cbc),
    (983,0x52cadeb608089d47d48f7fd68a2c8b37364447003c68),
    (991,0x6ea3b04892b8689184eb90da01ac83435dfd47dd2b6e),
    (997,0x305cdc1551766a3a7de50d121b302e0ba4dd3852bffe),
    (1009,0x3134c9cb2decdc9e5220fa611a199b06549d231cf607)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma available : JR11Code.Correct entries := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma encoded : ∀ x : Fin 171,
    JR11Code.observe flips (JR11Code.q x) entries = mask (cols x) := by decide +kernel

lemma coding : JR11Code.Coded R flips entries := by
  intro x hx j hj
  have eq : JR11Code.observe flips (JR11Code.q x) entries = mask (cols x) :=
    encoded ⟨x,mem_range.mp hx⟩
  rw [eq,mark,← List.mem_toFinset]
  change j ∈ points x ↔ x ∈ R j
  have hd : x ∈ D := hx
  rw [← point_eq hd,traceCol,mem_filter,mem]
  exact ⟨fun h => ⟨hd,h.2⟩,fun h => ⟨hj,h.2⟩⟩


lemma index_mem {V : Finset ℕ} {x : ℕ} (hx : x ∈ D) :
    x ∈ (JNine.cut V).image JNine.idx ↔ JR11Code.q x ∈ JR11Code.cut V := by
  constructor
  · intro h
    obtain ⟨p,hp,hpx⟩ := mem_image.mp h
    have hq := (JR11Code.points x hx).2
    have eq : p = JR11Code.q x :=
      JNine.idxInj (mem_filter.mp hp).1 hq (hpx.trans (index_q hx).symm)
    subst p
    exact hp
  · intro h
    exact mem_image.mpr ⟨JR11Code.q x,h,index_q hx⟩

lemma allEncoded (i : ℕ) (hi : i ∈ I) : Enc (R i) := by
  let V := PhaseRows.mask i entries
  have sub : (JNine.cut V).image JNine.idx ⊆ D := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have m := mem_image_of_mem JNine.idx (mem_filter.mp hp).1
    rw [JNine.idxOnto] at m
    exact m
  have key (x) (hx : x ∈ D) :
      x ∈ (JNine.cut V).image JNine.idx ↔
      if flips.testBit i then x ∉ R i else x ∈ R i :=
    (index_mem hx).trans (JR11Code.faithful available coding i (mem_range.mp hi) x hx)
  refine ⟨V,mem_powerset.mpr (JR11Code.allowed available i),?_⟩
  by_cases e : flips.testBit i = true
  · right
    ext x
    rw [mem_sdiff]
    constructor
    · intro h
      exact ⟨sub h,by simpa only [e,ite_true] using (key x (sub h)).mp h⟩
    · intro h
      apply (key x h.1).mpr
      simpa only [e,ite_true] using h.2
  · left
    ext x
    constructor
    · intro h
      simpa only [e,Bool.false_eq_true,ite_false] using (key x (sub h)).mp h
    · intro h
      apply (key x (inside i h)).mpr
      simpa only [e,Bool.false_eq_true,ite_false] using h

end KC2Frame
