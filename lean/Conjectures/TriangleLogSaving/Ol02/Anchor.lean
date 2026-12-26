import Mathlib
import Conjectures.TriangleLogSaving.Oh01
import Conjectures.TriangleLogSaving.Oe02.Row
import Conjectures.TriangleLogSaving.Oe02.PopProof

/- OL02. All arithmetic certificates in this proof are checked by reduction.
   The four-stripe decoder is based on OH01 by zcxiaobao, the table of rows
   on JG13 by minervaowl7, and the parity section and the weight computation
   on OE02 by jinyouzhi. The use of the six distinguished rows and the
   normalization by labels adapt the OH02 method of jinyouzhi.
   Each record is checked for realizability, losses on K and returns on S. -/

namespace Shells
open Finset OE
/- Each record holds four section corrections, the six old masks, and
   five slots for changes on K. The tests below use the transposed rows
   and the population-count lemma from OE02. -/
abbrev Q4 := ℕ × ℕ × ℕ × ℕ
def pole (z j : ℕ) : ℕ :=
  let a := (List.range 6).foldr (fun i v =>
    if z.testBit (12+4*i+j) then G ([30,37,47,103,121,173].getD i 0) ^^^ v else v)
    (C ((z >>> (3*j)) % 8))
  (List.range 5).foldr (fun i v =>
    let m := z >>> (36+12*i)
    if m.testBit j then G ((m >>> 4) % 256) ^^^ v else v) a

def poles (z : ℕ) : Q4 := (pole z 0,pole z 1,pole z 2,pole z 3)
def poleAt (p : Q4) (j : ℕ) :=
  if j = 0 then p.1 else if j = 1 then p.2.1 else if j = 2 then p.2.2.1 else p.2.2.2
def base : Q4 :=
  let A (i : ℕ) := OHOne.patBits.getD i 0
  (A 1,A 2,A 4,A 8)
def isolate (w : ℕ) (b : Bool) := if b then w else w ^^^ (2^171-1)
def sizesAt (p : Q4) (a b c d : Bool) :=
  pop (isolate p.1 a &&& isolate p.2.1 b &&& isolate p.2.2.1 c &&& isolate p.2.2.2 d)
def balance (p : Q4) :=
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun c =>
    [false,true].all fun d => sizesAt p a b c d == sizesAt base a b c d

def oddDot (i u : ℕ) := (pop (B i &&& u)).testBit 0
def bad (p : Q4) (i : ℕ) : Bool :=
  oddDot i p.1 || oddDot i p.2.1 || oddDot i p.2.2.1 || oddDot i p.2.2.2
def old : Finset ℕ := {30,37,47,103,121,173}
def kept := I \ old
def failSet (p : Q4) := kept.filter (fun i => bad p i)
def recover (p : Q4) := (old.filter fun i => !(bad p i)).card
def weightKey (T : Finset ℕ) := ∑ i ∈ T, 2^i

def raw : ℕ := 0x000ae9ac96a93a922222bab0ae7ab79577c77b72222258b1ae6aa69569367b62422228b1ae4a648a43a42b4262666831ae19e16c11410613322338b5ae59959859556d57222278f0ae48d48c44843646222228b1aeb8db22b17b07b929992eaaae18517b10410312222228b7acba7b7ab16b04b992929eaaac39d39232e320322222288eacc9dc54c3dc2bc22eeee8b1ac59857354a5445777772937aca97a89a23a1da222888091ace94e92e7fe7dec222228b1ac48643d42a42746622669f1ac85483c831820822aa2a4b1ac62c61d61860c6242422991000ab1aa19317c12322238b1000abaa1a71a4da282888ab9ab99c9519239209b2b22bab0ab99596b96693a92b22bb8b1abd90d8cd36d32df222228b1aba78a74a4ea49a8222228b1ab16015912b1221223232534ab45945143d41c42622229b1ab952927907904922b22b2b4aa1a218411110313233228b7aa3a137c37333a3121111887aa29829626d26520222228b1aac8dc8cc02c01ce222228b1aa68568465164764222228b1aad83d74d6cd65dff222f3f4aa28026626324920222028b9aa77d74b74972b7525525995aac78c75c52c4ece222228b1a999c97a94c93b92bb2bb0b5a958e58a16215d44100155eaa8ca7c86c83c6bc22e2228b1a8aa6a84a83a45a2282228b1a899e99c93f92791888816ada8f97f72f4af1ff2d2dd28b1a859657e57055e5772772872a8b95b74b4ab40b99222229ca899198193a9309bb22b22b4a898292c9089019bbb2b22b4a8a7ba74a70a4ba222882ca1a857556b5625455772272937a88498368178018a2a22aeb1a79a69689199139181111ca8a7ba4b41b12b10b9222928b1a75a358857a51d57227779b5a799e98397893f9b2bbbb2b4a739938835034f31121128b1a7c92c76c73c2acee222e3f1a7c8dc88c52c28c22ee2e531a7f85166160e55f232c3dacca765465264b6316442422991a7f44f3ef2ef1cf22222d8b1a62a023c2372362022022891a659952952051b52777729b5a6b93b84b6ab30b22292268ea6b92b8bb60b3fb99992268ea6c8274fc4b7317ee9555b47a6b6bb61b43b37b9292998b1000a6f2bf18f0bf2222223dca5ca3c96c5ac2bc22e22eaf1a558853c5385345722222872a587e8688138018aaa2aacb1a597c94c9469219188888ea9a5a61a37a0ea09a288888689a4a8a56955e5435411111ec7a497e92c92a920922b22bab0a476274774674175522258f8a4d4dd4cd14d0bdf22f2f537a325b25225121a2200222899a299ca509419379b182bb098a259959658157f52227228b1a2e95e8fe83e2aec22cc2e69a228227c25021c22022228b1a22822592042022022022889a1a9fa93a78a3ca828282ea9a119d18517a1491333223535a199b97a91190892b22bbab0a1d7ed4ad10d07df2f222e72a197b9249109099bb2b228b1a155754352151f57227728b1a049f49846442a4626626931a019f19415f12613323328b1a0e6de4ee3ee23e2cc22c501a056054250c5055222227872a024423f21620722222228919f19414111110f12332238b39fa8fa73a6da4aa8288888b19f68e67164c62964244249919f18c15e15c13f12222325359f17f16615e11d13322325379f17f15414412713333338b59fd7ed3ad19d10d2fff228b19fe7de47e26e1becc22cc3d99f95a93692e9219b2bb222b49eb87b7ab70b63b929929ab89eb87b4bb47b3eb9999994879d99c98990e90d9b2bb220b59de8be81e4ce45e22c2cc3d99d98a97194c92a9b22bb22b49d68a64563a62e64224229d99d77f74d72d72b75522258f89d97f93f92191b9b2bbbb2b49dd7dd59d4ad39df22fffe729d37b34d32932032212118b19db5cb34b11b0ab99299968e9dc4ac42c12c0bc22e22e5319cf94f76f3ef3afddddddaf89c39197b97694a9822118e849ca809659589269822111e849c27f25822d21a20222028b99c37b36635b32432222218b19c17316e16d15a13322228b19c26e23721420f20222028b99cb6db38b30b1bb222922eaa9b98598196a92292bbb2b0b59bc6cc5ec5cc52c2222e27719be69e45e3ce23ec2c2227499ae92e81e7fe2ee22c2221919aa81a63a2ca21a8288220919a77777473672075525228b19a57755950f50e52727729379a17515d15c12c12332225359919817b14b11f12322228b19999794393792d9bbbbb22b499977969918905922bb220b59947245441640042222228f19976b765744739752555286a98a8da75a42a36a88888209198d77d57d3fd36dffff228b19826024d22e21b200202289997d94d7ed61d37df22fffe7297b86b61b36b1db92992248797f76a73544a21f88d827a0f9755954c54853e522727283396f8df7ef7bf39f22ddd28b19698c96c92b91f9222bb2ab09618015413813713333238b396f7bf65f62f1bfd2dd22af896a6aa39a27a1ca222222ca19616414213c12713333328b19519314011810613323235379528326224f222222222288195b77b5cb2eb20b22222229c9499396e960930922b2b20b59499197f95b94b9111118ea994e82e76e6fe3ae2cc2cc3d99349248143441d42262669b19338d33a33931f32121128b19397e96394093392bbbb22b49268867c66f637622442499192a74571562a20f28228db0b92f5ef40f0ff0ef2d22d250791b8cb6db62b35b9992228b191c84c76c3ec33c2ee2ee7719196fc29519c15c1848843ea909899509059039b2222b0b58f78378274671c75522558f88f97695c95991d9b2bb2bab08e78b77b73671d75525258b18e18317214f13012333328b38e17515f15414e13232338b58ec62c5ec56c2bce2e2ee7718e44b42e41940342662669718de87e66e60e3fecc22ccc218db7fb69b5db1db992229eaa8d16515514e12213232235378ce88e57e42e3fe222ccc1918c27425823021f22220028818c96d96b9069029bbbbbb8b18c96493f9179059b22b2b4b78ca50a47a38a27a888882ab98c23122921821122200028b18b18516215b12913322338b18b98197f96894e9118818ea98b27e23123022b20002228b98b57056f55b52152277278b10008b16815e15313232328b58a98897797493992222b28b18a68767b64c62262222228b18a26225d23421b22000208998997e96b95b9269222bbbab08898194c93d93b92b22bb0b58887ef6e856630fdddb247488827c27224523922002228a988e73e61e56e45e2222cc1918718517016f11a13223225358798296f95194d9b2bb224b78737236a32b32131121118b187f5df45f10f0ff2d2d2d74e8697696491290198888112af8517f14914314113332328b38428125823721a22222028b98447f43441740842262629318467b67065664e64222448b184b75b33b12b0bb92222229c8414c14214113013233228b782b5bb53b41b24b299299eaa8115915014311f13233325348077275875174a72525559957fb72b51b47b3bb22229929c7e96e95294c94692b22b22b47e16b15d14d11d13323225357e26424121320722220028917e95c94c94091c92bbb2b8b17e73c737f2972276166e188e7db6fb3bb36b1bb229222ca37d96e95c94d9289181811ea97da6ba5ea47a35a8882824817d16315d11411312223238b37d15c15b14b12013322338b47cf50f4cf3bf2df2ddd225077b76f74b74072672555229dc7a67166a62e62764224228b17aa71a45a2aa21a2282282997857156b55f54b52727279f478c6bc3bc31c27ce2222e3f178c65c58c34c21c2222227717895294290e90c98818814ac77d6bd41d31d28df2222f1b57765463c61360964242228f976b6ab49b46b3db222292ab87597496e9159049888811ea97446d45b41f41d46622268f17476973070670575525529dc749509379199089881111ca800073f6ff5ef26f2dddd2af87216c147145133132222253572b6ab53b41b1cb22929909572e50e28e0ae07ec2222ce6970d6cd48d3ad21df2ff2f5376e73672672471a752222286a6d8478368358228222a2a2b16be6ae66e13e12e22c2228b16616015214313712322225346634934831931232212228b166845844818812822a2228b165c5dc58c06c03ceeee2e8b16175372671170875552259956194c946937923922b222ab06154553d53a52152272779b55fc56c52c11c0ace2e2227715e15714c12311d12323238b35b15113f11210f13233235375865464d62e62362422448b15385282480680282222a28b14f44e42440640142222628b14bc26c24c22c1cce2e2ee5314a94193e905902922bb2b2b44814113111911413323228b14732d31c30630132111128a32982882480780682222a28b10000000000000002222228b1
def cardAt (i : ℕ) := (raw >>> (96*i)) % 2^96
def entry (i : ℕ) := poles (cardAt i)
def failures (i : ℕ) := failSet (entry i)
def nrows (i : ℕ) := (failures i).card
def saved (i : ℕ) := recover (entry i)
def stage (n : ℕ) := (range 259).filter fun i => nrows i = n
def amount (n t : ℕ) := ((stage n).filter fun i => saved i = t).card
def markKey (i : ℕ) := weightKey (failures i)

end Shells

namespace Slice
open Finset

def atD (w i x : ℕ) := x / (2^w)^i % 2^w
variable {x y i w m n : ℕ}

lemma digit (x w i : ℕ) : atD w i x = (x >>> (w*i)) % 2^w := by
  rw [atD,Nat.shiftRight_eq_div_pow,pow_mul]

lemma bit (w i x j : ℕ) : (atD w i x).testBit j =
    (decide (j < w) && x.testBit (w*i+j)) := by
  rw [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
lemma ext {x y : ℕ} (hw : 0 < w) (p : ∀ i, atD w i x = atD w i y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h := congrArg (fun u : ℕ => u.testBit (j % w)) (p (j / w))
  simpa only [bit,Nat.div_add_mod,decide_eq_true (Nat.mod_lt j hw),Bool.true_and] using h

lemma dAnd (w i x y : ℕ) : atD w i (x &&& y) = atD w i x &&& atD w i y := by
  apply Nat.eq_of_testBit_eq; intro j
  simp [bit,Nat.testBit_and,Bool.and_left_comm,Bool.and_assoc]
lemma dOr (w i x y : ℕ) : atD w i (x ||| y) = atD w i x ||| atD w i y := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [bit,Nat.testBit_or]; cases decide (j < w) <;> simp
lemma dXor (w i x y : ℕ) : atD w i (x ^^^ y) = atD w i x ^^^ atD w i y := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [bit,Nat.testBit_xor]; cases decide (j < w) <;> simp

lemma dZero (w i : ℕ) : atD w i 0 = 0 := by simp [atD]

lemma dAdd (h : ∀ j ≤ i, atD w j x + atD w j y < 2^w) :
    atD w i (x+y) = atD w i x + atD w i y := by
  have d (j : ℕ) (hj : j ≤ i) : (x+y) / (2^w)^j = x / (2^w)^j + y / (2^w)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),
        Nat.add_div_eq_of_add_mod_lt (h j (by omega)),Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  rw [atD,d i le_rfl,Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i le_rfl)

lemma dShift (w i x n : ℕ) : atD w i (x >>> (w*n)) = atD w (n+i) x := by
  rw [digit,digit,Nat.mul_add,Nat.shiftRight_add]

lemma dLow (l : i < n) (x w : ℕ) : atD w i (x % (1 <<< (w*n))) = atD w i x := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [bit,bit,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow]
  by_cases h : j < w
  · have a := Nat.mul_le_mul_left w l
    rw [Nat.mul_succ] at a
    simp [show w*i+j < w*n by omega]
  simp [h]

lemma dTail (h : x < (2^w)^n) (hi : n ≤ i) : atD w i x = 0 := by
  have hv := h.trans_le (Nat.pow_le_pow_right (show 0 < 2^w by positivity) hi)
  simp [atD,Nat.div_eq_of_lt hv]
end Slice

namespace Slice
open Finset
variable {x y i w m n : ℕ}
def tile (w m n : ℕ) := ((1 <<< (w*m*n))-1) / ((1 <<< (w*m))-1)

lemma tile_eq (hw : 0 < w) (hm : 0 < m) (n : ℕ) :
    tile w m n = ∑ j ∈ range n, ((2^w)^m)^j := by
  have h : 1 < (2^w)^m := one_lt_pow₀ (one_lt_pow₀ (by decide) hw.ne') hm.ne'
  simp only [tile,Nat.shiftLeft_eq,one_mul,pow_mul]
  apply Nat.div_eq_of_eq_mul_left (by omega)
  have e := geom_sum_mul_add ((2^w)^m - 1) n
  rw [Nat.sub_add_cancel h.le] at e
  exact (Nat.eq_sub_of_add_eq e).symm

lemma tile_step (hw : 0 < w) (hm : 0 < m) (n x : ℕ) :
    x * tile w m (n+1) = x + (2^w)^m * (x * tile w m n) := by
  rw [tile_eq hw hm,tile_eq hw hm, sum_range_succ']
  simp_rw [pow_succ',← mul_sum]
  ring

lemma dBase (hi : i < m) (h : x < (2^w)^m) (y : ℕ) :
    atD w i (x + (2^w)^m * y) = atD w i x := by
  rw [← dLow hi, Nat.shiftLeft_eq,one_mul,pow_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

lemma dNext (h : x < (2^w)^m) (y i : ℕ) :
    atD w (m+i) (x + (2^w)^m * y) = atD w i y := by
  rw [atD,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]; rfl

lemma dTile (hw : 0 < w) (hm : 0 < m) (hx : x < (2^w)^m) (hi : i < m*n) :
    atD w i (x * tile w m n) = atD w (i % m) x := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [tile_step hw hm]
    rcases lt_or_ge i m with h|h
    · rw [dBase h hx,Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod h]
    have e := dNext hx (x * tile w m n) (i-m)
    rw [Nat.add_sub_of_le h] at e
    rw [e,ih (by rw [Nat.mul_succ] at hi; omega)]

lemma dFill (hw : 0 < w) (hx : x < 2^w) (hi : i < n) :
    atD w i (x * tile w 1 n) = x := by
  rw [dTile hw (by decide) (by simpa) (by simpa)]
  simp [atD,Nat.mod_one,Nat.mod_eq_of_lt hx]
end Slice

namespace Slice
open Finset

def W := 2720
def H := 4*W
def unit := tile H 1 171
def glyph (x : ℕ) := ((x % 2^171) * tile 1 (H-1) 171) &&& unit
def snap (a i : ℕ) := (a >>> (4*i)) &&& (15*unit)
def sheet (x t n : ℕ) := (x >>> (H*t)) % (1 <<< (4*n))

variable {t i n : ℕ}
lemma piece {b : ℕ} (hb : b ≤ H) (x t : ℕ) :
    atD H t x &&& (2^b-1) = (x >>> (H*t)) % 2^b := by
  rw [digit,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hb)]

lemma glyph_get (ht : t < 171) (x : ℕ) :
    atD H t (glyph x) = atD 1 t x := by
  have hu : atD H t unit = 1 := by
    simpa only [unit,one_mul] using dFill (by decide : 0 < H) (by decide +kernel : 1 < 2^H) ht
  have b := dTile (show 0 < 1 by decide) (show 0 < H-1 by decide)
    ((Nat.mod_lt x (by decide : 0 < 2^171)).trans_le (by decide +kernel : 2^171 ≤ (2^1)^(H-1)))
    (show H*t < (H-1)*171 by unfold H W; omega)
  rw [show H*t % (H-1) = t by
    rw [show H*t=t+(H-1)*t by unfold H W; omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by unfold H W; omega)]] at b
  have r := dLow ht x 1
  rw [Nat.one_mul,Nat.shiftLeft_eq,one_mul] at r
  have p (v : ℕ) : (atD H t v &&& 1) = atD 1 (H*t) v := by
    rw [digit v 1,one_mul]
    exact piece (b:=1) (by decide) v t
  rw [glyph,dAnd,hu,p,b,r]

lemma snap_get (ht : t < 171) (h : i < n) (a : ℕ) :
    atD H t (snap a i) = atD 4 i (sheet a t n) := by
  rw [snap,dAnd,unit,dFill (by decide : 0 < H) (by decide +kernel : 15 < 2^H) ht,show 15 = 2^4 - 1 by decide,
    piece (by decide),sheet,dLow h,digit,← Nat.shiftRight_add,← Nat.shiftRight_add,
    Nat.add_comm (4*i)]

lemma sheet_lt (a t n : ℕ) : sheet a t n < (2^4)^n := by
  unfold sheet
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  exact Nat.mod_lt _ (by positivity)

lemma matchSheet {x a : ℕ} (ht : t < 171) (h : i < n) (he : snap a i = glyph x) :
    atD 4 i (sheet a t n) = atD 1 t x := by rw [← snap_get ht h,he,glyph_get ht]
end Slice

namespace Slice
def tag (i : ℕ) := (0x1fffffffffffffffffffffffdb6dadb6d9249249249249249249249249246db6db6db6db6db6db6db6db6da492489249200000000000000000000000000000000 >>> (3*i)) % 8
def rid (i : ℕ) := (0xa7a3a29e90878483807f7574706d6362605a5748413f3e3534332a23201b1a18160f0b0100150807060302aeabaaa09b8f8c8a887d777673726f6e6c6a68665e5c5b54514d4a47463d362e26211d1ca9a69f9d969594918d8b89868582817b6b69615d58534f4e4b45433c3b39322d2b2924191714130e0d0c1211100a090504aca8a5a4a19c9a99989793928e7e7c7a787165645f59565552504c494442403a383731302c2827221fafaf >>> (8*i)) % 256
def cod (i : ℕ) := (0xfbfaf3f2f9f8f1f0fffef7f6fdfcf5f4ebeae3e2e9e8e1e0efeee7e6edece5e4dbdad3d2d9d8d1d0dfded7d6dddcd5d4cbcac3c2c9c8c1c0cfcec7c6cdccc5c4bebfb6b7bcbdb4b5babbb2b3b8b9b0b1aeafa6a7acada4a5aaaba2a3a8a9a0a19e9f96979c9d94959a9b9293989990918e8f86878c8d84858a8b8283888980817a7b7273787970717e7f76777c7d74756a6b6263686960616e6f66676c6d64655a5b5253585950515e5f56575c5d54554a4b4243484940414e4f46474c4d44453f3e37363d3c35343b3a3332393831302f2e27262d2c25242b2a2322292821201f1e17161d1c15141b1a1312191811100f0e07060d0c05040b0a030209080100 >>> (8*i)) % 256
def adj (i : ℕ) := (0x784a87c735e409e0d4c632be773248ddaccd4b93f802d55306002320fe01452460893097264b489b3d84408450903a0c000039c00b820401e027202794c1f05027fa1dfcdbfe870f5776f89d9f677c13ffb65101e702bd6bf798245074ebce8d3932142d96393bae9f9f208a6d411d6d7012bcc40f84523fe85118ca66f70c501ca2072c0d2843a8060b006b1582261d8da4a4858780e3401a3802e00586361880b345f34cce00d8034e203c0ebd678db001ec7fca33a4437ed0fbc0742dabfc0a5dd4521729a1ff9424a443cfb9042286dfb7fa84c195407ab8ed50200b6c3b866cd0d247b9957159104005d800ac87d4830902f0f81085413000c9eae21de506f9285d93a110f4217e4d289150e4145ff038fc1f6002e5345c1dd802a5921786665771615413143b7c580db30984233d41ab2cc8002d98910014168afd0b8682c161cf3dc04045e36e788862e7978dfd6513328e002066be208dec015cb90923b22bc0b962006f2dc23809d0d43af72221e98cfcc64102aec911bedcd7f7bc41e4e077a4ec2022c87737c635722be1de951d58b7500bec010f07fa83516191701bb11e04cc29e7622907073fa869e3a4d0ff2d127c29f7db028dc3f188fa83203a3532d21d6003c41f91a64a860db26793223bafd00aa90955e32a41871d78c42802be9a72668c3d11f7822221d505c2a04065586008d1a264c13365cb31c0206422848035b80950120522a81f8c21446cd64bfa3c0158536ee028a0e8199d466244275a15734bfb30bcc0f5f09d260d7002fadb07c25da319814727f8c0574029ce1c5f5bd0875734177096ab3848df1fbbd13505037bebc3e821907fe7a2bc38549fcb0fa53a1e990360b2bd47936dc813dd4989a47eee94822b4a50f7dfd81bb807fdcd3f438437bbc46e8fadbc7bfda2649ff68000000000000000000000000000000000000000000 >>> (171*i)) % 2^171
def which (i : ℕ) := (0x63a090268b4dc7325ffc9381a5812cc48b93b9324da9fbae479c3b30ee4846ba2762eba0f2853ee435059ce467fb3c63d271f0a3cafd738454f503560dedf9e410f8f1d08aaa70fa4c2ea48c08eabf2adf6b4271c00 >>> (4*i)) % 16
def low (i : ℕ) := (0xab8c86805c39322b00 >>> (8*i)) % 256

def lab (i : ℕ) : ℕ := OHOne.patBits.getD ((0xfdecb9a875643120 >>> (4*i)) % 16) 0
def corr (i : ℕ) := adj (cod i / 8)
def liftX (i : ℕ) := if i < 2 then 0 else OE.G (rid i) ^^^ corr (OE.ep (rid i)) ^^^ lab (which i)

end Slice

namespace Slice
open Finset
def turn (b : Bool) (t : ℕ) := if b then 170-t else t
def key (b : Bool) (i : ℕ) := tag (turn b i)
def orig (b : Bool) (i : ℕ) := liftX (turn b i)
def lo (b : Bool) (k : ℕ) := if b then 171-low (k+1) else low k
def top (b : Bool) (k : ℕ) := if b then 171-low k else low (k+1)
def len (b : Bool) (z t : ℕ) :=
  let c := z ^^^ key b t
  min t (top b c) - lo b c
def lead (b : Bool) (z : ℕ) : ℕ → ℕ
| 0 => 0
| i+1 => lead b z i + len b z i
def slot (b : Bool) (i j : ℕ) :=
  lead b (key b i ^^^ key b j) j + (i-lo b (key b i))

def source (b : Bool) := (List.range 171).foldr
  (fun i v => glyph (orig b i) ||| (v <<< 4)) 0
def line (b : Bool) (z i : ℕ) :=
  let w := len b z i
  let q := lo b (z ^^^ key b i)
  let t := source b
  ((t >>> (4*q)) &&& (unit*((1 <<< (4*w))-1))) ^^^ (snap t i * tile 4 1 w)

def board (b : Bool) (z : ℕ) := (List.range 171).foldr (fun i v =>
  if len b z i = 0 then v else line b z i ||| (v <<< (4*len b z i))) 0

lemma monotone (b : Bool) (z : ℕ) : Monotone (lead b z) :=
  monotone_nat_of_le_succ (fun t => by rw [lead]; exact Nat.le_add_right _ _)
end Slice

namespace Slice
open Finset
variable {x y i w t n u : ℕ}

lemma dMul (h : ∀ j ≤ i, atD w j x * y < 2^w) :
    atD w i (x*y) = atD w i x * y := by
  have d (j) (hj : j ≤ i) : (x*y) / (2^w)^j = (x / (2^w)^j)*y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),← Nat.div_div_eq_div_mul]
      let a := x / (2^w)^j
      have g : a % 2^w * y < 2^w := h j (by omega)
      change a*y / 2^w = a / 2^w * y
      conv => lhs; rw [← Nat.mod_add_div a (2^w)]
      rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt g,zero_add]
  rw [atD,d i le_rfl,← Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt (h i le_rfl)

lemma bitD (x t : ℕ) : atD 1 t x = if x.testBit t then 1 else 0 := by
  simp only [atD,pow_one,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  split <;> omega

lemma tileCap (h : n ≤ 43) : tile 4 1 n < 2^H := by
  rw [tile,Nat.shiftLeft_eq,one_mul]
  apply lt_of_le_of_lt (Nat.div_le_self ..)
  apply lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
  exact Nat.pow_le_pow_right (by decide) (by unfold H W; omega)

lemma read_at (a : ℕ) (hy : ∀ j ≤ t, atD H j a = atD 1 j x)
    (hn : n ≤ 43) (hi : i < n) :
    atD 4 i (atD H t (a * tile 4 1 n)) = atD 1 t x := by
  have h (j) (hj : j ≤ t) : atD H j a * tile 4 1 n < 2^H := by
    rw [hy j hj,bitD]; split
    · rw [one_mul]; exact tileCap hn
    rw [zero_mul]; positivity
  rw [dMul h,hy t le_rfl]
  have g : atD 1 t x < 2^4 := by rw [bitD]; split <;> decide
  exact dFill (by decide) g hi

lemma cell (a n t i : ℕ) (h : i < n) :
    atD 4 i (sheet a t n) = atD 4 (W*t+i) a := by
  rw [sheet,dLow h,show H*t = 4*(W*t) by rw [H,Nat.mul_assoc],dShift]
end Slice

namespace Slice
open Finset

def one (n : ℕ) := tile 4 1 n
def sumAt (n : ℕ) (v : ℕ → ℕ) (xs : List ℕ) :=
  xs.foldr (fun t r => (v t &&& one n) + r) 0
def gray (x : ℕ) (xs : List ℕ) := xs.countP fun t => x.testBit t
variable {n i x : ℕ} {v : ℕ → ℕ} {xs : List ℕ}
lemma ones (h : i < n) : atD 4 i (one n) = 1 := by
  simpa only [one_mul,one] using dFill (by decide : 0 < 4) (by decide : 1 < 2^4) h

lemma extent (h : xs.length < 16) (v : ℕ → ℕ) (hi : i < n) :
    atD 4 i (sumAt n v xs) ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp [dZero,sumAt]
  | cons t xs ih =>
    rw [List.length_cons] at h
    have b (j : ℕ) (hj : j < n) : atD 4 j (v t &&& one n) ≤ 1 := by
      rw [show atD 4 j (v t &&& one n) = atD 4 j (v t) &&& atD 4 j (one n) from dAnd ..,ones hj]
      exact Nat.and_le_right
    have e (j : ℕ) (hj : j ≤ i) : atD 4 j (v t &&& one n) + atD 4 j (sumAt n v xs) < 2^4 := by
      have := ih (by omega) (lt_of_le_of_lt hj hi)
      have := b j (lt_of_le_of_lt hj hi)
      omega
    change atD 4 i ((v t &&& one n) + sumAt n v xs) ≤ xs.length+1
    rw [dAdd e]
    have := b i hi
    have := ih (by omega) hi
    omega

lemma gray_sum (h : xs.length < 16) (hi : i < n)
    (ha : ∀ t ∈ xs, atD 4 i (v t) = atD 1 t x) :
    atD 4 i (sumAt n v xs) = gray x xs := by
  induction xs with
  | nil => simp [sumAt,dZero,gray]
  | cons t xs ih =>
    rw [List.length_cons] at h
    have e (j : ℕ) (hj : j ≤ i) : atD 4 j (v t &&& one n) + atD 4 j (sumAt n v xs) < 2^4 := by
      have hn := lt_of_le_of_lt hj hi
      have := extent (xs:=xs) (by omega) v hn
      have a : atD 4 j (v t &&& one n) ≤ 1 := by
        rw [dAnd,ones hn]; exact Nat.and_le_right
      omega
    change atD 4 i ((v t &&& one n) + sumAt n v xs) = _
    have d : atD 1 t x &&& 1 = if x.testBit t then 1 else 0 := by
      rw [show 1 = (2:ℕ)^1-1 by decide]
      change atD 1 t x &&& (2^1-1) = if x.testBit t then 1 else 0
      rw [Nat.and_two_pow_sub_one_eq_mod,atD,pow_one,Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.mod_mod,decide_eq_true_eq]
      split <;> omega
    rw [dAdd e,dAnd,ones hi,ha t List.mem_cons_self,d,
      ih (by omega) (fun u hu => ha _ (List.mem_cons_of_mem _ hu))]
    simp only [gray,List.countP_cons,Nat.add_comm]
end Slice

namespace Slice
open Finset

abbrev Atom := ℕ × ℕ × ℕ
abbrev Buckets := List (List ℕ)
def gapTest (v : List ℕ) (n : ℕ) (p : Atom) :=
  v.getD p.1 0 ^^^ (v.getD p.2.1 0 + p.2.2 * one n)
def stain (v : List ℕ) (n : ℕ) (l : List Atom) :=
  l.foldr (fun p r => gapTest v n p ||| r) 0
def high (n : ℕ) := 8*one n
def mask (n a : ℕ) := (((a &&& (7*one n)) + 7*one n) ||| a) &&& high n

def lawful (c : Buckets) (p : Atom) :=
  (c.getD p.1 []).length < 16 ∧ (c.getD p.2.1 []).length + p.2.2 < 16
instance (c : Buckets) (p : Atom) : Decidable (lawful c p) := by unfold lawful; infer_instance
def right (c : Buckets) (x : ℕ) (p : Atom) :=
  gray x (c.getD p.1 []) = gray x (c.getD p.2.1 []) + p.2.2

variable {n i x a : ℕ} {v : ℕ → ℕ} {c : Buckets}
lemma masked (hi : i < n) (hz : atD 4 i a = 0) : atD 4 i (mask n a) = 0 := by
  have h (j) (hj : j ≤ i) : atD 4 j (a &&& 7*one n) + atD 4 j (7*one n) < 2^4 := by
    rw [dAnd,one,dFill (by decide) (by decide) (lt_of_le_of_lt hj hi)]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right Nat.and_le_right _) (by decide : 7+7 < 2^4)
  rw [mask,dAnd,dOr,dAdd h,dAnd,high,one,
    dFill (by decide) (by decide) hi,dFill (by decide) (by decide) hi,hz]
  decide

lemma hit_test (hi : i < n) (ha : ∀ t, atD 4 i (v t) = atD 1 t x)
    {p : Atom} (hp : lawful c p) (he : right c x p) :
    atD 4 i (gapTest (c.map (sumAt n v)) n p) = 0 := by
  let u := c.getD p.1 []
  let w := c.getD p.2.1 []
  have hu : u.length < 16 := hp.1
  have hw : w.length + p.2.2 < 16 := hp.2
  have ht (j) (hj : j ≤ i) : atD 4 j (sumAt n v w) + atD 4 j (p.2.2 * one n) < 2^4 := by
    have hn := lt_of_le_of_lt hj hi
    rw [one,dFill (by decide) (by omega) hn]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (extent (by omega) v hn) _) hw
  have e (k : ℕ) : (c.map (sumAt n v)).getD k 0 = sumAt n v (c.getD k []) := by
    simp only [List.getD,List.getElem?_map]
    cases (c)[k]? <;> rfl
  rw [gapTest,e,e,dXor,dAdd ht,one,dFill (by decide) (by omega) hi,
    gray_sum hu hi (fun t _ => ha t),gray_sum (xs:=w) (by omega) hi (fun t _ => ha t)]
  exact Nat.xor_eq_zero_iff.mpr he

lemma hit_mask (hi : i < n) (ha : ∀ t, atD 4 i (v t) = atD 1 t x)
    {l : List Atom} (h : ∀ p ∈ l, lawful c p ∧ right c x p) :
    atD 4 i (mask n (stain (c.map (sumAt n v)) n l)) = 0 := by
  apply masked hi
  induction l with
  | nil => exact dZero .. 
  | cons p l ih =>
    obtain ⟨hp,he⟩ := h p List.mem_cons_self
    change atD 4 i (gapTest _ _ p ||| stain _ _ l) = 0
    rw [dOr,hit_test hi ha hp he,ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),Nat.zero_or]
end Slice
