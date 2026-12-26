import Conjectures.TriangleLogSaving.Ol02.Right

/- Split the sorted five slots at their median. Each side has a
   given three-bit class. The two lists are repeated with coprime periods.
   If both sides are nonempty, every ordered combination occurs. -/

namespace Slice
open Finset

variable {i j t z n : ℕ}

lemma readWin (a k : ℕ) (ht : t < 171) (hn : n ≤ 43) (hi : i < n) :
    atD 4 i (atD H t (win a k n)) = atD 4 (W*t+(k+i)) a := by
  have hl : 4*n ≤ H := by unfold H W; omega
  have h : wide n < 2^H := by
    rw [wide,Nat.shiftLeft_eq,one_mul]
    exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) hl)
  rw [win,dAnd,Nat.mul_comm unit,unit,dFill (by decide) h ht,wide,
    Nat.shiftLeft_eq,one_mul,piece hl]
  have e : (a >>> (4*k)) >>> (H*t) = (a >>> (H*t)) >>> (4*k) := by
    rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm]
  rw [e,show 2^(4*n) = 1 <<< (4*n) by rw [Nat.shiftLeft_eq,one_mul],
    dLow hi,dShift,show H*t = 4*(W*t) by rw [H,Nat.mul_assoc],dShift]

lemma src_read (b : Bool) (ht : t < 171) (hi : i < 171) :
    atD 4 (W*t+i) (source b) = atD 1 t (orig b i) := by
  rw [← cell _ 171 _ _ hi,← snap_get ht hi,leftCheck b i (mem_range.mpr hi),glyph_get ht]

lemma run_read {b : Bool} (h : rect b z) (ht : t < 171) (hj : j < 171)
    (hi : i < 171) (hlo : lo b (z ^^^ key b j) ≤ i)
    (hidx : i - lo b (z ^^^ key b j) < len b z j) :
    atD 4 (W*t+(lead b z j + (i-lo b (z ^^^ key b j)))) (board b z) =
      atD 1 t (orig b i ^^^ orig b j) := by
  have r := h j (mem_range.mpr hj)
  simp only [rowOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at r
  have e := r.2.resolve_left (by omega)
  have k : ∀ u ≤ t, atD H u (snap (source b) j) = atD 1 u (orig b j) := by
    intro u hu
    rw [leftCheck b j (mem_range.mpr hj),glyph_get (hu.trans_lt ht)]
  rw [← readWin _ _ ht r.1 hidx,e,dXor,dXor,readWin _ _ ht r.1 hidx,
    Nat.add_sub_of_le hlo,src_read b ht hi,read_at _ k r.1 hidx,dXor]
end Slice

namespace Slice
open Finset

variable {i j t k n z : ℕ}

lemma pair_cell (b : Bool) (hi : i < j) (hj : j < k) (hk : k ≤ 171) (ht : t < 171) :
    let z := key b i ^^^ key b j
    slot b i j < lead b z k ∧ atD 4 (W*t+slot b i j) (board b z) =
      atD 1 t (orig b i ^^^ orig b j) := by
  intro z
  have hk' (i) : key b i < 8 := Nat.mod_lt _ (by decide)
  have h := rects b z (Nat.xor_lt_two_pow (n:=3) (hk' i) (hk' j))
  have e : z ^^^ key b j = key b i := by simp [z]
  have hs := side (show i < 171 by omega) b
  have hm : i - lo b (key b i) < len b z j := by rw [len,e]; omega
  constructor
  · have hv : slot b i j < lead b z (j+1) := by
      rw [lead]; exact Nat.add_lt_add_left hm _
    exact hv.trans_le (monotone b z hj)
  · have r := run_read h ht (show j < 171 by omega) (show i < 171 by omega)
      (by rw [e]; exact hs.1) (by rw [e]; exact hm)
    rw [e] at r
    exact r

def pivot (b : Bool) (z n t u : ℕ) :=
  sheet (board b z) t n ^^^ ((atD 1 t u) * tile 4 1 n)

lemma axis {b : Bool} {u : ℕ} (hi : i < n) (_ht : t < 171) :
    atD 4 i (pivot b z n t u) = atD 4 (W*t+i) (board b z) ^^^ atD 1 t u := by
  have a : atD 1 t u < 2^4 := by rw [bitD]; split <;> decide
  rw [pivot,dXor,cell _ _ _ _ hi,dFill (by decide) a hi]

lemma pivot_lt (b : Bool) (z n t u : ℕ) : pivot b z n t u < (2^4)^n := by
  rw [pivot,bitD,← pow_mul]
  apply Nat.xor_lt_two_pow
  · rw [pow_mul]; exact sheet_lt ..
  split
  · rw [one_mul,tile,Nat.shiftLeft_eq,one_mul,Nat.mul_one]
    exact lt_of_le_of_lt (Nat.div_le_self ..) (Nat.sub_lt (by positivity) (by decide))
  rw [zero_mul]; positivity
end Slice

namespace Slice
open Finset

def pad (m n : ℕ) :=
  n + ((List.range 7).find? fun i => m.gcd (n+i) == 1).getD 0

def width (k z : ℕ) := lead false z k
def other (k z : ℕ) := z ^^^ tag k
def height (k z : ℕ) := lead true (other k z) (170-k)
def stack (k z : ℕ) := pad (width k z) (height k z)

def joint (k z : ℕ) (a b : ℕ) (t : ℕ) :=
  if t < 171 then
    (sheet (board false z) t (width k z) * tile 4 a b) ^^^
    (pivot true (other k z) (height k z) t (liftX k) * tile 4 b a)
  else 0

def spot (i j k l m : ℕ) :=
  liftX i ^^^ liftX j ^^^ (liftX m ^^^ liftX l ^^^ liftX k)

variable {i j k l m z : ℕ}
lemma pad_ge (m n : ℕ) : n ≤ pad m n := Nat.le_add_right _ _

set_option maxHeartbeats 600000 in
lemma patch (h : i < j) (g : j < k) (r : k < l) (s : l < m) (b : m < 171)
    (hz : z = tag i ^^^ tag j) (ha : other k z = tag m ^^^ tag l)
    (cop : (width k z).Coprime (stack k z)) (hs : spot i j k l m < 2^171) :
    ∃ u < width k z * stack k z, u % stack k z < height k z ∧
      ∀ t, atD 4 u (joint k z (width k z) (stack k z) t) = atD 1 t (spot i j k l m) := by
  let p := slot false i j
  let q := slot true (170-m) (170-l)
  have le (t) (ht : t < 171) : p < width k z ∧
      atD 4 (W*t+p) (board false z) = atD 1 t (liftX i ^^^ liftX j) := by
    rw [hz]; exact pair_cell false h g (by omega) ht
  have re (t) (ht : t < 171) : q < height k z ∧
      atD 4 (W*t+q) (board true (other k z)) = atD 1 t (liftX m ^^^ liftX l) := by
    have v := pair_cell true (show 170-m < 170-l by omega) (show 170-l < 170-k by omega)
      (by omega) ht
    simp only [key,turn,ite_true,orig,show 170-(170-m)=m by omega,
      show 170-(170-l)=l by omega] at v
    rw [height,ha]
    exact v
  have hp := (le 0 (by decide)).1
  have hq := (re 0 (by decide)).1
  have hp' : 0 < width k z := by omega
  have hn : height k z ≤ stack k z := pad_ge .. 
  have hq' : 0 < stack k z := by omega
  let u := Nat.chineseRemainder cop p q
  have hu : u.val < width k z * stack k z :=
    Nat.chineseRemainder_lt_mul cop p q hp'.ne' hq'.ne'
  have ha : u.val % width k z = p := Eq.trans u.property.1 (Nat.mod_eq_of_lt hp)
  have hb : u.val % stack k z = q := Eq.trans u.property.2 (Nat.mod_eq_of_lt (hq.trans_le hn))
  refine ⟨u.val,hu,by rw [hb]; exact hq,?_⟩
  intro t
  rw [joint]
  split
  next ht =>
    have y : pivot true (other k z) (height k z) t (liftX k) < (2^4)^(stack k z) :=
      (pivot_lt ..).trans_le (Nat.pow_le_pow_right (by decide) hn)
    rw [dXor,dTile (by decide) hp' (sheet_lt ..) hu,
      dTile (by decide) hq' y (show u.val < stack k z * width k z by simpa [mul_comm] using hu),
      ha,hb,cell _ _ _ _ hp,axis hq ht,(le t ht).2,(re t ht).2,spot]
    simp only [dXor]
  next ht =>
    rw [dZero,dTail (n:=171) (x:=spot i j k l m) (by simpa using hs) (le_of_not_gt ht)]
end Slice

namespace Slice
open Shells
def colors : Buckets := [[8,17,48,49,76,95,116,120,129,130,149,151],[0,2,28,32,64,105,113,124,134,139],[40,51,77,81,90,98,115,140,147,166,169],[1,3,25,31,69,73,84,85,108,110,126,127,138,154,163],[4,30,58,63,80,91,109,111,150,152],[7,15,42,92,96,103,112,119,123,133,158,160,161,167],[9,21,44,57,71,86,104,128,155,159],[10,13,23,59,60,88,101,136,137],[11,19,26,65,72,99,114,121,164,165],[5,14,36,38,39,46,89,94,97,131,143,162],[33,45,54,55,67,78,79,132,145,146],[12,16,27,41,61,74,100,106,142,148,153],[6,18,24,47,70,82,117,118,168,170],[20,34,35,62,66,87,107,122,156],[29,50,52,56,68,75,93,102,125,141,144,157],[22,37,43,53,83,135]]
def designs : List (List Atom) := [[(0,8,0),(1,9,0),(2,10,0),(3,11,0),(4,12,0),(5,13,0),(6,14,0),(7,15,0)],[(0,8,0),(9,1,2),(2,10,0),(3,11,4),(4,12,0),(5,13,0),(14,6,2),(7,15,0)],[(0,4,0),(1,5,0),(2,6,0),(3,7,0),(8,12,0),(9,13,0),(10,14,0),(11,15,0)],[(0,4,0),(5,1,4),(2,6,0),(3,7,6),(8,12,0),(9,13,0),(14,10,2),(11,15,0)],[(0,12,0),(1,13,0),(2,14,0),(3,15,0),(4,8,0),(5,9,0),(6,10,0),(7,11,0)],[(0,12,0),(1,13,0),(2,14,0),(3,15,0),(4,8,0),(5,9,2),(6,10,0),(11,7,2)],[(0,2,0),(1,3,0),(4,6,0),(5,7,0),(8,10,0),(9,11,0),(12,14,0),(13,15,0)],[(0,2,0),(3,1,5),(4,6,0),(5,7,5),(8,10,0),(9,11,1),(12,14,0),(13,15,3)],[(0,2,0),(1,3,0),(4,6,0),(5,7,2),(8,10,0),(11,9,2),(12,14,0),(13,15,0)],[(0,2,0),(3,1,5),(4,6,0),(5,7,3),(8,10,0),(9,11,3),(12,14,0),(13,15,3)],[(0,10,0),(1,11,0),(2,8,0),(3,9,0),(4,14,0),(5,15,0),(6,12,0),(7,13,0)],[(0,10,0),(1,11,0),(2,8,0),(3,9,0),(14,4,2),(5,15,8),(6,12,0),(7,13,0)],[(0,10,0),(1,11,0),(2,8,0),(3,9,0),(4,14,0),(5,15,4),(6,12,4),(7,13,0)],[(0,10,0),(1,11,0),(2,8,0),(3,9,0),(14,4,2),(5,15,4),(12,6,4),(7,13,0)],[(0,6,0),(1,7,0),(2,4,0),(3,5,0),(8,14,0),(9,15,0),(10,12,0),(11,13,0)],[(0,6,0),(1,7,0),(2,4,0),(3,5,0),(14,8,2),(9,15,6),(10,12,0),(11,13,2)],[(0,14,0),(1,15,0),(2,12,0),(3,13,0),(4,10,0),(5,11,0),(6,8,0),(7,9,0)],[(0,14,0),(1,15,4),(2,12,0),(3,13,6),(4,10,0),(5,11,0),(6,8,0),(7,9,0)],[(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(10,11,0),(12,13,0),(14,15,0)],[(0,1,0),(3,2,4),(5,4,4),(6,7,0),(9,8,2),(10,11,0),(12,13,0),(14,15,6)],[(0,9,0),(1,8,0),(2,11,0),(3,10,0),(4,13,0),(5,12,0),(6,15,0),(7,14,0)],[(0,9,0),(1,8,0),(2,11,0),(3,10,0),(4,13,0),(5,12,4),(6,15,4),(7,14,0)],[(0,5,0),(1,4,0),(2,7,0),(3,6,0),(8,13,0),(9,12,0),(10,15,0),(11,14,0)],[(0,5,0),(1,4,0),(2,7,2),(3,6,0),(8,13,0),(9,12,2),(10,15,4),(11,14,0)],[(0,13,0),(1,12,0),(2,15,0),(3,14,0),(4,9,0),(5,8,0),(6,11,0),(7,10,0)],[(0,13,0),(1,12,0),(2,15,5),(3,14,3),(4,9,0),(5,8,0),(11,6,1),(10,7,1)],[(0,3,0),(1,2,0),(4,7,0),(5,6,0),(8,11,0),(9,10,0),(12,15,0),(13,14,0)],[(0,3,0),(2,1,1),(4,7,1),(5,6,0),(11,8,1),(9,10,0),(12,15,0),(14,13,3)],[(0,11,0),(1,10,0),(2,9,0),(3,8,0),(4,15,0),(5,14,0),(6,13,0),(7,12,0)],[(0,11,0),(1,10,0),(9,2,1),(3,8,5),(4,15,0),(5,14,0),(6,13,1),(12,7,1)],[(0,7,0),(1,6,0),(2,5,0),(3,4,0),(8,15,0),(9,14,0),(10,13,0),(11,12,0)],[(0,7,0),(1,6,0),(5,2,3),(3,4,5),(8,15,0),(9,14,0),(10,13,1),(11,12,1)],[(0,15,0),(1,14,0),(2,13,0),(3,12,0),(4,11,0),(5,10,0),(6,9,0),(7,8,0)],[(0,15,0),(14,1,2),(2,13,2),(3,12,0),(4,11,0),(5,10,4),(9,6,2),(7,8,0)]]
def scheme (i : ℕ) := designs.getD i []
def area (i : ℕ) := (0x69966996969696969966996666666666a55aa55a5a5a5a5a55aa55aaaaaaaaaac33cc33c3c3c3c3c33cc33cc33cc33cccccccccccccccccc0ff00ff0f0f0f0f0ff00ff00 >>> (16*i)) % 65536
def send (i : ℕ) := (0xfdec8a9b46573120fedcba98765432109edabcf816523470fedcba98765432105ed61a927cf438b0fedcba9876543210f12cb56879a43de0fedcba9876543210defcb89a74561230fedcba9876543210f9dbcae871534260fedcba9876543210f5d7b193c6e482a0fedcba98765432101e3c5a7896b4d2f0fedcba987654321023dcba457689ef10fedcba9876543210fe54329876dcba10fedcba9876543210f593b1d782e4c6a0f5d7b193c6e482a0fe98badc32547610fedcba9876543210efdc6754ab982310fedc7654ba983210efdcab9867542310fedcba9876543210fedc7654ba983210fedcba98765432106745ba98efcd3210fedcba9876543210ab89efcd76543210fedcba9876543210 >>> (64*i)) % 2^64

def dest (a i : ℕ) := ((send a) >>> (4*i)) % 16
def moves (a x i : ℕ) := if (area a).testBit i then x ^^^ lab (dest a i) else lab (dest a i)
def quad (a x : ℕ) : Q4 := (moves a x 2,moves a x 1,moves a x 4,moves a x 8)
def recAt (i : ℕ) := (0x338a01a3751f275d05f07cf7161800eab4af271c1c0f14a718dc2378149f0ec30186dc970e5c19177c8f188505d0ac8f2d1934b03c872a590d43a47f12121be37c6f258a119eec6f10883983ac67078c15650c2d29d21727341c39c70e2e5c0d14ca06bd6c07010b0ed5c4053f86055ec3fe3b8a4db203f439050c1c83ef385352899bec3891212ff3ec3b1110607bcf3f030aed8bcf1558080f13cc128b1da383bf33cf29d12bbc211f3a4b7bac1ed0006c93ac3304103fe3a429540151e39f230616af839c1f830861bb940b9d18e0038f06481ff0137f059033ac3b7c061d1f884b77101a0ac6837728c924c91b5f28880d87d35f0b140cda935f06a12945f35c02861f076b5c06a11582b35c220413d69b5c0a8622edbb571b5c17f24b57178a1a50e3540b4d00ef5b54130e05d7f34f024900029b4d0742300b6b4c2dd20e52534c0d5f1dbe0b3f104a17bb5b3f38d713f6b33f0d1d1124533f021604d8c3371e92243e5334009b19425b2727d90cefcb272e5f18f1632405010e18132417de0159331f07dc17d7cb1c3a4205ec6b14055e02a96b0f278b05d71307322109c3d3043fc3c35852d331d3a9075ad3318e4bfefad3311d39d7dad3306036d9fad336d52860cad33060282842d3315dce1f8ad0344c64fcfad02a87a27382cb29870f819aca2ac2b1e8dac82847a74bb2c8261651b4bac33dc527aa9ac325500368aac32485123e7ac1251bc1c53ac0264b859a62c024dd607fa2c025df386622c03e1b1d8a92c02d4fadb392bb1d0a985aaabb1c55824ddabb1ca05bce2abb3004173b4abb360f94d9eab8395356fecab81cc6151052b8405f4dc972b31b923f3142b33b4b2daa12b340170ade12b31bc8732c92b035dd5f96aab03f4e3ac98ab01a991539aaab1b0ba69122a81acc7b621aa82461481c7aa83d191c0c5aa83edc02f9829a32c489af729815dc698dc2981f14052fa29812c655d4229312c63363ca93175f0c52229313c66a127290138c5124da9011cb803c3a8b180a09dac2893d5549e34a881e1d18edd28337050d68f2830f8c0a694a813cc30ba89a800f467ce9227b224b36293a7b3e870546227a2c920b6eaa71354a6923aa700ddc3d50aa702cd2335e7a70118b5ace6a6b0f1329e9ca6b269912b2626b21547ff58a682198196f72681a420e0ed2680a1f6a834a631d605de8aa630e972afc526335140d622263235b0a28b2631256107fba6004d94404725b0c893c77925b34cf34e6fa5b0850483f7a58071f0507d2511fcb0429925121d970f1da50030e603a624b10d9439eba4b309d28b6b24b039e057e4a4a034a53ffba4803c4265fda430fe101bae2422088647012400ac610a5fa4023923d88ca3b151268767a3808c4057b0a3801c157bc1a33335b6a948a2817062a234a2801831b06b22837c58c0e7a2016c625880a203ad5079c222001452513d21b381e1aea521b164202d7d21a325629789a1811123e84e21304010857a211099560af5a102b0f81c9aa08048956d80a08081706695a033c8081950a002fce3fa7c20016842e3f39d83a891a7879d80041044bf1d31413054a79d100c71e1141c2045b18b021c106cd146bb9c0148a1cff99b9348103a2e9b822d32a5059b02e101b90c9b00c5311d181a82f800eb241a826ca0dd8a1a220ce21d751a019201fc991a02a0f163c89913c570ad23990341d128349892bcb3a2799802b4b117121792b90287ac17828111f02617805d94523b9702f141e0069683e5d086029583a0b03a821583d8faa056150408b9f06e950408b470e5950366183e4b148358b5a187148368c545d31482f4c521f91402e8b17bfd138399a7e8a19302c5475cd71303bd4624ba1303bd4456021302c091a79d130229d1f781128378b05d129281f5f483b4118200a34de711820471c3ff9181d8e2f7711081e501110f9083c0759d6510019cb333691003c0724ad59001a1b0973c900199665e128f8291632db18f00cca48c688e8135247f758e80c0a0c0f30e80a60229450e009d60976a0d8088d41eab8d00905137bb8d0094f095cc8d015881c3890c01c0737a1b8b802c4333488b00d891a30a0a814541b0cc8880e0616302880 >>> (48*i)) % 2^48
def labelOf (p : ℕ) := (p >>> 32) % 64
def placeOf (p : ℕ) := (p >>> 11) % 2^21
def indexOf (p : ℕ) := (p >>> 38)
def pool (k z : ℕ) := ((List.range 252).map recAt).filter fun p => p % 2048 == 8*k+z
def tip (a i : ℕ) :=
  let t := (List.range 4).find? (fun j => (area a).testBit ([2,1,4,8].getD j 0))
  let j := t.getD 0
  poleAt (entry i) j ^^^ lab (dest a ([2,1,4,8].getD j 0))
def fit (v : ℕ → ℕ) (p : ℕ) : Bool :=
  let a := labelOf p
  let i := indexOf p
  let x := tip a i
  decide (i < 259) && decide (x < 2^171) && decide (quad a x = entry i) &&
    (List.range 171).all fun t => (v t).testBit (4*placeOf p) == x.testBit t
def skip (s : List ℕ) (a : ℕ) := s.foldr
  (fun p v => if labelOf p = a then (8 <<< (4*placeOf p)) ||| v else v) 0

def duty (m n r : ℕ) := (8*one n) * tile 4 r m
def confirm (k z : ℕ) : Bool :=
  let m := width k z
  let n := height k z
  let r := stack k z
  let h := duty m n r
  let v := joint k z m r
  let tickets := pool k z
  let sums := colors.map (sumAt (m*r) v)
  tickets.all (fit v) &&
    (List.range 34).all (fun a =>
      ((mask (m*r) (stain sums (m*r) (scheme a)) ||| skip tickets a) &&& h) == h)

def pass (k z : ℕ) :=
  width k z == 0 || height k z == 0 ||
    ((width k z).gcd (stack k z) == 1 && confirm k z)
end Slice

namespace Slice
open Finset
open Shells
variable {i a m n r x : ℕ} {v : ℕ → ℕ}

lemma dutyD (hn : n ≤ r) (hi : i < m*r) (h : i % r < n) :
    atD 4 i (duty m n r) = 8 := by
  have h' : 8*one n < (2^4)^r := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2^4) hn)
    rw [one,tile,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,Nat.mul_one,pow_mul]
    have e : 0 < (2^4:ℕ)^n := by positivity
    change 8*(((2^4)^n-1)/15) < (2^4)^n
    omega
  rw [duty,dTile (by decide) (by nlinarith : 0 < r) h' (by rw [mul_comm]; exact hi),one,
    dFill (by decide) (by decide) h]

lemma stamp (s : List ℕ) (h : (skip s a).testBit (4*i+3)) :
    ∃ p ∈ s, labelOf p = a ∧ placeOf p = i := by
  induction s with
  | nil => simp [skip] at h
  | cons p s ih =>
    change (if labelOf p = a then _ ||| skip s a else skip s a).testBit _ = true at h
    by_cases hp : labelOf p = a
    · rw [ite_eq_left hp,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · refine ⟨p,List.mem_cons_self,hp,?_⟩
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          show 8=2^3 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at h
        omega
      obtain ⟨q,hq,e⟩ := ih h
      exact ⟨_,List.mem_cons_of_mem _ hq,e⟩
    rw [ite_eq_right hp] at h
    obtain ⟨q,hq,e⟩ := ih h
    exact ⟨_,List.mem_cons_of_mem _ hq,e⟩

lemma fitted (e : ∀ t, atD 4 i (v t) = atD 1 t x) (hx : x < 2^171) (s : List ℕ)
    (hf : s.all (fit v) = true) (h : (skip s a).testBit (4*i+3)) :
    ∃ j ∈ range 259, quad a x = entry j := by
  obtain ⟨p,hp,ha,hi⟩ := stamp s h
  have hh := List.all_eq_true.mp hf p hp
  simp only [fit,ha,hi,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at hh
  obtain ⟨⟨⟨hj,hy⟩,he⟩,ht⟩ := hh
  have ex : x = tip a (indexOf p) := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases b : t < 171
    · have u := congrArg (fun k : ℕ => k.testBit 0) (e t)
      simp only [bit,show decide (0 < 4) = true from rfl,show decide (0 < 1) = true from rfl,
        Bool.true_and,Nat.add_zero,one_mul] at u
      exact u.symm.trans (ht t b)
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt b)
      rw [Nat.testBit_lt_two_pow (hx.trans_le hpow),Nat.testBit_lt_two_pow (hy.trans_le hpow)]
  exact ⟨_,mem_range.mpr hj,by rw [ex]; exact he⟩
end Slice

namespace Slice
open Finset
open Shells
variable {i j k l m z a : ℕ}

lemma group_result (hc : confirm k z = true)
    (h : i < width k z * stack k z) (hn : i % stack k z < height k z)
    {x : ℕ} (hs : x < 2^171)
    (e : ∀ t, atD 4 i (joint k z (width k z) (stack k z) t) = atD 1 t x)
    (ha : a < 34) (hr : ∀ p ∈ scheme a, lawful colors p ∧ right colors x p) :
    ∃ u ∈ range 259, quad a x = entry u := by
  unfold confirm at hc
  obtain ⟨hg,hb⟩ := Bool.and_eq_true_iff.mp hc
  apply fitted e hs _ hg
  have eq := eq_of_beq (List.all_eq_true.mp hb a (List.mem_range.mpr ha))
  have eq' := congrArg (atD 4 i) eq
  rw [dAnd,dOr,hit_mask h e hr,dutyD (r:=stack k z) (n:=height k z) (pad_ge _ _) h hn,Nat.zero_or] at eq'
  have hi := congrArg (fun x : ℕ => x.testBit 3) eq'
  simp only [Nat.testBit_and,bit,show decide (3 < 4) = true from rfl,
    show (8:ℕ).testBit 3 = true from rfl,Bool.true_and,Bool.and_true] at hi
  exact hi

def actual := ∀ k < 171, ∀ z < 8, pass k z = true

lemma projected (allpass : actual)
    (h : i < j) (g : j < k) (r : k < l) (s : l < m) (b : m < 171)
    (hz : z = tag i ^^^ tag j) (ha : other k z = tag m ^^^ tag l)
    (hs : spot i j k l m < 2^171)
    (he : a < 34) (hr : ∀ p ∈ scheme a, lawful colors p ∧ right colors (spot i j k l m) p) :
    ∃ u ∈ range 259, quad a (spot i j k l m) = entry u := by
  have h8 (i) : tag i < 8 := Nat.mod_lt _ (by decide)
  have f := allpass k (by omega) z (hz ▸ Nat.xor_lt_two_pow (n:=3) (h8 i) (h8 j))
  have w : width k z ≠ 0 := by
    rw [width,hz]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt (pair_cell false h g (by omega) (by decide : 0 < 171)).1)
  have u : height k z ≠ 0 := by
    have e := (pair_cell true (show 170-m < 170-l by omega) (show 170-l < 170-k by omega)
      (by omega) (by decide : 0 < 171)).1
    simp only [key,turn,ite_true,show 170-(170-m)=m by omega,show 170-(170-l)=l by omega] at e
    rw [height,ha]; exact Nat.ne_of_gt (Nat.zero_lt_of_lt e)
  simp only [pass,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,w,u,false_or] at f
  obtain ⟨q,hq,hn,e⟩ := patch h g r s b hz ha f.1 hs
  exact group_result f.2 hq hn hs e he hr
end Slice

namespace Slice
open Finset
def sweep (b0 k z : ℕ) (a b : ℕ) (t : ℕ) :=
  if t < 171 then
    (sheet (board false z) t (width k z) * tile 4 a b) ^^^
    (pivot true b0 (height k z) t (liftX k) * tile 4 b a)
  else 0

def confirmG (b k z : ℕ) : Bool :=
  let m := width k z
  let n := lead true b (170-k)
  let r := pad m n
  let h := duty m n r
  let v := sweep b k z m r
  let tickets := pool k z
  let sums := colors.map (sumAt (m*r) v)
  tickets.all (fit v) &&
    (List.range 34).all (fun a =>
      ((mask (m*r) (stain sums (m*r) (scheme a)) ||| skip tickets a) &&& h) == h)


def block (z b l r : ℕ) := ∀ k ∈ Ico l r, other k z = b ∧
  (width k z).gcd (stack k z) = 1 ∧ confirmG b k z = true
instance (z b l r : ℕ) : Decidable (block z b l r) := by unfold block; infer_instance

lemma inBlock {z b l r k : ℕ} (g : block z b l r) (hk : k ∈ Ico l r) :
    pass k z = true := by
  obtain ⟨e,hc,hg⟩ := g k hk
  subst b
  simp only [pass,Bool.or_eq_true]
  exact Or.inr (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hc,hg⟩)

def edge (b : Bool) (z : ℕ) :=
  (if b then [1,31,37,37,79,79,79,79] else [1,43,50,50,92,92,92,92]).getD z 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma cutoff : ∀ b : Bool, ∀ z ∈ range 8, lead b z (edge b z) = 0 := by decide +kernel

abbrev Job := ℕ × ℕ × ℕ × ℕ
def onDuty (k z : ℕ) (j : Job) := decide (z = j.1 ∧ j.2.2.1 ≤ k ∧ k < j.2.2.2)
def certified (j : Job) := block j.1 j.2.1 j.2.2.1 j.2.2.2
def scheduled (s : List Job) := ∀ k ∈ range 171, ∀ z ∈ range 8,
  k ≤ edge false z ∨ 170-k ≤ edge true (other k z) ∨ s.any (onDuty k z) = true
instance (s : List Job) : Decidable (scheduled s) := by unfold scheduled; infer_instance

lemma all_done {s : List Job} (h : scheduled s) (u : ∀ j ∈ s, certified j) :
    ∀ k < 171, ∀ z < 8, pass k z = true := by
  intro k hk z hz
  have zero {a t : ℕ} (b) (ha : a < 8) (ht : t ≤ edge b a) : lead b a t = 0 :=
    Nat.eq_zero_of_le_zero ((monotone b a ht).trans (cutoff b a (mem_range.mpr ha)).le)
  rcases h k (mem_range.mpr hk) z (mem_range.mpr hz) with e|e|e
  · have g : width k z = 0 := zero false hz e
    simp [pass,g]
  · have ha : other k z < 8 :=
      Nat.xor_lt_two_pow (n:=3) hz (Nat.mod_lt _ (by decide))
    have g : height k z = 0 := zero true ha e
    simp [pass,g]
  obtain ⟨j,hj,hj'⟩ := List.any_eq_true.mp e
  obtain ⟨rfl,hu,hv⟩ := of_decide_eq_true hj'
  exact inBlock (u _ hj) (mem_Ico.mpr ⟨hu,hv⟩)

end Slice
