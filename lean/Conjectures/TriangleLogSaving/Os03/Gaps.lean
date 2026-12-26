import Mathlib
import Conjectures.TriangleLogSaving.Os03.Bad

/- RGaps -/

namespace F
open Finset
namespace Petal
abbrev apartPair := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
def allT := D ×ˢ D ×ˢ D ×ˢ D
def three : ℕ := 0x31300e1f0b0533320e1b1a042120052d2c0d2e130d2726075b5a0a1d1c046564124746196612113f3e174342184948192928072322066d6c142b2a086f6e1439381024160635340f5554035756034140175d5c0a7170154d4c0137360f3b3a1151500261600c63620c4f4e013d3c169f7a1a7372156968134b4a00595809ac8e46535202ab7c0b9e953e5f5e0b9c801c4544186b6a139e842a886415a19230ab9032aa8a38a98120ac892ca49a3aa78866aa8f6c9c7c269f9a6ea57728a89242a67d22a3873cae8d48897c1ba994409e8a60a976249d982ea793349c995a91811da07b4a9f8b5ca8804caa9665a883118c36159d8968a98b62a587448447159b8250aa7552784e15958031997b1f986d15a17d549d77568a7f219b97589f7f3fa09170ac7a27a8896aab74498d8233907629a57e419b9172a778438b852da68e5e9b6f01a684458981238b7661898463a48a82a49578877d4d8a7716977e558c754fa7907f927735a5917a93822b887439a69674967f13917557a18e77a29981ab8b80a47e718e86379a7d5b887e5da899759f75699d907b9b8f749e767398803baa8551a28b01a58c85a0973dac9982a7866b8d7853ab9a83a294749f94869d937ea398859c9285a29084984b01a68a7ba39376a38d7cae9777927f15a48f7a9c8778ac947d967a59ae8786a7977ca08883ae957b9e8e818f835fa08c80aa9301
def six : ℕ := 0x3231190f07000020190c06003433150f09001c1b180e050022211a1106002e2d170e0100002f140e070028270f0e08005c5b190b07001e1d1910050066651306050048471a0f0500006713120900403f181007004443191108004a491a1209002a291712080024231a1107006e6d150605002c2b180e0900706f151007003a391711090000251712070036351a10080056551910040058571a1104004241181108005e5d1a0b08007271161007004e4d1a1102003837171009003c3b1812060052510f0e030062611a0d08006463170d0900504f171202003e3d170605a07b1b130e02007473161108006a69141108004c4b191001005a59190a07ad8f47160b0500545317120300ac7d160c029f963f130c0700605f170c099d811d131003004645191209006c6b1412099f852b130e04008965160a05a29331140c07ac9133160b09ab8b39160a09aa8221151103ad8a2d160a01a59b3b140d06a88967150a09ab906d160b059d7d27130e02a09b6f130d07a67829151201a99343150c08a77e23151103a4883d140a05af8e49160b098a7d1c180a02aa9541150c089f8b61130a08aa77251512019e992f130d07a89435150c089d9a5b130d0792821e190c03a17c4b141002a08c5d130a08a9814d151103ab9766160d0600a984151204008d37160b099e8a69130a08aa8c63150a09a68845150a09008548160f049c8351130e04ab765316120100794f161201968132190c039a7c20190d0200996e160d06a27e551410039e78571311018b80221a0a039c9859130d07a08040131003a19271140c07ad7b28160f02a98a6b150a09ac754a1612018e8334150b0491772a170b01a67f421511039c9273130c08a879441511018c862e170a04a78f5f150b09009c70131002a785461512048a82241a0a038c77621a0a018a8564170a04a58b83140a04a59679140c01887e4e1a0a03008b78170a01987f56190d038d7650170b01a89180150b039378361a0c01a6927b150c0294832c180c0489753a170a01a79775150d01009780140d039276581a0c01a28f78140b01a39a82140d03ac8c81160a03a57f721410038f8738170b049b7e5c190d03897f5e1a0a03a99a76150d01a0766a1311019e917c130b029c9075130b019f777413110199813c180d03ab8652160f0400a38c140a02a68d86150b04a1983e140d06ad9a83160d04a8876c1512048e7954170b01ac9b84160d04a39575140c01a09587130c049e947f130c03a49986140d049d9386130c04a39185140b0400994c190d02a78b7c150a02a49477140c01a48e7d140b02af9878160d01009380160c03a5907b140b029d8879130a01ad957e160c03977b5a190d02af8887160a04a8987d150d02a18984140a04af967c160c029f8f82130b03908460170b04a18d81140b0300ab94160c02
def colDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w =>
    let i := w % 256
    if i = 0 then 0 else (1 <<< (i-1)) ||| colDigits n (w >>> 8)
def col (x : ℕ) := colDigits 6 (six >>> (48*x)) % (2^175)
def transposed := (List.range 171).all fun x => (List.range 175).all fun i =>
  (col x).testBit i == (decide (i ∉ L) && (code i).testBit x)
def many (n : ℕ) := (n &&& (n-1)) != 0
def triKey (x y z : ℕ) := (x, min y z, x, max y z)
def quadKey (x y z w : ℕ) := (min x y, max x y, min z w, max z w)
def findK (v : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | m+1, i =>
    let j := i + 2^m
    findK v m (if j < 654 ∧ ((badTape >>> (32*j)) % (2^32)) ≤ v then j else i)
def addr (t : ℕ × ℕ × ℕ × ℕ) :=
  let (x,y,z,w) := t
  if x = z then findK (((x*256+y)*256+z)*256+w) 10 0
  else 654 + (List.range 130).findIdx (fun j => bad (654+j) == t)
def found (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := addr t
  decide (j < 784) && bad j == t
def tBits (x y z : ℕ) := (col x ^^^ col y) &&& (col x ^^^ col z)
def qBits (x y z w : ℕ) :=
  let p := col x ^^^ col y
  p ^^^ (p &&& (col z ^^^ col w))
def seen (t : ℕ × ℕ × ℕ × ℕ) :=
  let (x,y,z,w) := t
  if x = z then tBits x y w else qBits x y z w
abbrev proper (x y z w : ℕ) :=
  x < y ∧ z < w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w
def rightShape (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x,y,z,w) := t
  decide (x < 171 ∧ y < 171 ∧ z < 171 ∧ w < 171 ∧
    ((x = z ∧ y < w ∧ x ≠ y ∧ x ≠ w) ∨ (x < y ∧ z < w ∧ ({x,y,z,w} : Finset ℕ).card = 4)))
def verify (i : ℕ) : Bool :=
  let t := bad i
  let n := seen t
  addr t == i && rightShape t && (n != 0 || t == (12,46,92,118)) && !many n
def trio (x y z : ℕ) := many (tBits x y z) || found (triKey x y z)
def exceptionQ (t : ℕ × ℕ × ℕ × ℕ) :=
  let (x,y,z,w) := t
  decide (¬ proper x y z w) || found t
def quad (x y z w : ℕ) := many (qBits x y z w) || exceptionQ (quadKey x y z w)

def pick (x k : ℕ) := (three >>> (24*x + 8*k)) % 256
def petal (x i : ℕ) := (List.range 171).filter fun y =>
  y != x && (i == 175 || (code i).testBit y)
def twoOK (x i j : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => trio x y z
def allOK (x i j k : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => (petal x k).all fun w =>
    quad x y z w && quad x z y w && quad x w y z
def OK (x i j k : ℕ) := decide (
  i < 175 ∧ j < 175 ∧ i ∉ L ∧ j ∉ L ∧ i ≠ j ∧
  (code i &&& code j) = 2^x ∧
  (k = 175 ∨ (k < 175 ∧ k ∉ L ∧ i ≠ k ∧ j ≠ k ∧
    (code i &&& code k) = 2^x ∧ (code j &&& code k) = 2^x)) ∧
  twoOK x i j ∧ twoOK x i k ∧ twoOK x j k ∧ allOK x i j k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem verify_ok : (List.range 784).all verify = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem transpose_ok : transposed = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem cover_ok : (List.range 171).all
    (fun x => OK x (pick x 0) (pick x 1) (pick x 2)) = true := by decide +kernel

end Petal
end F

namespace F
open Finset
namespace Petal
section
variable {i x y : ℕ}
theorem inCol (hx : x ∈ D) (hi : i ∈ I) : (col x).testBit i ↔ i ∉ L ∧ x ∈ r i := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp transpose_ok x
    (List.mem_range.mpr (mem_range.mp hx))) i (List.mem_range.mpr (mem_range.mp hi))
  rw [r,mem_filter,and_iff_right hx,beq_iff_eq.mp e,Bool.and_eq_true,decide_eq_true_eq]

theorem active (hx : x ∈ D) (hy : y ∈ D) (h : (col x ^^^ col y).testBit i) :
    i ∈ I ∧ i ∉ L := by
  have hi : i ∈ I := by
    by_contra hi
    have g : ¬ i < 175 := mt mem_range.mpr hi
    simp only [col,Nat.testBit_xor,Nat.testBit_mod_two_pow,decide_eq_false g] at h
    simp at h
  refine ⟨hi,fun g => ?_⟩
  have a := Bool.eq_false_iff.mpr (fun q => (inCol hx hi).mp q |>.1 <| g)
  have b := Bool.eq_false_iff.mpr (fun q => (inCol hy hi).mp q |>.1 <| g)
  simp [Nat.testBit_xor,a,b] at h

theorem less (p q : ℕ) : (p ^^^ (p &&& q)).testBit i ↔ p.testBit i ∧ ¬ q.testBit i := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases q.testBit i <;> decide

end
section
variable {i j x y z w n : ℕ}
theorem diff (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ I) (hl : i ∉ L) :
    (col x ^^^ col y).testBit i ↔ apartPair (r i) x y := by
  rw [Nat.testBit_xor,apartPair,← (inCol hx hi).trans (and_iff_right hl),
    ← (inCol hy hi).trans (and_iff_right hl)]
  cases (col x).testBit i <;> cases (col y).testBit i <;> decide

theorem triBit (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hi : i ∈ I) (hl : i ∉ L) :
    (tBits x y z).testBit i ↔ apartPair (r i) x y ∧ apartPair (r i) x z := by
  rw [tBits,Nat.testBit_and,Bool.and_eq_true,diff hx hy hi hl,diff hx hz hi hl]

theorem quadBit (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (hi : i ∈ I) (hl : i ∉ L) :
    (qBits x y z w).testBit i ↔ apartPair (r i) x y ∧ ¬ apartPair (r i) z w := by
  simp only [qBits,less,diff hx hy hi hl,diff hz hw hi hl]

theorem powBit (hn : n ≠ 0) (h : many n = false) : ∃ k, n = 2^k :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp (by simpa [many] using h)

theorem manyTwo (d : i ≠ j) (hi : n.testBit i = true) (hj : n.testBit j = true) :
    many n = true := by
  by_contra! h
  obtain ⟨k,rfl⟩ := powBit (n := n) (by rintro rfl; simp at hi) (by simpa using h)
  simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hi hj
  exact d (hi.symm.trans hj)

theorem swap_trio (h : trio x y z) : trio x z y := by
  simpa only [trio,tBits,triKey,Nat.and_comm (col x ^^^ col y) (col x ^^^ col z),
    min_comm y z,max_comm y z] using h
theorem swap_last (h : quad x y w z) : quad x y z w := by
  simpa only [quad,qBits,quadKey,Nat.xor_comm (col w) (col z),
    min_comm w z,max_comm w z] using h
theorem swap_first (h : quad y x z w) : quad x y z w := by
  simpa only [quad,qBits,quadKey,Nat.xor_comm (col y) (col x),
    min_comm y x,max_comm y x] using h
end

section
variable {i j k x y z w : ℕ}
theorem base (hx : x ∈ D) : ∃ i j k, OK x i j k :=
  ⟨_,_,_,List.all_eq_true.mp cover_ok x (List.mem_range.mpr (mem_range.mp hx))⟩

theorem crosses (hx : x ∈ D) (e : (code i &&& code j) = 2^x) :
    x ∈ r i ∧ x ∈ r j ∧ ∀ y, y ≠ x → ¬ (y ∈ r i ∧ y ∈ r j) := by
  have h : (r i ∩ r j : Finset ℕ) = {x} := by
    ext z
    have g := congrArg (fun n : ℕ => n.testBit z) e
    change (code i &&& code j).testBit z = (2^x : ℕ).testBit z at g
    rw [Nat.testBit_and,Nat.testBit_two_pow,Bool.eq_iff_iff,Bool.and_eq_true,
      decide_eq_true_eq] at g
    rw [mem_inter,mem_singleton,r,r,mem_filter,mem_filter]
    grind
  have g : x ∈ r i ∩ r j := by rw [h]; simp
  exact ⟨(mem_inter.mp g).1,(mem_inter.mp g).2,fun y ne t =>
    ne (mem_singleton.mp (h ▸ (mem_inter.mpr t : y ∈ r i ∩ r j)))⟩

theorem on_list (p : y ∈ r i) (n : y ≠ x) : y ∈ petal x i := by
  rw [r,mem_filter] at p
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp p.1),
    by simp [p.2,n]⟩

theorem wild (p : y ∈ D) (n : y ≠ x) : y ∈ petal x 175 :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp p),by simp [n]⟩

theorem pair_ok (h : twoOK x i j) (p : y ∈ petal x i) (q : z ∈ petal x j) : trio x y z :=
  List.all_eq_true.mp (List.all_eq_true.mp h _ p) _ q

theorem full_ok (h : allOK x i j k) (p : y ∈ petal x i) (q : z ∈ petal x j)
    (r' : w ∈ petal x k) : quad x y z w ∧ quad x z y w ∧ quad x w y z := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ p) _ q) _ r'
  simpa only [Bool.and_eq_true,and_assoc] using a

end
section
variable {x y z : ℕ}
theorem three_law (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (yn : y ≠ x) (zn : z ≠ x) : trio x y z := by
  by_contra fail
  have alt {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (li : i ∉ L) (lj : j ∉ L) (ij : i ≠ j)
      (e : (code i &&& code j) = 2^x) (ck : twoOK x i j) :
      (y ∈ r i ∨ z ∈ r i) ↔ ¬ (y ∈ r j ∨ z ∈ r j) := by
    obtain ⟨xi,xj,apart⟩ := crosses hx e
    constructor
    · rintro (p|p) (q|q)
      · exact apart y yn ⟨p,q⟩
      · exact fail (pair_ok ck (on_list p yn) (on_list q zn))
      · exact fail (swap_trio (pair_ok ck (on_list p zn) (on_list q yn)))
      · exact apart z zn ⟨p,q⟩
    · intro q
      by_contra p
      apply fail
      rw [trio,Bool.or_eq_true]
      left
      apply manyTwo ij
      · exact (triBit hx hy hz hi li).mpr ⟨iff_of_true xi (not_or.mp p).1,iff_of_true xi (not_or.mp p).2⟩
      · exact (triBit hx hy hz hj lj).mpr ⟨iff_of_true xj (not_or.mp q).1,iff_of_true xj (not_or.mp q).2⟩
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨hi,hj,li,lj,ij,a,b,u,v,w,_⟩ := of_decide_eq_true ok
  have p := alt (mem_range.mpr hi) (mem_range.mpr hj) li lj ij a u
  rcases b with rfl|⟨hk,lk,ik,jk,b,c⟩
  · have no {s : ℕ} (hs : twoOK x s 175) : ¬(y ∈ r s ∨ z ∈ r s) := by
      rintro (q|q)
      · exact fail (pair_ok hs (on_list q yn) (wild hz zn))
      · exact fail (swap_trio (pair_ok hs (on_list q zn) (wild hy yn)))
    exact no v (p.mpr (no w))
  · have q := alt (mem_range.mpr hi) (mem_range.mpr hk) li lk ik b v
    have t := alt (mem_range.mpr hj) (mem_range.mpr hk) lj lk jk c w
    grind only
end
section
variable {x y z w : ℕ}
def alone (x y z w : ℕ) :=
  ∃ i ∈ I, i ∉ L ∧ x ∈ r i ∧ y ∉ r i ∧ z ∉ r i ∧ w ∉ r i
theorem centered (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (yn : y ≠ x) (zn : z ≠ x) (wn : w ≠ x) (no : ¬ alone x y z w) : quad x y z w := by
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨ii,jj,li,lj,_,a,b,_,_,_,ck⟩ := of_decide_eq_true ok
  obtain ⟨xi,xj,ij⟩ := crosses hx a
  have places {s : ℕ} (hr : s ∈ I) (lr : s ∉ L) (xr : x ∈ r s) :
      y ∈ r s ∨ z ∈ r s ∨ w ∈ r s := by
    by_contra! no'
    exact no ⟨s,hr,lr,xr,no'⟩
  have pi := places (mem_range.mpr ii) li xi
  have pj := places (mem_range.mpr jj) lj xj
  have a1 := ij y yn
  have a2 := ij z zn
  have a3 := ij w wn
  have all :
      (y ∈ r i ∧ z ∈ r j ∧ w ∈ petal x k) ∨
      (y ∈ r i ∧ w ∈ r j ∧ z ∈ petal x k) ∨
      (z ∈ r i ∧ y ∈ r j ∧ w ∈ petal x k) ∨
      (z ∈ r i ∧ w ∈ r j ∧ y ∈ petal x k) ∨
      (w ∈ r i ∧ y ∈ r j ∧ z ∈ petal x k) ∨
      (w ∈ r i ∧ z ∈ r j ∧ y ∈ petal x k) := by
    rcases b with rfl|⟨kk,lk,_,_,b,c⟩
    · have d1 := wild hy yn
      have d2 := wild hz zn
      have d3 := wild hw wn
      grind (splits := 15) only
    · obtain ⟨_,xk,ik⟩ := crosses hx b
      have jk := (crosses hx c).2.2
      have pk := places (mem_range.mpr kk) lk xk
      have b1 := ik y yn
      have b2 := ik z zn
      have b3 := ik w wn
      have c1 := jk y yn
      have c2 := jk z zn
      have c3 := jk w wn
      have d1 : y ∈ r k → y ∈ petal x k := fun p => on_list p yn
      have d2 : z ∈ r k → z ∈ petal x k := fun p => on_list p zn
      have d3 : w ∈ r k → w ∈ petal x k := fun p => on_list p wn
      grind (splits := 18) only
  rcases all with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact (full_ok ck (on_list p yn) (on_list q zn) r).1
  · exact swap_last (full_ok ck (on_list p yn) (on_list q wn) r).1
  · exact (full_ok ck (on_list p zn) (on_list q yn) r).2.1
  · exact (full_ok ck (on_list p zn) (on_list q wn) r).2.2
  · exact swap_last (full_ok ck (on_list p wn) (on_list q yn) r).2.1
  · exact swap_last (full_ok ck (on_list p wn) (on_list q zn) r).2.2

theorem four_law 
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (wx : w ≠ x) (wy : w ≠ y) :
    quad x y z w := by
  by_cases p : alone x y z w
  · by_cases q : alone y x z w
    · obtain ⟨i,hi,li,xi,yi,zi,wi⟩ := p
      obtain ⟨j,hj,lj,yj,xj,zj,wj⟩ := q
      have d : i ≠ j := fun e => xj (e ▸ xi)
      rw [quad,Bool.or_eq_true]
      left
      apply manyTwo d
      · exact (quadBit hx hy hz hw hi li).mpr ⟨iff_of_true xi yi,fun s => zi (s.mpr wi)⟩
      · exact (quadBit hx hy hz hw hj lj).mpr ⟨iff_of_false xj (not_not.mpr yj),fun s => zj (s.mpr wj)⟩
    · exact swap_first (centered hy hx hz hw xy yz.symm wy q)
  · exact centered hx hy hz hw xy.symm xz.symm wx p
end

end Petal
end F

namespace F
open Finset
open scoped Classical
namespace Petal
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem code_sep : ∀ i ∈ range 175, ∀ j ∈ range 175, code i = code j → i = j := by
  decide +kernel

theorem inj_r {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (he : r i = r j) : i = j := by
  apply code_sep i hi j hj
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have hh : x ∈ r i ↔ x ∈ r j := by rw [he]
    simpa [r,hd] using hh
  unfold code
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  simp [hx]

section
variable {t : ℕ × ℕ × ℕ × ℕ} {i : ℕ}
set_option maxRecDepth 8192 in
theorem view (ht : t ∈ allT) :
    (seen t).testBit i ↔ i ∈ I \ L ∧ hit (r i) t := by
  obtain ⟨x,y,z,w⟩ := t
  simp only [allT,mem_product] at ht
  obtain ⟨hx,hy,hz,hw⟩ := ht
  by_cases e : x = z
  · subst z
    simp only [seen,hit,ite_true]
    constructor
    · intro h
      have p := h
      rw [tBits,Nat.testBit_and,Bool.and_eq_true] at p
      obtain ⟨hi,li⟩ := active hx hy p.1
      exact ⟨mem_sdiff.mpr ⟨hi,li⟩,(triBit hx hy hw hi li).mp h⟩
    · rintro ⟨hi,h⟩
      exact (triBit hx hy hw (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).mpr h
  simp only [seen,hit,e,ite_false]
  rw [show (z ∈ r i ↔ w ∈ r i) ↔ ¬apartPair (r i) z w by unfold apartPair; tauto]
  constructor
  · intro h
    have p := h
    simp only [qBits,less] at p
    obtain ⟨hi,li⟩ := active hx hy p.1
    exact ⟨mem_sdiff.mpr ⟨hi,li⟩,(quadBit hx hy hz hw hi li).mp h⟩
  · rintro ⟨hi,h⟩
    exact (quadBit hx hy hz hw (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).mpr h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sparse (ht : t ∈ allT) (hc : (B.filter fun V => hit V t).card < 2) :
    many (seen t) = false := by
  by_cases n : seen t = 0
  · simp [n,many]
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero n
  have eq : seen t = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases d : i = j
    · subst j; rw [hi,decide_eq_true rfl]
    rw [decide_eq_false d]
    apply Bool.eq_false_iff.mpr
    intro hj
    obtain ⟨ui,vi⟩ := (view (i := i) ht).mp hi
    obtain ⟨uj,vj⟩ := (view (i := j) ht).mp hj
    have neq : r i ≠ r j := fun h => d (inj_r (mem_sdiff.mp ui).1 (mem_sdiff.mp uj).1 h)
    exact (Nat.not_le.mpr hc) (one_lt_card.mpr ⟨r i,mem_filter.mpr ⟨mem_image_of_mem r ui,vi⟩,
      r j,mem_filter.mpr ⟨mem_image_of_mem r uj,vj⟩,neq⟩)
  have h := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo n).mpr ⟨i,eq⟩
  simp [many,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem unique (ht : t ∈ allT) (hn : seen t ≠ 0) (hs : many (seen t) = false) :
    (B.filter fun V => hit V t).card = 1 := by
  obtain ⟨k,hk⟩ := powBit hn hs
  have eq (i : ℕ) : i ∈ I \ L ∧ hit (r i) t ↔ k = i := by
    rw [← view (i := i) ht,hk,Nat.testBit_two_pow,decide_eq_true_eq]
  refine card_eq_one.mpr ⟨r k,?_⟩
  ext V
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact congrArg r ((eq i).mp ⟨hi,p⟩).symm
  · rintro rfl
    obtain ⟨h,p⟩ := (eq k).mpr rfl
    exact ⟨mem_image_of_mem r h,p⟩
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem facts {i : ℕ} (hi : i ∈ range 784) :
    addr (bad i) = i ∧ rightShape (bad i) = true ∧
    (seen (bad i) ≠ 0 ∨ bad i = (12,46,92,118)) ∧ many (seen (bad i)) = false := by
  have h := List.all_eq_true.mp verify_ok i (List.mem_range.mpr (mem_range.mp hi))
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  exact ⟨a,b,c,by simpa using d⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem listed {i : ℕ} (hi : i ∈ range 784) :
    bad i ∈ gaps ∧ count B (bad i) = if bad i = (12,46,92,118) then 0 else 1 := by
  obtain ⟨_,hr,hn,hs⟩ := facts hi
  generalize e : bad i = t at hr hn hs ⊢
  have ht : t ∈ tests := by
    obtain ⟨x,y,z,w⟩ := t
    obtain ⟨hx,hy,hz,hw,h⟩ := of_decide_eq_true hr
    exact mem_filter.mpr ⟨by simp only [mem_product,D,mem_range]; exact ⟨hx,hy,hz,hw⟩,h⟩
  have hm : t ∈ allT := (mem_filter.mp ht).1
  have c : count B t = if t = (12,46,92,118) then 0 else 1 := by
    split
    next h =>
        have zero : seen t = 0 := h.symm ▸ (show seen (12,46,92,118) = 0 by decide +kernel)
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hv,hv'⟩ := mem_filter.mp hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        have p := (view (i := j) hm).mpr ⟨hj,hv'⟩
        simp [zero] at p
    next h => exact unique hm (hn.resolve_right h) hs
  exact ⟨mem_filter.mpr ⟨ht,by rw [c]; split <;> decide⟩,c⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem complete (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ gaps) : found t = true := by
  obtain ⟨x,y,z,w⟩ := t
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  obtain ⟨mem,h⟩ := mem_filter.mp ht
  have hs := sparse mem hc
  simp only [mem_product] at mem
  obtain ⟨hx,hy,hz,hw⟩ := mem
  rcases h with ⟨rfl,yw,xy,xw⟩|⟨xy,zw,hc⟩
  · have g := three_law hx hy hw (Ne.symm xy) (Ne.symm xw)
    simp only [seen,ite_true] at hs
    simpa only [trio,hs,Bool.false_or,triKey,min_eq_left yw.le,max_eq_right yw.le] using g
  · have h₁ := card_insert_le y ({z,w} : Finset ℕ)
    have h₂ := card_insert_le z ({w} : Finset ℕ)
    rw [card_singleton] at h₂
    have a : x ∉ ({y,z,w} : Finset ℕ) := by
      intro h
      rw [insert_eq_of_mem h] at hc
      omega
    rw [card_insert_of_notMem a] at hc
    have b : y ∉ ({z,w} : Finset ℕ) := by
      intro h
      rw [insert_eq_of_mem h] at hc
      omega
    simp only [mem_insert,mem_singleton,not_or] at a b
    obtain ⟨_,xz,xw⟩ := a
    obtain ⟨yz,yw⟩ := b
    have g := four_law hx hy hz hw xy.ne xz yz (Ne.symm xw) (Ne.symm yw)
    simp only [seen,xz,ite_false] at hs
    have p : proper x y z w := ⟨xy,zw,xz,xw,yz,yw⟩
    simpa only [quad,hs,Bool.false_or,quadKey,min_eq_left xy.le,max_eq_right xy.le,
      min_eq_left zw.le,max_eq_right zw.le,exceptionQ,decide_eq_false (not_not.mpr p)] using g
end Petal

open Petal
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gaps_eq : gaps = (range 784).image bad := by
  ext t
  rw [mem_image]
  constructor
  · intro ht
    have h := complete t ht
    simp only [found,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact ⟨addr t,mem_range.mpr h.1,h.2⟩
  · rintro ⟨i,hi,rfl⟩
    exact (listed hi).1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bad_inj : Set.InjOn bad (↑(range 784) : Set ℕ) := by
  intro i hi j hj h
  exact (facts hi).1.symm.trans ((congrArg addr h).trans (facts hj).1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gaps_card : gaps.card = 784 := by
  rw [gaps_eq,card_image_of_injOn bad_inj,card_range]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gaps_one : ∀ t ∈ gaps, count B t = if t = (12,46,92,118) then 0 else 1 := by
  intro a ha
  rw [gaps_eq] at ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (listed hi).2
end F

/- RSep -/

namespace F
open Finset
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem sep_of_gaps {H : Finset (Finset ℕ)} (hd : Disjoint B H)
    (hc : ∀ i ∈ range 784, (if bad i = (12,46,92,118) then 2 else 1) ≤ count H (bad i)) :
    sep (B ∪ H) := by
  have okCount (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ tests) : 2 ≤ count (B ∪ H) t := by
    have ds : Disjoint (B.filter fun C => hit C t) (H.filter fun C => hit C t) :=
      Disjoint.mono (filter_subset _ B) (filter_subset _ H) hd
    have eq : count (B ∪ H) t = count B t + count H t := by
      unfold count
      rw [filter_union,card_union_of_disjoint ds]
    rw [eq]
    by_cases low : count B t < 2
    · have g : t ∈ gaps := mem_filter.mpr ⟨ht,low⟩
      rw [gaps_one t g]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (gaps_eq ▸ g : t ∈ (range 784).image bad)
      have w := hc i hi
      by_cases e : bad i = (12,46,92,118)
      · rw [ite_eq_left e] at w ⊢
        omega
      · rw [ite_eq_right e] at w ⊢
        omega
    · omega
  exact ⟨fun t ht _ => okCount t ht,fun t ht _ => okCount t ht⟩

namespace GapSolve

def flag (v x : ℕ) := decide (x < 171) && v.testBit x

def checks (v : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x,y,z,w) := t
  decide ((flag v x = true ↔ flag v y ≠ true) ∧
    (if x = z then (flag v x = true ↔ flag v w ≠ true)
     else (flag v z = true ↔ flag v w = true)))

theorem marked (v x : ℕ) : flag v x = true ↔ x ∈ paint v := by
  simp only [flag,paint,mem_filter,Bool.and_eq_true,decide_eq_true_eq,D,mem_range]

def every (R : ℕ → ℕ) : Bool :=
  (List.range 784).all fun i => (List.range 10).any fun j => checks (R j) (bad i)

def twice (R : ℕ → ℕ) : Bool :=
  decide (∃ j ∈ range 10, ∃ k ∈ range 10, checks (R j) (12,46,92,118) ∧
      checks (R k) (12,46,92,118) ∧ ∃ x ∈ range 171, flag (R j) x ≠ flag (R k) x)

theorem works {H : Finset (Finset ℕ)} {R : ℕ → ℕ}
    (he : H ⊆ E) (hr : ∀ j ∈ range 10, paint (R j) ∈ H)
    (any_check : every R = true) (twice_check : twice R = true) : sep (B ∪ H) := by
  have hd : Disjoint B H := by
    apply disjoint_left.mpr
    intro C hc hC
    exact (mem_filter.mp (he hC)).2.1.2.1 hc
  have joinRow {j : ℕ} {t : ℕ × ℕ × ℕ × ℕ} (hj : j ∈ range 10) (h : checks (R j) t) :
      paint (R j) ∈ H.filter (fun V => hit V t) := by
    refine mem_filter.mpr ⟨hr j hj,?_⟩
    obtain ⟨x,y,z,w⟩ := t
    simpa only [checks,decide_eq_true_eq,ne_eq,marked,hit] using h
  refine sep_of_gaps hd fun i hi => ?_
  split
  next h =>
    rw [h]
    unfold twice at twice_check
    obtain ⟨j,hj,k,hk,a,b,x,_,e⟩ := of_decide_eq_true twice_check
    refine one_lt_card.mpr ⟨_,joinRow hj a,_,joinRow hk b,?_⟩
    intro eq
    apply e
    exact Bool.eq_iff_iff.mpr (by rw [marked,marked,eq])
  next =>
    unfold every at any_check
    obtain ⟨j,hj,a⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp any_check i (List.mem_range.mpr (mem_range.mp hi)))
    exact card_pos.mpr ⟨_, joinRow (mem_range.mpr (List.mem_range.mp hj)) a⟩

end GapSolve

end F
