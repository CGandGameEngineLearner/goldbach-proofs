import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

namespace J
open Finset
open scoped Classical
namespace Petal
def three : ℕ := 0x1e31301f1e0533320e1b1a040521200d2d2c2f2e0d0727265b5a0a1d1c041265641947461267663f3e17184342194948af2928062322146d6c2b2a08146f6e39381006252435340f5554035756031741405d5c0a1571704d4c0137360f3b3a115150020c61600c63624f4e013d3c169f1a7a1573721369684b4a005859098eac465352021e7cab3e9e955f5eaf1c9c80184544136b6a9e2a84ad88649230a13290ab38aa8aa98120ac2c893a9aa488a7668f6caa7c9c269f9a6e7728a592a8427da6223c87a3ae8d487c1b8994a9409e8a6076a9249d982e3493a79c5a991d67814a25a09f5c8b4ca88096aa65a8678336ad8c9d89688ba96287a544ad47849b50827552aa784ead9531801f7b9998ad6d5425a11e9d567f67219b58977f3f9f9170a07aac27a8896a74ab49338d827690297ea5419b729178a7432d8b855e8ea69b796fa64584252381768b618984638aa4827895a47d4d87778a257e9755754f8c7f90a735922f7a91a5932b823974889674a67f962f57912f778ea199a281ab8b807e71a437af865b9a2f7e5d889975a89f75699d7b909b748f9e76733b988051aa85798ba28ca5853d97a099ac826ba78678538d9aab839474a29f94867e9d939885a39c92859084a298794b7b8aa67693a37c8da39777ae7f92ad7a8fa49c788794ac677a5996ae87867c97a78883a07b95ae9e8e815f8f838ca0807993aa
def six : ℕ := 0x32311f190f070000201f190c0600003433150f0900001c1b180e05000022211a110600002e2d170e010000302f140e07000028270f0e0800005c5b190b0700001e1d19100500006665130605000048471a0f05000068671312090000403f1810070000444319110800004a491a120900b02a29171208000024231a110700006e6d15060500002c2b180e090000706f15100700003a3917110900002625171207000036351a100800005655191004000058571a11040000424118110800005e5d1a0b080000727116100700004e4d1a11020000383717100900003c3b181206000052510f0e03000062611a0d0800006463170d090000504f17120200003e3d17060500a07b1b130e020000747316110800006a6914110800004c4b19100100005a59190a0700ad8f47160b050000545317120300ac7d1f160c02009f963f130c0700b0605f170c09009d811d1310030000464519120900006c6b141209009f852b130e0400ae8965160a0500a29331140c0700ac9133160b0900ab8b39160a0900aa822115110300ad8a2d160a0100a59b3b140d06a8897a67150a0900ab906d160b05009d7d27130e0200a09b6f130d0700a6782915120100a99343150c0800a77e23151103a4887a3d140a0500af8e49160b09008a7d1c180a0200aa9541150c08009f8b61130a0800aa7725151201009e992f130d0700a89435150c08009d9a5b130d079282681e190c03a17c4b2614100200a08c5d130a0800a9814d15110300ab9766160d0600a9846815120400ae8d37160b09009e8a69130a0800aa8c63150a0900a68845150a0900ae8548160f04009c8351130e0400ab765316120100ae794f16120100968132190c03009a7c20190d0200ae996e160d06a27e55261410039e78571f1311018b8068221a0a03009c9859130d0700a0804013100300a19271140c0700ad7b28160f0200a98a6b150a0900ac754a161201008e8334150b040091772a170b0100a67f42151103ae9c9273130c0800a87944151101008c862e170a0400a78f5f150b09009c7a7013100200a785461512048a8226241a0a03008c77621a0a01008a8564170a0400a58b83140a0400a59679140c0100887e4e1a0a03008b7826170a0100987f56190d03008d7650170b0100a89180150b03937836301a0c0100a6927b150c020094832c180c040089753a170a0100a79775150d0100978030140d03927658301a0c01aea28f78140b0100a39a82140d0300ac8c81160a0300a57f72141003b08f8738170b049b7e5c30190d0300897f5e1a0a0300a99a76150d0100a0766a131101009e917c130b02ae9c9075130b01009f77741311010099813c180d0300ab8652160f0400a38c7a140a0200a68d86150b0400a1983e140d0600ad9a83160d0400a8876c151204008e7954170b0100ac9b84160d0400a39575140c0100a09587130c04009e947f130c0300a49986140d04009d9386130c0400a39185140b0400997a4c190d0200a78b7c150a0200a49477140c0100a48e7d140b0200af9878160d0100ae9380160c0300a5907b140b029d88791f130a01ad957e68160c0300977b5a190d02af88877a160a0400a8987d150d0200a18984140a0400af967c160c02009f8f82130b0300908460170b0400a18d81140b0300ab947a160c02
def colDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w =>
    let i := w % 256
    if i = 0 then 0 else (1 <<< (i-1)) ||| colDigits n (w >>> 8)

def col (x : ℕ) := colDigits 7 (six >>> (56*x)) % (2^176)

def transposed := (List.range 171).all fun x => (List.range 176).all fun i =>
  (col x).testBit i == (code i).testBit x

def many (n : ℕ) := (n &&& (n-1)) != 0
def trio (x y z : ℕ) := many ((col x ^^^ col y) &&& (col x ^^^ col z))
def quad (x y z w : ℕ) :=
  let p := col x ^^^ col y
  many (p ^^^ (p &&& (col z ^^^ col w)))

def pick (x k : ℕ) := (three >>> (24*x + 8*k)) % 256
def petal (x i : ℕ) := ((List.range 171).filter fun y => (code i).testBit y).filter fun y => y != x
def twoOK (x i j : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => trio x y z
def allOK (x i j k : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => (petal x k).all fun w =>
    quad x y z w && quad x z y w && quad x w y z
def OK (x i j k : ℕ) := decide (
  i < 176 ∧ j < 176 ∧ k < 176 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  (code i &&& code j) = 2^x ∧ (code i &&& code k) = 2^x ∧
  (code j &&& code k) = 2^x ∧
  twoOK x i j ∧ twoOK x i k ∧ twoOK x j k ∧ allOK x i j k)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem transpose_ok : transposed = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem cover_ok : (List.range 171).all
    (fun x => OK x (pick x 0) (pick x 1) (pick x 2)) = true := by decide +kernel

section

def enough (P : Finset ℕ → Prop) [DecidablePred P] := 2 ≤ (N.filter fun i => P (row best i)).card
def Three (x y z : ℕ) := enough fun U => sep U x y ∧ sep U x z
def Four (x y z w : ℕ) := enough fun U => sep U x y ∧ ¬ sep U z w

variable {P : Finset ℕ → Prop} [DecidablePred P] {i j x y z w : ℕ}

theorem enough2 (hi : i ∈ N) (hj : j ∈ N) (d : i ≠ j)
    (p : P (row best i)) (q : P (row best j)) : enough P :=
  one_lt_card.mpr ⟨_,mem_filter.mpr ⟨hi,p⟩,
    _,mem_filter.mpr ⟨hj,q⟩,d⟩

theorem enough_bits {n : ℕ} (h : many n) (hp : ∀ i, n.testBit i → i ∈ N ∧ P (row best i)) :
    enough P := by
  have ne : n ≠ 0 := by
    intro eq
    simp [many,eq] at h
  obtain ⟨i,hi⟩ : ∃ i, n.testBit i = true := by
    by_contra! no
    apply ne
    apply Nat.eq_of_testBit_eq
    intro j
    simpa using no j
  by_contra low
  have eq : n = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases d : i = j
    · subst j
      simp [hi]
    rw [decide_eq_false d]
    cases hj : n.testBit j with
    | false => rfl
    | true => exact (low (enough2 (hp i hi).1 (hp j hj).1 d (hp i hi).2 (hp j hj).2)).elim
  exact (bne_iff_ne.mp h) ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo ne).mpr ⟨i,eq⟩)

theorem hit (hx : x ∈ D) (hi : i ∈ N) : (col x).testBit i ↔ x ∈ row best i := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp transpose_ok x
    (List.mem_range.mpr (mem_range.mp hx))) i (List.mem_range.mpr (mem_range.mp hi))
  rw [row_best _ hi,mem_filter,and_iff_right hx,beq_iff_eq.mp e]

theorem active (h : (col x ^^^ col y).testBit i) : i ∈ N := by
  by_contra hi
  have g : ¬ i < 176 := mt mem_range.mpr hi
  simp only [col,Nat.testBit_xor,Nat.testBit_mod_two_pow,decide_eq_false g] at h
  simp at h

theorem diff (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ N) :
    (col x ^^^ col y).testBit i ↔ sep (row best i) x y := by
  rw [Nat.testBit_xor,sep,← hit hx hi,← hit hy hi]
  cases (col x).testBit i <;> cases (col y).testBit i <;> decide

theorem less (p q : ℕ) : (p ^^^ (p &&& q)).testBit i ↔ p.testBit i ∧ ¬ q.testBit i := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases q.testBit i <;> decide

theorem three_of_bits (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (ok : trio x y z) : Three x y z := by
  apply enough_bits ok
  intro i hi
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  have h := active hi.1
  exact ⟨h,(diff hx hy h).mp hi.1,(diff hx hz h).mp hi.2⟩

theorem four_of_bits (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ok : quad x y z w) : Four x y z w := by
  apply enough_bits ok
  intro i hi
  rw [less] at hi
  have h := active hi.1
  exact ⟨h,(diff hx hy h).mp hi.1,mt (diff hz hw h).mpr hi.2⟩

end

section

variable {i j k x y z w : ℕ}

theorem base (hx : x ∈ D) : ∃ i j k, OK x i j k :=
  ⟨_,_,_,List.all_eq_true.mp cover_ok x (List.mem_range.mpr (mem_range.mp hx))⟩

theorem crosses (hi : i ∈ N) (hj : j ∈ N) (hx : x ∈ D)
    (e : (code i &&& code j) = 2^x) :
    x ∈ row best i ∧ x ∈ row best j ∧
    ∀ y, y ≠ x → ¬ (y ∈ row best i ∧ y ∈ row best j) := by
  have h : (row best i ∩ row best j : Finset ℕ) = {x} := by
    ext z
    have g := congrArg (fun n : ℕ => n.testBit z) e
    change (code i &&& code j).testBit z = (2^x : ℕ).testBit z at g
    rw [Nat.testBit_and,Nat.testBit_two_pow,Bool.eq_iff_iff,Bool.and_eq_true,
      decide_eq_true_eq] at g
    rw [mem_inter,mem_singleton,row_best i hi,row_best j hj,
      mem_filter,mem_filter]
    grind
  have g : x ∈ row best i ∩ row best j := by rw [h]; simp
  exact ⟨(mem_inter.mp g).1,(mem_inter.mp g).2,fun y ne t =>
    ne (mem_singleton.mp (h ▸ (mem_inter.mpr t : y ∈ row best i ∩ row best j)))⟩

theorem on_list (hi : i ∈ N) (p : y ∈ row best i) (n : y ≠ x) : y ∈ petal x i := by
  rw [row_best i hi,mem_filter] at p
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp p.1), p.2⟩,
    bne_iff_ne.mpr n⟩

theorem pair_ok (hi : i ∈ N) (hj : j ∈ N) (h : twoOK x i j)
    (p : y ∈ row best i) (q : z ∈ row best j) (yn : y ≠ x) (zn : z ≠ x) : trio x y z :=
  List.all_eq_true.mp (List.all_eq_true.mp h _ (on_list hi p yn)) _ (on_list hj q zn)

theorem full_ok (hi : i ∈ N) (hj : j ∈ N) (hk : k ∈ N) (h : allOK x i j k)
    (p : y ∈ row best i) (q : z ∈ row best j) (r : w ∈ row best k)
    (yn : y ≠ x) (zn : z ≠ x) (wn : w ≠ x) :
    quad x y z w ∧ quad x z y w ∧ quad x w y z := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _
    (on_list hi p yn)) _ (on_list hj q zn)) _ (on_list hk r wn)
  simpa only [Bool.and_eq_true,and_assoc] using a

end

section

variable {x y z : ℕ}

theorem three_law (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (yn : y ≠ x) (zn : z ≠ x) : Three x y z := by
  by_contra low
  have fail : ¬ trio x y z := fun h => low (three_of_bits hx hy hz h)
  have alt {i j : ℕ} (hi : i ∈ N) (hj : j ∈ N) (ij : i ≠ j)
      (e : (code i &&& code j) = 2^x) (ck : twoOK x i j) :
      (y ∈ row best i ∨ z ∈ row best i) ↔ ¬ (y ∈ row best j ∨ z ∈ row best j) := by
    obtain ⟨xi,xj,apart⟩ := crosses hi hj hx e
    constructor
    · rintro (p|p) (q|q)
      · exact apart y yn ⟨p,q⟩
      · exact fail (pair_ok hi hj ck p q yn zn)
      · have h := pair_ok hi hj ck p q zn yn
        rw [trio,Nat.and_comm] at h
        exact fail h
      · exact apart z zn ⟨p,q⟩
    · intro q
      by_contra p
      apply low
      apply enough2 hi hj ij
      · exact ⟨iff_of_true xi (not_or.mp p).1,iff_of_true xi (not_or.mp p).2⟩
      · exact ⟨iff_of_true xj (not_or.mp q).1,iff_of_true xj (not_or.mp q).2⟩
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨hi,hj,hk,ij,ik,jk,a,b,c,u,v,w,_⟩ := of_decide_eq_true ok
  have p := alt (mem_range.mpr hi) (mem_range.mpr hj) ij a u
  have q := alt (mem_range.mpr hi) (mem_range.mpr hk) ik b v
  have r := alt (mem_range.mpr hj) (mem_range.mpr hk) jk c w
  grind only

end

section

def alone (x y z w : ℕ) :=
  ∃ i ∈ N, x ∈ row best i ∧ y ∉ row best i ∧ z ∉ row best i ∧ w ∉ row best i

variable {x y z w : ℕ}

theorem swap_last (h : quad x y w z) : quad x y z w := by
  rw [quad,Nat.xor_comm (col z) (col w)]
  exact h

theorem centered (hx : x ∈ D) (yn : y ≠ x) (zn : z ≠ x) (wn : w ≠ x)
    (no : ¬ alone x y z w) : quad x y z w := by
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨ii,jj,kk,_,_,_,a,b,c,_,_,_,ck⟩ := of_decide_eq_true ok
  have hi : i ∈ N := mem_range.mpr ii
  have hj : j ∈ N := mem_range.mpr jj
  have hk : k ∈ N := mem_range.mpr kk
  obtain ⟨xi,xj,ij⟩ := crosses hi hj hx a
  obtain ⟨_,xk,ik⟩ := crosses hi hk hx b
  have jk := (crosses hj hk hx c).2.2
  have places {r : ℕ} (hr : r ∈ N) (xr : x ∈ row best r) :
      y ∈ row best r ∨ z ∈ row best r ∨ w ∈ row best r := by
    by_contra! no'
    exact no ⟨r,hr,xr,no'⟩
  have all :
      (y ∈ row best i ∧ z ∈ row best j ∧ w ∈ row best k) ∨
      (y ∈ row best i ∧ w ∈ row best j ∧ z ∈ row best k) ∨
      (z ∈ row best i ∧ y ∈ row best j ∧ w ∈ row best k) ∨
      (z ∈ row best i ∧ w ∈ row best j ∧ y ∈ row best k) ∨
      (w ∈ row best i ∧ y ∈ row best j ∧ z ∈ row best k) ∨
      (w ∈ row best i ∧ z ∈ row best j ∧ y ∈ row best k) := by
    have pi := places hi xi
    have pj := places hj xj
    have pk := places hk xk
    have a1 := ij y yn
    have a2 := ij z zn
    have a3 := ij w wn
    have b1 := ik y yn
    have b2 := ik z zn
    have b3 := ik w wn
    have c1 := jk y yn
    have c2 := jk z zn
    have c3 := jk w wn
    grind (splits := 15) only
  rcases all with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact (full_ok hi hj hk ck p q r yn zn wn).1
  · exact swap_last (full_ok hi hj hk ck p q r yn wn zn).1
  · exact (full_ok hi hj hk ck p q r zn yn wn).2.1
  · exact (full_ok hi hj hk ck p q r zn wn yn).2.2
  · exact swap_last (full_ok hi hj hk ck p q r wn yn zn).2.1
  · exact swap_last (full_ok hi hj hk ck p q r wn zn yn).2.2

theorem four_law (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (wx : w ≠ x) (wy : w ≠ y) :
    Four x y z w := by
  by_cases p : alone x y z w
  · by_cases q : alone y x z w
    · obtain ⟨i,hi,xi,yi,zi,wi⟩ := p
      obtain ⟨j,hj,yj,xj,zj,wj⟩ := q
      have d : i ≠ j := fun e => xj (e ▸ xi)
      apply enough2 hi hj d
      · exact ⟨iff_of_true xi yi,fun s => zi (s.mpr wi)⟩
      · exact ⟨iff_of_false xj (not_not.mpr yj),fun s => zj (s.mpr wj)⟩
    · have h := centered hy xy yz.symm wy q
      rw [quad,Nat.xor_comm (col y) (col x)] at h
      exact four_of_bits hx hy hz hw h
  · exact four_of_bits hx hy hz hw (centered hx xy.symm xz.symm wx p)

end

end Petal
theorem best_pass : passes N (row best) := by
  intro x hx y hy z hz xy xz yz
  exact ⟨Petal.three_law hx hy hz xy.symm xz.symm,
    fun w hw wx wy _ => Petal.four_law hx hy hz hw xy xz yz wx wy⟩
end J
