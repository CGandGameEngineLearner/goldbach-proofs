import Conjectures.TriangleLogSaving.Ol02.Cases

/- The kernel now has dimension one. For a nonzero vector h in it,
   find all short words of the quotient, a graph of compatible pairs,
   and all triangles on at most five coordinates. The search with two
   short words and a third word of size three uses either a column of
   labels with its two halves interchanged, or a second table of pairs.
   The digit calculations in this part only use natural numbers. -/
namespace Trip.Tight
open Finset Slice OE Paired

def W := 1024
def H := 4*W
def unit := tile H 1 171
def glyph (x : ℕ) := ((x % 2^171) * tile 1 (H-1) 171) &&& unit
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

lemma sheet_lt (a t n : ℕ) : sheet a t n < (2^4)^n := by
  unfold sheet
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  exact Nat.mod_lt _ (by positivity)

lemma cell (a n t i : ℕ) (h : i < n) :
    atD 4 i (sheet a t n) = atD 4 (W*t+i) a := by
  rw [sheet,dLow h,show H*t = 4*(W*t) by rw [H,Nat.mul_assoc],dShift]
end Trip.Tight

namespace Trip
open Finset Slice OE Paired

abbrev Seed := ℕ × ℕ × List Group

def nodes (s : Seed) := s.2.2.flatMap (fun c => c.2.map (fun r => (c.1,r)))
def pieceAt (l : List Link) (i : ℕ) := l.getD i (0,0)
def slot2 (r : ℕ) := r >>> 4
def part2 (r : ℕ) := r % 16
def atPair (r : ℕ) := undo 0 (slot2 r)
def rhs (r : ℕ) := flatten 0 (slot2 r) ^^^ lab (part2 r)
def lowList (n x : ℕ) := (List.range n).map (fun i => (x >>> (16*i)) % 65536)
def roll (l : List Link) :=
  l.foldr (fun c v => Tight.glyph (rhs c.2) ||| (v <<< 4)) 0
def lineMask (l : List Link) (t : ℕ) :=
  l.foldr (fun c v => (if c.1 = t then 8 else 0) ||| (v <<< 4)) 0

def tile4 (m : ℕ) := tile 4 m m
def inflate (m x : ℕ) :=
  ((x * tile 4 (m-1) m) &&& (15*tile4 m)) * one m
def grid (l : List Link) (m t : ℕ) :=
  let c := Tight.sheet (roll l) t (m-1)
  inflate m c ^^^ (c * tile4 m)
def matchesAt (v : ℕ → ℕ) (n q : ℕ) :=
  (List.range 16).map (fun j => equal v n q (wgt j))
def oneLine (h m : ℕ) (l : List Link) (xs : List ℕ)
    (t0 t1 : List ℕ) (t : ℕ) :=
  inflate m (lineMask l t) &&& join (fun u =>
    if t < u then
      (lineMask l u * tile4 m) &&& t0.getD (t ^^^ u) 0 &&& t1.getD (t ^^^ u ^^^ h) 0
    else 0) xs

def table (s : Seed) :=
  let l := nodes s
  let m := l.length + 1
  let n := (m*m+1)/2
  let v := grid l m
  let xs := s.2.2.map Prod.fst
  let e := matchesAt v n 0
  let f := matchesAt v n s.2.1
  join (oneLine s.1 m l xs e f) xs

def twoGrid (t : ℕ) := sheet (board false 0) t 2665
def zone2 := (8*one 2665) ^^^ join (fun j => beacon (startAt 0 j)) (List.range' 1 42)
def provided (l : List ℕ) (a : ℕ) :=
  join (fun r => if part2 r = a then beacon (slot2 r) else 0) l
def verifiedSeed (d : Panel) (s : Seed) :=
  s.2.2.all fun c =>
    (List.range 16).all fun a =>
      let h := readP d a c.1 &&& readP d (a ^^^ s.2.1) (c.1 ^^^ s.1) &&& zone2
      (h &&& provided c.2 a) == h
def verifiedBatch (l : List Seed) := l.all (verifiedSeed (panel twoGrid 1333))

end Trip

namespace Trip
open Finset Slice OE Paired

def arrange (f : Link → ℕ) (l : List Link) :=
  l.foldr (fun c v => f c ||| (v <<< 4)) 0

variable {f : Link → ℕ} {l : List Link} {x y i j t m : ℕ}
lemma arrange_cons (c : Link) (h : f c < 2^4) :
    arrange f (c::l) = f c + (2^4)^1 * arrange f l := by
  change f c ||| (arrange f l <<< 4) = _
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt h,Nat.shiftLeft_eq,pow_one,Nat.mul_comm,Nat.add_comm]

lemma arrange_lt (h : ∀ c, f c < 2^4) (l : List Link) :
    arrange f l < (2^4)^l.length := by
  induction l with
  | nil => simp [arrange]
  | cons c l ih =>
    rw [arrange_cons c (h c),List.length_cons,pow_one,pow_succ (2^4) l.length]
    have := h c
    omega

lemma arrange_get (h : ∀ c, f c < 2^4) (hi : i < l.length) :
    atD 4 i (arrange f l) = f (pieceAt l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons c l ih =>
    rw [arrange_cons c (h c)]
    have b : f c < (2^4)^1 := by simpa using h c
    cases i with
    | zero =>
      rw [dBase (by decide : 0 < 1) b]
      change atD 4 0 (f c) = f c
      rw [atD,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (h c)]
    | succ i =>
      rw [show i+1 = 1+i by omega,dNext b,Nat.add_comm 1 i]
      exact ih (by simpa using hi)

def valAt (t : ℕ) (c : Link) := atD 1 t (rhs c.2)
lemma valAt_lt (t : ℕ) (c : Link) : valAt t c < 2^4 :=
  lt_of_le_of_lt (bitval _ _) (by decide)

end Trip

namespace Trip
open Finset Slice OE Paired

variable {l : List Link} {t : ℕ}
lemma append_emit {w x t y : ℕ} {g : ℕ → Link → ℕ} (hk : ∀ j c, g j c < 2^4)
    (hn : l.length < w)
    (hu : ∀ j ≤ t, atD (4*w) j x = arrange (g j) l) :
    atD (4*w) t (y ||| (x <<< 4)) = atD (4*w) t y ||| (arrange (g t) l <<< 4) := by
  have e (j) (hj : j ≤ t) : atD (4*w) j x * 2^4 < 2^(4*w) := by
    rw [hu _ hj,pow_mul]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (arrange_lt (hk j) l)
      (by decide : 0 < 2^4)) (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hn)
  rw [dOr,Nat.shiftLeft_eq,Nat.shiftLeft_eq,dMul e,hu t le_rfl]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {i j k m n x : ℕ}

lemma unit_cap {w a : ℕ} (ha : a < 2^w) (n : ℕ) :
    a * tile w 1 n < (2^w)^n := by
  by_cases zero : w = 0
  · subst w
    have : a = 0 := by rw [pow_zero] at ha;omega
    simp [this]
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile_step (by omega) (by decide),pow_one,pow_succ']
    have h := Nat.mul_le_mul_left (2^w) ih
    rw [Nat.mul_succ] at h
    omega

def spread (m x : ℕ) := (x * tile 4 (m-1) m) &&& (15*tile4 m)
lemma spread_at (hi : i < m-1) (hx : x < (2^4)^(m-1)) :
    atD (4*m) i (spread m x) = atD 4 i x := by
  have hm : 0 < m-1 := by omega
  have hmul : m*i < (m-1)*m := by
    rw [mul_comm m]
    exact Nat.mul_lt_mul_of_pos_right hi (by omega)
  have hse : i < m := by omega
  have q : tile4 m = tile (4*m) 1 m := by simp only [tile4,tile,Nat.mul_one]
  have c : 15 < 2^(4*m) := lt_of_lt_of_le (by decide : 15 < 2^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have a : m*i % (m-1) = i := by
    rw [show m*i = i + (m-1)*i by rw [Nat.add_comm i,← Nat.succ_mul, show (m-1).succ=m by omega],
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  rw [spread,dAnd,q,dFill (by omega) c hse,show 15 = 2^4-1 by decide,digit,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show 4 ≤ 4*m by omega)),
    Nat.mul_assoc,← digit,dTile (by decide) hm hx hmul,a]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {i j m x : ℕ}
lemma subdigit (hi : i < m) (x w t : ℕ) :
    atD w i (atD (w*m) t x) = atD w (m*t+i) x := by
  rw [digit x (w*m),Nat.mul_assoc,← one_mul (2^(w*m)),← Nat.shiftLeft_eq,dLow hi,dShift]

lemma inflate_at (hi : i < m-1) (hj : j < m) (hx : x < (2^4)^(m-1)) :
    atD 4 (m*i+j) (inflate m x) = atD 4 i x := by
  have cap (j) : atD 4 j x < 2^4 := Nat.mod_lt _ (by decide)
  have hp (k) (hk : k ≤ i) : atD (4*m) k (spread m x) * one m < 2^(4*m) := by
    rw [spread_at (hk.trans_lt hi) hx,pow_mul]
    exact unit_cap (cap k) m
  change atD 4 (m*i+j) (spread m x * one m) = _
  rw [← subdigit hj,dMul hp,spread_at hi hx,one,dFill (by decide) (cap i) hj]

lemma cloned (hi : i < m) (hj : j < m) (hx : x < (2^4)^(m-1)) :
    atD 4 (m*i+j) (x * tile4 m) = atD 4 j x := by
  have r : m*i+j < m*m := by
    have p := Nat.mul_le_mul_left m hi
    rw [Nat.mul_succ] at p
    omega
  have lt := hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1))
  rw [tile4,dTile (by decide) (by omega) lt r, Nat.add_comm (m*i),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {i t : ℕ} {l : List Link}

lemma pack_bounded {w : ℕ} (g : ℕ → Link → ℕ) (a : Link → ℕ)
    (h1 : ∀ j c, g j c < 2^4)
    (h2 : ∀ j < 171, ∀ c, atD (4*w) j (a c) = g j c)
    (ht : t < 171) (hl : l.length ≤ w) :
    atD (4*w) t (arrange a l) = arrange (g t) l := by
  induction l generalizing t with
  | nil => exact dZero _ _
  | cons c l ih =>
    have r (j) (hj : j ≤ t) := ih (hj.trans_lt ht) (Nat.le_of_succ_le hl)
    have h := append_emit (y:=a c) (x:=arrange a l) h1 (w:=w) hl r
    rw [h2 _ ht] at h
    exact h

lemma roll_pack (ht : t < 171) (hl : l.length ≤ Tight.W) :
    atD Tight.H t (roll l) = arrange (valAt t) l :=
  pack_bounded (w:=Tight.W) valAt (fun c => Tight.glyph (rhs c.2)) valAt_lt
    (fun _ hj _ => Tight.glyph_get hj _) ht hl

lemma roll_read (hi : i < l.length) (hl : l.length ≤ Tight.W) (ht : t < 171) :
    atD 4 i (Tight.sheet (roll l) t l.length) = atD 1 t (rhs (pieceAt l i).2) := by
  rw [Tight.cell _ _ _ _ hi,← subdigit (hi.trans_le hl),show 4*Tight.W = Tight.H from rfl,
    roll_pack ht hl,arrange_get (valAt_lt t) hi]
  rfl

end Trip

namespace Trip
open Finset Slice OE Paired

variable {l : List Link} {i j k m t q n u : ℕ} {v : ℕ → ℕ}
lemma square (hi : i < m) (hj : j < m) : m*i+j < m*m := by
  have h := Nat.mul_le_mul_left m hi
  rw [Nat.mul_succ] at h;omega

lemma grid_ok (hl : l.length ≤ Tight.W) (hi : i < l.length) (hj : j < l.length) :
    Holds (grid l (l.length+1)) ((l.length+1)*i+j)
      (rhs (pieceAt l i).2 ^^^ rhs (pieceAt l j).2) := by
  intro t ht
  have hm := Nat.lt_succ_of_lt hi
  have hn := Nat.lt_succ_of_lt hj
  have he : i < l.length+1-1 := by omega
  unfold grid
  dsimp only
  rw [dXor,inflate_at he hn (Tight.sheet_lt ..),cloned hm hn (Tight.sheet_lt ..),
    Nat.add_sub_cancel,roll_read hi hl ht,roll_read hj hl ht,dXor]

def flag (t : ℕ) (c : Link) := if c.1 = t then 8 else 0
lemma flag_lt (t : ℕ) (c : Link) : flag t c < 2^4 := by unfold flag;split <;> decide
lemma flag_get (hi : i < l.length) : atD 4 i (lineMask l (pieceAt l i).1) = 8 := by
  exact (arrange_get (flag_lt _) hi).trans (ite_eq_left rfl)

lemma line_at (hi : i < l.length) (hj : j < l.length) :
    seen (inflate (l.length+1) (lineMask l (pieceAt l i).1)) ((l.length+1)*i+j) ∧
    seen (lineMask l (pieceAt l j).1 * tile4 (l.length+1)) ((l.length+1)*i+j) := by
  have h (t) : lineMask l t < (2^4)^(l.length+1-1) := by
    rw [Nat.add_sub_cancel]
    exact arrange_lt (flag_lt t) _
  exact ⟨mark_bit ((inflate_at (m:=l.length+1) (i:=i) (by omega) (Nat.lt_succ_of_lt hj)
    (h _)).trans (flag_get hi)),mark_bit ((cloned (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
      (h _)).trans (flag_get hj))⟩

lemma at_match (hk : k < 16) :
    (matchesAt v n q).getD k 0 = equal v n q (wgt k) := by
  simp only [matchesAt,List.getD,List.getElem?_map,List.getElem?_eq_getElem
    (show k < (List.range 16).length by simpa using hk),
    Option.map_some,Option.getD_some,List.getElem_range]

lemma at_weight {U : ℕ → ℕ} {x : ℕ} (h : Profile U) (hi : u < 2*n)
    (hv : Holds v u x) (hf : Track U x t q) : seen ((matchesAt v n q).getD t 0) u := by
  rw [at_match hf.1,← uwt h hf.1,hf.2.2]
  exact equal_seen hi hv hf.2.1

end Trip

namespace Trip
open Finset Slice OE Paired

variable {s : Seed} {U : ℕ → ℕ} {i j : ℕ}

lemma headed (hi : i < (nodes s).length) :
    (pieceAt (nodes s) i).1 ∈ s.2.2.map Prod.fst := by
  have g : pieceAt (nodes s) i ∈ nodes s := by
    rw [pieceAt,List.getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨c,hc,e⟩ := List.mem_flatMap.mp g
  obtain ⟨r,_,he⟩ := List.mem_map.mp e
  exact List.mem_map.mpr ⟨c,hc,congrArg Prod.fst he⟩

def Host (U : ℕ → ℕ) (s : Seed) (i : ℕ) :=
  i < (nodes s).length ∧
  Follows U ((pieceAt (nodes s) i).1,rhs (pieceAt (nodes s) i).2)

lemma arc (h : Profile U) (ha : Label U s.1 s.2.1) (hl : (nodes s).length ≤ Tight.W)
    (hi : Host U s i) (hj : Host U s j)
    (ht : (pieceAt (nodes s) i).1 < (pieceAt (nodes s) j).1) :
    seen (table s) (((nodes s).length+1)*i+j) := by
  let l := nodes s
  let m := l.length+1
  let x := pieceAt l i
  let y := pieceAt l j
  have hx : x.1 < 16 ∧ U x.1 = rhs x.2 := hi.2
  have hy : y.1 < 16 ∧ U y.1 = rhs y.2 := hj.2
  have f : Track U (rhs x.2 ^^^ rhs y.2) (x.1 ^^^ y.1) 0 := by
    refine ⟨Nat.xor_lt_two_pow (n:=4) hx.1 hy.1,by decide,?_⟩
    rw [h.xor _ hx.1 _ hy.1,hx.2,hy.2,show lab 0 = 0 by decide +kernel,Nat.xor_zero]
  have h' := track_more h f ha
  rw [Nat.zero_xor] at h'
  have lim : m*i+j < 2*((m*m+1)/2) := by
    have g : m*i+j < m*m := square (Nat.lt_succ_of_lt hi.1) (Nat.lt_succ_of_lt hj.1)
    omega
  have hv := grid_ok hl hi.1 hj.1
  have e := line_at hi.1 hj.1
  refine seen_join.mpr ⟨_,headed hi.1,seen_and.mpr ⟨e.1,?_⟩⟩
  refine seen_join.mpr ⟨_,headed hj.1,?_⟩
  rw [ite_eq_left ht]
  exact seen_and.mpr ⟨seen_and.mpr ⟨e.2,at_weight h lim hv f⟩,at_weight h lim hv h'⟩

end Trip

namespace Trip
open Finset Slice OE Paired

def row (g m i : ℕ) := (g >>> (4*(m*i))) % (1 <<< (4*m))
def word (l : List Link) (i : ℕ) :=
  let c := pieceAt l i
  (c.1,rhs c.2)

def permit (s : Seed) (a b c : Link) :=
  let t := a.1 ^^^ b.1 ^^^ c.1
  let x := a.2 ^^^ b.2 ^^^ c.2
  t == 0 || t == s.1 || pop x != wgt t || pop (x ^^^ lab s.2.1) != wgt (t ^^^ s.1) ||
    confirmQ (extend (extend (extend (extend [(0,0)] (s.1,lab s.2.1)) a) b) c)

def positions (r : ℕ) :=
  let x := atPair r
  ((1 <<< x.1) ||| (1 <<< x.2)) &&& ((1 <<< 171)-4)
def full (l : List Link) (i j k : ℕ) :=
  pop (positions (pieceAt l i).2 ||| positions (pieceAt l j).2 |||
    positions (pieceAt l k).2)
def tri (s : Seed) (g m p : ℕ) :=
  let i := p / m
  let j := p % m
  let r := row g m i &&& row g m j
  r == 0 || walk (fun k => permit s (word (nodes s) i) (word (nodes s) j)
    (word (nodes s) k) || decide (5 < full (nodes s) i j k)) 10 0 r
def triangles (s : Seed) :=
  let m := (nodes s).length+1
  let g := table s
  decide (m ≤ 1024) && walk (tri s g m) 20 0 g

end Trip

namespace Trip
open Finset Slice OE Paired

def Lost (r : ℕ) := shown (0,(atPair r).1,(atPair r).2)
def Exact (U : ℕ → ℕ) (s : Seed) (i : ℕ) :=
  Host U s i ∧ yt U (pieceAt (nodes s) i).1 = Lost (pieceAt (nodes s) i).2
variable {s : Seed} {U : ℕ → ℕ} {i j k u m g : ℕ}

lemma mem_lost {r x : ℕ} (h : (positions r).testBit x = true) :
    x ∈ Lost r := by
  simp only [positions,Nat.testBit_and,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hh : 2 ≤ x := by
    by_contra! e
    have a := h.2
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> revert a <;> decide +kernel
  simp only [Lost,shown,mem_filter,mem_insert,mem_singleton]
  rcases h.1 with h'|h'
  · exact ⟨Or.inr (Or.inl (by first | exact h' | exact h'.symm)),hh⟩
  exact ⟨Or.inr (Or.inr (by first | exact h' | exact h'.symm)),hh⟩

lemma cap_three (hlim : (trail U).card ≤ 5)
    (hi : Exact U s i) (hj : Exact U s j) (hk : Exact U s k) :
    full (nodes s) i j k ≤ 5 := by
  have hit {a x} (h : Exact U s a) (e : (positions (pieceAt (nodes s) a).2).testBit x = true) :
      x ∈ trail U := by
    have r := mem_lost e
    rw [← h.2] at r
    exact subset_trail h.1.2.1 r
  rw [full,pop_eq,wt]
  apply le_trans _ hlim
  apply card_le_card
  intro x hx
  have he := (mem_filter.mp hx).2
  simp only [Nat.testBit_or,Bool.or_eq_true] at he
  exact he.elim (fun e => e.elim (hit hi) (hit hj)) (hit hk)

lemma row_seen (hj : j < m) (he : seen g (m*i+j)) : seen (row g m i) j := by
  rw [row,seen,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    show 4*(m*i)+dot j=dot (m*i+j) by unfold dot; omega,Bool.and_eq_true]
  exact ⟨decide_eq_true (by unfold dot;omega),he⟩

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {s : Seed} {i j k : ℕ} {a b c : Link}

lemma sum_ok (h : Profile U) (ha : Follows U a) (hb : Follows U b) :
    Follows U (plus a b) := by
  exact ⟨Nat.xor_lt_two_pow (n:=4) ha.1 hb.1,
    (h.xor _ ha.1 _ hb.1).trans (congrArg₂ (· ^^^ ·) ha.2 hb.2)⟩

lemma count_at (h : Profile U) (ha : Follows U a) : pop a.2 = wgt a.1 := by
  rw [pop_eq,← ha.2,uwt h ha.1]

lemma permitted (h : Profile U) (hh : Label U s.1 s.2.1)
    (ha : Follows U a) (hb : Follows U b) (hc : Follows U c)
    (hne : a.1 ^^^ b.1 ^^^ c.1 ≠ 0) (hn : a.1 ^^^ b.1 ^^^ c.1 ≠ s.1)
    (e : permit s a b c = true) : named U := by
  have h0 : ∀ u ∈ [(0,0)], Follows U u := by
    intro u hu;rw [List.mem_singleton.mp hu];exact ⟨by decide,h.zero⟩
  have hf : Follows U (s.1,lab s.2.1) := ⟨hh.1,hh.2.2⟩
  have f := sum_ok h (sum_ok h ha hb) hc
  have r := count_at h f
  have t := count_at h (sum_ok h f hf)
  simp only [plus] at r t
  simp only [permit,r,t,bne_self_eq_false,Bool.or_false,Bool.or_eq_true,beq_iff_eq,hne,hn,
    false_or] at e
  exact confirm_good (extend_good h (extend_good h (extend_good h (extend_good h h0 hf) ha) hb) hc) e

lemma tri_good (ha : triangles s = true)
    (hi : i < (nodes s).length) (hj : j < (nodes s).length) (hk : k < (nodes s).length)
    (e : seen (table s) (((nodes s).length+1)*i+j))
    (f : seen (table s) (((nodes s).length+1)*i+k))
    (g : seen (table s) (((nodes s).length+1)*j+k))
    (hlim : full (nodes s) i j k ≤ 5) :
    permit s (word (nodes s) i) (word (nodes s) j) (word (nodes s) k) = true := by
  let m := (nodes s).length+1
  obtain ⟨hn,hp⟩ := Bool.and_eq_true_iff.mp ha
  have ht : m ≤ 1024 := of_decide_eq_true hn
  have hm : m*i+j < 2^20 :=
    lt_of_lt_of_le (square (by unfold m;omega) (by unfold m;omega))
      ((Nat.mul_le_mul ht ht).trans (by decide))
  have b := walk_good hp hm e
  rw [zero_add,tri] at b
  have hx : (m*i+j)/m = i := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by unfold m; omega),
      Nat.div_eq_of_lt (by unfold m; omega),zero_add]
  have hy : (m*i+j) % m = j := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold m;omega)]
  rw [hx,hy] at b
  have h := seen_and.mpr ⟨row_seen (Nat.lt_succ_of_lt hk) f,row_seen (Nat.lt_succ_of_lt hk) g⟩
  have ht' := walk_good ((Bool.or_eq_true_iff.mp b).resolve_left (nonzero_seen h))
    (show k < 2^10 by unfold m at ht;omega) h
  rw [zero_add] at ht'
  exact (Bool.or_eq_true_iff.mp ht').resolve_right (by rw [decide_eq_true_eq];omega)

end Trip

namespace Trip
open Finset Slice OE Paired

variable {i j k r a t u : ℕ}
set_option maxRecDepth 12000 in
lemma positions2 : lead false 0 171 = 2665 ∧
    ∀ i ∈ range 43, tag i = 0 ∧ slot false 0 i = startAt 0 i := by decide +kernel

lemma marked_slot (hi : 1 ≤ i) (hj : i < j) (hk : j < 171) (hz : 0 = tag i ^^^ tag j) :
    seen zone2 (slot false i j) ∧ Holds twoGrid (slot false i j) (liftX i ^^^ liftX j) ∧
      slot false i j < 2665 := by
  have hb : slot false i j < 2665 := by
    rw [← positions2.1,hz]
    exact (pair_cell false hj hk le_rfl (by decide : 0 < 171)).1
  have e : ¬seen (join (fun j => beacon (startAt 0 j)) (List.range' 1 42)) (slot false i j) := by
    intro h
    obtain ⟨x,hx,eq⟩ := seen_join.mp h
    rw [List.mem_range'_1] at hx
    obtain ⟨z1,z2⟩ := positions2.2 x (mem_range.mpr (by omega))
    have hs : slot false 0 x = slot false i j := z2.trans (seen_beacon.mp eq)
    have h0 := undo_pair (i:=0) (j:=x) (z:=0) hx.1 (by omega) (by rw [z1];decide +kernel)
    rw [hs,undo_pair hj hk hz] at h0
    have g := (Prod.mk.inj h0).1
    omega
  have d := mark_bit (dFill (by decide : 0 < 4) (by decide : 8 < 2^4) hb)
  refine ⟨?_,?_,hb⟩
  · unfold seen at d e
    rw [zone2,seen,Nat.testBit_xor,one,d,Bool.eq_false_iff.mpr e]
    rfl
  intro x hx
  rw [twoGrid,cell _ _ _ _ hb,hz]
  exact (pair_cell false hj hk le_rfl hx).2

lemma unmask {l : List ℕ} (h : seen (provided l a) u) :
    ∃ r ∈ l, part2 r = a ∧ slot2 r = u := by
  obtain ⟨r,hr,e⟩ := seen_join.mp h
  split at e
  next eq => exact ⟨r,hr,eq,seen_beacon.mp e⟩
  simp [seen] at e

variable {U : ℕ → ℕ} {s : Seed}
lemma projected2 {l : List ℕ} {x : ℕ}
    (h : Profile U) (hs : verifiedSeed (panel twoGrid 1333) s = true)
    (hq : Label U s.1 s.2.1) (ht : (t,l) ∈ s.2.2)
    (hu : u < 2665) (he : seen zone2 u) (hv : Holds twoGrid u x)
    (hf : Track U x t a) :
    ∃ r ∈ l, part2 r = a ∧ slot2 r = u := by
  have e := eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hs _ ht) a
    (List.mem_range.mpr hf.2.1))
  have lim : u < 2*1333 := by omega
  have g := seen_and.mpr ⟨seen_and.mpr ⟨seen_at h lim hv hf,
    seen_at h lim hv (track_more h hf hq)⟩,he⟩
  rw [← e] at g
  exact unmask (seen_and.mp g).2

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {s : Seed} {t i j : ℕ}
lemma pack2 (h : Profile U) (ht : t < 16) (hn : 1 ≤ (yt U t).card)
    (hc : (yt U t).card ≤ 2) :
    ∃ i j a, 1 ≤ i ∧ i < j ∧ j < 171 ∧ 0 = tag i ^^^ tag j ∧
      Track U (liftX i ^^^ liftX j) t a ∧ yt U t = shown (0,i,j) := by
  let l := (yt U t).sort (· ≤ ·)
  have hl : l.length = (yt U t).card := length_sort _
  have he : l.toFinset = yt U t := sort_toFinset _ _
  have ho : l.SortedLT := sortedLT_sort _
  have hm : ∀ i ∈ l, 2 ≤ i ∧ i < 171 := fun i hi =>
    mem_Ico.mp (mem_filter.mp (show i ∈ edges (U t) from (mem_sort _).mp hi)).1
  obtain ⟨ha,a,hb,hc'⟩ := decode h ht (sort_nodup ..) he
  have hh : ∃ d : List ℕ, d.length+l.length = 2 ∧ d.SortedLT ∧
      (∀ x ∈ d, x = 1) ∧ OE.fold tag d = 0 ∧ OE.fold liftX d = 0 := by
    by_cases e : l.length = 1
    · exact ⟨[1],by simp [e],by decide,by decide,by decide +kernel,by decide +kernel⟩
    exact ⟨[],by simp only [List.length_nil];omega,by decide,by decide,rfl,rfl⟩
  obtain ⟨d,hd,hs,hy,hz,hx⟩ := hh
  have hp : (d++l).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_append]
    exact ⟨hs.pairwise,ho.pairwise,fun i hi j hj => by rw [hy i hi];exact (hm j hj).1⟩
  have hlen : (d++l).length = 2 := by rwa [List.length_append]
  obtain ⟨i,j,eq⟩ := List.length_eq_two.mp hlen
  rw [eq] at hp
  have heq (x) (v : x ∈ [i,j]) : 1 ≤ x ∧ x < 171 := by
    rw [← eq] at v
    rcases List.mem_append.mp v with z|z
    · rw [hy _ z];decide
    have := hm _ z;omega
  refine ⟨i,j,a,(heq i (by simp)).1,by simp at hp;exact hp.1,(heq j (by simp)).2,?_,?_,?_⟩
  · have e : OE.fold tag [i,j] = 0 := by rw [← eq,join_words,hz,ha,Nat.zero_xor]
    simpa only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] using e.symm
  · have e : OE.fold liftX [i,j] = OE.fold liftX l := by rw [← eq,join_words,hx,Nat.zero_xor]
    simp only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] at e
    exact ⟨ht,hb,by rw [e];exact hc'⟩
  have e : shown (0,i,j) = (d++l).toFinset.filter (fun x => 2 ≤ x) := by
    rw [eq];ext x
    simp only [shown,List.mem_toFinset,mem_filter,mem_insert,mem_singleton,List.mem_cons,
      List.not_mem_nil,or_false]
    omega
  rw [e,← he];ext x
  simp only [mem_filter,List.mem_toFinset,List.mem_append]
  exact ⟨fun b => ⟨Or.inr b,(hm _ b).1⟩,fun b => b.1.resolve_left fun z => by
    have := hy _ z;omega⟩

lemma nodeAt {l : List ℕ} (h : Profile U) (hs : verifiedSeed (panel twoGrid 1333) s = true)
    (hq : Label U s.1 s.2.1) (hg : (t,l) ∈ s.2.2)
    (ht : t < 16) (hn : 1 ≤ (yt U t).card) (hc : (yt U t).card ≤ 2) :
    ∃ i, Exact U s i ∧ (pieceAt (nodes s) i).1 = t := by
  obtain ⟨a,b,f,h1,h2,h3,hz,hf,he⟩ := pack2 h ht hn hc
  obtain ⟨hh,hv,hp⟩ := marked_slot h1 h2 h3 hz
  obtain ⟨r,hr,hl,hu⟩ := projected2 h hs hq hg hp hh hv hf
  have hm : (t,r) ∈ nodes s :=
    List.mem_flatMap.mpr ⟨_,hg,List.mem_map.mpr ⟨_,hr,rfl⟩⟩
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hm
  have e' : pieceAt (nodes s) i = (t,r) := by
    rw [pieceAt,List.getD,List.getElem?_eq_getElem hi]; exact e
  refine ⟨i,⟨⟨hi,?_⟩,?_⟩,congrArg Prod.fst e'⟩
  · simp only [e',rhs,flatten,hu,hl,undo_pair h2 h3 hz]
    exact ⟨ht,hf.2.2⟩
  simp only [e',Lost,atPair,hu,undo_pair h2 h3 hz,he]

end Trip

namespace Trip
open Finset Slice OE Paired

def storeN (w : ℕ) (l : List ℕ) := l.foldr (fun x v => x ||| (v <<< w)) 0
def body (s : Seed) := storeN 20 ((nodes s).map fun c => c.1 + 16*c.2)
def tok (b i : ℕ) := (b >>> (20*i)) % 1048576
def left (p : ℕ) := p % 16
def right (p : ℕ) := p / 16
def start (p : ℕ) := (atPair (right p)).1
def endAt (p : ℕ) := (atPair (right p)).2
def values : ℕ := 0x1f05495081a31ba4ba40ea5a85138d021051fdb6780960b10e99b85944837a1e89548c9fae4c930f02e90777f5542af884eeff82b73af6366d920bcf1c5f8787b0666426d1b1fd0c1cb275309a3ece40d43ebf1ac15d6050873efa2038c1ad1dc721100e5f10dc5edd489e803eca66849c640d483ae6cca46623e0be7051ccad4a73fa174b59bc8f0f7913d2ec9f7840b23753a8801cf83d6bef66365d74be86aafdbb37fb8d6060dc1c53f40dcd4ca000bb8eb144c21525539601f09512939323fcbb09a7f45b77af7c09df37bbbf18390effe4d90ad84a8038b25a06201e2c95448d01c0430e942c2d6a1005543aa01b50000aab0ca1192049b1be20d56d69322f23d0ab1a5401bde29a9851a8e9600b347c6d3889b854ea60e288e317d8286734176e36c0087cc381d272c4880cfb29c00a01a66f52a48011dcd3d16275b6294e465261001da1c18b21324d02cc925d01207d3852341fb50eac66a38ec50dcd5523e26411f3ccae23b18d3d0ba213ec0e067f1591d5d117fdf00e0f4cd0df2b27ff61dff493c8f5e7f77e2ae37794cbbd59844a4761104b9a7ec0e205e7c85a4314633bb43a03b092803d62278d09ee551c176c08fb20bf5f797306b223069d964aba90a582244fe480e55b5167358548740aadb2cd02301b38888e6208552e9c495443b839190f3d82011183a95e8d0a801f70ccd428d4b8701c7a1b02be16dd2aad4dbf64e9ab9dd4adbdbf66ecc0c8ded10261729def8d1f88af73ee9e9af2a1d7bdce5891f68a3822d1fef55cc912be3f55b506d8ff8a6f48eefadd88279163c436e0d3e50a0db87ca09a260210de706cb999b890d058920626a4e8004484d9426004688ec188393b05cee0297b0aa43adb418f0415bade82e06dca6306f0ad561287c856855eb25ba843277e24a0fcb52884fcb23d6b2685a4dc34bb97dca13a1cb10aa719b655097478d85fa052b989716fa2533df18d409b1cba5a33cfecaaa717de2375fc5659d7f1b66eb4341bc675f009d98261704b4606054d8802cca7826e0e802888ae0135c176bea74b68195be90bb7d92ff1f0664886de38a9fa055191e8059b3e28006bf9d9f71c3882336654b7ac6f605ddb1b871a9f33aa22d788ece1af6982890b2af826930ffae30e56f80b3a7b3a3e326017dfe14f024fe84295805311e8836e06564064fa9b1d34593b36f6f09d2ffccbc19bd3b9b4d579eefc31df2facd20ff407f6a4fba5d440f9b3bfb88f584ecc67ea49589af974e8d4ad7131a68f127456777e99c1873eaec999374b4b901df0eea1ce070de889a99607985fc6f14f5f5a98dc87ded58fa3c39d6d60bf47ded23cc8d57aaee3fe844a331bb883451d450a3fa64ccea37133c898cab75b4750449ec8e9f4199a3f3668a0b4d63ac3b2bb1a5bb1801ceef2110a755e2e46d523f0195d5e605122f69548590fd813943aca66335139f990aa29454bbe0fa9a0a375c30d75d014f887faa0cfba17249217f0f7599ce1817f5d2e157bc9d7c03e93c3c9d0ade4b7a9512116b0a7ea04014f790a920b11705016442b77dc42bb7387b719c4a3d5e5b518bde8c8923df87f0bd35d3ecffab97d9f375fefc18fffdfe7ff81611f76e2d8c2ec2617a7b2e00c54f2613afa3a3de0b8e68364c9ba04d1051710eb42c020fd8902306065a83de49cfe33eba500001fba42350a826ce8c82c7a9300f3c85b9575741a008e5773072c60475d1d9b6310409af3b774c5594a951c0f7226083dac04d1dd8842096e635f73761a29501f370e44c502dd9a99b3a034d9439a997722636777a7bddff5f857efbffd35bb5f53b8fdbdf89c6f7ea56a0c477993559e564279cf8c2502a6c8ae3dbb7fe143d640ae11eca4909a0ff443a4e2ea3049cfc5beecd5383519e72dd4687d49e71a5074ca9b2a324226e9bd401b3f7a7a3d288e4eebdc3d7bc0cb7fdba984d7ab18a0f46735355525f5079eaa41d02d2cbe152fdcfdcae19cfb7e26a55fec97ebff83ca88ec78ef26b2a6cc2281579c3c5d5447d716628fb76911a33bf7cafcb771842119e42255a6b61c8c8848c031382ee9daddfe819abbdf31b35577c16c7feaafcb05384ae7131c2e5ebc07ac8fee4a594beabefbb4436068d1eeff93380491431271c00080a6d8e902104795083a81266bbd084d400001787a0428266a0844350a4300c8933ea47d2ffee0e60ff7c5fca5eb799fde620b676dc79715dd51f4606e4d6dae15603f83cd76925e02ee6bffa213da16ac2cde9dbdc63c636769aecaf6885c63ee871e9eb82887c4edd803013d2152b6068e3e2f428826a166972ec0351f3894685d1fca578c38ff87c660ec97bdfad1614960b66a89a0ccb80b3d1885380a2e2dd2b710b3ee88bc8ec5dc2f597f1493ef987881d95281ea7e0b8fe135c1bfba34af16fb4af65b0f207c405ec8942a942b0a03cb0332ae1844d649b73d7a261752792690819340b1f4676825a6c9da05b35589c21219d720db6a384ebbec9ce0c1ecfdcc4b3ce36e9817e97135bbe966ab0143edda18947a625b26be079c100be244aed2c4f56a1d7f39c0179f5f4b4ad58cfd83462e885bcb32e76355c33eaa8da4f3db13bd1abac012de26c7c32bb346a879ffc5cc5f5d3975abef9b940ece778c71251f4a287042b729a01676197a870083f334e0b8bb414fac0aa227a60b357d1445d3d3b2ec626318fa41a34f251fa114b47b48b0f7891d23c957804c22d33d61316fbfbeb1696e99d3fb3ff9de65d9cb51abc510f716f2b5ae8462cdfb82837ef2748e671ea0203ad397e94a44d13a996377d017b6cd518ad98d088321aef552ecefeaac050427686c51c18066baf200548c00a017b34b5b6eea65f6c7d17f9f37356f67bf748401710d64b1e095458a007b5256a00b6a45403f0807b3398a9ffc792e17aefbef19047bbf7395dfdcd5b42fe96e4b7896761d21400d7c4ed0e1098deb04e667408425212016a13fbab9fe4e1907f37febc30d49b791a78392ddb6f69858d54ae5b8a3e91c2c46ee46aedd3701c105a8f2c08090a15c34201061c54cc48023fa02a12b5d93dadf58ac05641730685148a86ebef903504a06806f21d55d68a982e6c9d1be14b3b476655b491a2159b715ea627f700b91dc3a056e2fc3815eb01e008b9b5439a7e3b6a319726b207eab097c173b37139a9f676cadf7e5a6e0542e746180cf023e12376239f94aaec90062d7c04bf6b5f70f4d0f5a6debb2bb0dfb51d7d05e8e5f67d47a52c607ecbae8532595de7660227e4dcb9bb77956b08e155fb4e955555f4cdb806efdb3477a9f32cdf525ca14e35fd0e50732fb5494c93fd0cad2533be924b2d328707cfb8c157d783baa1abb144e9c025bdeffd475503351195385683b7292591519331f02e79d6592d7a309667b0573ab41ec162bb511187f67fa0534f42742a11e702620c057a61223d923d9486c0c53c73b1a1aea81810549c3f004b13a3cc98c683d8044ab17f20e559604d0a1a15f8f076404c9bf82014a07d431e6961f5acbbd1b544d2fa9eb59ec85dd4079276aca0e1c00a80f7b83a24201642d5cdd901d6863252f708983fcff01f61d77dda178efdbdf3ae83d05bb8be50ce58000803dc44a88000110944374602d71cc091993c70c1677aecc2ab803fbab6220c55dd12e0ee5b8ff7322aea161c7c3c9c0e5c95a6b2a62f63dcd71bab8ededc04a847976b8012e0c6dee0100147e9ab3fe700f39209b7f515b036d23fe50acbcebadf1d514a470fea1b32d71b0ac25b57322e69e05e4dbf3270206757fb47902a6000af8fc4a060287ee0a450a05a827f75ccaaca8b43b6b8e7fa0dcb5f697f9b0b9df2f11e347a8f75a421f2d5b2ce4220e96cd4d071222f341cb6d2687a8801eff8ffe48fa43eeaf3a7ce75fb0fe3df1c54cda5a2749846eb01140e292a69c2e487df40f2ed09adc27ca1bfa830e1349c3f2c4b7ea15e9bc0121b1d438bc649f5dd463e63923ff1e94eeca8fbf2d163de0e6191e85b7ca3c1b8bf02d5f5a4e0e4cfec6218751a523a6f80cae11ce81f202557248780fb136b4cecde7bd94a40682291b5b0a80d545c9d12081fa17007a6e2b824cf407a03cc525c3840d10fd1323442f71b4406264f37fa4b2079f605875a9321a1f75388afe5496fdac0823f4140060b4850eb02201306e04118d464197975da9fe8ae00f0180e9d21484b11dd0aa89c94980635a905bd359004b1638bad4908c8d8ade01612624efae4920c06efa847c08241fe9928f481527f504070e086e61da7ded4fdc81e28ff14e547befb28268b7e1cf5d8ce8ee2e01ea0b069da14983d0dd8be89995e2c607bcd8b62d9845b1d3e38d5b46c0d039e49412588fee0e611c59a80710342f4285469d406083a3e43f0c1e0e0c4ba38be110c89e6065d581afa0bb666a0443da7280a8959aac3d69c18812bd2cf975c448c6f963d9f60a9127df09d473f6381bbd9e92cfcb9eaea807bff4ef4b0fec3fd08c034bd7087e9ad2204ea910a0c7c2ec254ded3957704718d4f5fc381bb5466ffe819e168ba00e25107b29060521103530a7c82010902b8926842e8cc000c0801c8c21c81001a0ac43244c7513d0e03252235692110cfc081033022b3612062d10c40fe5b01cb9702cf556e97a89e99f8a77fbbe325d879b9d0ce11444de83b01cf7b289d616487f9dc898b7d8de6eb3ba5883f3dd20793a2f7a56b0de8f8b9d50e894bd36ea2c0dd3ae70b406888468f8d2c25705593303c631cae717ea7cab51cc51b00ee71a48732e9ba210c2e7bbf508e7e00401e671060c400c84e1d90a23ed9c260030991a80259a65d123c6455950f8c038c494793c73ea1153513a19a8f5a01b07573d34c1968bfdc203e2bafc9553ff2894e33e11e6ca3ad25cbe1c3ddf82d0c3524ac4ffe7f69ee142dd5b5b9a799fdbadc6d96618dbc24d3560d8d4482b0a3969346e834214286d16050268f50293eee0053e4e346a59539fd11d32dd8227e7f9a9c5ce70aa114381624c0578014e2f923ab4122844d15212177dc7ee9d3512aa7ba7cf19d6442db7e2974ea30742ed1878dda37a155af4fecb0c8de561f4d27ae7183c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
lemma values_check : values = storeN 171 ((List.range 171).map liftX) := by decide +kernel
def lifted (i : ℕ) := (values >>> (171*i)) % 2^171
def value (p : ℕ) := lifted (start p) ^^^ lifted (endAt p) ^^^ lab (part2 (right p))
def width0 (z : ℕ) := low (z+1) - low z
def alph (q : ℕ) :=
  let x := (List.range 16).filter (fun i => decide (i < i ^^^ q))
  x ++ x.map (fun i => i ^^^ q)
def stripes (n : ℕ) := tile 184 1 n
def paint (w q : ℕ) :=
  let l := (alph q).map lab
  storeN (184*w) (l.map (fun i => i * stripes w))
def columns (l : List ℕ) (q : ℕ) :=
  storeN 184 l * tile 184 l.length 16 ^^^ paint l.length q
def palette (q z : ℕ) := columns ((List.range' (low z) (width0 z)).map lifted) q

def countBytes (n x : ℕ) :=
  let f := fill (n*23)
  let a := 85*f
  let b := 51*f
  let c := 15*f
  let u := (x &&& a) + ((x >>> 1) &&& a)
  let v := (u &&& b) + ((u >>> 2) &&& b)
  (v &&& c) + ((v >>> 4) &&& c)
def shrink (n x : ℕ) :=
  let r := countBytes n x * stripe
  let y := (r >>> 168) &&& (255*stripes n)
  y % ((1 <<< (8*n))-1)
def sw (n v x : ℕ) := shrink n (v ^^^ x * stripes n)

end Trip

namespace Four
open Finset Slice OE Paired Trip

def mergeUnit (d x : ℕ) :=
  (x &&& ((1 <<< d)-1)) + (x >>> d)
def fold23 (n x : ℕ) :=
  let a := mergeUnit (8*n*12) x
  let b := mergeUnit (8*n*6) a
  let c := mergeUnit (8*n*3) b
  let d := mergeUnit (8*n*2) c
  let f := mergeUnit (8*n) d
  f % ((1 <<< (8*n))-1)

lemma merge_mod (n k x : ℕ) :
    mergeUnit (8*n*k) x ≡ x [MOD (1 <<< (8*n))-1] := by
  rw [mergeUnit,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have e : 2^(8*n) ≡ 1 [MOD 2^(8*n)-1] :=
    ((Nat.modEq_iff_dvd' (show 0 < (2:ℕ)^(8*n) by positivity)).mpr (dvd_refl _)).symm
  have h := ((e.pow k).symm.mul_right (x / 2^(8*n*k))).add_left (x % 2^(8*n*k))
  rw [one_pow,one_mul,← pow_mul,Nat.mod_add_div] at h
  exact h

lemma fold23_eq (n x : ℕ) : fold23 n x = x % ((1 <<< (8*n))-1) := by
  have a := merge_mod n 12 x
  have b := (merge_mod n 6 _).trans a
  have c := (merge_mod n 3 _).trans b
  have d := (merge_mod n 2 _).trans c
  have e := (merge_mod n 1 _).trans d
  rw [Nat.mul_one] at e
  exact e

def compressF (n v x : ℕ) :=
  let r := countBytes n (v ^^^ x * stripes n) * stripe
  let y := (r >>> 168) &&& (255*stripes n)
  fold23 n y

lemma compress_eq (n v x : ℕ) : compressF n v x = sw n v x := fold23_eq _ _

end Four

namespace Trip
open Finset Slice OE Paired

def swapHalves (m x : ℕ) := (x >>> (8*m)) ||| ((x % (1 <<< (8*m))) <<< (8*m))
def probes (h t u : ℕ) := (List.range 16).filter (fun g =>
  decide (g < g ^^^ h) && g != 0 && g != t && g != u &&
    g != t ^^^ u && g != t ^^^ u ^^^ h)
def duet (n v t a b g : ℕ) :=
  same8 n ((a ^^^ (wgt g*v)) ||| (b ^^^ (wgt (g ^^^ t)*v)))

def bars (n h t a b g : ℕ) :=
  let f := duet n (fill n) t a b
  f g &&& swapHalves (n/2) (f (g ^^^ h))

def testDuo (n h t u v z x y : ℕ) :=
  let a := Four.compressF n v z
  let b := Four.compressF n v (z ^^^ x)
  let c := Four.compressF n v (z ^^^ y)
  let d := Four.compressF n v (z ^^^ x ^^^ y)
  (probes h t u).all fun g =>
    let q := bars n h t a b g
    q == 0 || (q &&& bars n h t c d (g ^^^ u)) == 0

def separate (r s : ℕ) :=
  (2 ≤ start r) && (2 ≤ start s) && (start r != start s) && (start r != endAt s) &&
  (endAt r != start s) && (endAt r != endAt s)
def checkWide (h q b m p : ℕ) :=
  let r := tok b (p/m)
  let s := tok b (p % m)
  !(separate r s) ||
    let z := tag (start r) ^^^ tag (start s)
    let v := ((List.range 8).map (palette q)).getD z 0
    let a := lifted (start r) ^^^ lifted (start s)
    testDuo (16*width0 z) h (left r) (left s) v a (value r) (value s)

end Trip

namespace Trip
open Finset Slice OE Paired

def stage (x mask d : ℕ) := (x &&& mask) + ((x >>> d) &&& mask)
def sum8 (x : ℕ) := stage (stage (stage x 85 1) 51 2) 15 4

variable {i j x n d a : ℕ}

lemma valid_byte : ∀ x ∈ range 256, sum8 x ≤ 8 ∧ sum8 x = ∑ j ∈ range 8, atD 1 j x :=
  by decide +kernel

lemma mask_right (h : a < 2^(8-d)) (hd : d ≤ 8) :
    atD 8 i (x >>> d) &&& a = ((atD 8 i x >>> d) &&& a) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hp : k < 8-d
  · simp only [Nat.testBit_and,bit,Nat.testBit_shiftRight,decide_eq_true (show k < 8 by omega),
      decide_eq_true (show d+k < 8 by omega),Bool.true_and,show d+(8*i+k)=8*i+(d+k) by omega]
  have hg := Nat.testBit_lt_two_pow (i:=k)
    (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [Nat.testBit_and,hg,Bool.and_false]

lemma step8 (hi : i < n) (h : a < 2^(8-d)) (hd : d ≤ 8) (ha : a < 128) :
    atD 8 i (stage x (a*fill n) d) = stage (atD 8 i x) a d := by
  have small : a < 2^8 := by omega
  have k (j) (hj : j ≤ i) :
      atD 8 j (x &&& a*fill n) + atD 8 j ((x >>> d) &&& a*fill n) < 2^8 := by
    rw [dAnd,dAnd,fill,dFill (by decide) small (hj.trans_lt hi)]
    exact lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right)
      (show a+a < 2^8 by omega)
  rw [stage,dAdd k,dAnd,dAnd,fill,dFill (by decide) small hi,mask_right h hd,stage]

lemma byte_get (hi : i < n*23) :
    atD 8 i (countBytes n x) = sum8 (atD 8 i x) := by
  change atD 8 i (stage (stage (stage x (85*fill (n*23)) 1)
    (51*fill (n*23)) 2) (15*fill (n*23)) 4) = _
  rw [step8 hi (by decide) (by decide) (by decide),step8 hi (by decide) (by decide) (by decide),
    step8 hi (by decide) (by decide) (by decide)]
  rfl

lemma byte_cap (hi : i < n*23) : atD 8 i (countBytes n x) ≤ 8 := by
  rw [byte_get hi]
  exact (valid_byte _ (mem_range.mpr (Nat.mod_lt _ (by decide)))).1

end Trip

namespace Trip
open Finset Slice OE Paired

variable {p i n x j w : ℕ}

lemma digit_mul (w i x j : ℕ) :
    atD w i (x*(2^w)^j) = if j ≤ i then atD w (i-j) x else 0 := by
  rw [atD]
  have h : 0 < (2^w)^j := by positivity
  split
  next h' =>
    conv => lhs;arg 1;arg 2;rw [← Nat.sub_add_cancel h',pow_add]
    rw [Nat.mul_div_mul_right _ _ h,atD]
  next h' =>
    have e : j = (i+1)+(j-(i+1)) := by omega
    rw [e,pow_add,pow_succ,show x*((2^w)^i*2^w*(2^w)^(j-(i+1))) =
        (x*(2^w)^(j-(i+1))*2^w)*(2^w)^i by ac_rfl,Nat.mul_div_cancel _ (by positivity),
      Nat.mul_mod_left]

def addBytes (x : ℕ) (j : ℕ) := x * (2^8)^(21-j)
def mass (n x : ℕ) := countBytes n x * stripe
def totalBits (x : ℕ) := ∑ j ∈ range 176, atD 1 j x

lemma mass_eq (n x : ℕ) :
    mass n x = pile (addBytes (countBytes n x)) (List.range 22) := by
  have g : stripe = ∑ j ∈ range 22, (2^8:ℕ)^(21-j) := by decide +kernel
  rw [total List.nodup_range,List.toFinset_range,mass,g,mul_sum]
  rfl

lemma mass_term (hp : p < n) (hj : j ∈ range 22) (x : ℕ) :
    atD 8 (23*p+21) (addBytes (countBytes n x) j) =
      ∑ k ∈ range 8, atD 1 (8*j+k) (atD 184 p x) := by
  have hj' := mem_range.mp hj
  rw [addBytes,digit_mul,ite_eq_left (by omega : 21-j ≤ 23*p+21),
    show 23*p+21-(21-j)=23*p+j by omega,byte_get (by omega)]
  have hx : atD 8 (23*p+j) x ∈ range 256 := mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [(valid_byte _ hx).2]
  apply sum_congr rfl
  intro k hk
  have hkj : 8*j+k < 184 := by have := mem_range.mp hk;omega
  rw [show (8:ℕ) = 1*8 by decide] at *
  rw [subdigit (mem_range.mp hk),show 184 = 1*184 by decide,subdigit hkj]
  congr 1
  omega

lemma blocks_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (8*n), f i = ∑ j ∈ range n, ∑ k ∈ range 8, f (8*j+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ _ n,ih]

lemma mass_get (hp : p < n) (x : ℕ) :
    atD 8 (23*p+21) (mass n x) = totalBits (atD 184 p x) := by
  have h1 (j) (_ : j ∈ List.range 22) (i) (hi : i < n*23) :
      atD 8 i (addBytes (countBytes n x) j) ≤ 8 := by
    rw [addBytes,digit_mul]
    split
    · exact byte_cap (by omega)
    decide
  have h := aggregate (f:=addBytes (countBytes n x)) (b:=fun _ => 8)
    (s:=List.range 22) h1 (by decide +kernel) (show 23*p+21 < n*23 by omega)
  rw [mass_eq,h.2,total List.nodup_range,List.toFinset_range,totalBits]
  rw [show 176=8*22 by decide,blocks_sum]
  exact sum_congr rfl (fun j hj => mass_term hp hj _)

lemma total_lt (x : ℕ) : totalBits x ≤ 176 := by
  unfold totalBits
  simpa using (sum_le_sum (s:=range 176) (fun i _ => bitval x i))

lemma total_wt (hx : x < 2^171) : totalBits x = wt x := by
  rw [totalBits,wt,D,card_filter]
  refine Eq.trans (sum_subset (s₁:=range 171) (s₂:=range 176) (f:=fun j => atD 1 j x)
    (range_mono (by decide)) ?_).symm ?_
  · intro j _ hj
    exact dTail (by simpa using hx : x < (2^1)^171) (by simpa using hj)
  apply sum_congr rfl;intro i _;rw [bitD]

end Trip

namespace Trip
open Finset Slice OE Paired

def series (w n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * (2^w)^i
variable {n w i x : ℕ} {f : ℕ → ℕ}

lemma series_zero (w : ℕ) (f : ℕ → ℕ) : series w 0 f = 0 := by simp [series]
lemma series_step (w n : ℕ) (f : ℕ → ℕ) :
    series w (n+1) f = f 0 + (2^w)^1 * series w n (fun i => f (i+1)) := by
  rw [series,sum_range_succ',pow_zero,mul_one,add_comm,pow_one,series,mul_sum]
  refine congrArg (f 0 + ·) (sum_congr rfl (fun i hi => ?_))
  rw [pow_succ'];ac_rfl

lemma series_cap (h : ∀ i < n, f i < 2^w) : series w n f < (2^w)^n := by
  induction n generalizing f with
  | zero => simp [series_zero]
  | succ n ih =>
    rw [series_step,pow_one,pow_succ' (2^w) n]
    have hm := ih (f:=fun j => f (j+1)) (fun i hi => h _ (by omega))
    have a := Nat.mul_le_mul_left (2^w) hm
    rw [Nat.mul_succ] at a
    have := h 0 (by omega)
    omega

lemma series_small (hn : 0 < n) (h : ∀ i < n, f i ≤ 176) : series 8 n f < (2^8)^n-1 := by
  cases n with
  | zero => omega
  | succ n =>
    have ht := series_cap (w:=8) (n:=n) (f:=fun j => f (j+1)) (fun i hi =>
      lt_of_le_of_lt (h _ (by omega)) (by decide))
    rw [series_step,pow_one,pow_succ' (2^8) n]
    have := h 0 hn
    omega

lemma series_get (h : ∀ i < n, f i < 2^w) (hi : i < n) : atD w i (series w n f) = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [series_step]
    have hb : f 0 < (2^w)^1 := by rw [pow_one];exact h _ (by omega)
    cases i with
    | zero =>
      rw [dBase (by decide : 0 < 1) hb]
      rw [atD,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ i =>
      rw [show i+1=1+i by omega,dNext hb,Nat.add_comm 1 i]
      exact ih (fun _ hj => h _ (Nat.succ_lt_succ hj)) (by omega)

lemma unpacked (hw : 0 < w) (h : x < (2^w)^n) : series w n (fun j => atD w j x) = x := by
  have h' : ∀ i < n, atD w i x < 2^w := fun i _ => Nat.mod_lt _ (by positivity)
  apply Slice.ext hw;intro i
  rcases lt_or_ge i n with e|e
  · exact series_get h' e
  rw [dTail (series_cap h') e,dTail h e]

end Trip

namespace Trip
open Finset Slice OE Paired

def spin (n i : ℕ) := 23*i % n
def modulus (n : ℕ) := (2^8)^n-1
variable {n k i j : ℕ}

lemma spin_lt (hn : 0 < n) (i : ℕ) : spin n i < n := Nat.mod_lt _ hn

lemma spin_inj (hc : n.Coprime 23) (hi : i < n) (hj : j < n)
    (e : spin n i = spin n j) : i = j :=
  (Nat.ModEq.cancel_left_of_coprime hc (show 23*i ≡ 23*j [MOD n] from e)).eq_of_lt_of_lt hi hj

lemma spin_inv (hn : 0 < n) (hc : n.Coprime 23) :
    ∃ p : ℕ → ℕ, (∀ i < n, p (spin n i) = i) ∧ ∀ i < n, p i < n ∧ spin n (p i) = i := by
  have inj : Set.InjOn (spin n) (↑(range n) : Set ℕ) :=
    fun _ hi _ hj h => spin_inj hc (mem_range.mp hi) (mem_range.mp hj) h
  have e : (range n).image (spin n) = range n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => mem_range.mpr (spin_lt hn i)
    rw [card_image_iff.mpr inj]
  have r : ∀ j, ∃ i, j < n → i < n ∧ spin n i = j := by
    intro j
    by_cases hj : j < n
    · have h := mem_range.mpr hj
      rw [← e] at h
      obtain ⟨i,hi,hij⟩ := mem_image.mp h
      exact ⟨i,fun _ => ⟨mem_range.mp hi,hij⟩⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose p hp using r
  exact ⟨p,fun i hi => spin_inj hc (hp _ (spin_lt hn i)).1 hi (hp _ (spin_lt hn i)).2,hp⟩

lemma modpow (n j : ℕ) :
    (2^8)^j ≡ (2^8)^(j % n) [MOD modulus n] := by
  have e : (2^8)^n ≡ 1 [MOD modulus n] :=
    ((Nat.modEq_iff_dvd' (show 0 < (2^8:ℕ)^n by positivity)).mpr (dvd_refl _)).symm
  have t := (e.pow (j/n)).mul_left ((2^8)^(j % n))
  rwa [one_pow,mul_one,← pow_mul (2^8) n,← pow_add,Nat.mod_add_div] at t

lemma swallow {f : ℕ → ℕ} (hc : n.Coprime 23) (hi : i < n)
    (h : ∀ k < n, f k ≤ 176) :
    atD 8 (spin n i) (series 184 n f % modulus n) = f i := by
  have hn := Nat.zero_lt_of_lt hi
  obtain ⟨p,inv,iso⟩ := spin_inv hn hc
  have h1 : ∀ k < n, f (p k) ≤ 176 := fun k hk => h _ (iso _ hk).1
  have h2 : series 184 n f ≡ series 8 n (fun j => f (p j)) [MOD modulus n] := by
    have e : series 8 n (fun j => f (p j)) =
        ∑ j ∈ range n, f j * (2^8)^(spin n j) := by
      symm;unfold series
      refine sum_bij (fun i _ => spin n i) (fun i _ => mem_range.mpr (spin_lt hn i))
        (fun i hi j hj h => spin_inj hc (mem_range.mp hi) (mem_range.mp hj) h) ?_ ?_
      · exact fun j hj => ⟨p j,mem_range.mpr (iso _ (mem_range.mp hj)).1,(iso _ (mem_range.mp hj)).2⟩
      intro j hj;simp only [inv _ (mem_range.mp hj)]
    rw [e,series]
    apply Nat.ModEq.sum
    intro j _
    rw [show 184=8*23 by decide,pow_mul,← pow_mul (2^8)]
    exact (modpow n (23*j)).mul_left _
  have hx := Eq.trans (show _ = _ from h2) (Nat.mod_eq_of_lt (series_small hn h1))
  rw [hx,series_get (fun j hj => lt_of_le_of_lt (h1 _ hj) (by decide)) (spin_lt hn i),inv i hi]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {n i x y v z : ℕ}

def keepBytes (n x : ℕ) := (mass n x >>> 168) &&& (255*stripes n)

lemma column_get (hi : i < n) (x : ℕ) :
    atD 184 i (keepBytes n x) = totalBits (atD 184 i x) := by
  rw [keepBytes,dAnd,stripes,dFill (by decide) (by decide) hi,digit,show 255 = 2^8-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by decide : 8 ≤ 184)),
    ← Nat.shiftRight_add,show 168+184*i=8*(23*i+21) by omega,← digit,mass_get hi]

lemma compression (hc : n.Coprime 23) (hi : i < n) (x : ℕ) :
    atD 8 (spin n i) (shrink n x) = totalBits (atD 184 i x) := by
  have h : keepBytes n x < (2^184)^n :=
    lt_of_le_of_lt Nat.and_le_right (unit_cap (by decide : 255 < 2^184) n)
  have hb : ∀ j < n, atD 184 j (keepBytes n x) ≤ 176 := by
    intro j hj;rw [column_get hj];exact total_lt _
  have f := swallow hc hi hb
  rw [unpacked (by decide) h,column_get hi] at f
  change atD 8 _ (keepBytes n x % ((1 <<< (8*n))-1)) = _
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  exact f

lemma sw_get (hc : n.Coprime 23) (hi : i < n) (hx : x < 2^184)
    (hv : atD 184 i v = y) (he : y ^^^ x = z) (hz : z < 2^171) :
    atD 8 (spin n i) (sw n v x) = wt z := by
  rw [sw,compression hc hi,dXor,stripes,dFill (by decide) hx hi,hv,he,total_wt hz]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {l : List ℕ} {i w : ℕ}

lemma put_eq (w x : ℕ) (l : List ℕ) (h : x < 2^w) :
    storeN w (x::l) = x + (2^w)^1 * storeN w l := by
  change x ||| (storeN w l <<< w) = _
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt h,Nat.shiftLeft_eq,pow_one,Nat.mul_comm,Nat.add_comm]

lemma store_lt (h : ∀ x ∈ l, x < 2^w) :
    storeN w l < (2^w)^l.length := by
  induction l with
  | nil => simp [storeN]
  | cons a l ih =>
    have b := h a List.mem_cons_self
    rw [put_eq _ _ _ b,List.length_cons,pow_one,pow_succ' (2^w) l.length]
    have u := Nat.mul_le_mul_left (2^w) (ih fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    rw [Nat.mul_succ] at u
    omega

lemma store_get (h : ∀ x ∈ l, x < 2^w) (hi : i < l.length) :
    atD w i (storeN w l) = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have b := h a List.mem_cons_self
    rw [put_eq _ _ _ b]
    have ha : a < (2^w)^1 := by rwa [pow_one]
    cases i with
    | zero =>
      rw [dBase (by decide : 0 < 1) ha,atD,pow_zero,Nat.div_one,Nat.mod_eq_of_lt b]
      rfl
    | succ i =>
      rw [show i+1=1+i by omega,dNext ha,Nat.add_comm 1 i]
      exact ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)) (by simpa using hi)

lemma store_map {α : Type} {s : List α} {f : α → ℕ} (h : ∀ x ∈ s, f x < 2^w)
    (hi : i < s.length) : atD w i (storeN w (s.map f)) = f s[i] := by
  have e : ∀ x ∈ s.map f, x < 2^w := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h _ ha
  rw [store_get e (by simpa),List.getD,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

lemma lift_bound171 {i : ℕ} (hi : i < 171) : liftX i < 2^171 :=
  keys_ok.2.2.2.2.2.2.2.1 i (mem_range.mpr hi)
lemma lift_val (hi : i < 171) : lifted i = liftX i := by
  have e : i < (List.range 171).length := by simpa using hi
  rw [lifted,← digit,values_check,store_map (fun j h => lift_bound171 (List.mem_range.mp h)) e,
    List.getElem_range]

lemma lab_cap {i : ℕ} (hi : i < 16) : lab i < 2^171 :=
  (metrics.1 i (mem_range.mpr hi)).2.2
lemma upsize {x : ℕ} (h : x < 2^171) : x < 2^184 :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (by decide))

end Trip

namespace Trip
open Finset Slice OE Paired

variable {q c w i j p a : ℕ}

lemma sizes : ∀ c ∈ range 8, low c + width0 c ≤ 171 ∧
    (16*width0 c).Coprime 23 := by decide +kernel

lemma arrangement : ∀ q ∈ Ico 1 16, (alph q).length = 16 ∧
    ∀ a ∈ range 16, ∃ i ∈ range 16, (alph q).getD i 0 = a ∧
      (alph q).getD ((i+8) % 16) 0 = a ^^^ q := by decide +kernel

lemma alph_lt (hq : q < 16) (ha : a ∈ alph q) : a < 16 := by
  rcases List.mem_append.mp ha with b | b
  · exact List.mem_range.mp (List.mem_filter.mp b).1
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp b
  exact Nat.xor_lt_two_pow (n:=4) (List.mem_range.mp (List.mem_filter.mp hx).1) hq

lemma paint_get (hq : q ∈ Ico 1 16) (hi : i < 16) (hj : j < w)
    (he : (alph q).getD i 0 = a) :
    atD 184 (w*i+j) (paint w q) = lab a := by
  have f : i < (alph q).length := (arrangement _ hq).1.symm ▸ hi
  have g : ∀ x ∈ alph q, lab x * stripes w < 2^(184*w) := by
    intro x hx
    rw [pow_mul]
    exact unit_cap (upsize (lab_cap (alph_lt (mem_Ico.mp hq).2 hx))) _
  rw [List.getD,List.getElem?_eq_getElem f,Option.getD_some] at he
  rw [← subdigit hj,paint,List.map_map,Function.comp_def,store_map (f:=fun x => lab x * stripes w) g f,
    stripes,dFill (by decide) (upsize (lab_cap (alph_lt (mem_Ico.mp hq).2
      (List.getElem_mem f)))) hj,he]

lemma palette_get (hq : q ∈ Ico 1 16) (hi : i < 16) (hc : c < 8)
    (hj : j < width0 c) (he : (alph q).getD i 0 = a) :
    atD 184 (width0 c*i+j) (palette q c) = liftX (low c+j) ^^^ lab a := by
  let l := List.range' (low c) (width0 c)
  have hl : l.length = width0 c := List.length_range'
  have hh : (l.map lifted).length = width0 c := by rw [List.length_map,hl]
  have hcap := (sizes _ (mem_range.mpr hc)).1
  have b : ∀ x ∈ l, lifted x < 2^184 := by
    intro x hx
    have hm := List.mem_range'.mp hx
    rw [lift_val (by omega)]
    exact upsize (lift_bound171 (by omega))
  have g : storeN 184 (l.map lifted) < (2^184)^(width0 c) := by
    rw [← hh]
    apply store_lt
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact b a ha
  have hu : width0 c*i+j < width0 c*16 := by
    have v := Nat.mul_le_mul_left (width0 c) hi
    rw [Nat.mul_succ] at v
    omega
  have hj' : j < l.length := by omega
  change atD 184 _ (columns (l.map lifted) q) = _
  rw [columns,hh,dXor,paint_get hq hi hj he,dTile (by decide) (by omega) g hu,
    Nat.add_comm (width0 c*i),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,store_map b hj']
  unfold l
  rw [List.getElem_range',Nat.one_mul,lift_val (by omega)]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {i j m n w r x : ℕ}

def Opposite (m i j : ℕ) := i+m = j ∨ j+m = i

lemma opp_comm (h : Opposite m i j) : Opposite m j i := Or.symm h

lemma spin_aux (hn : n = 2*m) (hi : i < n) :
    Opposite m (spin n i) (spin n (i+m)) := by
  have t : spin n (i+m) = (spin n i+m) % n := by
    rw [spin,spin,show 23 * (i+m) = 23*i+m+11*n by omega,
      Nat.add_mul_mod_self_right,Nat.mod_add_mod]
  have e := spin_lt (show 0 < n by omega) i
  rw [t]
  by_cases b : spin n i+m < n
  · exact Or.inl (Nat.mod_eq_of_lt b).symm
  right
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : spin n i + m - n < n)]
  omega

lemma spin_opp (hn : n = 2*m) (hi : i < n) (hj : j < n) (h : Opposite m i j) :
    Opposite m (spin n i) (spin n j) := by
  rcases h with e|e
  · rw [← e]; exact spin_aux hn hi
  rw [← e]; exact opp_comm (spin_aux hn hj)

lemma opp_slot (hi : i < 16) (hr : r < w) :
    w*i+r < 16*w ∧ w*((i+8) % 16)+r < 16*w ∧
    Opposite (8*w) (w*i+r) (w*((i+8) % 16)+r) := by
  have g (t : ℕ) (ht : t < 16) : w*t+r < 16*w := by
    have u := Nat.mul_le_mul_left w ht
    rw [Nat.mul_succ,Nat.mul_comm w 16] at u
    omega
  refine ⟨g _ hi,g _ (Nat.mod_lt _ (by decide)),?_⟩
  by_cases h : i < 8
  · left
    rw [Nat.mod_eq_of_lt (show i+8 < 16 by omega),Nat.mul_add,Nat.mul_comm w 8]
    omega
  right
  have p : i = (i+8) % 16 + 8 := by omega
  have m := congrArg (w*·) p
  rw [Nat.mul_add,Nat.mul_comm w 8] at m
  omega

lemma swap_seen (hi : i < 2*m) (_hj : j < 2*m) (h : Opposite m i j)
    (hx : x.testBit (8*j+7) = true) :
    (swapHalves m x).testBit (8*i+7) = true := by
  rw [swapHalves,Nat.testBit_or,Bool.or_eq_true]
  rcases h with e|e
  · left
    rw [Nat.testBit_shiftRight,show 8*m+(8*i+7)=8*j+7 by omega,hx]
  right
  rw [Nat.testBit_shiftLeft,decide_eq_true (show 8*m ≤ 8*i+7 by omega),
    show 8*i+7 - 8*m = 8*j+7 by omega,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,
    decide_eq_true (show 8*j+7 < 8*m by omega),hx]
  rfl

end Trip

namespace Trip
open Finset Slice OE Paired

variable {n v i h g t u x y z a b c d : ℕ} {U : ℕ → ℕ}

lemma match_byte (hi : i < n) (he : atD 8 i a = wgt g) :
    atD 8 i (a ^^^ (wgt g * fill n)) = 0 := by
  have e : wgt g < 2^8 := Nat.mod_lt _ (by decide)
  rw [dXor,he,fill,dFill (by decide) e hi,Nat.xor_self]

lemma sw_weight (p : Profile U) (hc : n.Coprime 23) (hi : i < n) (hz : z < 2^184)
    (hg : g < 16) (he : atD 184 i v ^^^ z = U g) :
    atD 8 (spin n i) (sw n v z) = wgt g :=
  (sw_get hc hi hz rfl he (p.bound _ hg)).trans (uwt p hg)

end Trip

namespace Trip
open Finset Slice OE Paired

variable {n v i j h g t u z c a q k : ℕ} {U : ℕ → ℕ}

lemma duet_bit (p : Profile U) (hc : n.Coprime 23) (hi : i < n) (hz : z < 2^184)
    (hg : g < 16) (he : atD 184 i v ^^^ z = U g) (ht : t < 16) :
    (duet n (fill n) t (Four.compressF n v z)
      (Four.compressF n v (z ^^^ U t)) g).testBit (8*spin n i+7) = true := by
  have a := sw_weight p hc hi hz hg he
  have b := sw_weight p hc hi (Nat.xor_lt_two_pow hz (upsize (p.bound t ht)))
    (Nat.xor_lt_two_pow (n:=4) hg ht)
    (by rw [← Nat.xor_assoc,he,p.xor _ hg _ ht] : atD 184 i v ^^^ (z ^^^ U t) = _)
  rw [Four.compress_eq,Four.compress_eq]
  have h := spin_lt (show 0 < n by omega) i
  have f : atD 8 (spin n i) (duet n (fill n) t (sw n v z)
      (sw n v (z ^^^ U t)) g) = 128 := by
    apply good8 h
    rw [dOr,match_byte h a,match_byte h b];rfl
  simpa only [bit,show decide (7 < 8) = true from rfl,Bool.true_and,
    show (128 : ℕ).testBit 7 = true from rfl] using congrArg (fun x : ℕ => x.testBit 7) f

lemma bars_bit (p : Profile U) (hn : n = 2*(n/2)) (hc : n.Coprime 23)
    (hi : i < n) (hj : j < n) (ho : Opposite (n/2) i j)
    (hz : z < 2^184) (hh : h < 16) (ht : t < 16) (hg : g < 16)
    (he : atD 184 i v ^^^ z = U g) (he' : atD 184 j v ^^^ z = U (g ^^^ h)) :
    (bars n h t (Four.compressF n v z) (Four.compressF n v (z ^^^ U t)) g).testBit
      (8*spin n i+7) = true := by
  have a := duet_bit p hc hi hz hg he ht
  have b := duet_bit p hc hj hz (Nat.xor_lt_two_pow (n:=4) hg hh) he' ht
  have b' := swap_seen ((spin_lt (by omega : 0 < n) i).trans_eq hn)
    ((spin_lt (by omega : 0 < n) j).trans_eq hn) (spin_opp hn hi hj ho) b
  rw [bars,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨a,b'⟩

lemma burst_out (p : Profile U) (hn : n = 2*(n/2)) (hc : n.Coprime 23)
    (hi : i < n) (hj : j < n) (ho : Opposite (n/2) i j)
    (hz : z < 2^184) (hh : h < 16) (ht : t < 16) (hu : u < 16)
    (hg : g ∈ probes h t u)
    (he : atD 184 i v ^^^ z = U g) (he' : atD 184 j v ^^^ z = U (g ^^^ h))
    (check : testDuo n h t u v z (U t) (U u) = true) : False := by
  have hg' := List.mem_range.mp (List.mem_filter.mp hg).1
  have a := bars_bit p hn hc hi hj ho hz hh ht hg' he he'
  have f : atD 184 i v ^^^ (z ^^^ U u) = U (g ^^^ u) := by
    rw [← Nat.xor_assoc,he,p.xor _ hg' _ hu]
  have f' : atD 184 j v ^^^ (z ^^^ U u) = U (g ^^^ u ^^^ h) := by
    rw [← Nat.xor_assoc,he',← p.xor _ (Nat.xor_lt_two_pow (n:=4) hg' hh) _ hu,
      Nat.xor_assoc,Nat.xor_comm h,Nat.xor_assoc]
  have b := bars_bit p hn hc hi hj ho (Nat.xor_lt_two_pow hz (upsize (p.bound _ hu)))
    hh ht (Nat.xor_lt_two_pow (n:=4) hg' hu) f f'
  rw [show z ^^^ U u ^^^ U t = z ^^^ U t ^^^ U u by ac_rfl] at b
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check g hg) with u|u
  · rw [eq_of_beq u,Nat.zero_testBit] at a
    contradiction
  have w := congrArg (fun x : ℕ => x.testBit (8*spin n i+7)) (eq_of_beq u)
  simp only [Nat.testBit_and,a,b,Bool.and_self,Nat.zero_testBit] at w
  contradiction

lemma palette_out (p : Profile U) (hl : Label U h q) (hq : 0 < q)
    (ht : t < 16) (hu : u < 16) (hg : g ∈ probes h t u)
    (hz : z < 2^184) (hk : k < 171) (hc : c = tag k)
    (he : Track U (z ^^^ liftX k) g a)
    (check : testDuo (16*width0 c) h t u (palette q c) z (U t) (U u) = true) : False := by
  have hq' := mem_Ico.mpr (show 1 ≤ q ∧ q < 16 from ⟨hq,hl.2.1⟩)
  obtain ⟨i,hi,ha,hb⟩ := (arrangement _ hq').2 a (mem_range.mpr he.2.1)
  have pc : c < 8 := by rw [hc]; exact Nat.mod_lt _ (by decide)
  have pk : low c ≤ k ∧ k < low (c+1) := by rw [hc]; exact side hk false
  have e : k-low c < width0 c := by unfold width0;omega
  have hi' := mem_range.mp hi
  have s := palette_get hq' hi' pc e ha
  have s' := palette_get hq' (Nat.mod_lt _ (by decide)) pc e hb
  rw [Nat.add_sub_of_le pk.1] at s s'
  obtain ⟨h1,h2,h3⟩ := opp_slot hi' e
  apply burst_out p (by omega) (sizes _ (mem_range.mpr pc)).2 h1 h2
    (by rw [show 16*width0 c/2=8*width0 c by omega];exact h3) hz hl.1 ht hu hg _ _ check
  · rw [s,he.2.2,Nat.xor_comm _ z,← Nat.xor_assoc]
  rw [s',(track_more p he hl).2.2,Nat.xor_comm _ z,← Nat.xor_assoc]

end Trip

namespace Trip
open Finset Slice OE Paired

def ticket (a : Link) :=
  decide (a.1 < 16 ∧ a.2 < 65536 ∧ 1 ≤ (atPair a.2).1 ∧
    (atPair a.2).1 < (atPair a.2).2 ∧ (atPair a.2).2 < 171)
def tickets (s : Seed) := (nodes s).all ticket
def code (s : Seed) (i : ℕ) := tok (body s) i
def area (r : ℕ) := shown (0,start r,endAt r)
structure Located (U : ℕ → ℕ) (r : ℕ) : Prop where
  lo : 1 ≤ start r
  mid : start r < endAt r
  hi : endAt r < 171
  small : left r < 16
  val : value r = U (left r)
  supp : yt U (left r) = area r

variable {U : ℕ → ℕ} {s : Seed} {i j r : ℕ}

lemma ticket_ok (h : tickets s = true) (hi : i < (nodes s).length) :
    left (code s i) = (pieceAt (nodes s) i).1 ∧
    right (code s i) = (pieceAt (nodes s) i).2 ∧
    1 ≤ start (code s i) ∧ start (code s i) < endAt (code s i) ∧ endAt (code s i) < 171 := by
  have f (u) (hu : u ∈ nodes s) := of_decide_eq_true (List.all_eq_true.mp h u hu)
  have e : ∀ a ∈ nodes s, a.1 + 16*a.2 < 2^20 := by
    intro a ha
    have b := f a ha
    omega
  have a := f _ (List.getElem_mem hi)
  have v : code s i = (nodes s)[i].1 + 16*(nodes s)[i].2 := by
    rw [code,tok,show 1048576=2^20 by decide,← digit,body,store_map (f:=fun a => a.1+16*a.2) e hi]
  have y : right (code s i) = (nodes s)[i].2 := by rw [right,v];omega
  rw [pieceAt,List.getD,List.getElem?_eq_getElem hi,Option.getD_some,start,endAt,y]
  exact ⟨by rw [left,v];omega,rfl,a.2.2⟩

lemma locate (ht : tickets s = true) (hi : Exact U s i) :
    Located U (code s i) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := ticket_ok ht hi.1.1
  refine ⟨h3,h4,h5,by rw [h1]; exact hi.1.2.1,?_,?_⟩
  · rw [value,lift_val (h4.trans h5),lift_val h5,h1,hi.1.2.2,start,endAt,h2]
    rfl
  rw [area,start,endAt,h1,hi.2,h2]
  rfl

lemma cap_start (h : Located U r) : lifted (start r) < 2^171 := by
  rw [lift_val (h.mid.trans h.hi)]
  exact lift_bound171 (h.mid.trans h.hi)

end Trip

namespace Trip
open Finset Slice OE Paired

abbrev Tandem := ℕ × ℕ
abbrev Pack := Seed × List Tandem
def unfoldPairs (n d : ℕ) : List Tandem :=
  (List.range n).map fun i =>
    let x := d >>> (40*i)
    (x % 1048576,(x >>> 20) % 1048576)

def validEnds (r s : ℕ) :=
  endAt r != endAt s && start r != endAt s && endAt r != start s
def orderTwo (r s : ℕ) : Tandem := if start r = 1 then (s,r) else (r,s)
def route (l : List Tandem) (r s : ℕ) :=
  !validEnds r s || separate r s || l.contains (orderTwo r s)
def inspect (s : Seed) (l : List Tandem) (g m b u : ℕ) :=
  tri s g m u && checkWide s.1 s.2.1 b m u && route l (tok b (u/m)) (tok b (u % m))
def combined (p : Pack) :=
  let s := p.1
  let m := (nodes s).length+1
  let g := table s
  decide (m ≤ 1024) && tickets s && walk (inspect s p.2 g m (body s)) 20 0 g

variable {U : ℕ → ℕ} {s : Seed} {l : List Tandem} {i j g t u r a k : ℕ}

lemma unpack_check (hp : combined (s,l) = true) (hi : i < (nodes s).length)
    (hj : j < (nodes s).length)
    (e : seen (table s) (((nodes s).length+1)*i+j)) :
    tri s (table s) ((nodes s).length+1) (((nodes s).length+1)*i+j) = true ∧
    checkWide s.1 s.2.1 (body s) ((nodes s).length+1) (((nodes s).length+1)*i+j) = true ∧
    route l (code s i) (code s j) = true := by
  let m := (nodes s).length+1
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hp
  have ht : m ≤ 1024 := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1
  have hm : m*i+j < 2^20 :=
    lt_of_lt_of_le (square (by unfold m;omega) (by unfold m;omega))
      ((Nat.mul_le_mul ht ht).trans (by decide))
  have b := walk_good h2 hm e
  rw [zero_add,inspect,Bool.and_eq_true,Bool.and_eq_true] at b
  have hx : (m*i+j)/m = i := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by unfold m;omega),
      Nat.div_eq_of_lt (by unfold m;omega),zero_add]
  have hy : (m*i+j) % m = j := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold m;omega)]
  refine ⟨b.1.1,b.1.2,?_⟩
  show route l (code s i) (code s j) = true
  have f : route l (tok (body s) ((m*i+j)/m)) (tok (body s) ((m*i+j) % m)) = true := b.2
  rw [hx,hy] at f
  exact f

lemma ticket_part (hp : combined (s,l) = true) : tickets s = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2

lemma m_part (hp : combined (s,l) = true) : (nodes s).length + 1 ≤ 1024 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {s : Seed} {l : List Tandem} {i j g a k r b : ℕ}

lemma lookup {α : Type} {f : ℕ → α} {c m : ℕ} (hc : c < m) (u : α) :
    ((List.range m).map f).getD c u = f c := by
  rw [List.getD,List.getElem?_map,List.getElem?_eq_getElem
    (show c < (List.range m).length by simpa),Option.map_some,Option.getD_some,List.getElem_range]

lemma paletted (p : Profile U) (hl : Label U s.1 s.2.1) (hq : 0 < s.2.1)
    (hi : Located U r) (hj : Located U b) (hg : g ∈ probes s.1 (left r) (left b))
    (hk : k < 171) (hc : tag (start r) ^^^ tag (start b) = tag k)
    (he : Track U (liftX (start r) ^^^ liftX (start b) ^^^ liftX k) g a)
    (check : testDuo (16*width0 (tag (start r) ^^^ tag (start b))) s.1 (left r) (left b)
      (((List.range 8).map (palette s.2.1)).getD (tag (start r) ^^^ tag (start b)) 0)
      (lifted (start r) ^^^ lifted (start b)) (value r) (value b) = true) : False := by
  have hn : tag (start r) ^^^ tag (start b) < 8 := by rw [hc];exact Nat.mod_lt _ (by decide)
  rw [lookup hn,hi.val,hj.val] at check
  have hz := upsize (Nat.xor_lt_two_pow (cap_start hi) (cap_start hj))
  exact palette_out p hl hq hi.small hj.small hg hz hk hc (by
    rw [lift_val (hi.mid.trans hi.hi),lift_val (hj.mid.trans hj.hi)];exact he) check

lemma wide_end (p : Profile U) (hl : Label U s.1 s.2.1) (hq : 0 < s.2.1)
    (hp : combined (s,l) = true) (hi : Exact U s i) (hj : Exact U s j)
    (e : seen (table s) (((nodes s).length+1)*i+j))
    (hs : separate (code s i) (code s j) = true)
    (hg : g ∈ probes s.1 (left (code s i)) (left (code s j)))
    (hk : k < 171) (hc : tag (start (code s i)) ^^^ tag (start (code s j)) = tag k)
    (he : Track U (liftX (start (code s i)) ^^^ liftX (start (code s j)) ^^^ liftX k) g a) :
    False := by
  let m := (nodes s).length+1
  have c := (unpack_check hp hi.1.1 hj.1.1 e).2.1
  have hx : (m*i+j)/m = i := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by unfold m;omega),
      Nat.div_eq_of_lt (by unfold m;have := hj.1.1;omega),zero_add]
  have hy : (m*i+j) % m = j := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold m;have := hj.1.1;omega)]
  change checkWide s.1 s.2.1 (body s) m (m*i+j) = true at c
  unfold code at hs
  simp only [checkWide,hx,hy,hs,Bool.not_true,Bool.false_or] at c
  exact paletted p hl hq (locate (ticket_part hp) hi) (locate (ticket_part hp) hj) hg hk hc he c

end Trip

namespace Trip
open Finset Slice OE Paired

abbrev Extra := ℕ × ℕ × ℕ × ℕ
def others (l : List Pack) : List Extra :=
  l.flatMap fun p => p.2.map fun e => (p.1.1,p.1.2.1,e)

def pairSize (z : ℕ) := [2665,948,948,2706,2717,937,937,2677].getD z 0
def bothPair (z : ℕ) := (pairSize z+1)/2
def center (z i t : ℕ) :=
  let x := sheet (board false z) t (pairSize z)
  if (lifted i).testBit t then x ^^^ one (pairSize z) else x
def layout (z : ℕ) :=
  (List.range' (low z) (width0 z)).map fun i => panel (center z i) (bothPair z)
def readLayout (z : ℕ) (p : List Panel) (i : ℕ) := p.getD (i - low z) []

def trial (d e : Panel) (h q t k g a : ℕ) :=
  readP d a g &&& readP d (a ^^^ q) (g ^^^ h) &&&
  readP e (a ^^^ k) (g ^^^ t) &&& readP e (a ^^^ k ^^^ q) (g ^^^ t ^^^ h)
def finish (h q t u x y g b : ℕ) :=
  let w := b ^^^ y
  let c := g ^^^ u
  let v := lab q
  pop w != wgt c || pop (w ^^^ v) != wgt (c ^^^ h) ||
    pop (w ^^^ x) != wgt (c ^^^ t) || pop (w ^^^ x ^^^ v) != wgt (c ^^^ t ^^^ h) ||
    confirmQ (extend (extend (extend (extend [(0,0)] (h,v)) (t,x)) (u,y)) (g,b))
def possibleOne (h q t k g a : ℕ) :=
  phase g a == phase (g ^^^ h) (a ^^^ q) &&
  phase (g ^^^ t) (a ^^^ k) == phase (g ^^^ t ^^^ h) (a ^^^ k ^^^ q)
def narrow (h q t k g : ℕ) := (List.range 16).filter (possibleOne h q t k g)
def partialX (z i j : ℕ) :=
  let u := undo z j
  lifted i ^^^ lifted u.1 ^^^ lifted u.2
def middleCheck (z : ℕ) (p : List Panel) (h q r s : ℕ) :=
  let t := left r
  let u := left s
  let k := part2 (right r)
  let i := start r
  let j := endAt r
  let d := readLayout z p i
  let e := readLayout z p j
  (probes h t u).all fun g =>
    (narrow h q t k g).all fun a =>
      let m := trial d e h q t k g a
      m == 0 || walk (fun b =>
        finish h q t u (value r) (value s) g (partialX z i b ^^^ lab a)) 12 0 m
def usePair (z : ℕ) (e : Extra) :=
  let i := start e.2.2.1
  i != 1 && tag i == z
def midCheck (l : List Extra) (z : ℕ) :=
  let p := layout z
  (l.filter (usePair z)).all fun e =>
    middleCheck z p e.1 e.2.1 e.2.2.1 e.2.2.2

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {h q t u x y g b z k a j i : ℕ}

lemma finish_good (p : Profile U) (hl : Label U h q) (ht : Follows U (t,x)) (hu : Follows U (u,y))
    (hg : Follows U (g,b)) (e : finish h q t u x y g b = true) : named U := by
  have h0 : ∀ u ∈ [(0,0)], Follows U u := by
    intro u hu;rw [List.mem_singleton.mp hu];exact ⟨by decide,p.zero⟩
  have hf : Follows U (h,lab q) := ⟨hl.1,hl.2.2⟩
  have r := sum_ok p hg hu
  have v := sum_ok p r ht
  have a := count_at p r
  have b' := count_at p (sum_ok p r hf)
  have c := count_at p v
  have d := count_at p (sum_ok p v hf)
  simp only [plus] at a b' c d
  simp only [finish,a,b',c,d,bne_self_eq_false,Bool.false_or] at e
  exact confirm_good (extend_good p (extend_good p (extend_good p (extend_good p h0 hf) ht) hu) hg) e

lemma trial_seen {v v' : ℕ → ℕ} {n i : ℕ}
    (p : Profile U) (hl : Label U h q) (_ht : t < 16)
    (hg : Track U x g a) (ht' : Track U y (g ^^^ t) (a ^^^ k))
    (hi : i < 2*n) (hv : Holds v i x) (hv' : Holds v' i y) :
    seen (trial (panel v n) (panel v' n) h q t k g a) i :=
  seen_and.mpr ⟨seen_and.mpr ⟨seen_and.mpr ⟨seen_at p hi hv hg,
    seen_at p hi hv (track_more p hg hl)⟩,seen_at p hi hv' ht'⟩,
    seen_at p hi hv' (track_more p ht' hl)⟩

lemma narrowed (p : Profile U) (hl : Label U h q)
    (hg : Track U x g a) (ht' : Track U y (g ^^^ t) (a ^^^ k))
    (hx : perp x) (hy : perp y) : a ∈ narrow h q t k g := by
  rw [narrow,List.mem_filter,possibleOne,phase_at p hg hx,phase_at p ht' hy,
    phase_at p (track_more p hg hl) hx,phase_at p (track_more p ht' hl) hy]
  simp [hg.2.1]

lemma size_pair : ∀ z ∈ range 8, pairSize z = lead false z 171 ∧ pairSize z ≤ 2^12 :=
  by decide +kernel

lemma center_at (hi : i < 171) (hj : j < k) (hk : k < 171)
    (hz : z = tag j ^^^ tag k) :
    slot false j k < pairSize z ∧
    Holds (center z i) (slot false j k) (liftX i ^^^ liftX j ^^^ liftX k) := by
  have h8 (c : ℕ) : tag c < 8 := Nat.mod_lt _ (by decide)
  have hn : z < 8 := hz ▸ Nat.xor_lt_two_pow (n:=3) (h8 j) (h8 k)
  have hb : slot false j k < pairSize z := by
    rw [(size_pair _ (mem_range.mpr hn)).1,hz]
    exact (pair_cell false hj hk le_rfl (by decide : 0 < 171)).1
  refine ⟨hb,?_⟩
  intro t ht
  rw [center,lift_val hi,Nat.xor_assoc,dXor,bitD,bitD]
  have e := cell (board false z) (pairSize z) t (slot false j k) hb
  have eh : atD 4 (slot false j k) (sheet (board false z) t (pairSize z)) =
      atD 1 t (liftX j ^^^ liftX k) := by
    rw [e,hz]; exact (pair_cell false hj hk le_rfl ht).2
  have o : atD 4 (slot false j k) (one (pairSize z)) = 1 := by
    simpa only [Nat.one_mul,one] using dFill (by decide) (by decide : 1 < 2^4) hb
  split
  next h =>
    rw [dXor,o,eh,bitD,Nat.xor_comm]
  next h =>
    rw [eh,bitD,Nat.zero_xor]

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {z i j k x y r s g a : ℕ}

lemma layout_at (hi : i < 171) (hz : z = tag i) :
    readLayout z (layout z) i = panel (center z i) (bothPair z) := by
  have e : low z ≤ i ∧ i < low (z+1) := by rw [hz];exact side hi false
  have hu : i - low z < (List.range' (low z) (width0 z)).length := by
    rw [List.length_range',width0];omega
  rw [readLayout,layout,List.getD,List.getElem?_map,List.getElem?_eq_getElem hu,
    Option.map_some,Option.getD_some,List.getElem_range',Nat.one_mul,Nat.add_sub_of_le e.1]

lemma partial_at (hi : i < 171) (hj : j < k) (hk : k < 171) (hz : z = tag j ^^^ tag k) :
    partialX z i (slot false j k) = liftX i ^^^ liftX j ^^^ liftX k := by
  simp only [partialX,undo_pair hj hk hz,lift_val hi,lift_val (hj.trans hk),lift_val hk]

lemma size_two (hr : Located U r) (hi : 2 ≤ start r) :
    yt U (left r) = {start r,endAt r} := by
  rw [hr.supp];ext v
  have h := hr.mid
  simp only [area,shown,mem_filter,mem_insert,mem_singleton]
  omega

lemma size_one (hr : Located U r) (hi : start r = 1) :
    yt U (left r) = {endAt r} := by
  rw [hr.supp];ext v
  have h := hr.mid
  simp only [area,shown,mem_filter,mem_insert,mem_singleton]
  omega

lemma tag_pair (p : Profile U) (hr : Located U r) (hi : 2 ≤ start r) :
    tag (start r) = tag (endAt r) := by
  have hn : [start r,endAt r].Nodup := by simp [hr.mid.ne]
  have e : [start r,endAt r].toFinset = yt U (left r) := by
    rw [size_two hr hi];simp
  have d := (decode p hr.small hn e).1
  simpa only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,Nat.xor_eq_zero_iff] using d

lemma perp_three (hi : i < 171) (hj : j < k) (hk : k < 171) :
    perp (liftX i ^^^ liftX j ^^^ liftX k) := by
  have h : ∀ u ∈ [i,j,k], u < 171 := by simp [hi,hj.trans hk,hk]
  simpa only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,← Nat.xor_assoc] using orth h

lemma xor_exchange (a b c d e f : ℕ) :
    a ^^^ c ^^^ d ^^^ e ^^^ (f ^^^ (b ^^^ a)) = b ^^^ c ^^^ d ^^^ (e ^^^ f) := by
  rw [← Nat.xor_assoc,← Nat.xor_assoc,Nat.xor_comm _ a]
  simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  ac_rfl

lemma exchange (p : Profile U) (hr : Located U r)
    (hg : Track U (liftX (start r) ^^^ liftX j ^^^ liftX k) g a) :
    Track U (liftX (endAt r) ^^^ liftX j ^^^ liftX k)
      (g ^^^ left r) (a ^^^ part2 (right r)) := by
  have hk : part2 (right r) < 16 := Nat.mod_lt _ (by decide)
  refine ⟨Nat.xor_lt_two_pow (n:=4) hg.1 hr.small,Nat.xor_lt_two_pow (n:=4) hg.2.1 hk,?_⟩
  rw [p.xor _ hg.1 _ hr.small,hg.2.2,← hr.val,value,lift_val (hr.mid.trans hr.hi),
    lift_val hr.hi,lab_add hg.2.1 hk]
  rw [Nat.xor_comm (liftX (start r)) (liftX (endAt r)),Nat.xor_comm (liftX (endAt r) ^^^ liftX (start r)) (lab _)]
  exact xor_exchange (liftX (start r)) (liftX (endAt r)) (liftX j) (liftX k) (lab a) (lab (part2 (right r)))

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {h q i j k r s g a z : ℕ} {l : List Extra}

lemma located_ok (hr : Located U r) : Follows U (left r,value r) :=
  ⟨hr.small,hr.val.symm⟩

lemma complete_middle (p : Profile U) (hl : Label U h q) (hr : Located U r) (hs : Located U s)
    (hi : 2 ≤ start r) (hj : j < k) (hk : k < 171)
    (hz : z = tag (start r)) (he : z = tag j ^^^ tag k)
    (hg : g ∈ probes h (left r) (left s))
    (hf : Track U (liftX (start r) ^^^ liftX j ^^^ liftX k) g a)
    (hm : middleCheck z (layout z) h q r s = true) : named U := by
  have hn : z ∈ range 8 := mem_range.mpr (by rw [hz];exact Nat.mod_lt _ (by decide))
  obtain ⟨hu,hv⟩ := center_at (hr.mid.trans hr.hi) hj hk he
  have hv' := (center_at hr.hi hj hk he).2
  have f := exchange p hr hf
  have hm' := List.all_eq_true.mp (List.all_eq_true.mp hm _ hg) a
    (narrowed p hl hf f (perp_three (hr.mid.trans hr.hi) hj hk) (perp_three hr.hi hj hk))
  have hpos : slot false j k < 2 * bothPair z := by unfold bothPair;omega
  have h1 := trial_seen p hl hr.small hf f hpos hv hv'
  have h2 := hz.trans (tag_pair p hr hi)
  rw [← layout_at (hr.mid.trans hr.hi) hz,← layout_at hr.hi h2] at h1
  have w := walk_good ((Bool.or_eq_true_iff.mp hm').resolve_left (nonzero_seen h1))
    (hu.trans_le (size_pair z hn).2) h1
  rw [zero_add,partial_at (hr.mid.trans hr.hi) hj hk he] at w
  exact finish_good p hl (located_ok hr) (located_ok hs) ⟨hf.1,hf.2.2⟩ w

def allMiddle (l : List Extra) := ∀ z < 8, midCheck l z = true

lemma mid_end (p : Profile U) (hl : Label U h q) (hr : Located U r) (hs : Located U s)
    (hi : 2 ≤ start r) (hj : j < k) (hk : k < 171)
    (he : tag (start r) = tag j ^^^ tag k)
    (hg : g ∈ probes h (left r) (left s))
    (hf : Track U (liftX (start r) ^^^ liftX j ^^^ liftX k) g a)
    (hm : allMiddle l) (hm' : (h,q,r,s) ∈ l) : named U := by
  have hb : usePair (tag (start r)) (h,q,r,s) = true := by
    simp only [usePair,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,and_true];omega
  exact complete_middle p hl hr hs hi hj hk rfl he hg hf
    (List.all_eq_true.mp (hm _ (show tag (start r) < 8 from Nat.mod_lt _ (by decide))) _
      (List.mem_filter.mpr ⟨hm',hb⟩))

end Trip

namespace Trip
open Finset Slice OE Paired

def gridSize (z : ℕ) := spanW z * spanH z
def gridPlus (z x t : ℕ) :=
  let b := grid3 z t
  if x.testBit t then b ^^^ one (gridSize z) else b
def readTriple (z i : ℕ) :=
  let v := undo z (i % spanW z)
  lifted v.1 ^^^ lifted v.2 ^^^ lifted (i % spanH z + low z)
def useSingle (e : Extra) := start e.2.2.1 == 1
def singleCheck (z : ℕ) (d : Panel) (h q r s : ℕ) :=
  let t := left r
  let u := left s
  let x := value r
  let e := panel (gridPlus z x) ((gridSize z+1)/2)
  (probes h t u).all fun g =>
    (List.range 16).all fun a =>
      let m := trial d e h q t 0 g a &&& bar z
      m == 0 || walk (fun b =>
        finish h q t u x (value s) g (readTriple z b ^^^ lab a)) 17 0 m
def singleBatch (l : List Extra) (z : ℕ) :=
  let p := panel3 z
  (l.filter useSingle).all fun e =>
    singleCheck z p e.1 e.2.1 e.2.2.1 e.2.2.2
def allSingle (l : List Extra) := ∀ z < 8, singleBatch l z = true

end Trip

namespace Trip
open Finset Slice OE Paired

variable {U : ℕ → ℕ} {z i j k a b c g y h q t x r s : ℕ}

lemma size_eq (hz : z < 8) : gridSize z = wide3 z * high3 z := by
  obtain ⟨e,f⟩ := sizes3 z (mem_range.mpr hz)
  rw [gridSize,e,f]

lemma grid_cap (hz : z < 8) : gridSize z ≤ 2^17 :=
  (show ∀ i ∈ range 8, gridSize i ≤ 2^17 by decide +kernel) z (mem_range.mpr hz)

lemma plus_hit (hv : Holds (grid3 z) b y) (hb : b < gridSize z) :
    Holds (gridPlus z x) b (y ^^^ x) := by
  intro t ht
  have o : atD 4 b (one (gridSize z)) = 1 := by
    simpa only [Nat.one_mul,one] using dFill (by decide) (by decide : 1 < 2^4) hb
  rw [gridPlus,dXor,bitD x]
  split
  · rw [dXor,hv t ht,o]
  rw [hv t ht,Nat.xor_zero]

lemma grid_read (hz : z < 8) (hi : i < j) (hj : j < k) (hk : k < 171)
    (he : z = tag i ^^^ tag j) (hb : b % wide3 z = slot false i j)
    (hc : key3 z b = k) :
    readTriple z b = liftX i ^^^ liftX j ^^^ liftX k := by
  obtain ⟨e,f⟩ := sizes3 z (mem_range.mpr hz)
  change b % high3 z + low z = k at hc
  simp only [readTriple,e,f,hb,hc,undo_pair hi (hj.trans hk) he,
     lift_val (hi.trans (hj.trans hk)),lift_val (hj.trans hk),lift_val hk]

lemma alt_track (p : Profile U) (ht : Follows U (t,x)) (hg : Track U y g a) :
    Track U (y ^^^ x) (g ^^^ t) (a ^^^ 0) := by
  have he : U t = x := ht.2
  rw [Nat.xor_zero]
  refine ⟨Nat.xor_lt_two_pow (n:=4) hg.1 ht.1,hg.2.1,?_⟩
  rw [p.xor g hg.1 t ht.1,hg.2.2,he]
  ac_rfl

lemma single_end (p : Profile U) (hl : Label U h q) (hr : Located U r) (hs : Located U s)
    (hg : g ∈ probes h (left r) (left s))
    (hi : i < j) (hj : j < k) (hk : k < 171)
    (he : tag i ^^^ tag j = tag k)
    (hf : Track U (liftX i ^^^ liftX j ^^^ liftX k) g a)
    (hm : singleCheck (tag k) (panel3 (tag k)) h q r s = true) : named U := by
  let z := tag k
  have hz : z < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨b,hb,hb',hc,hs',hv⟩ := grid_show hi hj hk he.symm rfl
  have hb'' : b < gridSize z := by rw [size_eq hz];exact hb
  have tm := List.all_eq_true.mp (List.all_eq_true.mp hm _ hg) a (List.mem_range.mpr hf.2.1)
  have f := alt_track p (located_ok hr) hf
  have hp : b < 2*((gridSize z+1)/2) := by omega
  have hit := trial_seen p hl hr.small hf f hp hv (plus_hit hv hb'')
  have eq : panel3 z = panel (grid3 z) ((gridSize z+1)/2) := by rw [panel3,size_eq hz]
  rw [← eq] at hit
  have w := seen_and.mpr ⟨hit,hs'⟩
  have d := walk_good ((Bool.or_eq_true_iff.mp tm).resolve_left (nonzero_seen w))
    (hb''.trans_le (grid_cap hz)) w
  rw [zero_add,grid_read hz hi hj hk he.symm hb' hc] at d
  exact finish_good p hl (located_ok hr) (located_ok hs) ⟨hf.1,hf.2.2⟩ d

end Trip
