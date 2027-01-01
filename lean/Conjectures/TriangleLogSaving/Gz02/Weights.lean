import Conjectures.TriangleLogSaving.Gz02.Bounds

namespace GZ02.Cuts

open Finset
variable {n m x i j a b : ℕ} {p q z f g s t l h : ℕ → ℕ}

def band (n : ℕ) (p f : ℕ → ℕ) (k : ℕ) :=
  cv n (n+n) f p (n+k)

def bil (n : ℕ) (p f g : ℕ → ℕ) :=
  ∑ k ∈ range (n+1), f k * band n p g k

def Sym (n : ℕ) (p : ℕ → ℕ) := ∀ k ≤ n+n, p (n+n-k) = p k

lemma band_def (p f : ℕ → ℕ) (hi : i ≤ n) :
    band n p f i = ∑ j ∈ range (n+1), f j * p (n+i-j) := by
  unfold band cv
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  exact ite_eq_left ⟨by omega, by omega⟩

lemma bil_comm (hs : Sym n p) (f g : ℕ → ℕ) : bil n p f g = bil n p g f := by
  have e (u v : ℕ → ℕ) : bil n p u v =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), u i * (v j * p (n+i-j)) := by
    apply sum_congr rfl
    intro k hk
    rw [band_def _ _ (Nat.le_of_lt_succ (mem_range.mp hk)), mul_sum]
  rw [e, e, sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hi hj
  rw [← hs (n+j-i) (by omega), show n+n-(n+j-i)=n+i-j by omega, mul_left_comm]

lemma center (hr : Rev n f g) (hf : Bits n f) : cv n n f g n = size n f := by
  apply sum_congr rfl
  intro k hk
  have hk := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [ite_eq_left ⟨hk, Nat.sub_le _ _⟩, hr k hk]
  have e := hf k hk
  rcases Nat.eq_zero_or_pos (f k) with h|h
  · rw [h,zero_mul]
  · rw [show f k=1 by omega,one_mul]

lemma bil_corr (hr : Rev n f g) (p : ℕ → ℕ) :
    bil n p f f = ∑ d ∈ range (n+n+1), cv n n f g d * p d := by
  simp only [cv_double,sum_mul]
  rw [sum_comm (s:=range (n+n+1))]
  apply sum_congr rfl
  intro k hk
  have hk := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [band_def _ _ hk,mul_sum,sum_comm (s:=range (n+n+1))]
  apply sum_bij' (fun i _ => n-i) (fun j _ => n-j)
  · intro i hi; rw [mem_range]; omega
  · intro j hj; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro j hj; rw [mem_range] at hj; omega
  · intro i hi
    have hi := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [sum_eq_single (k+(n-i)),ite_eq_left rfl,hr i hi,
      show k+(n-i)=n+k-i by omega,mul_assoc]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj),zero_mul]
    · intro hh
      rw [mem_range] at hh;omega

lemma bil_split (p g : ℕ → ℕ) (hl : LE n l t) :
    bil n p t g = bil n p l g + bil n p (fun i => t i - l i) g := by
  unfold bil
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [←add_mul,Nat.add_sub_of_le (hl i (Nat.le_of_lt_succ (mem_range.mp hi)))]

lemma bil_mono (f : ℕ → ℕ) (hg : LE n g h) (p : ℕ → ℕ) :
    bil n p f g ≤ bil n p f h := by
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (cv_mono hg (fun _ _ => le_rfl) _)

lemma bil_split_sym (hs : Sym n p) (hl : LE n l t) :
    bil n p t t = bil n p l l + bil n p (fun i => t i - l i) l +
      bil n p (fun i => t i - l i) t := by
  rw [bil_split p t hl, bil_comm hs l t, bil_split p l hl]

def credit (n : ℕ) (p l h : ℕ → ℕ) (a : ℕ) (i : ℕ) :=
  band n p l i + a + band n p h i

def gain (n : ℕ) (p q l h : ℕ → ℕ) (a b : ℕ) (i : ℕ) :=
  (h i - l i) * (credit n p l h a i - credit n q l l b i)

def fixed (n : ℕ) (p l : ℕ → ℕ) (a : ℕ) (i : ℕ) :=
  l i * (band n p l i + a)

lemma linearize (p : ℕ → ℕ) (hl : LE n l t) (h : ℕ → ℕ) (a) :
    bil n p l l + bil n p (fun i => t i-l i) l +
    bil n p (fun i => t i-l i) h + a * size n t =
    size n (fixed n p l a) +
    size n (fun i => (t i - l i) * credit n p l h a i) := by
  unfold size bil
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have e : l i + (t i-l i)=t i := Nat.add_sub_of_le (hl i (Nat.le_of_lt_succ (mem_range.mp hi)))
  unfold fixed credit
  conv_lhs => rhs; rw [←e]
  ring

lemma cap (hp : Sym n p) (hq : Sym n q) (hl : LE n l t) (hh : LE n t h) (a b : ℕ) :
    bil n p t t + a * size n t + size n (fixed n q l b) ≤
    bil n q t t + b * size n t + size n (fixed n p l a) +
      size n (gain n p q l h a b) := by
  let u := fun i => t i - l i
  have e : size n (fun i => u i * credit n p l h a i) ≤
      size n (fun i => u i * credit n q l l b i) + size n (gain n p q l h a b) := by
    unfold size
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    let r := credit n p l h a i
    let s := credit n q l l b i
    change u i * r ≤ u i * s + (h i - l i) * (r-s)
    have hi := hh i (Nat.le_of_lt_succ (mem_range.mp hi))
    calc
      _ ≤ u i * (s + (r-s)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hi _)) _
  have h1 := bil_mono u hh p
  have h2 := bil_mono u hl q
  have h3 := linearize p hl h a
  have h4 := linearize q hl l b
  rw [bil_split_sym hp hl,bil_split_sym hq hl]
  dsimp [u] at e h1 h2
  omega

lemma band_bound (hp : size (n+n) p ≤ 510) (hf : Bits n f) (k : ℕ) :
    cv n (n+n) f p k ≤ 510 := by
  rw [cv_comm]
  apply le_trans _ hp
  apply sum_le_sum
  intro i _
  split
  · next h => simpa only [mul_one] using Nat.mul_le_mul_left (p i) (hf _ h.2)
  · exact Nat.zero_le _

lemma bits_col (n f : ℕ) (z : ℕ → ℕ) : Bits n (col f ∘ z) :=
  fun _ _ => col_le _ _

lemma forced (h : Keeps n x z) (w : Trace n m z) {r s : ℕ} (neg : NegPair r s) :
    LE n (fun i => 1-high x s i) (col r ∘ z) := by
  intro i hi
  simp only [Function.comp_apply,col]
  split
  · omega
  · next he =>
    have hb : s.testBit (z i) = true := by simp [neg _ (w.bound i hi), he]
    rw [(high_iff _ _ _).mpr ⟨_,h _ hi,hb⟩]

end GZ02.Cuts

namespace GZ02.Cuts
open Finset

variable {n i j a b w m x k d : ℕ} {p q : ℕ → ℕ}

lemma field_mod (w x) : field w x = x % 2^w := by
  change x &&& ((1 <<< w) - 1) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

lemma field_lt (w x) : field w x < 2^w := by
  rw [field_mod]
  exact Nat.mod_lt _ (pow_pos (by decide) _)

def point (d a i : ℕ) := if i=d then a else 0
def twin (n d a i : ℕ) := point (n-d) a i + point (n+d) a i

lemma point_size (a) (h : d≤n) : size n (point d a) = a := by
  simp [size,point,show d<n+1 by omega]

lemma point_pack (a) (h : d≤n) : pack n (point d a) = a * B^d := by
  simp [pack,point,ite_mul,show d<n+1 by omega]

lemma twin_size (a) (hd : d≤n) : size (n+n) (twin n d a) = a+a := by
  unfold twin size
  rw [sum_add_distrib]
  exact congrArg₂ Nat.add (point_size _ (by omega : n-d≤n+n)) (point_size _ (by omega : n+d≤n+n))

lemma twin_sym (a) (hd : d≤n) : Sym n (twin n d a) := by
  intro k hk
  simp only [twin,point,show (n+n-k=n-d) ↔ k=n+d by omega,
    show (n+n-k=n+d) ↔ k=n-d by omega, add_comm]

lemma twin_pack (a s) (hd : d≤n) :
    Nat.shiftLeft (Nat.add a (Nat.shiftLeft a (Nat.mul 34 d)))
        (Nat.add (Nat.mul 17 (Nat.sub n d)) s) =
      2^s * pack (n+n) (twin n d a) := by
  change (a+(a <<< (34*d))) <<< (17*(n-d)+s) = _
  unfold twin
  rw [←pack_add,point_pack _ (by omega),point_pack _ (by omega),powB,powB,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_add,show 17*(n+d)=34*d+17*(n-d) by omega,pow_add]
  ring

lemma Sym.add (hp : Sym n p) (hq : Sym n q) : Sym n (fun i => p i + q i) :=
  fun _i hi => congrArg₂ Nat.add (hp _ hi) (hq _ hi)

lemma size_add (n) (p q : ℕ → ℕ) :
    size n (fun k => p k + q k) = size n p + size n q := sum_add_distrib

lemma spread_ok (hw : w≤7) (n k x : ℕ) :
    ∃ p q, Sym n p ∧ Sym n q ∧ size (n+n) p + size (n+n) q ≤ 254*k ∧
      spread n w k x = pack (n+n) p + 2^4097 * pack (n+n) q := by
  induction k generalizing x with
  | zero =>
    exact ⟨fun _ => 0,fun _ => 0,fun _ _ => rfl,fun _ _ => rfl,by simp [size],by simp [spread,pack]⟩
  | succ k ih =>
    let d := Nat.mod (Nat.land x 127) (Nat.add n 1)
    have hd : d≤n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    let a := field w (Nat.shiftRight x 8)
    let s := Nat.land 1 (Nat.shiftRight x 7)
    have ha : a<128 := (field_lt _ _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hw)
    have hs : s ≤ 1 := land_le _ _
    have h1 := twin_sym a hd
    have h2 := twin_size a hd
    obtain ⟨p,q,hp,hq,hb,e⟩ := ih (Nat.shiftRight x (Nat.add w 8))
    have cycle_eq :
        spread n w (k+1) x =
        2^(s*4097) * pack (n+n) (twin n d a) + (pack (n+n) p + 2^4097 * pack (n+n) q) := by
      rw [spread,e,twin_pack _ _ hd]
      rfl
    by_cases hg : s=0
    · refine ⟨_,_,h1.add hp,hq,?_,?_⟩
      · rw [size_add,h2];omega
      · rw [cycle_eq,hg,zero_mul,pow_zero,one_mul,←pack_add,add_assoc]
    · refine ⟨_,_,hp,h1.add hq,?_,?_⟩
      · rw [size_add,h2];omega
      · rw [cycle_eq,show s=1 by omega,one_mul,←pack_add,mul_add]
        exact add_left_comm _ _ _

lemma size_of_member (p : ℕ → ℕ) (hi : i≤n) : p i ≤ size n p :=
  single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

lemma unpack (hn : n≤120) (w x : ℕ) :
    let width := Nat.land (Nat.shiftRight w 11) 7
    let len := Nat.land (Nat.shiftRight w 14) 63
    let v := spread n width len x
    ∃ p q, Sym n p ∧ Sym n q ∧
      field 4097 v = pack (n+n) p ∧ Nat.shiftRight v 4097 = pack (n+n) q ∧
      pack (n+n) p % 131071 = size (n+n) p ∧ pack (n+n) q % 131071 = size (n+n) q := by
  let width := Nat.land (Nat.shiftRight w 11) 7
  let len := Nat.land (Nat.shiftRight w 14) 63
  have hw : width≤7 := land_le' _ _
  have hl : len≤63 := land_le' _ _
  obtain ⟨p,q,hp,hq,hb,e⟩ := spread_ok hw n len x
  have hf : Fits (n+n) p := by
    intro i hi
    have := size_of_member p hi
    unfold B;omega
  have small : pack (n+n) p < 2^4097 := by
    have h := pack_lt hf
    rw [powB] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  refine ⟨p,q,hp,hq,?_,?_,pack_mod (show size (n+n) p<131071 by omega),
    pack_mod (show size (n+n) q<131071 by omega)⟩
  · rw [field_mod,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  · change spread n width len x >>> 4097 = _
    rw [Nat.shiftRight_eq_div_pow,e,Nat.add_mul_div_left _ _ (pow_pos (by decide : 0<2) _),
      Nat.div_eq_of_lt small,zero_add]

end GZ02.Cuts

namespace GZ02.Cuts
open Finset
variable {n m x i j a b : ℕ} {p q z f g s t l h : ℕ → ℕ}

lemma nearby_pack (hp : size (n+n) p ≤ 510) (hf : Bits n f) :
    nearby n (unit n) (pack (n+n) p) (pack n f) = pack n (band n p f) := by
  have ft : Fits (n+(n+n)) (cv n (n+n) f p) :=
    fun k _ => (band_bound hp hf k).trans_lt (by decide : 510<B)
  change Nat.land (unit n * 1023) (Nat.shiftRight (pack (n+n) p * pack n f) (17*n)) = _
  rw [mul_comm (pack (n+n) p),unit_mul,pack_mul,pack_land_any (fun _ _ => by decide)]
  apply pack_eq
  intro k hk
  rw [dig_shr,dig_pack ft (by omega)]
  change (2^10-1) &&& cv n (n+n) f p (n+k) = _
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ((band_bound hp hf _).trans_lt
    (by decide : 510<2^10))]
  rfl

lemma small_sum (hn : n≤120) (hf : ∀ i≤n, f i≤1083) :
    (pack n f) % 131071 = size n f := by
  apply pack_mod
  have e := sum_le_sum (s:=range (n+1)) (fun i hi => hf i (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [sum_const,card_range] at e
  change _ ≤ (n+1)*1083 at e
  omega

lemma mask_lane (t v : ℕ) (ht : t≤1) : Nat.land (t*2047) v = t*(v % 2048) := by
  rcases Nat.eq_zero_or_pos t with h|h
  · rw [h,zero_mul,zero_mul]
    exact Nat.zero_and _
  · rw [show t=1 by omega,one_mul,one_mul]
    change (2^11-1) &&& v = _
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod]

lemma read_sum (hn : n≤120) (ht : Bits n t) (hf : Fits n f)
    (e : ∀ i≤n, t i * (f i % 2048) = s i) (hs : ∀ i≤n, s i≤1083) :
    Nat.mod (Nat.land (Nat.mul (pack n t) 2047) (pack n f)) 131071 = size n s := by
  change (Nat.land (pack n t * 2047) (pack n f)) % 131071 = _
  rw [pack_scale,pack_land (fun i hi => by have := ht i hi; unfold B; omega) hf]
  have q : ∀ i≤n, Nat.land (t i*2047) (f i) = s i := fun i hi =>
    (mask_lane _ _ (ht _ hi)).trans (e _ hi)
  rw [pack_eq q,small_sum hn hs]

lemma fixed_pack (hn : n≤120) (hp : size (n+n) p ≤ 510) (hl : Bits n l) (ha : a≤63) :
    Nat.mod (Nat.land (Nat.mul (pack n l) 2047) (pack n (fun i => band n p l i+a))) 131071 =
    size n (fixed n p l a) := by
  have small (i : ℕ) : band n p l i + a ≤ 573 := Nat.add_le_add (band_bound hp hl _) ha
  refine read_sum hn hl (fun i _ => (small i).trans_lt (by decide)) ?_ ?_
  · intro i _
    rw [Nat.mod_eq_of_lt ((small i).trans_lt (by decide : 573<2048))]
    rfl
  · intro i hi
    exact (Nat.mul_le_mul (hl _ hi) (small i)).trans (by decide)

lemma sign_bit (x i : ℕ) :
    Nat.land 1 (dig (Nat.shiftRight x 11) i) = (dig x i / 2048) % 2 := by
  change (2^1-1) &&& dig (x >>> 11) i = _
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,dig,dig,Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (by decide : 2^1 ∣ B),Nat.div_div_eq_div_mul,mul_comm,←Nat.div_div_eq_div_mul]
  change x / B^i / 2048 % 2 = x / B^i % B / 2048 % 2
  rw [←Nat.mod_mul_right_div_self (x / B^i) 2048 2,
    ←Nat.mod_mul_right_div_self (x / B^i % B) 2048 2,Nat.mod_mod_of_dvd _
    (by decide : 2048*2 ∣ B)]

lemma select_pack (ht : Bits n t) (hf : Fits n f) :
    Nat.land (pack n t) (Nat.shiftRight (pack n f) 11) =
    pack n (fun i => t i * (f i / 2048 % 2)) := by
  rw [pack_land_any ht.fit]
  apply pack_eq
  intro i hi
  have e := ht i hi
  rcases Nat.eq_zero_or_pos (t i) with h|h
  · rw [h,zero_mul]
    exact Nat.zero_and _
  · rw [show t i=1 by omega,one_mul,sign_bit,dig_pack hf hi]

lemma diff_good (x y : ℕ) (hx : x ≤ 1083) (hy : y ≤ 1083) :
    let d := 2048+x-y
    d / 2048 % 2 * (d % 2048) = x-y := by
  dsimp
  by_cases h : x<y
  · rw [show (2048+x-y) / 2048 % 2 = 0 by omega]
    omega
  · rw [show (2048+x-y) / 2048 % 2 = 1 by omega,one_mul]
    omega

lemma gain_pack (hn : n≤120) (ht : Bits n t)
    (hf : ∀ i≤n, f i≤1083) (hg : ∀ i≤n, g i≤1083) :
    let d := pack n (fun i => 2048 + f i - g i)
    let m := Nat.land (pack n t) (Nat.shiftRight d 11)
    Nat.mod (Nat.land (Nat.mul m 2047) d) 131071 =
      size n (fun i => t i * (f i - g i)) := by
  have ft : Fits n (fun i => 2048 + f i - g i) := by
    intro i hi;dsimp only;have := hf i hi;unfold B;omega
  dsimp only
  rw [select_pack ht ft]
  refine read_sum hn (fun i hi => Nat.mul_le_mul (ht _ hi)
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<2)))) ft ?_ ?_
  · intro i hi
    rw [mul_assoc,diff_good (f i) (g i) (hf _ hi) (hg _ hi)]
  · intro i hi
    exact Nat.mul_le_mul (ht i hi) ((Nat.sub_le _ _).trans (hf _ hi))

lemma score_pack (hn : n≤120) (hp : size (n+n) p ≤ 510) (hq : size (n+n) q ≤ 510)
    (hl : Bits n l) (hh : Bits n h) (le : LE n l h) (ha : a≤63) (hb : b≤63) :
    score n (unit n) a b (pack n l) (pack n h) (pack (n+n) p) (pack (n+n) q) =
    131072 + size n (gain n p q l h a b) + size n (fixed n p l a) - size n (fixed n q l b) := by
  have h1 (i : ℕ) : credit n p l h a i ≤ 1083 :=
    Nat.add_le_add (Nat.add_le_add (band_bound hp hl _) ha) (band_bound hp hh _)
  have h2 (i : ℕ) : credit n q l l b i ≤ 1083 :=
    Nat.add_le_add (Nat.add_le_add (band_bound hq hl _) hb) (band_bound hq hl _)
  have h3 : ∀ i≤n, credit n q l l b i ≤ 2048 + credit n p l h a i := by
    intro i hi; have := h2 i;omega
  have ft : Bits n (fun i => h i-l i) := fun i hi => (Nat.sub_le _ _).trans (hh _ hi)
  unfold score
  dsimp only
  rw [nearby_pack hp hl,nearby_pack hq hl,nearby_pack hp hh]
  have ad (x y : ℕ) : Nat.add x y=x+y := rfl
  have mu (x y : ℕ) : Nat.mul x y=x*y := rfl
  have su (x y : ℕ) : Nat.sub x y=x-y := rfl
  simp only [ad,mu,su,unit_mul,pack_add]
  unfold credit at h3
  rw [pack_sub h3,pack_sub le]
  have gg := gain_pack hn ft (f:=credit n p l h a) (g:=credit n q l l b)
    (fun i _ => h1 i) (fun i _ => h2 i)
  exact congrArg₂ Nat.sub
    (congrArg₂ Nat.add (congrArg (Nat.add 131072) gg) (fixed_pack hn hp hl ha))
    (fixed_pack hn hq hl hb)

end GZ02.Cuts

namespace GZ02.Cuts
open Finset
variable {n m x r s a b : ℕ} {p q z : ℕ → ℕ}

def row (n x r s a b p q : ℕ) :=
  let g := unit n
  score n g a b (Nat.sub g (take1 g x s)) (take1 g x r) p q

lemma row_bound (w : Trace n m z) (gx : Grid n x) (kx : Keeps n x z)
    (hp : Sym n p) (hq : Sym n q) (cp : size (n+n) p ≤ 510) (cq : size (n+n) q ≤ 510)
    (pair : NegPair r s) (hr : r ≤ 65535) (hs : s ≤ 65535) (ha : a ≤ 63) (hb : b ≤ 63) :
    let t := col r ∘ z
    131072 + (bil n p t t + a * size n t) ≤
      row n x r s a b (pack (n+n) p) (pack (n+n) q) + (bil n q t t + b * size n t) := by
  let l := fun i => 1-high x s i
  let h := high x r
  have lo : LE n l (col r ∘ z) := forced kx w pair
  have hi : LE n (col r ∘ z) h := kx.hi r
  have lh : LE n l h := fun i hi' => (lo _ hi').trans (hi _ hi')
  have bl : Bits n l := fun i _ => Nat.sub_le _ _
  have bh : Bits n h := high_bit _ _ _
  have e : Nat.sub (unit n) (take1 (unit n) x s) = pack n l := by
    change unit n - take1 (unit n) x s = _
    rw [gx.high_pack hs,unit_pack,pack_sub (high_bit _ _ _)]
  have u := cap hp hq lo hi a b
  dsimp only [row]
  rw [e,gx.high_pack hr,score_pack w.small cp cq bl bh lh ha hb]
  omega

lemma test_false (w : Trace n m z) (gx : Grid n x) (kx : Keeps n x z) (v : ℕ) :
    test n m x v = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  let h := Nat.land v 31
  let t := Nat.land (Nat.shiftRight v 5) 63
  let a := t - 31
  let b := 31 - t
  have ht : t≤63 := land_le' _ _
  have hh : h≤31 := land_le' _ _
  have ha : h+a≤63 := by unfold a;omega
  have hb : b≤63 := by unfold b;omega
  obtain ⟨p,q,hp,hq,ep,eq,mp,mq⟩ := unpack w.small v (Nat.shiftRight v 20)
  unfold test at bad
  dsimp only at bad
  rw [ep,eq,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at bad
  have lim : (pack (n+n) p % 131071) + (pack (n+n) q % 131071) ≤ 510 := bad.1
  rw [mp,mq] at lim
  have cp : size (n+n) p ≤ 510 := by omega
  have cq : size (n+n) q ≤ 510 := by omega
  have ca := row_bound w gx kx hp hq cp cq negA (by decide) (by decide) ha hb
  have cu := row_bound w gx kx hq hp cq cp negU (by decide) (by decide) hb
    (by unfold a;omega : a≤63)
  have count : size n (A ∘ z) = size n (U ∘ z) := by
    rw [← center w.revA (bits_col _ _ _), ← center w.revU (bits_col _ _ _),w.corr]
  have corr (r : ℕ → ℕ) : bil n r (A ∘ z) (A ∘ z) = bil n r (U ∘ z) (U ∘ z) := by
    rw [bil_corr w.revA,bil_corr w.revU]
    simp only [w.corr]
  change 131072 + (bil n p (A ∘ z) (A ∘ z) + (h+a) * size n (A ∘ z)) ≤
    row n x 0xff00 0xff (h+a) b (pack (n+n) p) (pack (n+n) q) +
    (bil n q (A ∘ z) (A ∘ z) + b * size n (A ∘ z)) at ca
  change 131072 + (bil n q (U ∘ z) (U ∘ z) + b * size n (U ∘ z)) ≤
    row n x 0xcccc 0x3333 b a (pack (n+n) q) (pack (n+n) p) +
    (bil n p (U ∘ z) (U ∘ z) + a * size n (U ∘ z)) at cu
  have e : row n x 0xff00 0xff (h+a) b (pack (n+n) p) (pack (n+n) q) +
      row n x 0xcccc 0x3333 b a (pack (n+n) q) (pack (n+n) p) < 262144 + h*m := bad.2
  rw [corr,count,corr,add_mul] at ca
  have need := Nat.mul_le_mul_left h w.cardU
  omega

lemma probe_false (w : Trace n m z) (gx : Grid n x) (kx : Keeps n x z) (v : ℕ) :
    probe n m x v = false := by
  unfold probe
  simp only [test_false w gx kx]
  have h (r : Bool) : (bif r then false else false)=false := by cases r <;> rfl
  rw [h,h]

end GZ02.Cuts
