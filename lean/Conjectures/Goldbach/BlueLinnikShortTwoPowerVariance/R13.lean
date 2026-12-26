import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R08
-- SPDX-License-Identifier: Apache-2.0

/- Kernel reductions for the RidgeDue table. The base definitions are adapted
from BlueLinnikTwoPowerShiftsModThreeUnequal at 26e6688ad7eb. Each evaluator
below is proved equal to the original definition before it is applied. -/
namespace Linnik2.Finch.Melia.Pyrus.FastCheck
noncomputable section
open Linnik2.Finch.Azalea.Daphne

/- Merge sorted input while reusing the unconsumed lists at the next step. -/
def woven : ℕ → Bag → Bag → Bag :=
  Nat.rec (motive := fun _ => Bag → Bag → Bag)
    (fun l r => l ++ r)
    (fun _ h l r => List.casesOn l r fun u us =>
      List.casesOn r l fun v vs =>
        bif Nat.ble u.1 v.1 then u :: h us r else v :: h l vs)

theorem woven_eq (n : ℕ) (l r : Bag) : woven n l r = weave n l r := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons u us =>
      cases r with
      | nil => rfl
      | cons v vs =>
        change (bif Nat.ble u.1 v.1 then u :: woven n us (v :: vs)
          else v :: woven n (u :: us) vs) = _
        rw [ih,ih]
        rfl

def pairFold (n : ℕ) : List Bag → Bool → Bag → List Bag :=
  List.rec (motive := fun _ => Bool → Bag → List Bag)
    (fun b a => bif b then [a] else [])
    (fun x _ f b a => bif b then woven n a x :: f false [] else f true x)

def pairs (n : ℕ) (L : List Bag) := pairFold n L false []

theorem pairs_eq (n : ℕ) (L : List Bag) : pairs n L = pairUp n L := by
  induction L using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y l ih _ =>
    change woven n x y :: pairs n l = _
    rw [ih,woven_eq]
    rfl

def ordered : ℕ → List Bag → List Bag :=
  Nat.rec (motive := fun _ => List Bag → List Bag)
    id (fun k f x => pairs (Nat.shiftLeft 1024 k) (f x))

theorem ordered_eq (n : ℕ) (L : List Bag) : ordered n L = chain n L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairs (Nat.shiftLeft 1024 n) (ordered n L) = _
    rw [ih,pairs_eq]
    rfl

def charge (a : Pay) := Nat.add (Nat.sub a.1 a.2) (Nat.sub a.2 a.1)

/- Fuse the reduction of equal keys with the final absolute differences. -/
def accumulate : Bag → ℕ → Pay → ℕ :=
  List.rec (motive := fun _ => ℕ → Pay → ℕ)
    (fun _ v => charge v)
    (fun a _ h k v => bif Nat.beq k a.1 then h k (add v a.2)
      else Nat.add (charge v) (h a.1 a.2))

theorem accumulate_eq (A : Bag) (k : ℕ) (v : Pay) :
    accumulate A k v = fee (regroup k v A) := by
  induction A generalizing k v with
  | nil => rfl
  | cons a l ih =>
    change (bif Nat.beq k a.1 then accumulate l k (add v a.2)
      else Nat.add (charge v) (accumulate l a.1 a.2)) = _
    rw [regroup]
    cases Nat.beq k a.1 <;> simp only [Bool.cond_false, Bool.cond_true, ih]; rfl

def sumAll (L : List Bag) := accumulate (ordered 15 L).flatten 0 (0,0)
theorem sumAll_eq (L : List Bag) : sumAll L = total L := by
  rw [sumAll,accumulate_eq,ordered_eq]
  rfl

open Linnik2.Finch.Ore

/- The two signs give a difference of transformed tags. Its key is linear,
so each normalization step can reuse the two shorter input tags. -/
def reflectTag (j : Bool) (x : Tag) :=
  bif j then skew x 0 else strip x

def jointTag (j : Bool) (x y : Tag) :=
  strip (bif j then rotate (pairTag y x) else pairTag y x)

lemma jointTag_eq (j : Bool) (x y : Tag) :
    jointTag j x y = (reflectTag j x).minus (reflectTag j y) := by
  cases j <;> simp [jointTag,reflectTag,strip,skew,pairTag,slot,rotate,Tag.minus,Chord.minus]
  ring

def quickKey (x y : Tag) := combo (tint x) (tint y) (key x - key y).natAbs

lemma quickKey_eq (x y : Tag) : quickKey x y = serial (x.minus y) := by
  have hk : key x - key y = key (x.minus y) := by
    simp only [key,bits,Tag.minus,Chord.minus]
    ring
  have ht : Nat.add (tint x) (tint y) = tint (x.minus y) := by
    simp only [Tag.minus,tint,ink,Amp.add,Nat.add_eq,Nat.mul_eq]
    ring
  rw [quickKey,hk,combo,ht]
  rfl

def evenPart (x : ℤ) := x.natAbs % 2
def plausible (x y : Tag) :=
  Nat.beq (evenPart x.y) (evenPart y.y) && Nat.beq (evenPart x.z) (evenPart y.z) &&
  Int.beq' x.p.a y.p.a && Int.beq' x.q.a y.q.a &&
  Nat.beq x.b.a 0 && Nat.beq y.b.a 0 && Nat.beq x.d.a 0 && Nat.beq y.d.a 0

lemma plausible_eq (x y : Tag) :
    plausible x y = true ↔ (x.minus y).ready := by
  simp [plausible,evenPart,Tag.minus,Tag.ready,Chord.minus,Amp.add,Nat.beq_eq]
  omega

lemma half_eq (x y : Tag) (h : (x.minus y).ready) :
    (x.minus y).half = x.half.minus y.half := by
  simp only [Tag.half,Tag.minus,Chord.tail,Chord.minus,Amp.tail,Amp.add]
  simp only [Tag.ready,Tag.minus] at h
  rw [show (x.y-y.y)/2 = x.y/2-y.y/2 by omega,show (x.z-y.z)/2 = x.z/2-y.z/2 by omega]
  simp

def digest : ℕ → Tag → Tag → ℕ :=
  Nat.rec (motive := fun _ => Tag → Tag → ℕ) quickKey
    (fun _ h x y => bif plausible x y then h x.half y.half else quickKey x y)

lemma digest_eq (n : ℕ) (x y : Tag) : digest n x y = serial ((x.minus y).roll n) := by
  induction n generalizing x y with
  | zero => exact quickKey_eq x y
  | succ n ih =>
    change (bif plausible x y then digest n x.half y.half else quickKey x y) = _
    rw [Tag.roll]
    by_cases he : plausible x y = true
    · have h := (plausible_eq x y).mp he
      rw [he,Bool.cond_true,ih,Tag.step,ite_eq_left h,half_eq x y h]
    have hn := mt (plausible_eq x y).mpr he
    have hs : ∀ k, (x.minus y).roll k = x.minus y := by
      intro k
      induction k with
      | zero => rfl
      | succ k h => rw [Tag.roll,Tag.step,ite_eq_right hn,h]
    rw [Bool.eq_false_iff.mpr he,Bool.cond_false,quickKey_eq,Tag.step,ite_eq_right hn,hs]

def address (j : Bool) (x : Tag) := bif j then x.y+x.z else x.y-x.z

def zeroHint (j : Bool) (x y : Tag) :=
  Int.beq' (address j x) (address j y) && !(Int.beq' x.z y.z)

theorem zeroHint_eq (j : Bool) (x y : Tag) :
    zeroHint j x y = true ↔ (jointTag j x y).hush := by
  cases j <;> simp [zeroHint,address,jointTag,strip,slot,rotate,pairTag,Tag.minus,Tag.hush] <;> omega

def push (j : Bool) (x y : Tag) (v : Pay) : Bag :=
  bif zeroHint j x y then [] else [(digest 4 (reflectTag j x) (reflectTag j y),v)]

theorem push_eq (j : Bool) (x y : Tag) (v : Pay) :
    push j x y v = stash (jointTag j x y) v := by
  unfold push stash
  by_cases he : zeroHint j x y = true
  · rw [he,ite_eq_left ((zeroHint_eq ..).mp he)]
    rfl
  rw [Bool.eq_false_iff.mpr he,ite_eq_right (mt (zeroHint_eq ..).mpr he),Bool.cond_false,
    digest_eq,← jointTag_eq]
def directF (rev : Bool) (x y : Frame) (v : Pay) : Bag :=
  (bif same x y then push false x.u y.u v else []) ++
    factor rev (extraBit x y) v (fun w => bif inner x y then push true x.u y.u w else [])

def pairFee (d : Side) (x y : Frame) (v : Pay) : Bag :=
  match d with
  | .m => bif outer x y then push false x.u y.u v else []
  | .b => directF false x y v
  | .c => directF true x y v

theorem pairFee_eq (d : Side) (x y : Frame) (v : Pay) :
    pairFee d x y v = piece x y v .f d := by
  cases d <;> simp only [pairFee,directF,push_eq] <;> rfl

/- Push directly into the remaining rows. The equations with push and
coin below also preserve the original order of the entries. -/
def enter (j : Bool) (x y : Tag) (v : Pay) (A : List Bag) : List Bag :=
  bif zeroHint j x y then A else [(digest 4 (reflectTag j x) (reflectTag j y),v)] :: A

lemma enter_eq (j : Bool) (x y : Tag) (v : Pay) (A : List Bag) :
    enter j x y v A = (push j x y v).map (fun p => [p]) ++ A := by
  unfold enter push
  cases zeroHint j x y <;> rfl

def rowSecond (rev : Bool) (x y : Frame) (v : Pay) (A : List Bag) : List Bag :=
  bif inner x y then
    bif extraBit x y then
      bif rev then A else enter true x.u y.u (add v v) A
    else bif rev then enter true x.u y.u (flip v) A else enter true x.u y.u v A
  else A

def byRow (rev : Bool) (x y : Frame) (v : Pay) (A : List Bag) :=
  let W := rowSecond rev x y v A
  bif same x y then enter false x.u y.u v W else W

theorem rowSecond_eq (rev : Bool) (x y : Frame) (v : Pay) (A : List Bag) :
    rowSecond rev x y v A =
      (factor rev (extraBit x y) v (fun w => bif inner x y then push true x.u y.u w else [])).map
        (fun p => [p]) ++ A := by
  simp only [rowSecond,factor,enter_eq]
  cases inner x y <;> cases extraBit x y <;> cases rev <;> rfl

theorem byRow_eq (rev : Bool) (x y : Frame) (v : Pay) (A : List Bag) :
    byRow rev x y v A = (directF rev x y v).map (fun p => [p]) ++ A := by
  simp only [byRow,directF,enter_eq,rowSecond_eq,List.map_append,List.append_assoc]
  cases same x y <;> rfl

def postF (d : Side) (x y : Frame) (v : Pay) (A : List Bag) :=
  match d with
  | .m => bif outer x y then enter false x.u y.u v A else A
  | .b => byRow false x y v A
  | .c => byRow true x y v A

lemma postF_eq (d : Side) (x y : Frame) (v : Pay) (A : List Bag) :
    postF d x y v A = (pairFee d x y v).map (fun p => [p]) ++ A := by
  cases d <;> simp only [postF, pairFee, enter_eq, byRow_eq]
  cases outer x y <;> rfl

def postM (b : Bool) (x y : Frame) (v : Pay) (a : Bag) :=
  bif inner x y then a else
    bif extraBit x y then
      bif b then a else (straight x y,add v v) :: a
    else bif b then (straight x y,flip v) :: a else (straight x y,v) :: a

lemma postM_eq (b : Bool) (x y : Frame) (v : Pay) (a : Bag) :
    postM b x y v a = factor b (extraBit x y) v (rowM x y) ++ a := by
  simp only [postM,factor,rowM]
  cases inner x y <;> cases extraBit x y <;> cases b <;> rfl

def applyCoin (r : Aim) (d : Side) (n : ℕ) (x y : Frame) (l : Bag) : Bag :=
  let v := cross n x.v y.v
  match r,d with
  | .z,.m => l
  | .z,_ => bif same x y || outer x y then l else (straight x y,v) :: l
  | .m,.m => bif outer x y then l else (twist x y,v) :: l
  | .m,.b => postM false x y v l
  | .m,.c => postM true x y v l
  | .f,_ => coin r d n x y ++ l

lemma applyCoin_eq (r : Aim) (d : Side) (n : ℕ) (x y : Frame) (l : Bag) :
    applyCoin r d n x y l = coin r d n x y ++ l := by
  cases r <;> cases d <;> simp only [applyCoin,postM_eq,coin,piece,lost,mainM]
  all_goals cases same x y <;> cases outer x y <;> rfl

def applyRest (r : Aim) (d : Side) (n : ℕ) (u : Frame) : List Frame → Bag :=
  List.rec (motive := fun _ => Bag) [] (fun v _ h => applyCoin r d n u v h)

lemma applyRest_eq (r : Aim) (d : Side) (n : ℕ) (u : Frame) (L : List Frame) :
    applyRest r d n u L = L.flatMap (coin r d n u) := by
  induction L with
  | nil => rfl
  | cons y l ih =>
    change applyCoin r d n u y (applyRest r d n u l) = _
    rw [applyCoin_eq,ih,List.flatMap_cons]

def listF (d : Side) (n : ℕ) (x : Frame) (t : List Frame)
    (A : List Bag) : List Bag :=
  List.rec (motive := fun _ => List Bag) A
    (fun y _ acc => postF d x y (cross n x.v y.v) acc) t

theorem listF_eq (d : Side) (n : ℕ) (x : Frame) (t : List Frame) (A : List Bag) :
    listF d n x t A = runs .f d n x t ++ A := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    change postF d x y (cross n x.v y.v) (listF d n x t A) = _
    rw [postF_eq,ih,pairFee_eq]
    simp only [runs,List.flatMap_cons,List.map_append,List.append_assoc,coin]

def simpleFork (r : Aim) (d : Side) (n : ℕ) (u : Frame) :
    List Frame → Bag → List Bag → List Bag :=
  List.rec (motive := fun _ => Bag → List Bag → List Bag)
    (fun l acc => l::acc)
    (fun v t h l acc => bif sortBefore d u v then h (applyCoin r d n u v l) acc
      else l :: (applyRest r d n u (v::t)) :: acc)

theorem simpleFork_eq (r : Aim) (d : Side) (n : ℕ) (u : Frame)
    (t : List Frame) (l : Bag) (A : List Bag) :
    simpleFork r d n u t l A = fork r d n u t l ++ A := by
  induction t generalizing l with
  | nil => rfl
  | cons v t ih =>
    change (bif sortBefore d u v then simpleFork r d n u t (applyCoin r d n u v l) A
      else l :: (applyRest r d n u (v::t)) :: A) = _
    rw [ih,applyCoin_eq,applyRest_eq,fork]
    cases sortBefore d u v <;> rfl

def newRow (r : Aim) (d : Side) (n : ℕ) (u : Frame) (t : List Frame)
    (A : List Bag) : List Bag :=
  match r with
  | .f => listF d n u t A
  | _ => simpleFork r d n u t [] A

theorem newRow_eq (r : Aim) (d : Side) (n : ℕ) (u : Frame) (t : List Frame)
    (A : List Bag) : newRow r d n u t A = runs r d n u t ++ A := by
  cases r <;> simp only [newRow,listF_eq,simpleFork_eq,runs]

def newRows (r : Aim) (d : Side) (n : ℕ) (L H : List Frame) (A : List Bag) : List Bag :=
  List.rec (motive := fun _ => List Bag) A (fun u _ acc => newRow r d n u H acc) L

theorem newRows_eq (r : Aim) (d : Side) (n : ℕ) (L H : List Frame) (A : List Bag) :
    newRows r d n L H A = (L.flatMap (fun u => runs r d n u H)) ++ A := by
  induction L with
  | nil => rfl
  | cons u l ih =>
    change newRow r d n u H (newRows r d n l H A) = _
    rw [newRow_eq,ih,List.flatMap_cons,List.append_assoc]

open Finset GBLin.Alias.Carry

/- Expand a row of 28-bit digits into disjoint 72-bit lanes. One step
splits all equal length blocks at once. -/
lemma many_steps (f : ℕ → ℕ) (n : ℕ) : many f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [many]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

def deckAt (w n : ℕ) (f : ℕ → ℕ) :=
  many (fun i => Nat.shiftLeft (f i) (Nat.mul w i)) n

lemma deckAt_sum (w n : ℕ) (f : ℕ → ℕ) :
    deckAt w n f = ∑ i ∈ range n, f i * 2^(w*i) := by
  rw [deckAt,many_steps]
  exact sum_congr rfl fun i _ => Nat.shiftLeft_eq _ _

lemma deckAt_head (w n : ℕ) (f : ℕ → ℕ) :
    deckAt w (n+1) f = 2^w * deckAt w n (fun i => f (i+1)) + f 0 := by
  rw [deckAt_sum,deckAt_sum,sum_range_succ',mul_sum]
  simp only [mul_zero,pow_zero,mul_one]
  refine congrArg (· + f 0) (sum_congr rfl fun i _ => ?_)
  rw [mul_add,mul_one,pow_add]
  ring

lemma deckAt_bit (w n i k : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 2^w) (hk : k < w) :
    (deckAt w n f).testBit (w*i+k) = (decide (i<n) && (f i).testBit k) := by
  induction n generalizing f i with
  | zero => simp [deckAt_sum]
  | succ n ih =>
    rw [deckAt_head,Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases i with
    | zero => simp [hk]
    | succ i =>
      rw [mul_add,mul_one]
      have hu : ¬ w*i+w+k < w := by omega
      rw [ite_eq_right hu, show w*i+w+k-w = w*i+k by omega, ih _ _ (fun j => hf (j+1))]
      simp

lemma mask_deck {w d p : ℕ} (hd : p+d ≤ w) (hw : 0 < w)
    (n : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 2^w) :
    ((deckAt w n f >>> p) &&& deckAt w n (fun _ => 2^d-1)) =
      deckAt w n (fun j => (f j >>> p) % 2^d) := by
  have hpow : (2:ℕ)^d ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : ∀ _ : ℕ, 2^d-1 < (2:ℕ)^w := fun _ =>
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) hpow
  have hr : ∀ j, (f j >>> p) % 2^d < 2^w :=
    fun _ => lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpow
  apply Nat.eq_of_testBit_eq
  intro t
  let i := t / w
  let k := t % w
  have hk : k < w := Nat.mod_lt _ hw
  have eq : t = w*i+k := (Nat.div_add_mod _ _).symm
  rw [eq,Nat.testBit_and,Nat.testBit_shiftRight,deckAt_bit _ _ _ _ _ hm hk,
    deckAt_bit _ _ _ _ _ hr hk,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases h : k < d
  · rw [show p+(w*i+k) = w*i+(p+k) by omega,deckAt_bit w n i (p+k) f hf (by omega)]
    by_cases hq : i < n <;> simp [h,hq,Nat.testBit_shiftRight]
  simp [h]

lemma deck_interleave (p n : ℕ) (u v w : ℕ → ℕ)
    (h₀ : ∀ i < n, w (2*i) = u i) (h₁ : ∀ i < n, w (2*i+1) = v i) :
    deckAt (2*p) n u + (deckAt (2*p) n v <<< p) = deckAt p (2*n) w := by
  simp only [deckAt_sum,Nat.shiftLeft_eq,sum_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
      sum_range_succ,h₀ n (by omega),h₁ n (by omega)]
    have h := ih (fun i hi => h₀ i (by omega)) (fun i hi => h₁ i (by omega))
    rw [show p*(2*n+1) = 2*p*n+p by ring,show p*(2*n) = 2*p*n by ring,pow_add,← h]
    ring

def revIdx (back : Bool) (n i : ℕ) := bif back then n - 1 - i else i

def chunk (x m i : ℕ) := (x >>> (28*m*i)) % (2^(28*m) : ℕ)
def layer (back : Bool) (m n x : ℕ) :=
  deckAt (72*m) n (fun i => chunk x m (revIdx back n i))

lemma half_chunk (x m j : ℕ) :
    chunk x (2*m) j % 2^(28*m) = chunk x m (2*j) := by
  unfold chunk
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow (2:ℕ) (show 28*m ≤ 28*(2*m) by omega))]
  congr 2
  ring

lemma whole_chunk (x m j : ℕ) :
    (chunk x (2*m) j >>> (28*m)) % 2^(28*m) = chunk x m (2*j+1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [chunk,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : k < 28*m
  · simp [h, show 28*m+k < 28*(2*m) by omega,
      show 28*(2*m)*j+(28*m+k) = 28*m*(2*j+1)+k by ring]
  simp [h]

def separate (back : Bool) (m n y : ℕ) : ℕ :=
  let M := deckAt (Nat.mul 144 m) n (fun _ => Nat.sub (Nat.shiftLeft 1 (Nat.mul 28 m)) 1)
  let a := Nat.land y M
  let b := Nat.land (Nat.shiftRight y (Nat.mul 28 m)) M
  bif back then Nat.add b (Nat.shiftLeft a (Nat.mul 72 m))
    else Nat.add a (Nat.shiftLeft b (Nat.mul 72 m))

lemma separate_eq (back : Bool) (m n x : ℕ) (hm : 0 < m) :
    separate back m n (layer back (2*m) n x) = layer back m (2*n) x := by
  let f := fun j => chunk x (2*m) (revIdx back n j)
  have hf : ∀ j, f j < 2^(144*m) := fun j => lt_of_lt_of_le
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  have h₀ := mask_deck (w:=144*m) (p:=0) (d:=28*m) (by omega) (by omega) n f hf
  have h₁ := mask_deck (w:=144*m) (p:=28*m) (d:=28*m) (by omega) (by omega) n f hf
  simp only [Nat.shiftRight_zero] at h₀
  have eq : layer back (2*m) n x = deckAt (144*m) n f := by
    unfold layer f
    rw [show 72*(2*m) = 144*m by ring]
  rw [eq]
  have hp : Nat.shiftLeft 1 (Nat.mul 28 m) = 2^(28*m) := by
    change 1 <<< (28*m) = (2:ℕ)^(28*m)
    rw [Nat.shiftLeft_eq,one_mul]
  change (1:ℕ) <<< (28*m) = _ at hp
  simp only [separate,hp,Nat.land_eq,Nat.shiftRight_eq',Nat.shiftLeft_eq',Nat.sub_eq,Nat.add_eq,Nat.mul_eq]
  rw [h₀,h₁]
  unfold layer
  rw [show 144*m = 2*(72*m) by ring]
  unfold f
  cases back with
  | false =>
    exact deck_interleave _ _ _ _ _ (fun i _ => (half_chunk x m i).symm)
      (fun i _ => (whole_chunk x m i).symm)
  | true =>
    apply deck_interleave
    · intro i hi
      change chunk x m (2*n-1-2*i) = (chunk x (2*m) (n-1-i) >>> (28*m)) % 2^(28*m)
      rw [whole_chunk,show 2*n-1-2*i = 2*(n-1-i)+1 by omega]
    intro i hi
    change chunk x m (2*n-1-(2*i+1)) = chunk x (2*m) (n-1-i) % 2^(28*m)
    rw [half_chunk,show 2*n-1-(2*i+1) = 2*(n-1-i) by omega]

def separated (b : Bool) (x : ℕ) :=
  separate b 1 128 (separate b 2 64 (separate b 4 32 (separate b 8 16
    (separate b 16 8 (separate b 32 4 (separate b 64 2 (separate b 128 1
      (Nat.mod x (Nat.shiftLeft 1 7168)))))))))

theorem separated_eq (b : Bool) (x : ℕ) : separated b x = layer b 1 256 x := by
  have hu (t : ℕ) : Nat.mod x (Nat.shiftLeft 1 (28*t)) = layer b t 1 x := by
    cases b <;> simp [layer,deckAt_sum,revIdx,chunk,Nat.shiftLeft_eq] <;> rfl
  have h : Nat.mod x (Nat.shiftLeft 1 7168) = layer b 256 1 x := hu 256
  rw [separated,h,separate_eq b 128 1 x (by decide),separate_eq b 64 2 x (by decide),
    separate_eq b 32 4 x (by decide),separate_eq b 16 8 x (by decide),
    separate_eq b 8 16 x (by decide),separate_eq b 4 32 x (by decide),
    separate_eq b 2 64 x (by decide),separate_eq b 1 128 x (by decide)]

theorem layer_small (b : Bool) (x n : ℕ) :
    layer b 1 n x = ∑ i ∈ range n, digit x i * 2^(72*revIdx b n i) := by
  have e (j : ℕ) : chunk x 1 j = digit x j := rfl
  rw [layer,deckAt_sum]
  cases b with
  | false => simp only [e,revIdx,Bool.cond_false,mul_one]
  | true =>
    simp only [e,revIdx,Bool.cond_true,mul_one]
    rw [←sum_range_reflect (fun i => digit x (n-1-i)*2^(72*i)) n]
    exact sum_congr rfl fun i hi => by
      have hi' := mem_range.mp hi
      rw [show n-1-(n-1-i) = i by omega]

theorem digit_truncated (x n i : ℕ) :
    digit (x % 2^(28*n)) i = if i<n then digit x i else 0 := by
  have e (t : ℕ) : digit t i = (t >>> (28*i)) % (2^28:ℕ) := rfl
  rw [e,e]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  split
  · rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    by_cases hk : k < 28
    · simp [hk, show 28*i+k < 28*n by omega]
    simp [hk]
  simp [show ¬28*i+k < 28*n by omega]

theorem separated_sum (b : Bool) (x n : ℕ) (hn : n ≤ 256) :
    separated b (x % 2^(28*n)) = ∑ i ∈ range n, digit x i * 2^(72*revIdx b 256 i) := by
  rw [separated_eq,layer_small]
  trans ∑ i ∈ range n, digit (x % 2^(28*n)) i * 2^(72*revIdx b 256 i)
  · symm
    apply sum_subset (range_mono hn)
    intro i _ hi
    simp [digit_truncated,show ¬ i < n by simpa using hi]
  exact sum_congr rfl fun i hi => by rw [digit_truncated,ite_eq_left (mem_range.mp hi)]

def forward (n x : ℕ) := separated false (Nat.mod x (Nat.shiftLeft 1 (Nat.mul 28 n)))
def backward (n x : ℕ) :=
  Nat.shiftRight (separated true (Nat.mod x (Nat.shiftLeft 1 (Nat.mul 28 n))))
    (Nat.mul 72 (Nat.sub 256 n))

lemma forward_eq (x n : ℕ) (hn : n ≤ 256) : forward n x = fwd n x := by
  change separated false (x % (1 <<< (28*n))) = _
  rw [Nat.shiftLeft_eq,one_mul,separated_sum _ _ _ hn, fwd,many_steps]
  exact sum_congr rfl fun i _ => (Nat.shiftLeft_eq (digit x i) (72*i)).symm

lemma backward_eq (x n : ℕ) (hn : n ≤ 256) : backward n x = rev n x := by
  change separated true (x % (1 <<< (28*n))) >>> (72*(256-n)) = _
  rw [Nat.shiftLeft_eq,one_mul,separated_sum _ _ _ hn]
  suffices (∑ i ∈ range n, digit x i * 2^(72*revIdx true 256 i)) =
      rev n x <<< (72*(256-n)) by
    rw [this,Nat.shiftLeft_shiftRight]
  rw [rev,many_steps,Nat.shiftLeft_eq,sum_mul]
  apply sum_congr rfl
  intro i h
  have hi := mem_range.mp h
  change digit x i * 2^(72*(256-1-i)) = ((digit x i) <<< (72*(n-1-i))) * 2^(72*(256-n))
  rw [Nat.shiftLeft_eq,mul_assoc,← pow_add]
  congr 2
  omega

/- Reduction modulo 2^72 - 1 sums the expanded digits, since their total
for 256 or fewer entries is smaller than the modulus. -/
def ring72 := (2:ℕ)^72-1

theorem lane_eq (n x : ℕ) : Nat.ModEq ring72 (fwd n x) (many (digit x) n) := by
  rw [fwd,many_steps,many_steps]
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    refine ih.add ?_
    change Nat.ModEq ring72 ((digit x n) <<< (72*n)) (digit x n)
    rw [Nat.shiftLeft_eq,pow_mul]
    have h : Nat.ModEq ring72 (2^72) 1 := by decide +kernel
    simpa using (h.pow n).mul_left (digit x n)

theorem lane_small (n x : ℕ) (hn : n ≤ 256) : many (digit x) n < ring72 := by
  rw [many_steps]
  calc
    _ ≤ ∑ _i ∈ range n, radix := by
      apply sum_le_sum
      exact fun i _ => (Nat.mod_lt _ (by decide : 0 < radix)).le
    _ = n * radix := by simp
    _ ≤ 256 * radix := Nat.mul_le_mul_right _ hn
    _ < ring72 := by decide +kernel

def quickPack (n x : ℕ) : Packed :=
  bif Nat.ble n 256 then
    ⟨forward n x, backward n x, Nat.mul offset (Nat.mod (forward n x) ring72)⟩
  else encode n x

lemma quickPack_eq (n x : ℕ) : quickPack n x = encode n x := by
  by_cases hn : n ≤ 256
  · have h := lane_eq n x
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt (lane_small n x hn)] at h
    rw [quickPack,Nat.ble_eq.mpr hn,Bool.cond_true, forward_eq _ _ hn,backward_eq _ _ hn]
    change Packed.mk _ _ (Nat.mul offset (fwd n x % ring72)) = _
    rw [h]
    rfl
  rw [quickPack,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hn)]
  rfl

def quickFrame (n z : ℕ) (t : Seed) :=
  {frame n z t with v := quickPack n t.data}

def quickRows (n : ℕ) (l : Stripe) := l.data.map (quickFrame n l.z)

lemma quickRows_eq (n : ℕ) (l : Stripe) : quickRows n l = l.fr n := by
  have he : quickFrame n l.z = frame n l.z := by
    funext t
    simp only [quickFrame,quickPack_eq,frame]
  rw [quickRows,he]
  rfl

def newArea (r : Aim) (d : Side) (n : ℕ) (l h : Stripe) (A : List Bag) :=
  newRows r d n (quickRows n l) (quickRows n h) A
theorem newArea_eq (r : Aim) (d : Side) (n : ℕ) (l h : Stripe) (A : List Bag) :
    newArea r d n l h A = area r d n l h ++ A := by
  rw [newArea,quickRows_eq,quickRows_eq]
  exact newRows_eq ..

/- Apply the slot filter inside the two traversals of the book. This avoids
constructing the entire list of jobs for each individual slot. -/
def pick (test : ℕ → Bool) (s : Classify) (r : Aim) (d : Side)
    (n : ℕ) (l : Stripe) (H : List Stripe) (A : List Bag) : List Bag :=
  List.rec (motive := fun _ => List Bag) A
    (fun h _ acc => bif test (s (classifyGap r l h)) then newArea r d n l h acc else acc) H

def groupAt (test : ℕ → Bool) (s : Classify) (r : Aim) (d : Side)
    (n : ℕ) (L H : List Stripe) (A : List Bag) : List Bag :=
  List.rec (motive := fun _ => List Bag) A (fun l _ acc => pick test s r d n l H acc) L

def collect (test : ℕ → Bool) (s : Classify) (r : Aim) (d : Side)
    (L : List Block) (A : List Bag) : List Bag :=
  List.rec (motive := fun _ => List Bag) A
    (fun l _ acc => groupAt test s r d l.dim l.data l.data acc) L

variable (test : ℕ → Bool) (s : Classify) (r : Aim) (d : Side)
variable (n : ℕ) (l : Stripe) (L H : List Stripe) (A : List Bag)

theorem pick_eq : pick test s r d n l H A = portion test (sections s r d n l H) ++ A := by
  induction H with
  | nil => rfl
  | cons h t ih =>
    change (bif test (s (classifyGap r l h)) then newArea r d n l h (pick test s r d n l t A)
      else pick test s r d n l t A) = _
    rw [newArea_eq,ih]
    simp only [sections, List.map_cons,portion, List.flatMap_cons]
    cases test (s (classifyGap r l h)) <;> simp

theorem portion_append (v w : List Job) : portion test (v ++ w) = portion test v ++ portion test w :=
  List.flatMap_append

theorem groupAt_eq : groupAt test s r d n L H A = portion test (groups s r d n L H) ++ A := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    change pick test s r d n x H (groupAt test s r d n t H A) = _
    rw [pick_eq,ih]
    simp only [groups,List.flatMap_cons,portion_append,List.append_assoc]

theorem collect_eq (D : List Block) :
    collect test s r d D A = portion test (blocks s r d D) ++ A := by
  induction D with
  | nil => rfl
  | cons x t ih =>
    change groupAt test s r d x.dim x.data x.data (collect test s r d t A) = _
    rw [groupAt_eq,ih]
    simp only [blocks,List.flatMap_cons,portion_append,List.append_assoc]

def takeDue (D : Book) (k t : ℕ) (r : Aim) (s : Classify) (test : ℕ → Bool) :=
  let P := collect test s r .c D.c []
  let Q := collect test s r .b D.b P
  let M := collect test s r .m D.m Q
  let Y := bif test (s 1) then (tailFee k t r).drop 8 :: M else M
  bif test (s 0) then (tailFee k t r).take 8 :: Y else Y

theorem takeDue_eq (D : Book) (k t : ℕ) :
    takeDue D k t r s test = portion test (jobs D k t s r) := by
  simp only [takeDue, collect_eq, jobs,List.append_nil]
  change _ = (bif test (s 0) then [(tailFee k t r).take 8] else []) ++
    ((bif test (s 1) then [(tailFee k t r).drop 8] else []) ++
      portion test (blocks s r .m D.m ++ blocks s r .b D.b ++ blocks s r .c D.c))
  rw [portion_append,portion_append,List.append_assoc]
  cases test (s 0) <;> cases test (s 1) <;> rfl

theorem dueAt_eq (D : Book) (k t : ℕ) (R : Aim) (S : Slots) (i : ℕ) :
    dueAt D k t R S i = sumAll (takeDue D k t R S.get (Nat.beq i)) := by
  rw [sumAll_eq, takeDue_eq]
  rfl

theorem dueLast_eq (D : Book) (k t : ℕ) (R : Aim) (S : Slots) :
    dueLast D k t R S = sumAll (takeDue D k t R S.get (Nat.ble S.count)) := by
  rw [sumAll_eq, takeDue_eq]
  rfl

end
end Linnik2.Finch.Melia.Pyrus.FastCheck
