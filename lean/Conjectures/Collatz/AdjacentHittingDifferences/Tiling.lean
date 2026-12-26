import Conjectures.Collatz.AdjacentHittingDifferences.Trace

-- HighStripe
section
namespace FirstStops.High
open Pack

def blanket (w n : Nat) := (1 <<< (w*n))-1

theorem blanket_yes {w n i : Nat} (hi : i<n) : cell w (blanket w n) i=2^w-1 := by
  have h : cell w (clip w n (blanket w (i+1))) i=cell w (blanket w (i+1)) i :=
    clipped _ hi
  have e : cell w (blanket w (i+1)) i=2^w-1 := by
    rw [blanket,single_shift,Nat.mul_succ,Nat.pow_add,cell,Nat.mul_comm (2^(w*i))]
    have hp : 0<2^(w*i) := Nat.pow_pos (by decide)
    have hq : 0<2^w := Nat.pow_pos (by decide)
    rw [show 2^w*2^(w*i)-1 = 2^(w*i)-1+2^(w*i)*(2^w-1) by
          rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm (2^w)]
          have := Nat.mul_le_mul_left (2^(w*i)) hq
          rw [Nat.mul_one] at this
          omega,
        Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega),Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]
  change cell w (blanket w (i+1) &&& blanket w n) i=_ at h
  rw [cell_and,e,Nat.and_comm,Nat.and_two_pow_sub_one_of_lt_two_pow (cell_fit _ _ _)] at h
  exact h

theorem blanket_no {w n i : Nat} (hi : n≤i) : cell w (blanket w n) i=0 := by
  have h : Fit w n (blanket w n) := by
    rw [Fit,blanket,single_shift]
    exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  exact h.empty hi

theorem nested {m j : Nat} (w x i : Nat) (h : j<m) :
    cell w x (m*i+j)=cell w (cell (w*m) x i) j := by
  rw [Nat.add_comm,← cell_shr,← Nat.mul_assoc w m i]
  rw [← clipped (x >>> (w*m*i)) h]
  simp only [clip_eq,cell,Nat.shiftRight_eq_div_pow]

def stripe (w s n : Nat) := blanket w s * repeatUnit (w*(6*s)) n

theorem stripe_at {w s n i j : Nat} (hw : 0<w) (hs : 0<s) (hi : i<n) (hj : j<6*s) :
    cell w (stripe w s n) (6*s*i+j)=cell w (blanket w s) j := by
  have h : blanket w s < 2^(w*(6*s)) := by
    rw [blanket,single_shift]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  rw [stripe,nested w _ _ hj,cell_repeat (Nat.mul_pos hw (by omega)) hi _ h]

def pairUp (w s n x : Nat) :=
  let p := stripe w s n
  (x &&& p) ||| ((x >>> (w*(2*s))) &&& (p <<< (w*s)))

theorem first_half {w s n i j : Nat} (hw : 0<w) (hi : i<n) (hj : j<s) (x : Nat) :
    cell w (pairUp w s n x) (6*s*i+j)=cell w x (6*s*i+j) := by
  have hs : 0<s := by omega
  have e : cell w (stripe w s n <<< (w*s)) (6*s*i+j)=0 := by
    cases i with
    | zero => simp only [Nat.mul_zero,Nat.zero_add,cell_shl_low hj]
    | succ i =>
      rw [Nat.mul_succ,show 6*s*i+6*s+j=s+(6*s*i+(5*s+j)) by omega,
        cell_hi,stripe_at hw hs (by omega) (by omega),blanket_no (by omega)]
  unfold pairUp
  rw [cell_or,cell_and,cell_and,e,Nat.and_zero,Nat.or_zero,stripe_at hw hs hi (by omega),
    blanket_yes hj,Nat.and_two_pow_sub_one_of_lt_two_pow (cell_fit _ _ _)]

theorem next_half {w s n i j : Nat} (hw : 0<w) (hi : i<n) (hj : j<s) (x : Nat) :
    cell w (pairUp w s n x) (6*s*i+(s+j))=cell w x (6*s*i+(3*s+j)) := by
  have hs : 0<s := by omega
  unfold pairUp
  rw [cell_or,cell_and,cell_and,stripe_at hw hs hi (by omega),blanket_no (by omega),
    Nat.and_zero,Nat.zero_or,show 6*s*i+(s+j)=s+(6*s*i+j) by omega,cell_hi,
    stripe_at hw hs hi (by omega),blanket_yes hj,Nat.and_two_pow_sub_one_of_lt_two_pow
    (cell_fit _ _ _),cell_shr,show s+(6*s*i+j)+2*s=6*s*i+(3*s+j) by omega]

end FirstStops.High
end

-- HighSkim
section
namespace FirstStops.High
open Pack

/-- Keep every third cell. In a block of 3s cells, the first s have settled. -/
def sweep (w L x : Nat) : Nat → Nat
 | 0 => x
 | k+1 => pairUp w (1 <<< k) (1 <<< (L-(k+1))) (sweep w L x k)

theorem sweep_ok {w L k : Nat} (hw : 0<w) (hk : k≤L) (x i j : Nat)
    (hi : i<2^(L-k)) (hj : j<2^k) :
    cell w (sweep w L x k) (3*2^k*i+j)=cell w x (3*(2^k*i+j)) := by
  induction k generalizing i j with
  | zero =>
    rw [Nat.pow_zero] at hj
    simp [sweep,show j=0 by omega]
  | succ k ih =>
    have h : 2*i+1<2^(L-k) := by
      rw [show L-k=L-(k+1)+1 by omega,Nat.pow_succ]
      omega
    rw [sweep,single_shift,single_shift,Nat.pow_succ',← Nat.mul_assoc (3:Nat),
      show 3*2=6 by decide]
    rw [Nat.pow_succ'] at hj
    by_cases e : j<2^k
    · rw [first_half hw hi e,
        show 6*2^k*i=3*2^k*(2*i) by rw [show 6=3*2 by decide];ac_rfl,
        ih (by omega) _ _ (by omega) e]
      ac_rfl
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2^k≤j)
      rw [next_half hw hi (by omega : u<2^k),
          show 6*2^k*i+(3*2^k+u)=3*2^k*(2*i+1)+u by
            rw [Nat.mul_add (3*2^k),Nat.mul_one,show 6=3*2 by decide];ac_rfl,
          ih (by omega) _ _ h (by omega)]
      rw [Nat.mul_add (2^k),Nat.mul_one]
      ac_rfl

def triple (w n x : Nat) := paste w n x (paste w n x x)

theorem triple_at {w n x i : Nat} (hx : Fit w n x) (hi : i<3*n) :
    cell w (triple w n x) i=cell w x (i % n) := by
  unfold triple
  by_cases h : i<n
  · rw [paste_in _ _ _ h,Nat.mod_eq_of_lt h]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤i)
  rw [paste_out _ _ hx,Nat.add_mod_left]
  by_cases g : j<n
  · rw [paste_in _ _ _ g,Nat.mod_eq_of_lt g]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
  rw [paste_out _ _ hx,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

def skim (w L x : Nat) :=
  let n := 1 <<< L
  clip w n (sweep w L (triple w n x) L)

theorem skim_at {w L x i : Nat} (hw : 0<w) (hx : Fit w (2^L) x) (hi : i<2^L) :
    cell w (skim w L x) i=cell w x ((3*i) % 2^L) := by
  unfold skim
  rw [single_shift,clipped _ hi]
  have e := sweep_ok hw (Nat.le_refl L) (triple w (2^L) x) 0 i (by simp) hi
  simp only [Nat.mul_zero,Nat.zero_add] at e
  rw [e,triple_at hx (by omega)]

def shiftRows (w L x : Nat) : Nat → Nat
 | 0 => x
 | u+1 => skim w L (shiftRows w L x u)

theorem rows_fit {w L x : Nat} (hx : Fit w (2^L) x) (u : Nat) :
    Fit w (2^L) (shiftRows w L x u) := by
  cases u with
  | zero => exact hx
  | succ u =>
    rw [shiftRows,skim,single_shift]
    exact clip_fit _ _ _

theorem shiftRows_at {w L x i : Nat} (hw : 0<w) (hx : Fit w (2^L) x) (u : Nat)
    (hi : i<2^L) : cell w (shiftRows w L x u) i=cell w x (3^u*i % 2^L) := by
  induction u generalizing i with
  | zero => simp [shiftRows,Nat.mod_eq_of_lt hi]
  | succ u ih =>
    rw [shiftRows,skim_at hw (rows_fit hx u) hi,ih (Nat.mod_lt _ (Nat.pow_pos (by decide))),
      Nat.mul_mod_mod,Nat.pow_succ,Nat.mul_assoc]

end FirstStops.High
end

-- HighArrange
section
namespace FirstStops.High
open Pack

theorem period_inverse {n s : Nat} (pn : 1<n) (hs : 3*s % n=1) (u y : Nat) :
    (3^u*(y*s^u)) % n=y % n := by
  rw [show 3^u*(y*s^u)=(3*s)^u*y by rw [Nat.mul_pow]; ac_rfl, Nat.mul_mod,
    Nat.pow_mod,hs,Nat.one_pow,Nat.mod_eq_of_lt pn,Nat.one_mul,Nat.mod_mod]

def position (u y : Nat) := y*10923^u % 32768

theorem position_ok (u y j : Nat) :
    3^u*((j+position u y) % 32768) % 32768=(y+3^u*j) % 32768 := by
  unfold position
  rw [Nat.mul_mod_mod,Nat.mul_add,Nat.add_mod,Nat.mul_mod_mod,
    period_inverse (by decide) (by decide),Nat.add_comm,← Nat.add_mod]

def arranged (pool e : Nat) := triple 16 32768 (shiftRows 16 15 pool e)
def forceNat (x : Nat) (f : Nat → Nat) : Nat := Nat.casesOn x (f 0) (fun k => f (k+1))

theorem forceNat_eq (x : Nat) (f : Nat → Nat) : forceNat x f=f x := by
  cases x <;> rfl

def readCols (pool e y : Nat) := forceNat e (arranged pool) >>> (16 * position e y)

theorem readCols_ok {pool j : Nat} (hp : SoundHigh 0 32768 pool) (e y : Nat)
    (hj : j<32780) :
    cell 16 (readCols pool e y) j=cell 16 pool ((y+3^e*j) % 32768) := by
  have h : Fit 16 (2^15) pool := hp.fit
  have g : position e y<32768 := Nat.mod_lt _ (by decide)
  rw [readCols,cell_shr,forceNat_eq,arranged,triple_at (rows_fit h e) (by omega),
      shiftRows_at (by decide) h _ (Nat.mod_lt _ (by decide))]
  exact congrArg (cell 16 pool) (position_ok e y j)

def ticks := repeatUnit 16 32780

theorem tick_fit : Fit 16 32780 ticks := by
  simpa only [ticks,Nat.one_mul] using
    (repeat_fit (n:=32780) (w:=16) (v:=1) (by decide) (by decide))

theorem tick_at {i : Nat} (hi : i<32780) : cell 16 ticks i=1 :=
  cell_unit (by decide) hi

def testCols (pool e y B : Nat) :=
  if 32767≤B then ticks
  else ((readCols pool e y+(B+1)*ticks) >>> 15) &&& ticks

theorem testCols_fit (pool e y B : Nat) : Fit 16 32780 (testCols pool e y B) := by
  unfold testCols
  split
  · exact tick_fit
  · exact Nat.lt_of_le_of_lt Nat.and_le_right tick_fit

theorem testCols_ok {pool j : Nat} (hp : SoundHigh 0 32768 pool) (e y B : Nat)
    (hj : j<32780) :
    cell 16 (testCols pool e y B) j =
      if 32768≤cell 16 pool ((y+3^e*j) % 32768)+(B+1) then 1 else 0 := by
  unfold testCols
  split
  · rw [tick_at hj,ite_eq_left (by omega)]
  rename_i hB
  have safe (i : Nat) (hi : i<32780) : cell 16 (readCols pool e y) i≤32767 := by
    rw [readCols_ok hp e y hi]
    have q := (hp.bound ((y+3^e*i) % 32768) (Nat.mod_lt _ (by decide))).1
    exact q
  have line (i : Nat) (hi : i<32780) : cell 16 ((B+1)*ticks) i=B+1 :=
    cell_repeat (by decide) hi (B+1) (by omega)
  have g := low_add (w:=16) (n:=32780) (x:=readCols pool e y) (y:=(B+1)*ticks)
    (fun i hi => by rw [line i hi]; have := safe i hi; omega) j hj
  rw [cell_and,tick_at hj,top_bit (w:=15),g,line _ hj,← readCols_ok hp _ _ hj]
  have := safe j hj
  split <;> omega

end FirstStops.High
end

-- HighGrid
section
namespace FirstStops.High
open Pack

structure Window where
  small : Nat
  pool : Nat
  u : Nat
  V : Nat

namespace Window
variable (f : Window)

structure Valid : Prop where
  low : SoundLow 0 2048 f.small
  high : SoundHigh 0 32768 f.pool

def flags (a : Nat) := mark f.small f.pool f.V (3^f.u*a)

def row (i : Nat) : Nat :=
  let a := 3^f.u*i
  let r := a % 2048
  let word := dex 64 f.small r
  if f.V≤lowG word*16 then 0
  else
    let y := lowB word+lowS word*(a/2048)
    testCols f.pool (f.u+lowU word) y (key f.V r word)

theorem row_fit (i : Nat) : Fit 16 32780 (f.row i) := by
  unfold row
  dsimp only
  split
  · exact fit_zero _ _
  · exact testCols_fit _ _ _ _

theorem row_at (h : f.Valid) (i j : Nat) (hj : j<32780) :
    cell 16 (f.row i) j = f.flags (i+2048*j) := by
  let a := 3^f.u*i
  let r := a % 2048
  let word := dex 64 f.small r
  have e : Word11 r word := by
    have g := h.low.valid r (Nat.mod_lt _ (by decide))
    rwa [Nat.zero_add] at g
  have ha : 3^f.u*(i+2048*j) = a+2048*(3^f.u*j) := by
    unfold a
    rw [Nat.mul_add]
    ac_rfl
  have he : lowB word+lowS word*(a/2048+3^f.u*j) =
      (lowB word+lowS word*(a/2048))+3^(f.u+lowU word)*j := by
    rw [Nat.mul_add,← Nat.add_assoc,Nat.pow_add,Nat.mul_comm (3^f.u) (3^lowU word),
      Nat.mul_assoc (3^lowU word),e.count,e.slope]
  unfold flags mark
  rw [ha,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide)]
  change _ = if f.V≤lowG word*16 then 0 else if 32768≤cell 16 f.pool
    ((lowB word+lowS word*(a/2048+3^f.u*j)) % 32768)+(key f.V r word+1) then 1 else 0
  rw [he]
  by_cases hv : f.V≤lowG word*16
  · have z : f.row i=0 := ite_eq_left hv
    rw [z,ite_eq_left hv]
    simp [cell]
  · have z : f.row i=testCols f.pool (f.u+lowU word) (lowB word+lowS word*(a/2048))
        (key f.V r word) := ite_eq_right hv
    rw [z,ite_eq_right hv,testCols_ok h.high _ _ _ hj]

end Window

def span (g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => span g a j+g (a+j)

theorem span_add (g : Nat → Nat) (a m n : Nat) :
    span g a (m+n) = span g a m + span g (a+m) n := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [← Nat.add_assoc,span,ih,span,Nat.add_assoc a m n,Nat.add_assoc]

theorem span_mono {g : Nat → Nat} {a n m : Nat} (h : n≤m) :
    span g a n ≤ span g a m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [span_add]
  exact Nat.le_add_right _ _

theorem span_le {g : Nat → Nat} (h : ∀ i, g i≤1) (a n : Nat) : span g a n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [span];exact Nat.add_le_add ih (h _)

namespace Window
variable (f : Window)

def block (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => block a n + f.row (a+n)

theorem flag_le (i : Nat) : f.flags i≤1 := mark_le _ _ _ _

theorem block_ok (h : f.Valid) (a n : Nat) (hn : n≤32) :
    Fit 16 32780 (f.block a n) ∧ ∀ j, j<32780 →
      cell 16 (f.block a n) j=span f.flags (a+2048*j) n := by
  induction n with
  | zero =>
    exact ⟨fit_zero _ _,fun _ _ => by simp [block,cell,span]⟩
  | succ n ih =>
    obtain ⟨fit,eval⟩ := ih (by omega)
    have s := pack_add fit (f.row_fit (a+n)) (fun j hj => by
      rw [eval j hj,f.row_at h _ _ hj]
      have := span_le f.flag_le (a+2048*j) n
      have := f.flag_le (a+n+2048*j)
      omega)
    refine ⟨s.1,?_⟩
    intro j hj
    rw [block,s.2 _ hj,eval _ hj,f.row_at h _ _ hj,span,Nat.add_right_comm a _ n]

end Window
end FirstStops.High
end

-- HighSegments
section
namespace FirstStops.High
open Pack

def order (a : Nat) := (32780*a) % 2097919

theorem order_ok (a : Nat) : order a<2097919 := Nat.mod_lt _ (by decide)

theorem order_full {i : Nat} (hi : i<2097919) : order (64*i)=i := by
  unfold order
  rw [show 32780*(64*i)=i+2097919*i by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem order_index (a : Nat) :
    order a=32780*(a % 2097919 % 64)+(a % 2097919)/64 := by
  have h : 32780*(a % 2097919 % 64)+(a % 2097919)/64<2097919 := by omega
  rw [order,← Nat.mul_mod_mod,
    show 32780*(a % 2097919)=32780*(a % 2097919 % 64)+(a % 2097919)/64+
      2097919*((a % 2097919)/64) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem order_sum (a t : Nat) : order (a+t)=(order a+order t) % 2097919 := by
  rw [order,order,order,Nat.mul_add,Nat.add_mod]

namespace Window
variable (f : Window)

def segment : Nat → Nat → Nat
  | 0,i => f.block (32*i) 32
  | k+1,i =>
    paste 16 (32780*(1 <<< k)) (segment k i) (segment k (i+(1 <<< k)))

theorem segment_ok (h : f.Valid) (k i : Nat) :
    Fit 16 (32780*2^k) (f.segment k i) ∧
    ∀ b, b<2^k → ∀ j, j<32780 →
      cell 16 (f.segment k i) (32780*b+j) = span f.flags (32*(i+b+64*j)) 32 := by
  induction k generalizing i with
  | zero =>
    obtain ⟨e,p⟩ := f.block_ok h (32*i) 32 (by decide)
    rw [Nat.pow_zero,Nat.mul_one,segment]
    refine ⟨e,?_⟩
    intro b hb j hj
    rw [show b=0 by omega, Nat.mul_zero,Nat.zero_add,p _ hj,
      show 32*(i+0+64*j)=32*i+2048*j by omega]
  | succ k ih =>
    obtain ⟨e,p⟩ := ih i
    obtain ⟨d,q⟩ := ih (i+2^k)
    rw [segment,single_shift,Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    refine ⟨e.paste_fit d,?_⟩
    intro b hb j hj
    by_cases he : b<2^k
    · rw [paste_in _ _ _ (by omega : 32780*b+j<32780*2^k),p _ he _ hj]
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2^k≤b)
      rw [Nat.mul_add 32780 (2^k),Nat.add_assoc (32780*2^k),paste_out _ _ e,
        q u (by omega) _ hj,← Nat.add_assoc i]

def start := clip 16 2097919 (f.segment 6 0)
def blockSum (a : Nat) := span f.flags (32*(a % 2097919)) 32

theorem block_le (a : Nat) : f.blockSum a≤32 := span_le f.flag_le _ _

theorem start_at (h : f.Valid) (a : Nat) :
    cell 16 f.start (order a)=f.blockSum a := by
  have e := (f.segment_ok h 6 0).2 (a % 2097919 % 64) (by omega)
    (a % 2097919/64) (by omega)
  rw [Nat.zero_add,Nat.mod_add_div] at e
  rw [start,clipped _ (order_ok a),order_index]
  exact e

end Window
end FirstStops.High
end

-- HighRoll
section
namespace FirstStops.High
open Pack

def turn (x t : Nat) :=
  let s := order t
  clip 16 2097919 ((x >>> (16*s)) ||| (x <<< (16*(2097919-s))))

theorem turn_at {x : Nat} (hx : Fit 16 2097919 x) (a t : Nat) :
    cell 16 (turn x t) (order a) = cell 16 x (order (a+t)) := by
  have h := order_ok a
  have g := order_ok t
  unfold turn
  rw [clipped _ h,cell_or,cell_shr,order_sum]
  by_cases e : order a+order t<2097919
  · rw [Nat.mod_eq_of_lt e,cell_shl_low (by omega : order a<2097919-order t),Nat.or_zero]
  · have he : order a = 2097919-order t+(order a+order t-2097919) := by omega
    have hh := cell_hi 16 x (2097919-order t) (order a+order t-2097919)
    rw [← he] at hh
    rw [hx.empty (by omega),Nat.zero_or,hh,
      show (order a+order t) % 2097919=order a+order t-2097919 by omega]

namespace Window
variable {f : Window}

structure Covers (f : Window) (m x : Nat) : Prop where
  fit : Fit 16 2097919 x
  val : ∀ a, cell 16 x (order a) = span f.blockSum a m

theorem covers_start (h : f.Valid) : f.Covers 1 f.start := by
  refine ⟨clip_fit _ _ _,fun a => ?_⟩
  simp only [f.start_at h,span,Nat.add_zero,Nat.zero_add]

theorem span_blocks (f : Window) (a m : Nat) : span f.blockSum a m≤32*m := by
  induction m with
  | zero => simp [span]
  | succ m ih =>
    rw [span,Nat.mul_succ]
    exact Nat.add_le_add ih (f.block_le _)

theorem Covers.grow {m k x y : Nat} (hx : f.Covers m x) (hy : f.Covers k y)
    (h : m+k≤257) : f.Covers (m+k) (x+turn y m) := by
  have a : ∀ i, i<2097919 → cell 16 x i+cell 16 (turn y m) i<2^16 := by
    intro i hi
    rw [← order_full hi,hx.val,turn_at hy.fit,hy.val,← span_add]
    have := f.span_blocks (64*i) (m+k)
    omega
  have p := pack_add hx.fit (show Fit 16 2097919 (turn y m) from clip_fit _ _ _) a
  refine ⟨p.1,?_⟩
  intro i
  rw [p.2 _ (order_ok i),hx.val,turn_at hy.fit,hy.val,span_add]

def ceilingTest (x b : Nat) :=
  Nat.ble b 32767 &&
  Nat.beq ((x+(32767-b)*repeatUnit 16 2097919) &&& topMask 15 2097919) 0

theorem Covers.cap {m x b : Nat} (hx : f.Covers m x) (h : m≤257)
    (hb : ceilingTest x b=true) (a : Nat) : span f.blockSum a m≤b := by
  simp only [ceilingTest,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hb
  have v (i : Nat) (hi : i<2097919) :
      cell 16 ((32767-b)*repeatUnit 16 2097919) i=32767-b :=
    cell_repeat (by decide) hi _ (by omega)
  have z := low_add (w:=16) (x:=x) (n:=2097919)
    (y:=(32767-b)*repeatUnit 16 2097919) (fun i hi => by
      rw [v i hi,← order_full hi,hx.val]
      have := f.span_blocks (64*i) m
      omega) _ (order_ok a)
  have e := top_zero hb.2 _ (order_ok a)
  rw [z,v _ (order_ok a),hx.val] at e
  omega

def inspect (bounds x : Nat) : Nat → Nat → Nat → Bool
 | 0,_,_ => true
 | k+1,j,y =>
   ceilingTest (y+turn x (1<<<j)) (dex 16 bounds j) &&
   inspect bounds x k (j+1) (y+turn y (1<<<j))

def run (f : Window) (bounds : Nat) := inspect bounds f.start 9 0 f.start

theorem inspect_ok {bounds x y j k : Nat} (hx : f.Covers 1 x) (hy : f.Covers (2^j) y)
    (hk : j+k≤9) (p : inspect bounds x k j y=true)
    (i : Nat) (hl : j≤i) (hh : i<j+k) (a : Nat) :
    span f.blockSum a (2^i+1)≤dex 16 bounds i := by
  induction k generalizing j y with
  | zero => omega
  | succ k ih =>
    rw [inspect,Bool.and_eq_true,single_shift] at p
    have g : 2^j≤256 := Nat.pow_le_pow_right (by decide : 2>0) (by omega : j≤8)
    by_cases e : j=i
    · subst i
      exact (hy.grow hx (by omega)).cap (by omega) p.1 a
    · have v : 2^j≤128 := Nat.pow_le_pow_right (by decide : 2>0) (by omega : j≤7)
      have q := hy.grow hy (by omega)
      rw [← Nat.mul_two,← Nat.pow_succ] at q
      exact ih q (by omega) p.2 (by omega) (by omega)

theorem run_ok {bounds : Nat} (h : f.Valid) (p : f.run bounds=true)
    (i : Nat) (hi : i<9) (a : Nat) : span f.blockSum a (2^i+1)≤dex 16 bounds i :=
  inspect_ok (covers_start h) (covers_start h) (by decide) p i (by omega) hi a

end Window
end FirstStops.High
end

-- HighSlide
section
namespace FirstStops.High

theorem span_cover {g : Nat → Nat} {a b m n : Nat} (h : b≤a) (v : a+m≤b+n) :
    span g a m≤span g b n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  apply Nat.le_trans _ (span_mono (g:=g) (a:=b) (n:=d+m) (by omega : d+m≤n))
  rw [span_add]
  exact Nat.le_add_left _ _

theorem span_cmp {g p : Nat → Nat} {a b : Nat} (n : Nat)
    (h : ∀ i, i<n → g (a+i)≤p (b+i)) : span g a n≤span p b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [span,span]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

def Caps (u V bounds : Nat) : Prop :=
  ∀ z (g : Nat → Nat), (∀ i, g i≤1) →
    (∀ i, g i=1 → Reach 16 26 V 128 (z+3^u*i)) →
    ∀ a j, j<9 → span g a (32*2^j) ≤ dex 16 bounds j

namespace Window
variable (f : Window)

theorem expand_blocks {a n : Nat} (h : a+n≤2097919) :
    span f.blockSum a n=span f.flags (32*a) (32*n) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span,ih (by omega),blockSum,Nat.mod_eq_of_lt (by omega), Nat.mul_add 32 a,
      Nat.mul_succ,span_add]

theorem cover_unaligned {bounds : Nat} (h : f.Valid) (p : f.run bounds=true)
    {b : Nat} (hb : b<67108864) (j : Nat) (hj : j<9) :
    span f.flags b (32*2^j)≤dex 16 bounds j := by
  have d : 2^j≤256 := Nat.pow_le_pow_right (by decide : 2>0) (by omega : j≤8)
  have s := run_ok h p j hj (b/32)
  rw [f.expand_blocks (by omega)] at s
  exact Nat.le_trans (span_cover (by omega) (by omega)) s

theorem caps {bounds : Nat} (h : f.Valid) (p : f.run bounds=true) :
    Caps f.u f.V bounds := by
  intro z g one alive a j hj
  let x := z+3^f.u*a
  let b := x * 44739243^f.u % 67108864
  refine Nat.le_trans (span_cmp _ ?_)
    (f.cover_unaligned h p (Nat.mod_lt _ (by decide) : b<67108864) j hj)
  intro i _
  have v := one (a+i)
  by_cases e : g (a+i)=1
  · have r : (3^f.u*(b+i)) % 67108864=(z+3^f.u*(a+i)) % 67108864 := by
      unfold b
      rw [Nat.mul_add,Nat.add_mod,Nat.mul_mod_mod,period_inverse (by decide) (by decide),
        ← Nat.add_mod,Nat.mul_add (3^f.u) a i,← Nat.add_assoc]
    rw [e,flags,periodic f.small f.pool f.V r,mark_reached h.low h.high (by decide)
      (alive (a+i) e)]
    exact Nat.le_refl 1
  · omega

end Window
end FirstStops.High
end

-- HighWage
section
namespace FirstStops.High

def ceiling (x d : Nat) := (x+d-1)/d

theorem paid_up {d : Nat} (hd : 0<d) (x : Nat) : x≤ceiling x d * d := by
  have a := Nat.mod_add_div (x+d-1) d
  have b := Nat.mod_lt (x+d-1) hd
  rw [Nat.mul_comm] at a
  unfold ceiling
  omega

def chunks (bounds : Nat) : Nat → Nat → Nat
 | 0,n => n
 | k+1,n =>
    let len := 32*2^k
    (n/len)*min len (dex 16 bounds k) + chunks bounds k (n % len)

theorem many_chunks {g : Nat → Nat} {m price : Nat}
    (h : ∀ i, span g i m ≤ price) (k i : Nat) : span g i (k*m)≤k*price := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [Nat.succ_mul,span_add,Nat.succ_mul]
    exact Nat.add_le_add ih (h _)

theorem chunks_ok {g : Nat → Nat} {bounds : Nat}
    (one : ∀ i, g i≤1)
    (h : ∀ a j, j<9 → span g a (32*2^j) ≤ dex 16 bounds j)
    (k : Nat) (hk : k≤9) (a n : Nat) : span g a n ≤ chunks bounds k n := by
  induction k generalizing a n with
  | zero => exact span_le one _ _
  | succ k ih =>
    let m := 32*2^k
    have p (i : Nat) : span g i m≤min m (dex 16 bounds k) :=
      Nat.le_min.mpr ⟨span_le one i m,h i k (by omega)⟩
    have e : n=n/m*m+n % m := by
      rw [Nat.mul_comm _ m,Nat.add_comm,Nat.mod_add_div]
    conv => lhs; rw [e,span_add]
    exact Nat.add_le_add (many_chunks p _ _) (ih (by omega) _ _)

def wages (b s : Nat) : Nat → Nat → Nat
 | 0,_ => 0
 | j+1,lim =>
    let k := min lim (chunks b 9 (s*(j+1)))
    wages b s j k + ceiling (4294967296*k) (s*(64+j)*(65+j))

def stripPrice (b s : Nat) :=
  let k := chunks b 9 (s*64)
  ceiling (wages b s 63 k + ceiling (4294967296*k) (s*127)) 65536

def fullPrice : Nat → Nat
 | 0 => 65536
 | 1 => 54614
 | 2 => 49777
 | 3 => 47538
 | 4 => 46467
 | 5 => 45943
 | 6 => 45684
 | _ => 45555

def harmonic (h : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => harmonic h i + ceiling 4294967296 (h+i)

theorem harmonic_test : allAt (fun i => Nat.ble (harmonic (2^i) (2^i)) (65536*fullPrice i)) 8=true := by
  decide +kernel

end FirstStops.High
end

-- HighChart
section
namespace FirstStops.High

/-- The first tabulated cutoff not strictly below i supplies a value. -/
abbrev Bands := List (Nat × Nat)

def pick (i : Nat) (base : Nat) : Bands → Nat
  | [] => base
  | (b,v)::rest => if i≤b then v else pick i base rest

def evenTag (s : Nat) := (5*s) % 9
def oddTag (s : Nat) := (5*(3*s+1)) % 9
def heavy (s : Nat) := evenTag s=2 ∨ evenTag s=8

def Tag (s : Nat) := s<9 ∧ s % 3≠0

theorem to_tag {z : Nat} (h : z % 3≠0) : Tag (z % 9) := by unfold Tag;omega

theorem Tag.left {s : Nat} (h : Tag s) : Tag (evenTag s) := by
  unfold Tag evenTag
  unfold Tag at h
  omega

theorem Tag.right (s : Nat) : Tag (oddTag s) := by unfold Tag oddTag;omega

structure Grid where
  d : Nat
  n : Nat
  cap : Nat
  cliff : Nat
  peak : Nat
  rate : Nat
  bias : Nat
  seeds : Nat
  jumps : Bands

namespace Grid
variable (g : Grid)

def level (i : Nat) := dex 24 g.seeds (i % g.d) <<< (i/g.d)
def up (i : Nat) := if i=0 then 0 else if g.n<i then i+g.peak else i+pick i g.peak g.jumps
def cutoff (s : Nat) := if evenTag s=2 ∨ evenTag s=8 then g.cliff else g.d
def down (s i : Nat) := if i≤g.cutoff s then 0 else i-g.d
def next (u : Nat) := min (u+1) g.cap
def ramp (i : Nat) := g.rate*i+g.bias

structure Valid : Prop where
  dpos : 0<g.d
  tall : g.d≤g.cliff
  high : g.cliff≤g.n
  seed : g.level 0=393216
  mono : ∀ i, i≤g.n → g.level i≤g.level (i+1)
  step : ∀ i, 0<i → g.level i≤2*g.level (i-g.d) ∧
    3*(g.level i+65536)≤2*g.level (g.up i)
  special : ∀ i, i≤g.cliff → 2*g.level (i-g.d)≤21*65536
  belt : ∀ i, i≤g.n → g.up i≤g.n+g.peak
  tail : 2*45555+g.rate*g.peak≤g.rate*g.d

theorem increase (h : g.Valid) {i j : Nat} (hij : i≤j) (hj : j≤g.n) :
    g.level i≤g.level j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (h.mono j (by omega))

theorem doubled (hd : 0<g.d) (i : Nat) : g.level (i+g.d)=2*g.level i := by
  rw [level,level,Nat.add_mod_right,Nat.add_div_right _ hd,Nat.shiftLeft_eq,
    Nat.shiftLeft_eq,Nat.pow_succ]
  ac_rfl

def inspectStep (i : Nat) :=
  Nat.ble (g.level (i+1)) (2*g.level (i+1-g.d)) &&
  Nat.ble (3*(g.level (i+1)+65536)) (2*g.level (g.up (i+1)))

def inspectTable (i : Nat) :=
  Nat.ble (g.level i) (g.level (i+1)) && Nat.ble (g.up i) (g.n+g.peak)

def inspect :=
  Nat.blt 0 g.d && Nat.ble g.d g.cliff && Nat.ble g.cliff g.n &&
  Nat.beq (g.level 0) 393216 &&
  Nat.ble (2*45555+g.rate*g.peak) (g.rate*g.d) &&
  allAt g.inspectTable (g.n+1) && allAt g.inspectStep (g.n+g.d) &&
  allAt (fun i => Nat.ble (2*g.level (i-g.d)) (21*65536)) (g.cliff+1)

theorem valid (h : g.inspect=true) : g.Valid := by
  simp only [inspect,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,ht⟩,hh⟩,hz⟩,ha⟩,hv⟩,hs⟩,hc⟩ := h
  have table (i : Nat) (hi : i≤g.n) := allAt_ok hv i (by omega)
  simp only [inspectTable,Bool.and_eq_true,Nat.ble_eq] at table
  refine ⟨hd,ht,hh,hz,fun i hi => (table i hi).1,?_,?_,fun i hi => (table i hi).2,ha⟩
  · intro i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases he : i≤g.n+g.d
      · have q := allAt_ok hs (i-1) (by omega)
        simp only [inspectStep,Nat.sub_add_cancel hi,Bool.and_eq_true,Nat.ble_eq] at q
        exact q
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : g.d≤i)
      have p := ih j (by omega) (by omega)
      rw [up,ite_eq_right (by omega),ite_eq_left (by omega)] at p
      rw [up,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_comm g.d,
        Nat.add_sub_cancel,g.doubled hd,show j+g.d+g.peak=j+g.peak+g.d by omega,
        g.doubled hd]
      omega
  · intro i hi
    exact Nat.ble_eq.mp (allAt_ok hc i (by omega))

end Grid
end FirstStops.High
end

-- HighBranch
section
namespace FirstStops.High

theorem odd_scale (u : Nat) : 3^u % 2=1 := by
  rw [Nat.pow_mod]
  simp

theorem broad {u : Nat} (hu : 2≤u) : 9∣3^u := Nat.pow_dvd_pow 3 hu

/-- Choose the first endpoint of the required parity in an odd-step progression. -/
def skip (z b : Nat) := if b=0 then bit z else 1-bit z
def child (z u b : Nat) := jump (z+3^u*skip z b)
def subrow (f : Nat → Nat) (z b i : Nat) := f (2*i+skip z b)

theorem step_tag {z u : Nat} (hu : 2≤u) (p : Nat) :
    (z+3^u*p) % 9=z % 9 := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (broad hu) p),
    Nat.add_zero,Nat.mod_mod]

theorem child_bit {z u b : Nat} (hb : b≤1) :
    bit (z+3^u*skip z b)=b := by
  rw [bit,Nat.add_mod,Nat.mul_mod,odd_scale,Nat.one_mul]
  unfold skip bit
  split <;> omega

theorem descend {z u b : Nat} (hb : b≤1) (i : Nat) :
    bit (z+3^u*(2*i+skip z b))=b ∧
    jump (z+3^u*(2*i+skip z b))=child z u b+3^(u+b)*i := by
  rw [Nat.mul_add,Nat.add_comm (3^u*(2*i)),← Nat.add_assoc,
    show 3^u*(2*i)=2*(3^u*i) by ac_rfl]
  obtain ⟨a,c⟩ := lift_once (z+3^u*skip z b) (3^u*i)
  rw [a,c,child_bit hb,child,Nat.pow_add]
  exact ⟨rfl,by ac_rfl⟩

theorem child_left {z u : Nat} (hu : 2≤u) :
    child z u 0 % 9=evenTag (z % 9) := by
  have e := jump_eq (z+3^u*skip z 0)
  rw [child_bit (by decide),Nat.pow_zero] at e
  have h := step_tag (z:=z) hu (skip z 0)
  unfold child evenTag
  omega

theorem child_right {z u : Nat} (hu : 2≤u) :
    child z u 1 % 9=oddTag (z % 9) := by
  have e := jump_eq (z+3^u*skip z 1)
  rw [child_bit (by decide),Nat.pow_one] at e
  have h := step_tag (z:=z) hu (skip z 1)
  unfold child oddTag
  omega

structure Run (g : Grid) (u z l i : Nat) (f : Nat → Nat) : Prop where
  wide : 2≤u
  tag : z % 3≠0
  one : ∀ j, f j≤1
  live : ∀ j, f j=1 → Reach 16 (l+19) (g.level i) 65536 (z+3^u*j)

namespace Run
variable {g : Grid} {u z l i : Nat} {f : Nat → Nat}

set_option maxRecDepth 4096 in
theorem zero (h : Run g u z l 0 f) (v : g.Valid) (j : Nat) : f j=0 := by
  have a := h.one j
  apply Classical.byContradiction
  intro e
  have t := (h.live j (by omega)).current (by decide)
  rw [v.seed] at t
  omega

set_option maxRecDepth 4096 in
theorem left (h : Run g u z (l+1) i f) (v : g.Valid) (hi : 0<i) :
    Run g u (child z u 0) l (g.down (z % 9) i) (subrow f z 0) := by
  have hh := h.wide
  refine ⟨hh,?_,fun _ => h.one _,?_⟩
  · have p := (to_tag h.tag).left.2
    have e := child_left (z:=z) hh
    omega
  intro j hj
  have r := (h.live (2*j+skip z 0) hj).take (i:=1) (k:=l+19) (by omega) (m:=16) (by omega)
  obtain ⟨hb,ht⟩ := descend (z:=z) (u:=u) (by decide : 0≤1) j
  simp only [path,flow,odds,offset,hb,ht,Nat.add_zero,Nat.pow_zero,Nat.one_mul,
    Nat.mul_zero] at r
  have h0 := (v.step i hi).1
  have hc : g.cliff≥g.d := v.tall
  unfold Grid.down Grid.cutoff
  split
  · by_cases sc : i≤g.cliff
    · have a := step_tag (z:=child z u 0) hh j
      rw [child_left hh] at a
      have b := r.stricter (by decide) (by omega)
      have c := v.special i sc
      omega
    · rw [ite_eq_right sc]
      exact r.enlarge (by decide) (by omega)
  · split
    · rename_i e
      rw [Nat.sub_eq_zero_of_le e] at h0
      exact r.enlarge (by decide) (by omega)
    · exact r.enlarge (by decide) (by omega)

set_option maxRecDepth 4096 in
theorem right (h : Run g u z (l+1) i f) (v : g.Valid) (hi : 0<i) :
    Run g (u+1) (child z u 1) l (g.up i) (subrow f z 1) := by
  have hh := h.wide
  refine ⟨by omega,?_,fun _ => h.one _,?_⟩
  · have p := (Tag.right (z % 9)).2
    have e := child_right (z:=z) hh
    omega
  intro j hj
  have r := (h.live (2*j+skip z 1) hj).take (i:=1) (k:=l+19) (by omega) (m:=16) (by omega)
  obtain ⟨hb,ht⟩ := descend (z:=z) (u:=u) (by decide : 1≤1) j
  simp only [path,flow,odds,offset,hb,ht,Nat.add_zero,Nat.pow_zero,Nat.pow_one,Nat.one_mul,
    Nat.mul_zero] at r
  have e := (v.step i hi).2
  apply r.enlarge (by decide)
  rw [show 3*g.level i+65536*(3*1)=3*(g.level i+65536) by omega]
  exact Nat.le_trans (Nat.mul_le_mul_right 65536 e) (Nat.le_of_eq (by ac_rfl))

end Run
end FirstStops.High
end

-- HighQuote
section
namespace FirstStops.High

def verifiedPrice (b entry : Nat) :=
  allAt (fun j => Nat.ble (stripPrice b (2^(j+1))) (dex 16 entry j)) 10

def Quote (g : Grid) (u i entry : Nat) :=
  i≤g.n ∧ ∃ V b, Caps u V b ∧ g.level i≤V*512 ∧ verifiedPrice b entry=true

theorem giveQuote {g : Grid} {u i entry V b : Nat}
    (cap : Caps u V b) (ok : Nat.ble i g.n && Nat.ble (g.level i) (V*512))
    (v : verifiedPrice b entry=true) : Quote g u i entry := by
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  exact ⟨ok.1,V,b,cap,ok.2,v⟩

def ValidList (g : Grid) (u : Nat) (l : Bands) : Prop :=
  ∀ t ∈ l, Quote g u t.1 t.2

theorem emptyList (g : Grid) (u : Nat) : ValidList g u [] := by
  intro t h
  exact False.elim (List.not_mem_nil h)

theorem addQuote {g : Grid} {u i e : Nat} {l : Bands}
    (a : Quote g u i e) (b : ValidList g u l) : ValidList g u ((i,e)::l) := by
  intro t h
  rcases List.mem_cons.mp h with rfl | p
  · exact a
  · exact b _ p

abbrev Books := Nat → Bands
def ValidBooks (g : Grid) (m : Books) := ∀ u, u<g.cap → ValidList g u (m u)

def tagPrice (l e : Nat) := if l<7 then fullPrice l else dex 16 e (l-7)
def priceBands (l : Nat) : Bands → Bands
 | [] => []
 | (i,e)::tail => (i,tagPrice l e)::priceBands l tail

def menu (g : Grid) (m : Books) (u l : Nat) : Bands :=
  if u<g.cap then priceBands l (m u) else []

def ask (g : Grid) (m : Books) (u l i : Nat) :=
  min (fullPrice l) (pick i (fullPrice l) (menu g m u l))

theorem fullSmall (l : Nat) : fullPrice l≤65536 := by
  match l with
  | 0|1|2|3|4|5|6 => decide
  | k+7 => exact (by decide : 45555≤65536)

theorem menuSmall {g : Grid} {m : Books} {u l : Nat} {p : Nat × Nat}
    (h : p∈menu g m u l) : p.2≤65536 := by
  unfold menu at h
  split at h
  · generalize m u=b at h
    induction b with
    | nil => exact False.elim (List.not_mem_nil h)
    | cons a b ih =>
      obtain ⟨i,e⟩ := a
      rw [priceBands] at h
      rcases List.mem_cons.mp h with rfl|q
      · show tagPrice l e≤65536
        rw [tagPrice]
        split
        · exact fullSmall _
        · rw [dex_eq]
          exact Nat.le_of_lt (Pack.cell_fit 16 _ _)
      · exact ih q
  · exact False.elim (List.not_mem_nil h)

end FirstStops.High
end

-- HighLedger
section
namespace FirstStops.High

/-- Finite horizon prices and a single potential, in units of 1/65536. -/
structure Ledger (g : Grid) (m : Books) where
  J : Nat → Nat → Nat → Nat → Nat
  P : Nat → Nat → Nat → Nat

namespace Ledger
variable {g : Grid} {m : Books} (t : Ledger g m)

def evenJ (u s l i : Nat) := t.J u (evenTag s) l (g.down s i)
def oddJ (u s l i : Nat) := t.J (g.next u) (oddTag s) l (g.up i)
def evenP (u s i : Nat) := t.P u (evenTag s) (g.down s i)
def oddP (u s i : Nat) := t.P (g.next u) (oddTag s) (g.up i)

structure Valid : Prop where
  grid : g.Valid
  books : ValidBooks g m
  init : ∀ u s i, u≤g.cap → Tag s → 0<i → 65536≤t.J u s 0 i
  step : ∀ u s l i, u≤g.cap → Tag s → l<16 → 0<i →
    ask g m u (l+1) i≤t.J u s (l+1) i ∨
    t.evenJ u s l i+t.oddJ u s l i≤2*t.J u s (l+1) i
  drift : ∀ u s i, 11≤u → u≤g.cap → Tag s → 0<i →
    2*t.J u s 16 i + t.evenP u s i + t.oddP u s i≤2*t.P u s i

end Ledger

end FirstStops.High
end

-- HighVector
section
namespace FirstStops.High.Vector
open Pack

abbrev read (x i : Nat) := cell 24 x i
def fill (n v : Nat) := v*repeatUnit 24 n
def switch (k x y : Nat) := clip 24 k x ||| ((y >>> (24*k)) <<< (24*k))

theorem filled {v i n : Nat} (hv : v<16777216) (hi : i<n) : read (fill n v) i=v :=
  cell_repeat (by decide) hi _ hv

theorem switched (k x y i : Nat) :
    read (switch k x y) i=if i<k then read x i else read y i := by
  unfold switch read
  rw [cell_or]
  split
  · rename_i h
    rw [cell_shl_low h,Nat.or_zero,clipped _ h]
  · rename_i h
    rw [(clip_fit _ _ _).empty (by omega : k≤i),Nat.zero_or]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤i)
    rw [cell_hi,cell_shr,Nat.add_comm j]

def compile (block : Nat → Nat) (base : Nat) : Bands → Nat
  | [] => block base
  | (top,x)::rest => switch (top+1) (block x) (compile block base rest)

theorem compiled (block : Nat → Nat) (base : Nat) (list : Bands) (i : Nat) :
    read (compile block base list) i = read (block (pick i base list)) i := by
  induction list with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    rw [compile,pick,switched,ih]
    by_cases h : i≤a
    · rw [ite_eq_left h,ite_eq_left (by omega)]
    · rw [ite_eq_right h,ite_eq_right (by omega)]

theorem pick_bound {i b : Nat} {t : Bands} {P : Nat → Prop}
    (hb : P b) (h : ∀ a ∈ t, P a.2) : P (pick i b t) := by
  induction t with
  | nil => exact hb
  | cons p xs ih =>
    obtain ⟨a,v⟩ := p
    rw [pick]
    split
    · exact h (a,v) (by simp)
    · exact ih (fun p hp => h _ (List.mem_cons_of_mem _ hp))

def advise (g : Grid) (m : Books) (u l : Nat) :=
  clip 24 (g.n+1) (compile (fun v => fill (g.n+1) (min (fullPrice l) v)) (fullPrice l) (menu g m u l))

theorem advise_at {g : Grid} {i : Nat} (m : Books) (u l : Nat) (hi : i≤g.n) :
    read (advise g m u l) i = ask g m u l i := by
  rw [advise,read,clipped _ (Nat.lt_succ_of_le hi)]
  rw [← show ∀ x, read x i=cell 24 x i from fun _ => rfl,compiled]
  have q : pick i (fullPrice l) (menu g m u l)≤65536 :=
    pick_bound (P:=fun b => b≤65536) (fullSmall l) (fun _ h => menuSmall h)
  unfold ask
  exact filled (by omega) (by omega)

theorem read_clip {i n : Nat} (x : Nat) (h : i<n) : read (clip 24 n x) i=read x i := clipped _ h

def upVec (g : Grid) (x : Nat) :=
  clip 24 (g.n+1) (switch 1 0 (compile (fun d => x >>> (24*d)) g.peak g.jumps))

theorem up_at {g : Grid} {i : Nat} (x : Nat) (hi : i≤g.n) :
    read (upVec g x) i = if i=0 then 0 else read x (g.up i) := by
  rw [upVec,read_clip _ (Nat.lt_succ_of_le hi),switched,
      compiled]
  by_cases h : i=0
  · simp [h,read,cell]
  · rw [ite_eq_right (by omega),ite_eq_right h,Grid.up,ite_eq_right h,
      ite_eq_right (by omega : ¬g.n<i),read,cell_shr]

def downVec (g : Grid) (s x : Nat) :=
  clip 24 (g.n+1) (switch (g.cutoff s + 1) 0 (x <<< (24*g.d)))

theorem down_at {g : Grid} (v : g.Valid) {i : Nat} (s x : Nat) (hi : i≤g.n) :
    read (downVec g s x) i=if i≤g.cutoff s then 0 else read x (i-g.d) := by
  rw [downVec,read_clip _ (Nat.lt_succ_of_le hi),switched]
  by_cases h : i≤g.cutoff s
  · rw [ite_eq_left (by omega),ite_eq_left h]
    simp [read,cell]
  · have p : g.d≤g.cutoff s := by
      rw [Grid.cutoff]
      split
      · exact v.tall
      · exact Nat.le_refl _
    rw [ite_eq_right (by omega),ite_eq_right h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : g.d≤i)
    rw [read,cell_hi,Nat.add_sub_cancel_left]

end FirstStops.High.Vector
end

-- HighBlend
section
namespace FirstStops.High.Vector
open Pack

def Light (n x : Nat) := ∀ i, i<n → read x i<8388608

def avg (n x y : Nat) :=
  ((x+y+repeatUnit 24 n) >>> 1) &&& fill n 8388607

theorem avg_at {x y n : Nat} (a : Light n x) (b : Light n y)
    (i : Nat) (hi : i<n) :
    read (avg n x y) i=(read x i+read y i+1)/2 := by
  have e (j : Nat) (h : j<n) : read (x+y) j=read x j+read y j :=
    low_add (w:=24) (n:=n) (x:=x) (y:=y) (fun z hz => by
      have u := a z hz
      have v := b z hz
      unfold read at u v
      omega) j h
  have r (j : Nat) (h : j<n) : read (x+y+repeatUnit 24 n) j=read x j+read y j+1 := by
    have m := low_add (w:=24) (n:=n) (x:=x+y) (y:=repeatUnit 24 n)
      (fun z hz => by
        rw [cell_unit (by decide) hz]
        change read (x+y) z+1<2^24
        rw [e z hz]
        have := a z hz
        have := b z hz
        omega) j h
    apply m.trans
    rw [cell_unit (by decide) h]
    exact congrArg (·+1) (e j h)
  have h : (read x i+read y i+1)/2<2^23 := by
    have := a i hi
    have := b i hi
    omega
  unfold read at r h
  unfold avg read fill
  rw [cell_and,cell_repeat (by decide) hi _ (by decide : 8388607<2^24),
    show (8388607:Nat)=2^23-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    cell_shift_mask (by decide : 1+23≤24),r i hi,Nat.pow_one,Nat.mod_eq_of_lt h]

theorem avg_light {x y n : Nat} (a : Light n x) (b : Light n y) : Light n (avg n x y) := by
  intro i hi
  rw [avg_at a b i hi]
  have := a i hi
  have := b i hi
  omega

def diff (n k x y : Nat) := (x+fill n k)-y

theorem diff_at {x y n k : Nat} (a : Light n x) (b : Light n y)
    (hx : Fit 24 n x) (hy : Fit 24 n y) (hk : 8388607≤k) (hk' : k≤8388608)
    (i : Nat) (hi : i<n) : read (diff n k x y) i=read x i+k-read y i := by
  have m := pack_add hx (show Fit 24 n (fill n k) from
    repeat_fit (by decide) (by omega)) (fun j hj => by
      change read x j + read (fill n k) j < 2^24
      rw [filled (by omega) hj]
      have := a j hj
      omega)
  have r (j : Nat) (h : j<n) : read (x+fill n k) j=read x j + k :=
    (m.2 _ h).trans (congrArg (read x j+·) (filled (by omega) h))
  have s := pack_sub m.1 hy (fun j hj => by
    change read y j≤read (x+fill n k) j
    rw [r j hj]
    have := b j hj
    omega)
  exact (s.2 _ hi).trans (congrArg (· - read y i) (r i hi))

def leTest (n x y : Nat) :=
  Nat.beq (diff n 8388607 x y &&& topMask 23 n) 0

theorem le_test {x y n : Nat} (a : Light n x) (b : Light n y)
    (hx : Fit 24 n x) (hy : Fit 24 n y) (c : leTest n x y=true) (i : Nat) (hi : i<n) :
    read x i≤read y i := by
  have e := top_zero (Nat.beq_eq.mp c) i hi
  change read (diff n 8388607 x y) i<2^23 at e
  rw [diff_at a b hx hy (Nat.le_refl _) (by decide) i hi] at e
  omega

def smaller (n x y : Nat) :=
  let b := paint 24 n (diff n 8388608 y x >>> 23)
  y ^^^ ((x ^^^ y) &&& b)

theorem smaller_at {x y n : Nat} (a : Light n x) (b : Light n y)
    (hx : Fit 24 n x) (hy : Fit 24 n y) (i : Nat) (hi : i<n) :
    read (smaller n x y) i=min (read x i) (read y i) := by
  have d := diff_at b a hy hx (by decide : 8388607≤8388608) (Nat.le_refl _) i hi
  have p : bit (read (diff n 8388608 y x >>> 23) i) =
      (read y i+8388608-read x i)/8388608 := by
    rw [← d]
    exact (show bit _ = _ from (land_one _).symm.trans (top_bit (w:=23)))
  have u := a i hi
  have v := b i hi
  unfold smaller
  change read (y ^^^ ((x ^^^ y) &&& paint 24 n (diff n 8388608 y x >>> 23))) i=_
  unfold read at *
  rw [cell_xor,cell_and,cell_xor,coat (by decide) _ hi,p]
  by_cases h : cell 24 x i≤cell 24 y i
  · rw [show (cell 24 y i+8388608-cell 24 x i)/8388608=1 by omega,Nat.mul_one,
      Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow (cell_fit _ _ _)
        (cell_fit _ _ _)),Nat.min_eq_left h,Nat.xor_comm (cell 24 x i),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rw [show (cell 24 y i+8388608-cell 24 x i)/8388608=0 by omega,Nat.mul_zero,
      Nat.and_zero,Nat.xor_zero,Nat.min_eq_right (by omega)]

end FirstStops.High.Vector
end

-- HighFork
section
namespace FirstStops.High.Vector
open Pack

theorem avg_fit (x y n : Nat) : Fit 24 n (avg n x y) :=
  Nat.lt_of_le_of_lt Nat.and_le_right (repeat_fit (by decide) (by decide))

theorem smaller_fit {x y n : Nat} (hy : Fit 24 n y) : Fit 24 n (smaller n x y) := by
  refine Nat.xor_lt_two_pow hy (Nat.lt_of_le_of_lt Nat.and_le_right ?_)
  unfold paint
  rw [single_shift]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ Nat.and_le_right)
    (repeat_fit (by decide) (by decide))

theorem ask_small {g : Grid} (m : Books) (u l i : Nat) :
    ask g m u l i≤65536 :=
  Nat.le_trans (Nat.min_le_left _ _) (fullSmall l)

theorem advice_light (g : Grid) (m : Books) (u l : Nat) :
    Light (g.n+1) (advise g m u l) := by
  intro i hi
  rw [advise_at m u l (by omega)]
  exact Nat.lt_of_le_of_lt (ask_small m u l i) (by decide)

def extend (g : Grid) (x ext : Nat) := switch (g.n+1) x ext
def val (g : Grid) (x : Nat) (f : Nat → Nat) (i : Nat) :=
  if i≤g.n then read x i else f i

def Pad (g : Grid) (e : Nat) (f : Nat → Nat) :=
  ∀ i, g.n<i → i≤g.n+g.peak → read e i=f i

def Short (g : Grid) (x a : Nat) :=
  read x 0=0 ∧ ∀ i, i≤g.n → read x i≤a

theorem extend_at {g : Grid} {ext i : Nat} {f : Nat → Nat} (x : Nat) (h : Pad g ext f)
    (hi : i≤g.n+g.peak) :
    read (extend g x ext) i=val g x f i := by
  rw [extend,switched,val]
  by_cases e : i≤g.n
  · rw [ite_eq_left e,ite_eq_left (by omega)]
  rw [ite_eq_right e,ite_eq_right (by omega),h i (by omega) hi]

theorem down_val {g : Grid} (v : g.Valid) {x a i : Nat} (f : Nat → Nat)
    (h : Short g x a) (s : Nat) (hi : i≤g.n) :
    read (downVec g s x) i=val g x f (g.down s i) := by
  rw [down_at v s x hi,Grid.down,val]
  split
  · rw [ite_eq_left (by omega),h.1]
  · rw [ite_eq_left (by omega)]

theorem up_val {g : Grid} (v : g.Valid) {x a i ext : Nat} {f : Nat → Nat}
    (h : Short g x a) (p : Pad g ext f) (hi : i≤g.n) :
    read (upVec g (extend g x ext)) i=val g x f (g.up i) := by
  rw [up_at _ hi,extend_at _ p (v.belt i hi)]
  split
  · rename_i e
    rw [Grid.up,ite_eq_left e,val,ite_eq_left (by omega),h.1]
  · rfl

theorem down_mark {g : Grid} (v : g.Valid) {x a i : Nat}
    (h : Short g x a) (s : Nat) (hi : i≤g.n) : read (downVec g s x) i≤a := by
  rw [down_at v s x hi]
  split
  · omega
  · exact h.2 _ (by omega)

theorem up_mark {g : Grid} (v : g.Valid) {x a i ext : Nat} {f : Nat → Nat}
    (h : Short g x a) (p : Pad g ext f)
    (b : ∀ i, g.n<i → i≤g.n+g.peak → f i≤a)
    (hi : i≤g.n) : read (upVec g (extend g x ext)) i≤a := by
  rw [up_val v h p hi,val]
  split
  · exact h.2 _ (by assumption)
  · exact b _ (by omega) (v.belt _ hi)

def fork (g : Grid) (s x y ext : Nat) :=
  avg (g.n+1) (downVec g s x) (upVec g (extend g y ext))

theorem fork_rule {g : Grid} (v : g.Valid) {x y a ext : Nat} {f : Nat → Nat}
    (hx : Short g x a) (hy : Short g y a) (p : Pad g ext f)
    (b : ∀ i, g.n<i → i≤g.n+g.peak → f i≤a)
    (ha : a<8388608) (s : Nat) :
    Short g (fork g s x y ext) a ∧ ∀ i, i≤g.n →
      read (fork g s x y ext) i =
        (val g x f (g.down s i) + val g y f (g.up i) + 1) / 2 := by
  have d : Light (g.n+1) (downVec g s x) := fun i hi =>
    Nat.lt_of_le_of_lt (down_mark v hx s (Nat.le_of_lt_succ hi)) ha
  have u : Light (g.n+1) (upVec g (extend g y ext)) := fun i hi =>
    Nat.lt_of_le_of_lt (up_mark v hy p b (Nat.le_of_lt_succ hi)) ha
  have e (i : Nat) (hi : i≤g.n) := avg_at d u i (Nat.lt_succ_of_le hi)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [fork,e 0 (by omega),down_at v s x (by omega),up_at _ (by omega),
      ite_eq_left (by omega),ite_eq_left rfl]
  · intro i hi
    have w := down_mark v hx s hi
    have z := up_mark v hy p b hi
    rw [fork,e _ hi]
    omega
  · intro i hi
    rw [fork,e _ hi,down_val v f hx s hi,up_val v hy p hi]

end FirstStops.High.Vector
end

-- HighTemp
section
namespace FirstStops.High.Vector
open Pack

def prepare (g : Grid) (m : Books) (u l s x y : Nat) :=
  let v := fork g s x y (fill (g.n+g.peak+1) (fullPrice l))
  smaller (g.n+1) v (advise g m u (l+1))

theorem prepared {g : Grid} {x y : Nat} (m : Books) (v : g.Valid)
    (hx : Short g x 65536) (hy : Short g y 65536) (u l s : Nat) :
    Short g (prepare g m u l s x y) 65536 ∧ ∀ i, i≤g.n →
      read (prepare g m u l s x y) i =
        min ((val g x (fun _ => fullPrice l) (g.down s i) +
          val g y (fun _ => fullPrice l) (g.up i) + 1)/2) (ask g m u (l+1) i) := by
  have h := fullSmall l
  have p : Pad g (fill (g.n+g.peak+1) (fullPrice l)) (fun _ => fullPrice l) :=
    fun _ _ hi => filled (by omega) (Nat.lt_succ_of_le hi)
  obtain ⟨a,b⟩ := fork_rule v hx hy p (fun _ _ _ => h) (by decide) s
  let z := fork g s x y (fill (g.n+g.peak+1) (fullPrice l))
  have d : Light (g.n+1) z := fun i hi =>
    Nat.lt_of_le_of_lt (a.2 _ (Nat.le_of_lt_succ hi)) (by decide)
  have q (i : Nat) (hi : i≤g.n) : read (prepare g m u l s x y) i =
      min (read z i) (ask g m u (l+1) i) := by
    rw [prepare,smaller_at d (advice_light g m u (l+1)) (avg_fit _ _ _)
      (clip_fit _ _ _) _ (by omega),advise_at _ _ _ hi]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [q _ (by omega)]
    rw [show read z 0=0 from a.1,Nat.min_eq_left (Nat.zero_le _)]
  · intro i hi
    exact Nat.le_trans (Nat.le_of_eq (q i hi)) (Nat.le_trans (Nat.min_le_right _ _) (ask_small _ _ _ _))
  · intro i hi
    exact (q i hi).trans (congrArg (fun a => min a (ask g m u (l+1) i)) (b i hi))

def fetch (f : Nat → Nat → Nat) (u s : Nat) :=
  forceNat u (fun x => forceNat s (f x))

theorem fetch_eq (f : Nat → Nat → Nat) (u s : Nat) : fetch f u s=f u s := by
  rw [fetch,forceNat_eq,forceNat_eq]

def temp (g : Grid) (m : Books) : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => switch 1 0 (fill (g.n+1) 65536)
  | l+1 => fun u s => prepare g m u l s
    (fetch (temp g m l) u (evenTag s))
    (fetch (temp g m l) (g.next u) (oddTag s))

def J (g : Grid) (m : Books) (u s l : Nat) :=
  val g (temp g m l u s) (fun _ => fullPrice l)

theorem first_short (g : Grid) (m : Books) (u s : Nat) :
    Short g (temp g m 0 u s) 65536 := by
  refine ⟨?_,?_⟩
  · rw [temp,switched,ite_eq_left (by decide)]
    simp [read,cell]
  · intro i hi
    rw [temp,switched,filled (by decide) (by omega)]
    split
    · simp [read,cell]
    · exact Nat.le_refl _

theorem temp_short {g : Grid} (v : g.Valid) (m : Books) (l u s : Nat) :
    Short g (temp g m l u s) 65536 := by
  induction l generalizing u s with
  | zero => exact first_short g m u s
  | succ l ih =>
    rw [temp]
    simp only [fetch_eq]
    exact (prepared m v (ih _ _) (ih _ _) u l s).1

theorem J_init (g : Grid) (m : Books) (u s : Nat) {i : Nat} (hi : 0<i) :
    65536≤J g m u s 0 i := by
  rw [J,val]
  split
  · rw [temp,switched,ite_eq_right (by omega),filled (by decide) (by omega)]
    exact Nat.le_refl _
  · exact Nat.le_refl _

theorem J_step {g : Grid} (h : g.Valid) (m : Books) (u s l i : Nat) :
    ask g m u (l+1) i ≤ J g m u s (l+1) i ∨
    J g m u (evenTag s) l (g.down s i) + J g m (g.next u) (oddTag s) l (g.up i) ≤
      2*J g m u s (l+1) i := by
  by_cases hi : i≤g.n
  · have e : J g m u s (l+1) i = min
        ((J g m u (evenTag s) l (g.down s i) + J g m (g.next u) (oddTag s) l (g.up i)+1)/2)
        (ask g m u (l+1) i) := by
      rw [J,val,ite_eq_left hi,temp]
      simp only [fetch_eq]
      exact (prepared m h (temp_short h m _ _ _) (temp_short h m _ _ _) u l s).2 _ hi
    omega
  · left
    rw [J,val,ite_eq_right hi]
    exact Nat.min_le_left _ _

end FirstStops.High.Vector
end

-- PriceChart
section
namespace FirstStops.High
open FirstStops.High.Vector
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sky : Grid := ⟨145,2030,79,262,85,1519,196608,0xbf15a0be2c60bd4430bc5d20bb7720ba9250b9ae80b8cbd0b7ea30b709b0b62a40b54bd0b46e80b39230b2b700b1dcd0b103b0b02b90af5480ae7e70ada960acd560ac0260ab3060aa5f60a98f60a8c060a7f260a72550a65940a58e30a4c410a3faf0a332c0a26b80a1a530a0dfe0a01b709f58009e95709dd3e09d13309c53609b94909ad6a09a1990995d7098a23097e7e0972e709675e095be30950760945170939c5092e8209234c091825090d0a0901fd08f6fe08ec0c08e12808d65108cb8708c0ca08b61a08ab7808a0e208965a088bde08816f08770c086cb708626e085831084e010843de0839c7082fbc0825bd081bcb0811e508080b07fe3c07f47a07eac407e11a07d77b07cde807c46107bae607b17607a811079eb907956b078c290782f20779c60770a6076791075e86075587074c930743aa073acc0731f807292f0720710717be070f1507067706fde306f55a06ecdb06e46706dbfd06d39d06cb4806c2fc06babb06b28406aa5706a234069a1a06920b068a0506820a067a1806722f066a5106627c065ab00652ee064b36064387063be1063445062cb2062528061da8061630060ec206075d060000,
  [(7,117),(14,116),(22,115),(30,114),(38,113),(46,112),(55,111),(64,110),(73,109),(83,108),(93,107),(104,106),(115,105),(127,104),(139,103),(152,102),(166,101),(181,100),(196,99),(213,98),(232,97),(252,96),(274,95),(299,94),(326,93),(358,92),(396,91),(441,90),(499,89),(578,88),(707,87),(1100,86)]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def book : Nat → Bands
  | 15 => [(174,72456233209987863403344527477133121496057260164),(232,100644807646470363158039545754669366146423927317),(290,126737080047270795169045057796454710820079614399),(348,152271824290030338612059918957285268330019831895),(406,182712807339745242016433022460733891167913199944),(464,214848672205812283155863373744292553430114128118),(522,255102131508209781831198936295356996906659634699)]
  | 17 => [(174,74017310895483109428390296162265052844470904633),(232,102852615790199538818375618340345097198060777606),(290,129435511731411582072951945767376047248955553889),(348,156241416825984418500928757813380852239476737905),(406,185723452178893237249807008540044174476302961946),(464,218015423962746249435261442018837257387770074470),(522,258112777368225647807035172504551418335874277916),(580,293839116997547973400478403030245019177835850050),(638,329119436278324700689156856059269849225505108367),(696,368369347754747178431413811918849411146821696409),(754,413216832709061673610495697198364742488937497426),(812,457685196487739470999782039644920924722120264775),(870,499165216512765748461960125169839758451437573580),(928,536586437958435019414326756772464383861336742464)]
  | 19 => [(232,102250488523852391784598963337387840370185353208),(290,130260652574977220485421728322263053386319412761),(348,156821247090394844701488729689550632277343225373),(406,186236379527153723125133050531454000432317091193),(464,221048374651530784467280370195231371123824415361),(522,258424995627707212737033211970620388182717194471),(580,294976476781180680168418656521027679853345008245),(638,332531503378579906583342681828136843369552114667),(696,372918769193909522066356158434884700801347714549),(754,416941112283759354150729229966261532218398771540),(812,457216875394016111972404429245844071881695466379),(870,499923454780469005608540276810030901353354139942),(928,536831750579393474555182663518621631500345450422),(1044,627307256438227177131106609761436961098279923041),(1160,701837484473058404123499485991699169606878868084)]
  | 21 => [(232,100823217691550859666997171937601104709604750827),(348,154055911809544575848188400266749280787206589432),(406,183493346352678185072717171575849385321648642192),(464,216655062171957655837167930815553585882463036838),(522,255414351128909087294577517155114620601097941460),(580,296046929224862866285792291891735975308726925749),(638,330613614110382660099103222604558811747767844341),(696,371402300485340149719124902649049674427168163885),(812,457060771879183621914896980624667048493901715180),(928,537656894825907401421744531988954393324561211869),(986,587678229230903955299134720572632150318029186857),(1102,666646372256578436791886929826271590545776226932),(1218,742492363314210712787140812877586918292509667956)]
  | 23 => [(232,101425345978802224234416546603533578812527423694),(348,153319974627327408463325872514308901417268757260),(406,184229279451330404974635577593088615099564051588),(464,216320543507611851362153527231407057084099090186),(522,256306389784165885767878662954571316490844069910),(580,295556300920269649005758024952965152223788165781),(638,328963330381432562820727195452712641161881024568),(696,367588812485138355262867275367483493087901286649),(754,415179328912438668089764820239261259475940248446),(812,457239176479533357179018741620794315052397663980),(928,537656893124443642580749770894040481875815934006),(1102,666936286367944338010356139727495398531454644852)]
  | 25 => [(232,101938270944966715190817921087876045469676285809),(290,131888629773663733708671362897035713082447706235),(348,156888148305081025551984805431571816298754490130),(406,185455838812751828772548952443667743021123913777),(464,219866414058086519957695983832364351293862858998),(522,257443745484244030835021558180042966560416291943),(580,295087979486253538067555060215035657678802216897),(638,330680513283224058061065725207124480203319963061),(696,368882271700017836051607280056710677240388483140),(754,413551348651039500443183336033262857595253653281),(812,455811905306897532795043422332603298275843344957),(870,498607688354719667200872205079293528614120297065),(928,537433878866598107420831740908744898152420711539),(986,585671128474495134119386628481220891240969315327),(1044,627061943476975969921039134095936277339082959168),(1160,701770581556872116531798314791576891465658970740),(1276,777549670378919185726728144844599687104567947892)]
  | 28 => [(232,102741111383657729781326688442162453104066704293),(290,128565770418337523294928933299190926515539951254),(348,154769548246558019996140626005706344322008761864),(406,183939369763858550020186118318257984306330619962),(464,216721966449309758220768064010352912296736151442),(522,256194887759688916838655208741256447152312508647),(580,292590260634179444017316392291834011799205931786),(638,329030233978168007126086305474474578579668562623),(696,368993780530427728838513885222110635877422824225),(754,415000919888246811669325530550801913663710266433),(812,457239177500385650001147204086293135512173317954),(870,499566636732095678153638631012976328909924767180),(928,536519536063147757138685080364743270052921843083),(986,586763882684207372751393997435837768681543935517),(1102,666534865808259347023369814316187697116522393970),(1276,779378357347006470508071692291165286138812019316)]
  | 31 => [(232,102718809277288191752677001129501342431037764445),(348,157267265737461106323925849269667596827512030565),(406,186147174504618667326002945411330376693787218243),(464,219576501988560209885349047413203634551039089875),(522,258960220658500308098566558741846114496298707032),(580,294998777526420751305619084012492345385623909864),(638,330323699999042721632572450776297170895751184933),(696,371268492270907926645446458109503239056110488298),(812,456860061769516061118690402581593322969507601803),(928,539619391369592724227000914450345724710015640575),(986,587209911199856902715540453795192824604347313243),(1102,669233303277397684410020922134234105469184750196),(1218,745792928049685812772240132628032298337390539380)]
  | 34 => [(290,127205401481318060997701104602532035576437225716),(348,153565286567664012832971632461229978278006768211),(406,186124872057935607565160866672340101101302204929),(464,216387447784953568676665195158875812269901042270),(522,256863919983973669998426748304495943470403771529),(580,296582151873528810966513059424597778265034811300),(638,334493997880467178756631188661097433150711230183),(696,374569049179566654189113423140350376010928650376),(812,461743992344728499946531156671838023745400835089),(928,543009147856050554503557180938170132721323580531),(1044,629113642320838757140684710155874609185098607707),(1160,704134492875151415407822731799380446553550729844),(1334,807477725399767328899690690057749070672028545652)]
  | 37 => [(290,126001143885942268664954685723283718663343061888),(406,182690505913971592561580854260847223781595695617),(464,214982479399314326419284901172509720273779840079),(580,292322646247175357490520483937526623778355898147),(696,367967930257764455610097320252430088416207141481),(812,457172273903608665657059493945935237319489784849),(928,537612290613147555463939421353067142058537557107),(1044,629492762135273293426824830437666022410481347675),(1160,703554664992805829473491371054967710355715633780)]
  | 40 => [(348,154947952846907754705749870390775256136082866705),(464,216365145678552876232875794906017521365587023738),(522,257332240737414662342555213229047807615359541582),(696,367209691309465310048098601726163058568280898760),(812,460584335899462209246103399010415968656309457220),(928,536430332742107615150129428755197012159255846560),(1160,701034644374665334136705417201433840687202087540)]
  | 43 => [(290,129167897344371148517295910488089329322545658428),(406,184675300820754259170303746937227291204521577962),(464,217301789567494508573675984200328138318802670518),(580,292367246376349486461000830596370621582265181915),(696,366540659765766060313930056625058594973882481077),(812,456235626271436378178965226847190365188597320665),(928,536675642300374186481245326170520847258230168691),(1102,665241399787420979704082851843130516823506267751),(1218,740641371857689049869213303573911239991551046260)]
  | 46 => [(406,185277431149772519637861076898600099489699220046),(522,257488347995524540031382068546002582739126541943),(638,329966878887982702664772405901843967736281592580),(812,457060766774709264839113121760923197404429259024),(928,537255470182719772574014879052301226183242653067),(1102,664304755898474154907982307588893565743081828722)]
  | 49 => [(406,185411237662699444069600985640524573635932670753),(522,257153830692339358368106760600471016772853784183),(696,367165090839988043859900258470217490488764431073),(812,456168724716462637476834762076753630773137214774),(928,535716699027441378427026344996757248043238334666),(1160,699941893227634593928444197560654319166418825844)]
  | 53 => [(348,152606339551448624295907455647253292435124929041),(522,253853273103063971954076727325080281607997317855),(696,366362251762499191803039628715744478604874774897),(812,457395285439075838026163678098862942016811141866),(928,537523085250314555298537327887809349597115751259),(1160,700700128092358407968331714097295242116935103092)]
  | 57 => [(464,217680908361061174037963697807349585293034607828),(696,371134683375900583789325477390853418619132017504),(928,540935152010287394192614553757190872650184039539),(1160,708862324699697392214864110290795710659651089012)]
  | 61 => [(406,182623601636629874930203683848197372227680815822),(522,253251142093455014575711592501989496934446292417),(638,328338899987790889927884649562676239522127442016),(812,454652250903398137836305758101258966099175705910),(928,534958461780605991547590239227048810206248213619),(1160,700700127752076041126594817167580111469949465204)]
  | 66 => [(522,257711359190678191302279945126479466866842362604),(696,367298897012606639331792550046183994196575813274),(928,536251923037304293027522514756558957979742608219)]
  | 71 => [(464,215517704430091844018657902458446001171698045849),(638,328472704799217707855932286151182148361183063983),(928,536920955261609816246223475634769176487683529563)]
  | 78 => [(638,329699265862144430771270435162179841568363933719),(928,539708594690617288691236659917008922310090726235)]
  | _ => []
end FirstStops.High
end

-- HighBoundary
section
namespace FirstStops.High.Vector
open Pack

def line (g : Grid) (n : Nat) := rampPack 24 n g.bias g.rate

def Tiny (g : Grid) := g.ramp (g.n+g.peak)≤4194303

theorem below_line {g : Grid} (h : Tiny g) {i : Nat} (hi : i≤g.n+g.peak) :
    g.ramp i≤4194303 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left g.rate hi) _) h

theorem line_ok {g : Grid} (t : Tiny g) {n : Nat} (hn : n≤g.n+g.peak+1) :
    Fit 24 n (line g n) ∧ ∀ i, i<n → read (line g n) i=g.ramp i := by
  have hv : fits 24 n (fun i => g.bias+g.rate*i) := by
    intro i hi
    have v := below_line t (by omega : i≤g.n+g.peak)
    unfold Grid.ramp at v
    dsimp only
    omega
  rw [line,encode (by decide)]
  refine ⟨row_limit hv,?_⟩
  intro i hi
  rw [read,cell_row hv hi,Grid.ramp,Nat.add_comm]

theorem line_pad {g : Grid} (t : Tiny g) : Pad g (line g (g.n+g.peak+1)) g.ramp :=
  fun _ _ hi => (line_ok t (Nat.le_refl _)).2 _ (Nat.lt_succ_of_le hi)

structure Page (g : Grid) (x : Nat) : Prop where
  small : Short g x 4194303
  fit : Fit 24 (g.n+1) x
  edge : ∀ i, g.n<i+g.d → val g x g.ramp i ≤ g.ramp i

theorem Page.light {g : Grid} {x : Nat} (h : Page g x) : Light (g.n+1) x :=
  fun i hi => Nat.lt_of_le_of_lt (h.small.2 i (Nat.le_of_lt_succ hi)) (by decide)

def edgePart (g : Grid) (x : Nat) := clip 24 (g.n+1) (switch (g.n+1-g.d) 0 x)

def pageCheck (g : Grid) (x : Nat) :=
  let w := g.n+1
  Nat.beq (dex 24 x 0) 0 &&
  Nat.blt x (1 <<< (24*w)) &&
  Nat.beq (x &&& topMask 23 w) 0 &&
  leTest w x (fill w 4194303) && leTest w (edgePart g x) (line g w)

theorem page_proof {g : Grid} (t : Tiny g) {x : Nat} (h : pageCheck g x=true) :
    Page g x := by
  simp only [pageCheck,Bool.and_eq_true,dex_eq,Nat.blt_eq,single_shift,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hz,hf⟩,h1⟩,h2⟩,h3⟩ := h
  have a : Light (g.n+1) x := top_zero h1
  have b : Light (g.n+1) (fill (g.n+1) 4194303) := by
    intro i hi
    rw [filled (by decide) hi]
    decide
  have b' : Fit 24 (g.n+1) (fill (g.n+1) 4194303) := repeat_fit (by decide) (by decide)
  have sm (i : Nat) (hi : i≤g.n) : read x i≤4194303 := by
    have k := le_test a b hf b' h2 i (Nat.lt_succ_of_le hi)
    rwa [filled (by decide) (Nat.lt_succ_of_le hi)] at k
  refine ⟨⟨hz,sm⟩,hf,?_⟩
  intro i hi
  rw [val]
  split
  · rename_i he
    have ln := line_ok t (by omega : g.n+1≤g.n+g.peak+1)
    have ll : Light (g.n+1) (line g (g.n+1)) := by
      intro j hj
      rw [ln.2 j hj]
      exact Nat.lt_of_le_of_lt (below_line t (by omega)) (by decide)
    have left : Light (g.n+1) (edgePart g x) := by
      intro j hj
      rw [edgePart,read_clip _ hj,switched]
      split
      · simp [read,cell]
      · exact a j hj
    have k := le_test left ll (clip_fit _ _ _) ln.1 h3 i (Nat.lt_succ_of_le he)
    rwa [edgePart,read_clip _ (Nat.lt_succ_of_le he),switched,ite_eq_right (by omega),
      ln.2 _ (Nat.lt_succ_of_le he)] at k
  · exact Nat.le_refl _

theorem temp_fit (g : Grid) (m : Books) (l u s : Nat) :
    Fit 24 (g.n+1) (temp g m l u s) := by
  cases l with
  | zero =>
    rw [temp,switch,clip_eq,Nat.zero_mod,Nat.zero_or]
    have h : Fit 24 (g.n+1) (fill (g.n+1) 65536) := repeat_fit (by decide) (by decide)
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) h
  | succ l =>
    rw [temp]
    exact smaller_fit (clip_fit _ _ _)

end FirstStops.High.Vector
end

-- HighFunding
section
namespace FirstStops.High.Vector
open Pack

def spend (g : Grid) (m : Books) (u s x y : Nat) :=
  temp g m 16 u s + fork g s x y (line g (g.n+g.peak+1))

def check (g : Grid) (m : Books) (u s x y z : Nat) :=
  leTest (g.n+1) (spend g m u s x y) z

theorem inside_val {g : Grid} (x : Nat) (f : Nat → Nat) {i : Nat} (h : i≤g.n) :
    val g x f i=read x i := ite_eq_left h

theorem outside_val {g : Grid} (x : Nat) (f : Nat → Nat) {i : Nat} (h : g.n<i) :
    val g x f i=f i := ite_eq_right (by omega)

theorem from_check {g : Grid} {m : Books} {u s x y z : Nat}
    (v : g.Valid) (t : Tiny g) (hx : Page g x) (hy : Page g y) (hz : Page g z)
    (h : check g m u s x y z=true)
    (i : Nat) (hi : i≤g.n) :
    2*J g m u s 16 i + val g x g.ramp (g.down s i) + val g y g.ramp (g.up i) ≤
      2*val g z g.ramp i := by
  obtain ⟨a,b⟩ := fork_rule v hx.small hy.small (line_pad t)
    (fun _ _ h => below_line t h) (by decide) s
  let X := temp g m 16 u s
  let Y := fork g s x y (line g (g.n+g.peak+1))
  have c : Short g X 65536 := temp_short v m 16 u s
  have small (j : Nat) (hj : j<g.n+1) : read X j+read Y j<8388608 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (c.2 _ (Nat.le_of_lt_succ hj))
      (a.2 _ (Nat.le_of_lt_succ hj))) (by decide)
  have e := pack_add (temp_fit g m 16 u s) (show Fit 24 (g.n+1) Y from avg_fit _ _ _)
    (fun j hj => Nat.lt_trans (small j hj) (by decide))
  have d : Light (g.n+1) (X+Y) := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.le_of_eq (e.2 _ hj)) (small j hj)
  have h' := le_test d hz.light e.1 hz.fit h i (Nat.lt_succ_of_le hi)
  have r : read X i+read Y i≤read z i := Nat.le_trans
    (Nat.le_of_eq (e.2 _ (Nat.lt_succ_of_le hi)).symm) h'
  have q : read Y i=_ := b i hi
  rw [q] at r
  rw [J,inside_val _ _ hi,inside_val z _ hi]
  change 2*read X i + _ + _ ≤ _
  omega

theorem outside {g : Grid} {m : Books} {x : Nat} (v : g.Valid) (hx : Page g x)
    (s u y z i : Nat) (h : g.n<i) :
    2*J g m u s 16 i + val g x g.ramp (g.down s i) + val g y g.ramp (g.up i) ≤
      2*val g z g.ramp i := by
  have hh := v.high
  have hh' := v.tall
  have hd : g.down s i=i-g.d := by
    unfold Grid.down Grid.cutoff
    split <;> rw [ite_eq_right (by omega)]
  have hu : g.up i=i+g.peak := by
    rw [Grid.up,ite_eq_right (by omega),ite_eq_left h]
  rw [J,outside_val _ _ h,hd,hu,outside_val y _ (by omega : g.n<i+g.peak),
    outside_val z _ h]
  have a := hx.edge (i-g.d) (by omega)
  have b := v.tail
  change 2*45555 + _ + _ ≤ _
  unfold Grid.ramp at a ⊢
  rw [Nat.mul_sub] at a
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_left g.rate (by omega : g.d≤i)
  omega

abbrev Board := Nat → Nat → Nat
def ledger (g : Grid) (m : Books) (p : Board) : Ledger g m :=
  ⟨J g m,fun u s => val g (p u s) g.ramp⟩

def Certified (g : Grid) (m : Books) (p : Board) (u s : Nat) :=
  pageCheck g (p u s)=true ∧
  check g m u s (p u (evenTag s)) (p (g.next u) (oddTag s)) (p u s)=true

theorem funded {g : Grid} {m : Books} {p : Board} (v : g.Valid) (b : ValidBooks g m)
    (t : Tiny g) (h : ∀ u, 11≤u → u≤g.cap → ∀ s, Tag s → Certified g m p u s) :
    (ledger g m p).Valid := by
  refine ⟨v,b,fun u s _ _ _ hi => J_init _ _ _ _ hi,
    fun u s l i _ _ _ _ => J_step v m u s l i,?_⟩
  intro u s i low hu hs _
  have hx := page_proof t (h u low hu _ hs.left).1
  have hy := page_proof t (h (g.next u) (by unfold Grid.next;omega) (Nat.min_le_right _ _) _ (Tag.right s)).1
  have hz := page_proof t (h u low hu _ hs).1
  by_cases he : i≤g.n
  · exact from_check v t hx hy hz (h u low hu _ hs).2 _ he
  · exact outside (m:=m) v hx s u _ _ i (by omega)

end FirstStops.High.Vector
end

-- HighRows
section
namespace FirstStops.High.Vector

structure Column where
  t1 : Nat
  t2 : Nat
  t4 : Nat
  t5 : Nat
  t7 : Nat
  t8 : Nat

def Column.get (x : Column) : Nat → Nat
  | 1 => x.t1
  | 2 => x.t2
  | 4 => x.t4
  | 5 => x.t5
  | 7 => x.t7
  | 8 => x.t8
  | _ => 0

def six (q : Nat → Bool) := q 1 && q 2 && q 4 && q 5 && q 7 && q 8

theorem six_ok {q : Nat → Bool} (h : six q=true) {s : Nat} (v : Tag s) : q s=true := by
  simp only [six,Bool.and_eq_true] at h
  have e : s=1 ∨ s=2 ∨ s=4 ∨ s=5 ∨ s=7 ∨ s=8 := by unfold Tag at v; omega
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h4⟩,h5⟩,h7⟩,h8⟩ := h
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

def checkPair (g : Grid) (m : Books) (u : Nat) (x y : Column) :=
  six (fun s => pageCheck g (x.get s) &&
    check g m u s (x.get (evenTag s)) (y.get (oddTag s)) (x.get s))

def rowBook (c : Nat → Column) (u s : Nat) := (c u).get s

theorem pass {g : Grid} {m : Books} {c : Nat → Column}
    (v : g.Valid) (b : ValidBooks g m) (t : Tiny g)
    (h : ∀ u, 11≤u → u≤g.cap → checkPair g m u (c u) (c (g.next u))=true) :
    (ledger g m (rowBook c)).Valid := by
  apply funded v b t
  intro u lo hi s hs
  have p := six_ok (h u lo hi) hs
  rw [Bool.and_eq_true] at p
  exact p

theorem splitInterval {P : Nat → Prop} {a b m : Nat}
    (x : ∀ i, a≤i → i≤m → P i) (y : ∀ i, m+1≤i → i≤b → P i) :
    ∀ i, a≤i → i≤b → P i := by
  intro i hi hj
  by_cases h : i≤m
  · exact x _ hi h
  · exact y _ (by omega) hj

theorem singleInterval {P : Nat → Prop} {a : Nat} (x : P a) :
    ∀ i, a≤i → i≤a → P i := by
  intro i hi hj
  rwa [Nat.le_antisymm hj hi]

end FirstStops.High.Vector
end

-- HighArea
section
namespace FirstStops.High
namespace Grid
variable (g : Grid)

def EndIndex (y i : Nat) : Prop :=
  i≤g.n ∧ y≤g.level i ∧ (i=0 ∨ g.level (i-1)<y)

def hitIndex (y i : Nat) :=
  Nat.ble i g.n && Nat.ble y (g.level i) && (Nat.beq i 0 || Nat.blt (g.level (i-1)) y)

theorem target {y i : Nat} (p : g.hitIndex y i=true) : g.EndIndex y i := by
  simp only [hitIndex,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at p
  exact ⟨p.1.1,p.1.2,p.2⟩

noncomputable def index (y : Nat) : Nat := by
  classical
  exact if e : ∃ i, i≤g.n ∧ y≤g.level i ∧ ∀ j, j<i → ¬ y≤g.level j then
    Classical.choose e else 0

theorem index_ok {y : Nat} (hy : y≤g.level g.n) :
    g.index y≤g.n ∧ y≤g.level (g.index y) ∧ ∀ j, j<g.index y → ¬ y≤g.level j := by
  have e := first (p:=fun i => y≤g.level i) hy
  rw [index,dite_eq_left e]
  exact Classical.choose_spec e

theorem index_eq (v : g.Valid) {y i : Nat} (h : g.EndIndex y i) :
    g.index y=i := by
  obtain ⟨hi,hy,e⟩ := h
  obtain ⟨_,hle,r⟩ := g.index_ok (Nat.le_trans hy (g.increase v hi (Nat.le_refl _)))
  apply Nat.le_antisymm (Nat.le_of_not_gt fun a => r i a hy)
  apply Nat.le_of_not_gt
  intro hn
  have a := g.increase v (by omega : g.index y≤i-1) (by omega)
  omega

end Grid

def widths (g : Grid) (p : Nat → Nat) (i : Nat) :=
  (g.level (i+1)-g.level i)*p (i+1)
def area (g : Grid) (p : Nat → Nat) (n : Nat) := span (widths g p) 0 n

noncomputable def unitPrice (g : Grid) (p : Nat → Nat) (j : Nat) :=
  if j<g.level 0 then 0 else p (g.index (j+1))

theorem area_next (g : Grid) (p : Nat → Nat) (i : Nat) :
    area g p (i+1)=area g p i+(g.level (i+1)-g.level i)*p (i+1) := by
  rw [area,span,Nat.zero_add];rfl

theorem span_next (f : Nat → Nat) (i n : Nat) : span f i (n+1)=span f i n+f (i+n) :=
  span.eq_2 _ _ _

theorem piece {g : Grid} (v : g.Valid) (p : Nat → Nat) {i n : Nat}
    (h : i<g.n) (hn : g.level i+n≤g.level (i+1)) :
    span (unitPrice g p) (g.level i) n = n*p (i+1) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    have e : g.EndIndex (g.level i+n+1) (i+1) := ⟨h,by omega,Or.inr (by rw [Nat.add_sub_cancel];omega)⟩
    have b := g.increase v (Nat.zero_le i) (Nat.le_of_lt h)
    rw [span,ih (by omega),unitPrice,ite_eq_right (by omega),g.index_eq v e,Nat.succ_mul]

theorem area_end {g : Grid} (v : g.Valid) (p : Nat → Nat) {i : Nat} (hi : i≤g.n) :
    span (unitPrice g p) 0 (g.level i) = area g p i := by
  induction i with
  | zero =>
    have t (j : Nat) (h : j≤g.level 0) : span (unitPrice g p) 0 j=0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [span,ih (by omega),Nat.zero_add,Nat.zero_add,unitPrice,ite_eq_left (by omega)]
    exact t _ (Nat.le_refl _)
  | succ i ih =>
    have m := v.mono i (by omega)
    rw [show g.level (i+1)=g.level i+(g.level (i+1)-g.level i) by omega,
      span_add,Nat.zero_add,ih (by omega),piece v p hi (by omega),area_next]

theorem area_at {g : Grid} (v : g.Valid) (p : Nat → Nat) {i y : Nat}
    (h : g.EndIndex y i) (hy : g.level 0≤y) :
    span (unitPrice g p) 0 y = area g p i - (g.level i-y)*p i := by
  obtain ⟨hi,hm,hl⟩ := h
  cases i with
  | zero =>
    rw [Nat.le_antisymm hm hy,area_end v p hi,Nat.sub_self,Nat.zero_mul,Nat.sub_zero]
  | succ i =>
    have hf : g.level i<y := by rw [Nat.add_sub_cancel] at hl; omega
    have d := piece v p (i:=i) (n:=y-g.level i) hi (by omega)
    have b := span_add (unitPrice g p) 0 (g.level i) (y-g.level i)
    rw [Nat.zero_add,Nat.add_sub_of_le (Nat.le_of_lt hf),area_end v p (by omega),d] at b
    have a : (g.level (i+1)-g.level i)*p (i+1) =
        (y-g.level i)*p (i+1)+(g.level (i+1)-y)*p (i+1) := by
      rw [← Nat.add_mul,show y-g.level i+(g.level (i+1)-y)=g.level (i+1)-g.level i by omega]
    rw [b,area_next,a,← Nat.add_assoc,Nat.add_sub_cancel]

theorem folded_area {g : Grid} (v : g.Valid) (p : Nat → Nat) {h w i j : Nat}
    (e : g.EndIndex h i) (f : g.EndIndex (h-w) j)
    (hw : g.level 0≤h-w) :
    span (fun r => p (g.index (h-r))) 0 w =
      (area g p i-(g.level i-h)*p i)-(area g p j-(g.level j-(h-w))*p j) := by
  rw [← area_at v p e (by omega),← area_at v p f hw]
  have hz := v.seed
  have q (n : Nat) (hn : n≤w) : span (fun r => p (g.index (h-r))) 0 n +
      span (unitPrice g p) 0 (h-n)=span (unitPrice g p) 0 h := by
    induction n with
    | zero => simp [span]
    | succ n ih =>
      have a := ih (by omega)
      rw [show h-n=h-(n+1)+1 by omega,span_next (unitPrice g p),Nat.zero_add,unitPrice,
        ite_eq_right (by omega),show h-(n+1)+1=h-n by omega] at a
      rw [span,Nat.zero_add,Nat.add_right_comm,Nat.add_assoc]
      exact a
  exact (Nat.sub_eq_of_eq_add (q _ (Nat.le_refl _)).symm).symm

end FirstStops.High
end

-- HighCache
section
namespace FirstStops.High.Vector

def cutArea (g : Grid) (x start n : Nat) := span (widths g (dex 24 x)) start n
def cache (table : Nat) := dex 56 table
def checkCache (g : Grid) (x table : Nat) := Nat.beq (cache table 0) 0 &&
  allAt (fun j => Nat.beq (cache table (j+1)) (cache table j + cutArea g x (j*8) 8)) (g.n/8)

def prefixSum (g : Grid) (x table y i : Nat) :=
  let a := i/8
  cache table a + cutArea g x (a*8) (i % 8) - (g.level i-y)*dex 24 x i

theorem cut_ok {g : Grid} {x i n : Nat} (hi : i+n≤g.n) :
    cutArea g x i n=span (widths g (val g x g.ramp)) i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cutArea,span,show span (widths g (dex 24 x)) i n=cutArea g x i n by rfl,
       ih (by omega),span_next _ i n,widths,widths,inside_val _ _ (by omega : i+n+1≤g.n),
       dex_eq]

theorem cache_ok {g : Grid} {x t : Nat} (h : checkCache g x t=true)
    {j : Nat} (hj : j≤g.n/8) :
    cache t j=area g (val g x g.ramp) (j*8) := by
  simp only [checkCache,Bool.and_eq_true,Nat.beq_eq] at h
  induction j with
  | zero => exact h.1
  | succ j ih =>
    have a := allAt_ok h.2 j (by omega)
    simp only [Nat.beq_eq] at a
    rw [a,ih (by omega),cut_ok (by omega),Nat.succ_mul j 8]
    have e := span_add (widths g (val g x g.ramp)) 0 (j*8) 8
    rw [Nat.zero_add] at e
    exact e.symm

theorem prefix_ok {g : Grid} {x t y i : Nat} (h : checkCache g x t=true)
    (hi : i≤g.n) :
    prefixSum g x t y i = area g (val g x g.ramp) i - (g.level i-y)*val g x g.ramp i := by
  unfold prefixSum
  dsimp only
  rw [cache_ok h (by omega : i/8≤g.n/8),cut_ok (by omega),
    inside_val x _ hi,dex_eq]
  have e := span_add (widths g (val g x g.ramp)) 0 (i/8*8) (i % 8)
  rw [show i/8*8+i % 8=i by omega,Nat.zero_add] at e
  exact congrArg (fun j => j-(g.level i-y)*read x i) e.symm

def ready (g : Grid) (p tab : Board) :=
  ∀ u, 11≤u → u≤17 → ∀ s, Tag s → checkCache g (p u s) (tab u s)=true

theorem cache_six {g : Grid} {x t : Column}
    (h : six (fun s => checkCache g (x.get s) (t.get s))=true) :
    ∀ s, Tag s → checkCache g (x.get s) (t.get s)=true :=
  fun _ hs => six_ok h hs

end FirstStops.High.Vector
end

-- HighBill
section
namespace FirstStops.High

def multiplier (x : Nat) := 3^(odds 16 x)
def height (x : Nat) := incPart 6 16 x

theorem positive (x : Nat) : 0<multiplier x := Nat.pow_pos (by decide)

def tick (x p L : Nat) := Reach 0 L (6*multiplier x-p) (multiplier x) x

theorem shift_multiplier (r q : Nat) : multiplier (r+2^16*q)=multiplier r := by
  rw [multiplier,multiplier,(lift_path _ _ _).1]

theorem scaled_flow {t p : Nat} (ht : p≤6*t) (j x : Nat) :
    flow (6*t-p) t j x + p*3^(odds j x)=t*incPart 6 j x := by
  unfold flow incPart
  rw [Nat.add_right_comm,Nat.mul_comm p,← Nat.mul_add,Nat.sub_add_cancel ht,Nat.mul_add]
  ac_rfl

theorem reshuffle (a b c d : Nat) : a*(b*c)*d=a*(b*d)*c := by ac_rfl

theorem width_test {k L r q p j d s : Nat}
    (h : Reach 0 L (6*multiplier r-p) (multiplier r) (r+2^k*(3*q)))
    (hp : p≤6*multiplier r) (hk : k≤L) (h16 : k≤16)
    (e : echo 0 k 3 r j d s=true) :
    p < 3^(odds 16 r-odds j r)*lost 6 j r d s := by
  have a := apply_echo hk h e
  simp only [echo,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at e
  have hd : d≤j := by omega
  have bj : j≤16 := by omega
  have vo : odds j r≤odds 16 r := by
    have z := odds_add j (16-j) r
    rw [Nat.add_sub_of_le bj] at z
    omega
  have eu : multiplier r=3^(odds j r)*3^(odds 16 r-odds j r) := by
    rw [multiplier,← Nat.pow_add,Nat.add_sub_of_le vo]
  have b : multiplier r*(2^(j-d)*incPart 6 d s) <
      flow (6*multiplier r-p) (multiplier r) j r := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^d)
    apply Nat.lt_of_le_of_lt _ a
    apply Nat.le_of_eq
    rw [show 2^j=2^(j-d)*2^d by rw [← Nat.pow_add,Nat.sub_add_cancel hd]]
    exact reshuffle _ _ _ _
  have c := scaled_flow hp j r
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(odds j r))
  rw [← Nat.mul_assoc,← eu,lost,Nat.mul_sub,Nat.mul_comm (3^_) p]
  omega

def endCode (k r d s : Nat) :=
  echo 0 k 3 r k d s && Nat.beq (lost 6 k r d s) 0

theorem dead {k r d s L q p : Nat} (hk : k≤16) (hL : 16≤L) (e : endCode k r d s=true)
    (h : tick (r+2^k*(3*q)) p L)
    (hp : p≤6*multiplier (r+2^k*(3*q))) : False := by
  simp only [endCode,Bool.and_eq_true,Nat.beq_eq] at e
  unfold tick at h
  have a := apply_echo (by omega : k≤L) h e.1
  have v := Nat.le_of_sub_eq_zero e.2
  have g := scaled_flow hp k r
  have b : d≤k := by
    simp only [echo,Bool.and_eq_true,Nat.blt_eq] at e
    omega
  have c := Nat.mul_le_mul_right (2^d) (Nat.mul_le_mul_left
    (multiplier (r+2^k*(3*q))) v)
  rw [show ∀ t z : Nat, t*(2^(k-d)*z)*2^d=t*2^k*z by
      intro t z
      rw [show 2^k=2^(k-d)*2^d by rw [← Nat.pow_add,Nat.sub_add_cancel b]]
      ac_rfl] at c
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_right (2^d) (Nat.le_of_add_right_le
    (Nat.le_of_eq g))) c) a

def limitWidth (r j d s : Nat) := 3^(odds 16 r-odds j r)*lost 6 j r d s

theorem entry {r q p L j d s : Nat} (hk : 16≤L)
    (h : tick (r+2^16*(3*q)) p L) (hp : p≤6*multiplier r)
    (e : echo 0 16 3 r j d s=true) :
    p<limitWidth r j d s ∧
    Reach 16 (L-16) (height r-p) 65536 (path 16 r+3^(odds 16 r+1)*q) := by
  unfold tick at h
  rw [shift_multiplier] at h
  refine ⟨width_test h hp hk (Nat.le_refl _) e,?_⟩
  have a := h.take (i:=16) (k:=L-16) (m:=16) (by omega) (by omega)
  rw [flow_lift,(lift_path _ _ _).2,← Nat.mul_assoc _ 3,← Nat.pow_succ (3:Nat) (odds 16 r)] at a
  have b : flow (6*multiplier r-p) (multiplier r) 16 r=multiplier r*(height r-p) := by
    have v := scaled_flow hp 16 r
    change _ + p*multiplier r = multiplier r*height r at v
    rw [Nat.mul_sub]
    rw [Nat.mul_comm p] at v
    omega
  rw [b] at a
  apply a.enlarge (c:=height r-p) (d:=65536) (by decide)
  apply Nat.le_of_eq
  rw [show (2:Nat)^16=65536 by decide]
  exact (show ∀ a b c : Nat, a*b*c=b*(a*c) by intro a b c;ac_rfl) _ _ _

end FirstStops.High
end

-- HighReceipt
section
namespace FirstStops.High
open FirstStops.High.Vector

def countOdd (r : Nat) := odds 16 r+1
def label (r : Nat) := path 16 r % 9

def checkEnd (g : Grid) (r j d y hi lo : Nat) :=
  let w := limitWidth r j d y
  Nat.blt 0 (r % 3) && Nat.ble 11 (countOdd r) && Nat.ble (countOdd r) 17 &&
  echo 0 16 3 r j d y && Nat.ble w (3*multiplier r) && Nat.ble 393216 (height r-w) &&
  g.hitIndex (height r) hi && g.hitIndex (height r-w) lo

def evalEnd (g : Grid) (p tab : Board) (r j d y hi lo : Nat) :=
  let w := limitWidth r j d y
  let x := p (countOdd r) (label r)
  let t := tab (countOdd r) (label r)
  let a := prefixSum g x t (height r) hi
  let b := prefixSum g x t (height r-w) lo
  (a-b)*3^(16-odds 16 r)

structure Receipt {g : Grid} {m : Books} (t : Ledger g m) (r j d y A : Nat) : Prop where
  unit : 0<r % 3
  floor : 11≤countOdd r
  ceil : countOdd r≤17
  window : echo 0 16 3 r j d y=true
  upper : limitWidth r j d y≤3*multiplier r
  bottom : g.level 0≤height r-limitWidth r j d y
  top : height r≤g.level g.n
  cost : span (fun a => t.P (countOdd r) (label r) (g.index (height r-a))) 0
    (limitWidth r j d y)*3^(16-odds 16 r)=A

theorem receipt {g : Grid} {p tab : Board} {r j d y hi lo : Nat} (m : Books) (v : g.Valid)
    (h : ready g p tab) (e : checkEnd g r j d y hi lo=true) :
    Receipt (ledger g m p) r j d y (evalEnd g p tab r j d y hi lo) := by
  simp only [checkEnd,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨un,l⟩,b⟩,eq⟩,upp⟩,lb⟩,th⟩,tl⟩ := e
  have a := g.target th
  have c := g.target tl
  rw [← v.seed] at lb
  have u := to_tag (mod_path (Nat.ne_of_gt un) 16)
  have data := h _ l b (label r) u
  refine ⟨un,l,b,eq,upp,lb,Nat.le_trans a.2.1 (g.increase v a.1 (Nat.le_refl _)),?_⟩
  have z := folded_area v (val g (p (countOdd r) (label r)) g.ramp) a c lb
  unfold evalEnd
  dsimp only
  rw [prefix_ok data a.1,prefix_ok data c.1,← z]
  rfl

inductive Plan where
  | stop (d y : Nat)
  | live (j d y hi lo : Nat)
  | pair (l r : Plan)

namespace Plan

def test (g : Grid) : Plan → Nat → Nat → Bool
  | stop d y,k,r => endCode k r d y
  | live j d y a b,k,r => Nat.beq k 16 && checkEnd g r j d y a b
  | pair x y,k,r => Nat.blt k 16 && test g x (k+1) r && test g y (k+1) (r+3*2^k)

def tally (g : Grid) (p tab : Board) : Plan → Nat → Nat → Nat
  | stop _ _,_,_ => 0
  | live j d y hi lo,_,r => evalEnd g p tab r j d y hi lo
  | pair x y,k,r => tally g p tab x (k+1) r + tally g p tab y (k+1) (r+3*2^k)

end Plan
end FirstStops.High
end
