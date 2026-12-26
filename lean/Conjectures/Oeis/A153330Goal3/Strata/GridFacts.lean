import Conjectures.Oeis.A153330Goal3.Strata.GridCheck

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Grid
open Strata.Packed Strata.Term
variable {i j r : ℕ}

theorem w_pos : 0 < W := by decide
theorem n_pos : 0 < N := by decide
theorem h_pos : 0 < H := by decide

theorem get_all (hi : i < N) :
    routing i ∧ safeUpper i ∧ supports i ∧
    (i = 0 ∨ level (i-1) < level i) ∧ level i < height ∧
    (i < H ∨ level i ≤ 2*level (i-H)) := by
  have he : N = 8000 := rfl
  have h := all_safe ⟨i/100,by omega⟩ ⟨i % 100,by omega⟩
  change audit (i/100*100+i % 100) = true at h
  rw [show i/100*100+i % 100=i by omega] at h
  exact of_decide_eq_true h

theorem level_mono (h : i ≤ j) (hj : j < N) : level i ≤ level j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with he|he
    · rw [he]
    · have ht := (get_all hj).2.2.2.1
      exact (ih (by omega) (by omega)).trans ((ht.resolve_left (Nat.succ_ne_zero _)).le)

theorem index_ok (hi : i < N) : 1 ≤ dest i ∧ next i ≤ N ∧
    (next i = N ∨ 3*(level i + H) ≤ 2*level (next i)) := (get_all hi).1

theorem upper_ok (hi : i < N) : safeUpper i := (get_all hi).2.1

theorem cap_ok (hi : i < N) :
    B i = 1024 ∨ ∃ p ∈ caps, p.2 = B i ∧ 16*level i ≤ p.1*H := by
  rcases (get_all hi).2.2.1 with h|h
  · exact .inl h
  · obtain ⟨p,hp,t⟩ := List.any_eq_true.mp h
    exact .inr ⟨p,hp,of_decide_eq_true t⟩

theorem cap_le (hi : i < N) : B i ≤ 1024 := by
  rcases cap_ok hi with h|⟨p,hp,hb,_⟩
  · exact h.le
  · have hx : caps.all (fun p => decide (p.2 ≤ 1024)) = true := by decide +kernel
    rw [← hb]
    exact of_decide_eq_true (List.all_eq_true.mp hx p hp)

def UnitR (r : ℕ) := r < 81 ∧ r % 3 ≠ 0

theorem e_good (hr : UnitR r) : UnitR (e r) := by
  unfold UnitR e at *
  omega

theorem o_good (r : ℕ) : UnitR (o r) := by
  unfold UnitR o
  omega

theorem param (hr : UnitR r) :
    0 < initial r ∧ initial r < N ∧ 100 * level (initial r - 1) ≤ H * cents r ∧
      H * cents r < 100 * level (initial r) := param_ok ⟨r,hr.1⟩ hr.2

theorem valid_iff (hr : UnitR r) (hi : i < N) :
    initial r ≤ i ↔ H*cents r < 100*level i := by
  obtain ⟨_,hb,hc,hd⟩ := param hr
  constructor
  · intro h; have := level_mono h hi; omega
  · intro h
    by_contra ht
    have := level_mono (by omega : i ≤ initial r - 1) (by omega : initial r - 1 < N)
    omega

end Strata.Grid

/-! A sequence of masked shifts is checked by running it on the row of indices. -/
namespace Strata.Packed
open Finset

variable {n m w x y : ℕ} {f g h : ℕ → ℕ}

theorem Enc.join (a : Enc w n x f) (b : Enc w m y g)
    (hl : ∀ i < n, f i = h i) (hr : ∀ i < m, g i = h (n+i)) :
    Enc w (n+m) (x + (y <<< (w*n))) h := by
  constructor
  · rw [a.eqn,b.eqn,Nat.shiftLeft_eq,pool,pool,pool,sum_range_add,sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [hl i (mem_range.mp hi)]
    · apply sum_congr rfl
      intro i hi
      rw [hr i (mem_range.mp hi), mul_add w, pow_add]
      ring
  · intro i hi
    by_cases he : i < n
    · rw [← hl i he]; exact a.fit _ he
    have ht : h i = g (i-n) := by rw [hr _ (by omega),Nat.add_sub_of_le (by omega)]
    rw [ht]
    exact b.fit _ (by omega)

theorem maskAll (hw : 0 < w) (n : ℕ) :
    Enc w n ((1 <<< (w*n))-1) (fun _ => 2^w-1) := by
  have hd : 0 < (1 <<< w)-1 := by
    rw [oneShift]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  have hh := enc_rep hw n (2^w-1) (by have := Nat.two_pow_pos w; omega)
  have he : ((1 <<< w)-1) ∣ ((1 <<< (w*n))-1) := by
    rw [oneShift,oneShift,pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  rw [rep, ← oneShift w, Nat.div_mul_cancel he] at hh
  rw [oneShift w] at hh
  exact hh

end Strata.Packed

namespace Strata.Grid
open Strata.Packed
variable {k x y i : ℕ} {f : ℕ → ℕ}

theorem read_eq (x i : ℕ) : read x i = lane W x i := by
  rw [read,Nat.shiftRight_eq_div_pow,oneShift,Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem number_h (t : ℕ) (h : t + 2^k ≤ 2^W) :
    Enc W (2^k) (numbers k t) (fun i => t+i) := by
  induction k generalizing t with
  | zero =>
    rw [numbers,pow_zero]
    apply (enc_single w_pos (show t < 2^W by omega)).congr
    intro i hi
    omega
  | succ k ih =>
    rw [pow_succ,mul_two ] at h
    rw [numbers,pow_succ,mul_two]
    have hpos : (0:ℤ) ≤ ((2^k : ℕ) : ℤ) := Int.natCast_nonneg _
    exact (ih t (by omega)).join (ih (t+2^k) (by omega))
      (fun _ _ => rfl) (by intro i _; omega)

theorem tags_h : Enc W (N+1) tags (fun i => 1+i) := by
  apply enc w_pos
  intro i
  rw [tags,allBits,lane_lo]
  split
  next hi =>
    exact (number_h 1 (by decide : 1+2^13 ≤ 2^W)).get
      (hi.trans_le (by decide : N+1 ≤ 2^13))
  next => rfl

theorem lift_mask (x : ℕ) : ∃ b : ℕ → ℕ, (∀ j, b j ≤ 1) ∧
    Enc W (N+1) (lift x) (fun j => b j * (2^W-1)) := by
  let a := spread 16 13 13 (spread 8 13 13 (spread 4 13 13
    (spread 2 13 13 (spread 1 13 13 x))))
  let b := fun j => lane W a j &&& 1
  have hb (j : ℕ) : b j ≤ 1 := Nat.and_le_right
  have he : Enc W (N+1) (a &&& ones W (N+1)) b := by
    apply enc w_pos
    intro i
    rw [lane_land,ones,(enc_rep w_pos (N+1) 1 (by decide)).atLane]
    split <;> simp [b]
  refine ⟨b,hb,?_⟩
  unfold lift
  simp only [oneShift W]
  apply he.mul
  intro j _
  have := Nat.mul_le_mul_right (2^W-1) (hb j)
  rw [one_mul] at this
  have := Nat.two_pow_pos W
  omega

def Carries (f : ℕ → ℕ) (x y : ℕ) := ∀ i, lane W x i = f (lane W y i)

theorem mask_id (x i : ℕ) : lane W x i &&& (2^W-1) = lane W x i := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt _ _ _)]

theorem Carries.step (a : Carries f x y) (hf : f 0 = 0) (p : Move) :
    Carries f (applyMove x p) (applyMove y p) := by
  have s : Carries f
      (if p.up then x <<< (W*p.shift) else x >>> (W*p.shift))
      (if p.up then y <<< (W*p.shift) else y >>> (W*p.shift)) := by
    intro i
    split
    · rw [lane_up,lane_up]; split <;> [exact hf.symm; apply a]
    · rw [lane_drop,lane_drop]; apply a
  intro i
  obtain ⟨b,hb,he⟩ := lift_mask p.mark
  have hc := (maskAll w_pos (N+1)).sub he (by
    intro j _
    simpa only [one_mul] using Nat.mul_le_mul_right (2^W-1) (hb j))
  simp only [applyMove,allBits,lane_lor,lane_land,he.atLane,hc.atLane]
  by_cases hi : i < N+1
  · simp only [ite_eq_left hi]
    rcases (show b i = 0 ∨ b i = 1 by have := hb i; omega) with h|h
    · simp only [h,zero_mul,tsub_zero,mask_id,Nat.and_zero,Nat.or_zero]
      apply a
    · simp only [h,one_mul,tsub_self,Nat.and_zero,Nat.zero_or,mask_id]
      apply s
  · simp only [ite_eq_right hi,Nat.and_zero,Nat.or_zero,hf]

theorem Carries.many (a : Carries f x y) (hf : f 0 = 0) (ps : List Move) :
    Carries f (ps.foldl applyMove x) (ps.foldl applyMove y) := by
  induction ps generalizing x y with
  | nil => exact a
  | cons p ps ih => exact ih (a.step hf p)

theorem Carries.full (a : Carries f x y) (hf : f 0 = 0) :
    Carries f (gather x) (gather y) := by
  intro i
  rw [gather,gather,lane_lo,lane_lo]
  split
  · exact a.many hf plan i
  · exact hf.symm

end Strata.Grid

namespace Strata.Grid
open Strata.Packed
variable {x y c r t i : ℕ} {f g : ℕ → ℕ}

theorem const_h (x : ℕ) (hx : x < 4294967296) :
    Enc W N (unit x) (fun _ => x) := enc_rep w_pos _ x hx

theorem table_h (h : x >>> (W*N) = 0) : Enc W N x (read x) := by
  apply enc' w_pos
  · intro j _
    rw [read_eq]
  · intro j hj
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, ← lane_drop,h,lane_zero]

def right (f : ℕ → ℕ) (c i : ℕ) := if next i < N then f (next i) else c
def left (f : ℕ → ℕ) (i : ℕ) := if i < H then 0 else f (i-H)

theorem odd_h (a : Enc W N x f) (hc : c < 2^W) : Enc W N (oddChild x c) (right f c) := by
  let b := fun j => if j < N then f j else c
  have he : Enc W (N+1) (x + (c <<< (W*N))) b := by
    apply a.join (enc_single w_pos hc)
    · intro j hj; simp only [b,ite_eq_left hj]
    · intro j _; simp only [b,ite_eq_right (by omega : ¬N+j < N)]
  let t := fun j => if j = 0 then 0 else b (j-1)
  have ht : t 0 = 0 := rfl
  have h : Carries t (x + (c <<< (W*N))) tags := by
    intro j
    rw [he.atLane,tags_h.atLane]
    split
    · simp [t]
    · exact ht.symm
  apply enc' w_pos
  · intro j hj
    rw [oddChild,h.full ht j,← read_eq]
    change t (dest j) = _
    rw [show t (dest j) = b (dest j-1) from ite_eq_right (by have := (index_ok hj).1; omega)]
    rfl
  · intro j hj
    rw [oddChild,gather,lane_lo,ite_eq_right (not_lt.mpr hj)]

theorem even_h (a : Enc W N x f) : Enc W N (evenChild x) (left f) := by
  apply enc w_pos
  intro j
  rw [evenChild,lane_lo,lane_up]
  split
  next hj => rw [a.get (by omega : j-H < N)]; rfl
  next => rfl

theorem valid_h (hr : UnitR r) : Enc W N (valid r)
    (fun j => if initial r ≤ j then 2^W-1 else 0) := by
  have hl : Enc W N ((1 <<< (W*initial r))-1)
      (fun j => if j < initial r then 2^W-1 else 0) := by
    apply enc w_pos
    intro j
    rw [(maskAll w_pos (initial r)).atLane]
    have := (param hr).2.1
    split <;> split <;> omega
  apply ((maskAll w_pos N).sub hl (by intro j _; split <;> omega)).congr
  intro j _
  split <;> split <;> omega

def active (r : ℕ) (f : ℕ → ℕ) (i : ℕ) := if initial r ≤ i then f i else 0

theorem restricted (a : Enc W N x f) (hr : UnitR r) :
    Enc W N (x &&& valid r) (active r f) := by
  apply (a.land (valid_h hr) w_pos).congr
  intro j hj
  unfold active
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (a.fit j hj)]
  · rw [Nat.and_zero]

theorem lower_h (a : Enc W N x f) (b : Enc W N y g) (ha : ∀ i < N, f i ≤ 1024)
    (hb : ∀ i < N, g i ≤ 1024) :
    Enc W N (lower x y) (fun i => min (f i) (g i)) := by
  have hw : 2^W = 4294967296 := rfl
  let d := ((x + unit 2048 - y) &&& unit 2048) >>> 11
  let bit := fun i => if g i ≤ f i then 1 else 0
  have hm := const_h 2048 (by decide)
  have hx := (a.add hm (by intro j hj; have := ha j hj; omega)).sub b
    (by intro j hj; have := hb j hj; omega)
  have hd : Enc W N d bit := by
    apply (hx.land hm w_pos).shr_exact w_pos
    intro j hj
    have := ha j hj
    rw [show 2048 = 2^11 from rfl,guard_bit (by omega)]
    unfold bit
    split <;> split <;> omega
  have ht (j : ℕ) : bit j*2047 ≤ 2047 := by unfold bit; split <;> omega
  have hm' := hd.mul 2047 (by intro j _; have := ht j; omega)
  have hc := (const_h 2047 (by decide)).sub hm' (fun j _ => ht j)
  apply ((b.land hm' w_pos).lor (a.land hc w_pos) w_pos).congr
  intro j hj
  have ms (u : ℕ) (hu : u ≤ 1024) : u &&& 2047 = u := by
    rw [show 2047 = 2^11-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  unfold bit
  split
  next h =>
    simp [ms _ (hb j hj),min_eq_right h]
  next h =>
    simp [ms _ (ha j hj),min_eq_left (by omega : f j ≤ g j)]

theorem half_h (a : Enc W N x f) (hf : ∀ j < N, f j < 4294967295) :
    Enc W N (half x) (fun j => (f j + 1)/2) := by
  have he (j : ℕ) (hj : j < N) : f j+1 < 2^(1+31) := by have := hf _ hj; omega
  have ht := a.add (const_h 1 (by decide)) he
  exact ht.shr_mask w_pos (by decide : 1+31 ≤ W) he

end Strata.Grid

namespace Strata.Grid
open Strata.Packed
variable {k i j c r l : ℕ} {F : ℕ → ℕ → ℕ} {p : ℕ → ℕ}

/-- Sum of even and odd children with overflow bound c. -/
def branch (F : ℕ → ℕ → ℕ) (c r i : ℕ) :=
  left (F (e r)) i + right (F (o r)) c i

def paths : ℕ → ℕ → ℕ → ℕ
  | 0, r => active r (fun _ => 1)
  | k+1, r => active r (branch (paths k) (2^k) r)

def Q (r i : ℕ) := min (paths 10 r i) (B i)

def factor (k : ℕ) := if k < 10 then 0 else coef (104-k)

/-- A single iteration handles both the ordinary tail and the weighted finite range. -/
def X : ℕ → ℕ → ℕ → ℕ
  | 0, r => active r (fun i => U i * (1422*16))
  | k+1, r => active r (fun i =>
    (branch (X k) (615*fac) r i + 1)/2 + Q r i * factor k)

theorem branch_bound (hr : UnitR r) (hi : i < N)
    (h : ∀ r, UnitR r → ∀ i < N, F r i ≤ l) (hc : c ≤ l) :
    branch F c r i ≤ l+l := by
  have he := h _ (e_good hr) (i-H) (by omega)
  apply Nat.add_le_add
  · unfold left; split <;> omega
  · unfold right
    split
    · apply h _ (o_good _); assumption
    · exact hc

theorem branch_h (hr : UnitR r)
    (a : ∀ r, UnitR r → Enc W N (p r) (F r)) (hc : c < 2^W)
    (hf : ∀ i < N, branch F c r i < 2^W) :
    Enc W N (both p c r) (branch F c r) := by
  simp only [both,force_eq]
  exact (even_h (a _ (e_good hr))).add (odd_h (a _ (o_good _)) hc) hf

theorem paths_bound (k : ℕ) (hr : UnitR r) (hi : i < N) :
    paths k r i ≤ 2^k := by
  induction k generalizing i r with
  | zero => simp only [paths, active]; split <;> omega
  | succ k ih =>
    rw [paths,active,pow_succ,mul_two]
    split
    · exact branch_bound hr hi (fun r hr i hi => ih hr hi) le_rfl
    · exact Nat.zero_le _

theorem ordinary_h (hk : k ≤ 10) (hr : UnitR r) :
    Enc W N (ordinary k r) (paths k r) := by
  induction k generalizing r with
  | zero => exact restricted (const_h 1 (by decide)) hr
  | succ k ih =>
    rw [paths,ordinary,oneShift]
    apply restricted _ hr
    have hs : 2^(k+1) ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    rw [pow_succ,mul_two] at hs
    have hw : 2^W = 4294967296 := rfl
    apply branch_h hr (fun _ h => ih (by omega) h) (by omega)
    intro j hj
    exact lt_of_le_of_lt (branch_bound hr hj (fun _ h _ h' => paths_bound k h h') le_rfl)
      (by omega)

theorem Q_le (hr : UnitR r) (hi : i < N) : Q r i ≤ 1024 :=
  (min_le_left _ _).trans (paths_bound 10 hr hi)

theorem terminal_h (hr : UnitR r) : Enc W N (terminal r) (Q r) :=
  lower_h (ordinary_h (k := 10) le_rfl hr) (table_h table_size.1)
    (fun _ hi => paths_bound 10 hr hi) (fun _ hi => cap_le hi)

theorem coef_limits : ∀ i : Fin 105, coef i.val ≤ 1422 := by decide +kernel

theorem factor_le (k : ℕ) : factor k ≤ 2048 := by
  have h : coef (104-k) ≤ 1422 := coef_limits ⟨_,by omega⟩
  unfold factor
  split <;> omega

theorem credit_le (k : ℕ) (hr : UnitR r) (hi : i < N) :
    Q r i * factor k ≤ fac := Nat.mul_le_mul (Q_le hr hi) (factor_le k)

theorem X_bound (k : ℕ) (hr : UnitR r) (hi : i < N) :
    X k r i ≤ (615+k)*fac := by
  induction k generalizing r i with
  | zero =>
    rw [X,active]
    split
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (upper_ok hi).1)
        (by decide : 32000*(1422*16) < (615+0)*fac) |>.le
    · omega
  | succ k ih =>
    rw [X,active]
    split
    · rw [← add_assoc,Nat.succ_mul (615+k) fac]
      have hm : 615*fac ≤ (615+k)*fac := Nat.mul_le_mul_right _ (by omega)
      have hb := branch_bound hr hi (F := X k) (fun _ h _ h' => ih h h') hm
      exact Nat.add_le_add (by omega) (credit_le k hr hi)
    · omega

theorem X_branch_bound (hk : k < 104) (hr : UnitR r) (hi : i < N) :
    branch (X k) (615*fac) r i ≤ 3020000000 := by
  have hb := branch_bound hr hi (F := X k) (fun _ h _ h' => X_bound k h h')
    (Nat.mul_le_mul_right fac (by omega : 615 ≤ 615+k))
  have : fac = 2097152 := rfl
  rw [this] at hb ⊢
  omega

theorem value_h (hk : k ≤ 104) (hr : UnitR r) :
    Enc W N (value k r) (X k r) := by
  have hw : 2^W = 4294967296 := rfl
  have hfac : fac = 2097152 := rfl
  induction k generalizing r with
  | zero =>
    apply restricted _ hr
    apply (table_h table_size.2).mul
    intro j hj
    have : U j ≤ 32000 := (upper_ok hj).1
    change U j * (1422*16) < _
    omega
  | succ k ih =>
    have hb := branch_h hr (F := X k) (p := value k) (fun r h => ih (by omega) h)
      (show 615*fac < 2^W by decide) (fun j hj => (X_branch_bound hk hr hj).trans_lt (by decide))
    have ha := half_h hb (fun j hj => (X_branch_bound hk hr hj).trans_lt (by decide))
    have hd : Enc W N (if k < 10 then 0 else terminal r * coef (104-k))
        (fun j => Q r j * factor k) := by
      have he := (terminal_h hr).mul (factor k)
        (fun j hj => (credit_le k hr hj).trans_lt (by decide))
      unfold factor at he
      split
      next ht =>
        rw [ite_eq_left ht,mul_zero] at he
        simp only [factor,ite_eq_left ht,mul_zero]
        exact enc_zero _ _
      next ht =>
        rw [ite_eq_right ht] at he
        simp only [factor,ite_eq_right ht]
        exact he
    rw [value,X]
    apply restricted _ hr
    exact ha.add hd (by
      intro i hi
      have := X_branch_bound hk hr hi
      have := credit_le k hr hi
      omega)

end Strata.Grid

end A153330Goal3Proof
