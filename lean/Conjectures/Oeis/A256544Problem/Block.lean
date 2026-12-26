import Conjectures.Oeis.A256544Problem.Local
import Conjectures.Oeis.A153330Goal3.Strata.Lanes
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Local
open A153330Goal3Proof.Strata.Packed hiding rep force
variable {m n x i j k : ℕ} {f : ℕ → ℕ}

@[simp] theorem force_eq {α : Sort _} (v : ℕ) (f : ℕ → α) : Local.force v f=f v := by
  cases v <;> rfl

theorem scan_at {q : ℕ → Bool} (h : scan q k i x=true) (hj : j<2^k)
    (hx : lane 13 x j ≠ 0) : q (i+j)=true := by
  have hn : ¬Nat.beq x 0 = true := by simp only [Nat.beq_eq];rintro rfl;simp at hx
  induction k generalizing x i j with
  | zero =>
    have he : j=0 := by simpa using hj
    subst j
    simpa only [scan,Bool.or_eq_true,hn,Bool.false_eq_true,false_or,add_zero] using h
  | succ k ih =>
    rw [scan,ite_eq_right hn,Bool.and_eq_true] at h
    rw [show Nat.shiftLeft 13 k=13*2^k from Nat.shiftLeft_eq 13 k,
      show Nat.shiftLeft 1 k=2^k by simpa using Nat.shiftLeft_eq 1 k] at h
    change scan q k i (x &&& ((1 <<< (13*2^k))-1))=true ∧
      scan q k (i+2^k) (x >>> (13*2^k))=true at h
    by_cases he : j<2^k
    · have hw : lane 13 (x &&& ((1 <<< (13*2^k))-1)) j ≠ 0 := by
        rw [lane_lo,ite_eq_left he];exact hx
      exact ih h.1 he hw (by simp only [Nat.beq_eq];intro hg;rw [hg,lane_zero] at hw;contradiction)
    rw [pow_succ] at hj
    have hw : lane 13 (x >>> (13*2^k)) (j-2^k) ≠ 0 := by
      rw [lane_drop,Nat.sub_add_cancel (by omega : 2^k≤j)];exact hx
    rw [show i+j=i+2^k+(j-2^k) by omega]
    exact ih h.2 (by omega) hw
      (by simp only [Nat.beq_eq];intro hg;rw [hg,lane_zero] at hw;contradiction)

theorem every_at {q : ℕ → Bool} (h : every q x=true) (hj : j<1024)
    (hx : lane 13 x j = 4096) : q j=true := by
  simpa using scan_at (q:=q) (k:=10) (i:=0) h hj (by rw [hx];decide)

theorem pack_enc (f : ℕ → ℕ) (hf : ∀ i, f i<8192) (k i : ℕ) :
    Enc 13 (2^k) (pack f k i) (fun j => f (i+j)) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,pack]
    exact (enc_single (w:=13) (by decide) (hf i)).congr
      (by intro j hj;rw [show j=0 by omega,add_zero])
  | succ k ih =>
    rw [pack,pow_succ,show Nat.shiftLeft 1 k=2^k by simpa using Nat.shiftLeft_eq 1 k]
    change Enc 13 (2^k*2) (pack f k i ||| (pack f k (i+2^k) <<< (13*2^k))) _
    apply enc (by decide)
    intro j
    rw [lane_lor,lane_up,(ih i).atLane,(ih (i+2^k)).atLane]
    by_cases h : j<2^k
    · simp [h,show j<2^k*2 by omega]
    have hh : j-2^k < 2^k ↔ j<2^k*2 := by omega
    simp only [ite_eq_right h,Nat.zero_or,hh,show i+2^k+(j-2^k)=i+j by omega]

theorem cut_get (k x : ℕ) (h : ∀ i<n, lane 13 x (i+k)=f i) :
    Enc 13 n (cut n (x >>> (13*k))) f := by
  apply enc (by decide)
  intro i
  change lane 13 ((x >>> (13*k)) &&& ((1 <<< (13*n))-1)) i=_
  rw [lane_lo,lane_drop]
  split
  · exact h _ ‹_›
  rfl

theorem repeated {a : ℕ} (n : ℕ) (ha : a<8192) :
    Enc 13 n (Local.rep n a) (fun _ => a) :=
  enc_rep (w:=13) (by decide) n a ha

theorem tri_lt (hm : 0 < m) (x : ℕ) : tri m x < m := Nat.mod_lt _ hm

theorem tri_period (m i c : ℕ) : tri m (i+c % (2*m))=tri m (i+c) := by
  change (i+c % (2*m))*(i+c % (2*m)+1)/2 % m=(i+c)*(i+c+1)/2 % m
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
  have he : i+c % (2*m) ≡ i+c [MOD 2*m] := by simp [Nat.ModEq]
  exact congrArg (fun z => z/2) (show _ % (2*m)=_ % (2*m) from he.mul (he.add (Nat.ModEq.refl 1)))

structure Sizes (m n : ℕ) : Prop where
  pos : 0 < m
  sub : n ≤ m
  max : m ≤ 937

theorem Sizes.tap (h : Sizes m n) (c : ℕ) :
    Enc 13 n (Local.tap m n c) (fun j => tri m (4*j+c)) := by
  simp only [Local.tap,force_eq]
  let a := c % (2*m)
  let b := a % 4
  change Enc 13 n (cut n (deck m 4 b 11 >>> (13*(a/4)))) _
  apply cut_get
  intro j hj
  have hh : a<2*m := Nat.mod_lt _ (by have := h.pos;omega)
  have hi : j+a/4<2048 := by have := h.sub; have := h.max;omega
  have hp := pack_enc (fun i => tri m (4*i+b)) (fun i => (tri_lt h.pos _).trans_le
    (by have := h.max;omega : m≤8192)) 11 0
  rw [show deck m 4 b 11=pack (fun i => tri m (4*i+b)) 11 0 by rfl,
    hp.get (show j+a/4<2^11 from hi)]
  rw [show 4*(0+(j+a/4))+b=4*j+a by dsimp only [b];omega]
  exact tri_period m (4*j) c

theorem Sizes.deck5 (h : Sizes m n) :
    Enc 13 n (cut n (deck m 5 2 10)) (fun i => tri m (5*i+2)) := by
  have hp := pack_enc (fun i => tri m (5*i+2)) (fun i => (tri_lt h.pos _).trans_le
    (by have := h.max;omega : m≤8192)) 10 0
  have he : deck m 5 2 10=pack (fun i => tri m (5*i+2)) 10 0 := rfl
  apply enc (by decide)
  intro i
  change lane 13 (deck m 5 2 10 &&& ((1 <<< (13*n))-1)) i=_
  rw [lane_lo,he,hp.atLane]
  split
  · rw [ite_eq_left (by have := h.sub;have := h.max;omega : i<2^10),zero_add]
  rfl

end Triad.Local

namespace Triad.Local
open A153330Goal3Proof.Strata.Packed hiding rep force

variable {m n x s i j l u : ℕ} {f : ℕ → ℕ}

theorem side_bound {x : ℕ} (hx : x < m) (s : ℕ) : side m s x < m := by
  change (if Nat.beq s 0 then x else m-1-x) < m
  split <;> omega

theorem measure_lt (hm : 0 < m) (s i : ℕ) : measure m s i < m :=
  side_bound (tri_lt hm _) s

theorem Sizes.sideB (h : Sizes m n) (s : ℕ) (e : Enc 13 n x f)
    (hf : ∀ j<n, f j < m) :
    Enc 13 n (Local.sideB m n s x) (fun j => side m s (f j)) := by
  unfold Local.sideB side
  split
  · exact e
  have hh := repeated n (a:=m-1) (by have := h.max;omega)
  exact hh.sub e (by intro j hj;have := hf j hj;omega)

theorem Sizes.levels (h : Sizes m n) (s : ℕ) :
    Enc 13 n (Local.levels m n s) (measure m s) :=
  h.sideB s h.deck5 (by intros;exact tri_lt h.pos _)

theorem Sizes.flags (h : Sizes m n) (s v : ℕ) (hv : v≤4096) :
    Enc 13 n (Local.flags m n s v) (fun j => if v ≤ measure m s j then 4096 else 0) := by
  have he := (h.levels s).add (repeated n (a:=4096-v) (by omega)) (by
    intro j hj
    change measure m s j+(4096-v)<8192
    have := measure_lt h.pos s j
    have := h.max;omega)
  refine ((repeated n (a:=4096) (by decide)).land he (by decide)).congr ?_
  intro j _
  have := h.max
  have hg := measure_lt h.pos s j
  change 2^12 &&& (measure m s j+(4096-v))=_
  rw [Nat.and_comm,guard_bit (by omega)]
  split_ifs <;> omega

theorem Sizes.between (h : Sizes m n) (s : ℕ) (hu : u≤4096) (hj : j<n)
    (h₁ : l ≤ measure m s j) (h₂ : measure m s j < u) :
    lane 13 (Local.between m n s l u) j=4096 := by
  have hx : ¬Nat.ble u l=true := by rw [Nat.ble_eq];omega
  rw [Local.between,ite_eq_right hx]
  have hi := (h.flags s l (by omega)).sub (h.flags s u hu) (by
    intro i _
    split_ifs <;> omega)
  change lane 13 (Local.flags m n s l-Local.flags m n s u) j=_
  rw [hi.get hj,ite_eq_left h₁,ite_eq_right (by omega : ¬u ≤ measure m s j)]

def Paired (m s i j : ℕ) : Prop :=
  side m s (tri m (4*j+(3*i+3))) ≤ measure m s i+measure m s j ∧
  side m s (tri m (4*j+(4*m-3*i))) ≤ measure m s i+measure m s j

theorem Sizes.compare (h : Sizes m n) (s i c : ℕ) (hj : j<n)
    (hp : side m s (tri m (4*j+c)) ≤ measure m s i+measure m s j) :
    lane 13 (Local.rep n 4096 &&&
      (Local.levels m n s + Local.rep n (4096+measure m s i) - Local.sideB m n s (Local.tap m n c))) j=4096 := by
  have hm := h.max
  have hi := measure_lt h.pos s i
  have e := (h.levels s).add (repeated n (a:=4096+measure m s i) (by omega)) (by
    intro k hk
    change measure m s k+(4096+measure m s i)<8192
    have := measure_lt h.pos s k
    omega)
  have f := h.sideB s (h.tap c) (by intros;exact tri_lt h.pos _)
  have hf (k) := side_bound (tri_lt h.pos (4*k+c)) s
  have g := e.sub f (by intro k _;have := hf k;omega)
  rw [lane_land,(repeated n (a:=4096) (by decide)).get hj,g.get hj,Nat.and_comm]
  have := measure_lt h.pos s j
  change _ &&& 2^12=4096
  rw [guard_bit (by omega),ite_eq_left (by omega)]
  rfl

theorem Sizes.compatible (h : Sizes m n) (hj : j<n) (hc : Paired m s i j) :
    lane 13 (Local.compatible m n s i) j=4096 := by
  have hp := h.compare s i _ hj hc.1
  have hq := h.compare s i _ hj hc.2
  unfold Local.compatible
  change lane 13 (Local.rep n 4096 &&&
    ((Local.levels m n s + Local.rep n (4096+measure m s i) - Local.sideB m n s (Local.tap m n (3*i+3))) &&&
    (Local.levels m n s + Local.rep n (4096+measure m s i) - Local.sideB m n s (Local.tap m n (4*m-3*i))))) j=4096
  rw [←Nat.and_assoc,lane_land,hp]
  rw [lane_land,(repeated n (a:=4096) (by decide)).get hj] at hq
  exact hq

end Triad.Local

namespace Triad.Local
open A153330Goal3Proof.Strata.Packed hiding rep force

def height (m s i j k : ℕ) := measure m s i+measure m s j+measure m s k

structure Shape (m s lo hi i j k : ℕ) : Prop where
  ij : measure m s i ≤ measure m s j
  jk : measure m s j ≤ measure m s k
  lo' : lo ≤ height m s i j k
  hi' : height m s i j k ≤ hi
  a : Paired m s i j
  b : Paired m s i k
  c : Paired m s j k

variable {m n d s i j k lo hi code depth : ℕ}

theorem Shape.sift (h : Shape m s lo hi i j k) (hm : Sizes m n)
    (hu : hi < m) (hx : i<n) (hy : j<n) (hz : k<n)
    (h₀ : plane5 m d n s lo hi code depth=true) : final5 m d code depth i j k=true := by
  have h₁ := h.ij
  have h₂ := h.jk
  have h₃ := h.lo'
  have h₄ := h.hi'
  unfold height at h₃ h₄
  have := hm.max
  have := hm.sub
  have row : row5 m d n s lo hi code depth i=true := by
    apply every_at h₀ (by omega)
    change lane 13 (between m n s 0 (hi/3+1)) i=4096
    exact hm.between s (by omega) hx (by omega) (by omega)
  have cell : cell5 m d n s lo hi code depth i (measure m s i) j=true := by
    apply every_at row (by omega)
    change lane 13 (between m n s (measure m s i) ((hi-measure m s i)/2+1) &&&
      compatible m n s i) j=4096
    rw [lane_land,hm.compatible hy h.a,hm.between s (by omega) hy h₁ (by omega)]
    rfl
  apply every_at cell (by omega)
  let c := measure m s i+measure m s j
  change lane 13 (between m n s (max (measure m s j) (lo-c)) (hi+1-c) &&&
    (compatible m n s i &&& compatible m n s j)) k=4096
  dsimp only [c]
  rw [lane_land,lane_land,hm.compatible hz h.b,hm.compatible hz h.c,
    hm.between s (by omega) hz (by omega) (by omega)]
  rfl

theorem Shape.check (h : Shape m s lo hi i j k) (hm : Sizes m n)
    (hu : hi < m) (hx : i<n) (hy : j<n) (hz : k<n) (hs : s=0 ∨ s=1)
    (h₀ : sieve5 m d n lo hi code depth=true) (ht : 0 < pick code (key m i j k)) :
    Local.check m d 5 (fee m (key m i j k)) (key m i j k) (pick code (key m i j k)-1)
       depth (oddNum i) (oddNum j) (oddNum k)=true := by
  rw [sieve5,Bool.and_eq_true] at h₀
  have hc := h.sift (d:=d) (code:=code) (depth:=depth) hm hu hx hy hz
    (by rcases hs with rfl|rfl;exact h₀.1;exact h₀.2)
  simp only [final5,force_eq,Bool.or_eq_true,Nat.beq_eq] at hc
  exact hc.resolve_left (by omega)

end Triad.Local

end A256544ProblemProof
