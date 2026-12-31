import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Prod
import Conjectures.Goldbach.SharpAvoidedMultipleWeights.PartE

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

variable {q : ι → Klein}

namespace Joint

variable (h : Joint f q s)
include h

theorem no_five (big : 5 ≤ (down s f).card)
    (odd : ∀ i ∈ down s f, (-f i) % 2 = 1) (few : count s f 1 ≤ 1) :
    count s f 2 ≤ 3 := by
  by_contra! many
  obtain ⟨A,uniform⟩ := h.odd_uniform big many odd few
  let w := fun i => q i + ((-f i)/2) • A
  obtain ⟨t,td,choice⟩ := five w A big
  let z := ∑ i ∈ t, (-f i)/2
  let k := z+(t.card:ℤ)/2
  have even : t.card = 2 ∨ t.card = 4 := choice.imp And.left And.left
  have sum : (∑ i ∈ t, -f i) = 2*k := by
    calc
      _ = ∑ i ∈ t, (2*((-f i)/2)+1) :=
        sum_congr rfl fun i hi => by have := odd i (td hi); omega
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
        change 2*z+t.card = 2*k
        unfold k; omega
  have need : t.card < (down s f).card := by omega
  have live : (down s f \ t).Nonempty :=
    sdiff_nonempty.mpr (fun sub => need.not_ge (card_le_card sub))
  have pos : 0 < (∑ i ∈ down s f \ t, -f i) :=
    sum_pos (fun _ hi => neg_pos.mpr (mem_filter.mp (mem_sdiff.mp hi).1).2) live
  have total := sum_sdiff td (f := fun i => -f i)
  rw [h.toData.negative,sum] at total
  have mass := h.toData.sizes.2
  have lo : 0 ≤ k := by
    have l : 0 ≤ z := sum_nonneg fun i hi => by
      have := (mem_filter.mp (td hi)).2
      omega
    unfold k; omega
  have hi : k ≤ count s f 2 := by omega
  obtain ⟨u,us,num,val⟩ := take_value lo hi
  have sub : t ⊆ s := td.trans (filter_subset _ _)
  have dis : Disjoint t u := disjoint_left.mpr fun i ht hu => by
    have := (mem_filter.mp (td ht)).2
    have := val _ hu
    omega
  have costs : (∑ i ∈ t, q i) + k • A = 0 := by
    have eq : (∑ i ∈ t, w i) = (∑ i ∈ t, q i) + z • A := by
      unfold w z; rw [sum_add_distrib,sum_smul]
    unfold k
    rw [add_smul,← add_assoc,← eq]
    rcases choice with ⟨sz,hit⟩|⟨sz,hit⟩
    · rw [hit,sz,show ((2:ℕ):ℤ)/2 = 1 by decide,one_smul,twice]
    rw [hit,sz,show ((4:ℕ):ℤ)/2 = 2 by decide,two_smul,twice,zero_add]
  have ne : t.Nonempty := card_pos.mp (by omega)
  have full := h.joint.least (t ∪ u) (union_subset sub us) (ne.mono subset_union_left)
    ((pair_zero _ _ _).mpr (by
      rw [sum_union dis,sum_union dis,sum_eq_card_nsmul val,nsmul_eq_mul,num,
        sum_eq_card_nsmul (fun i hi => uniform _ (us hi) (val i hi)),← natCast_zsmul,num]
      rw [sum_neg_distrib] at sum
      exact ⟨by omega,costs⟩))
  obtain ⟨i,hi⟩ := live
  obtain ⟨hd,out⟩ := mem_sdiff.mp hi
  obtain ⟨hs,neg⟩ := mem_filter.mp hd
  have mem : i ∈ t ∪ u := full.symm ▸ hs
  have := val i ((mem_union.mp mem).resolve_left out)
  omega

end Joint

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

variable {q : ι → Klein}

def volume (r : ℤ) : ℤ := 5*r-4+3*(r % 2)

theorem volume_bounds (hr : 3 ≤ r) :
    3*r < volume r ∧ 6 < volume r ∧ 2*(volume r/2) = volume r := by
  unfold volume
  omega

theorem Data.parity (h : Data f s) (lim : ∀ i ∈ s, -r ≤ f i) :
    (r % 2 = 0 → weight s f ≤ r*(down s f).card - odds s f) ∧
    (r % 2 = 1 → weight s f ≤ (r-1)*(down s f).card + odds s f) := by
  have val (x : ℤ) : x*((down s f).card:ℤ) = ∑ _i ∈ down s f, x := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [← h.negative,odds,val,val,← sum_sub_distrib,← sum_add_distrib]
  constructor <;> intro par <;> apply sum_le_sum <;> intro i hi <;>
    have := lim i (mem_filter.mp hi).1 <;> omega

theorem Data.mass_le (h : Data f s) (lim : ∀ i ∈ s, -r ≤ f i) :
    weight s f ≤ r*(down s f).card := by
  rw [← h.negative]
  exact (sum_le_sum (g := fun _ => r)
    (fun i hi => neg_le.mp (lim i (mem_filter.mp hi).1))).trans
    (by rw [sum_const,nsmul_eq_mul,mul_comm,down])

theorem all_odd (eq : odds s f = (down s f).card) :
    ∀ i ∈ down s f, (-f i) % 2 = 1 := by
  intro i hi
  by_contra bad
  have le := sum_le_sum (s := (down s f).erase i)
    (f := fun j => (-f j) % 2) (g := fun _ => (1:ℤ)) (fun _ _ => by omega)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_erase_eq_sub hi] at le
  unfold odds at eq
  have := card_erase_add_one hi
  omega

namespace Joint

variable (h : Joint f q s)
include h

theorem at_six (sz : (down s f).card = 6) :
    ((up s f).card:ℤ) = 3 ∧ weight s f = 6 := by
  have le := h.limit.1
  unfold score at le
  have odd := (odds_bounds s f).2
  have one := count_nonneg s f 1
  have few := h.no_five (by omega) (all_odd (by omega)) (by omega)
  have mass := h.toData.sizes
  have low := h.toData.negative
  have bd : odds s f ≤ weight s f := by
    rw [← low,odds]
    exact sum_le_sum fun _ hi => by have := (mem_filter.mp hi).2; omega
  omega

theorem at_five (lim : ∀ i ∈ s, -r ≤ f i) (sz : (down s f).card = 5) :
    (((up s f).card:ℤ) ≤ 4 ∧ weight s f ≤ 7) ∨
      (count s f 1 = 0 ∧ odds s f = 4 ∧
        2*((up s f).card:ℤ) = weight s f ∧ weight s f ≤ volume r) := by
  have le := h.limit.1
  unfold score at le
  have odd := (odds_bounds s f).2
  have one := count_nonneg s f 1
  have mass := h.toData.sizes
  by_cases eq : odds s f = 5
  · have := h.no_five (by omega) (all_odd (by omega)) (by omega)
    left; omega
  have par := h.toData.parity lim
  rw [sz] at par
  right
  unfold volume
  omega

theorem at_four (hr : 3 ≤ r) (lim : ∀ i ∈ s, -r ≤ f i) (sz : (down s f).card = 4) :
    2*((up s f).card:ℤ) ≤ volume r ∧ weight s f < volume r := by
  have le := h.limit.1
  unfold score at le
  have odd := (odds_bounds s f).2
  have one := count_nonneg s f 1
  have mass := h.toData.sizes
  have par := h.toData.parity lim
  rw [sz] at par
  unfold volume
  omega

theorem border (hr : 3 ≤ r) (lim : ∀ i ∈ s, -r ≤ f i) :
    (((up s f).card:ℤ) ≤ 3*r ∧ (down s f).card ≤ 3 ∧ weight s f ≤ 3*r) ∨
    (((up s f).card:ℤ) ≤ volume r/2 ∧ (down s f).card ≤ 5 ∧ weight s f ≤ volume r) ∨
    (((up s f).card:ℤ) = 3 ∧ (down s f).card = 6 ∧ weight s f = 6) := by
  have high := h.limit.2
  by_cases low : (down s f).card ≤ 3
  · have le := h.toData.mass_le lim
    have := mul_le_mul_of_nonneg_left (show ((down s f).card:ℤ) ≤ 3 by omega)
      (show 0 ≤ r by omega)
    have := h.toData.sizes
    have := count_nonneg s f 2
    left; omega
  by_cases six : (down s f).card = 6
  · have := h.at_six six
    right; right; omega
  right; left
  by_cases five : (down s f).card = 5
  · have := h.at_five lim five
    have := volume_bounds hr
    omega
  have := h.at_four hr lim (by omega)
  omega

end Joint

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical

open QuotaMoves

namespace QuotaPair

noncomputable section

namespace SmallStep

variable {ι : Type*} {s t u : Finset ι} {f : ι → ℤ}
variable {B : Finset (Finset ι)} {i j : ι} {r : ℤ}

namespace Model

abbrev I := ℕ ⊕ ℕ
def A : Klein := fun i => if i = 0 then 1 else 0
def C : Klein := fun i => if i = 0 then 0 else 1

def a : I := Sum.inr 3
def b : I := Sum.inr 4

def old (M : ℤ) := (range M.toNat).disjSum (range 3)
def allRows (M : ℤ) := insert a (insert b (old M))

def step (t h : ℤ) : I → ℤ :=
  Sum.elim (fun _ => 2) (fun i => if i = 4 then -(2*h) else -t)

def label (h : ℤ) : I → Klein := Sum.elim (fun _ => A)
  (fun i => if i = 3 then C else if i = 4 then C+h • A else 0)

def main : ℤ × Klein →+ ℤ × ZMod 2 where
  toFun y := (y.1,y.2 0)
  map_zero' := rfl
  map_add' _ _ := rfl

def extra : ℤ × Klein →+ ZMod 2 where
  toFun y := y.2 1
  map_zero' := rfl
  map_add' _ _ := rfl

variable {M x h : ℤ}

theorem different : a ≠ b := by decide

theorem away (M : ℤ) : a ∉ insert b (old M) ∧ b ∉ old M := by
  simp [a,b,old]

theorem core (M : ℤ) : allRows M \ {a,b} = old M := by
  obtain ⟨left,right⟩ := away M
  ext i
  by_cases one : i = a
  · subst i
    have no : a ∉ old M := fun m => left (mem_insert_of_mem m)
    simp [no]
  by_cases two : i = b
  · subst i; simp [right]
  simp [allRows,one,two]

theorem old_step {i : ℕ} (hi : i ∈ range 3) (x h : ℤ) :
    step x h (Sum.inr i) = -x ∧ label h (Sum.inr i) = 0 := by
  have := mem_range.mp hi
  simp [step,label,show i ≠ 3 by omega,show i ≠ 4 by omega]

theorem core_counts (M x h : ℤ) (pos : 0 < x) :
    (down (old M) (step x h)).card = 3 ∧ (up (old M) (step x h)).card = M.toNat := by
  have dn : down (old M) (step x h) = (∅ : Finset ℕ).disjSum (range 3) := by
    ext i
    cases i with
    | inl k => rw [down,mem_filter]; simp [old,step]
    | inr k =>
      rw [down,mem_filter,old,inr_mem_disjSum,inr_mem_disjSum]
      exact ⟨And.left,fun hi => ⟨hi,by rw [(old_step hi x h).1]; omega⟩⟩
  have up' : up (old M) (step x h) = (range M.toNat).disjSum (∅ : Finset ℕ) := by
    ext i
    cases i with
    | inl k => rw [up,mem_filter]; simp [old,step]
    | inr k =>
      rw [up,mem_filter,old,inr_mem_disjSum,inr_mem_disjSum]
      exact ⟨fun m => by have := (old_step m.1 x h).1; have := m.2; omega,
        fun hi => (notMem_empty _ hi).elim⟩
  simp [dn,up']

theorem period (odd : x % 2 = 1) : ExactPeriod 2 (x • (1 : ZMod 2)+(2:ℤ) • (0:ZMod 2)) := by
  have eq : x • (1 : ZMod 2) = 1 := by
    conv_lhs => rw [show x = x/2*2+1 by omega,add_smul,mul_smul,two_smul,
      CharTwo.add_self_eq_zero,smul_zero,one_smul,zero_add]
  rw [eq,smul_zero,add_zero]
  constructor
  · change (2:ℤ) • (1:ZMod 2) = 0
    rw [two_smul,CharTwo.add_self_eq_zero]
  intro k kp kd
  rw [show k = 1 by omega,one_smul]
  exact one_ne_zero

end Model

end SmallStep

end

end QuotaPair
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaPair.SmallStep

namespace QuotaMoves.Fiber

noncomputable section

namespace Example

def base (p : ℤ) : Space := (p,Model.A)
def main (p : ℤ) : Space := (p-1,Model.A)
def side : Space := (0,Model.C)

variable {p : ℤ}

theorem twice_zero (j : ℤ) : (2*j) • Model.A = 0 := by
  rw [mul_comm,mul_smul,two_smul,twice,smul_zero]

theorem cycle (hp : 0 < p) :
    (2*p) • project (base p) (main p) = 0 := by
  rw [← map_zsmul,(line (g := base p) hp).kernel]
  refine ⟨2*(p-1),?_⟩
  rw [base,main,Prod.smul_mk,Prod.smul_mk,twice_zero,twice_zero,zsmul_eq_mul,zsmul_eq_mul,
    Int.cast_id,Int.cast_id]
  exact Prod.ext (by dsimp; ring) rfl

theorem first_return (hp : 0 < p) {k : ℤ} (lo : 0 < k) (hi : k < 2*p) :
    k • project (base p) (main p) ≠ 0 := by
  intro h
  rw [← map_zsmul,(line (g := base p) hp).kernel] at h
  obtain ⟨j,eq⟩ := h
  have val := congrArg (step Klein) eq
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,first,first] at val
  change k*(p-1) = j*p at val
  have same : (k-j)*p = k := by rw [sub_mul]; linarith
  have lower : 0 < k-j := (mul_pos_iff_of_pos_right hp).mp (by rw [same]; exact lo)
  have upper : k-j < 2 := (mul_lt_mul_iff_left₀ hp).mp (by rw [same]; exact hi)
  have label : k • Model.A = j • Model.A := congrArg Prod.snd eq
  have zero : (k-j) • Model.A = 0 := by rw [sub_smul,label,sub_self]
  rw [show k-j = 1 by omega,one_smul] at zero
  exact (by decide : Model.A ≠ 0) zero

theorem extra (hp : 0 < p) (k : ℕ) :
    project (base p) (base p-side) + k • project (base p) (main p) ≠ 0 := by
  intro h
  rw [← map_nsmul,← map_add,(line (g := base p) hp).kernel] at h
  obtain ⟨j,e⟩ := h
  have at_one := congrArg (fun v : Space => v.2 1) e
  simp [base,side,main,Model.A,Model.C] at at_one

theorem obstruction (hp : 2 ≤ p) {M : ℤ}
    (lim : PositiveLimit (step Klein) (project (base p)) p M) : (2*p-1)*p ≤ M := by
  let n := (2*p-1).toNat
  have size : (n:ℤ) = 2*p-1 := Int.toNat_of_nonneg (by omega)
  have pos : 0 < p := by omega
  have pair : project (base p) (base p-side) + project (base p) (main p+side) =
      project (base p) (main p) := by
    rw [map_sub,map_add,(line (g := base p) pos).vanish]
    abel
  have ok : 0 < p-1 ∧ p-1 ≤ p := by omega
  have t := lim.construction n (main p) (base p-side) (main p+side) ok
    (by change 0 < p-0 ∧ p-0 ≤ p; omega) (by change 0 < p-1+0 ∧ p-1+0 ≤ p; omega) pair
    (by rw [← natCast_zsmul, Nat.cast_add,Nat.cast_one,size,sub_add_cancel]; exact cycle pos)
    (fun k lo hi => by rw [← natCast_zsmul]; exact first_return pos (by omega) (by omega))
    (fun k _ => extra pos k)
  change (p-1+0)+(p-0+(n:ℤ)*(p-1)) ≤ M at t
  rw [size] at t
  linarith

end Example

theorem klein_iff {p : ℕ} (hp : 2 ≤ p) {c : ℤ} (hc : 0 ≤ c) :
    (∀ g : Space, g.1 = p → Universal (step Klein) (project g) g p c) ↔
      2*(p:ℤ)-2 ≤ c := by
  have pos : 0 < (p:ℤ) := by omega
  constructor
  · intro every
    have lim := (every (Example.base p) rfl).limit (line (g := Example.base p) pos) hc
    have big := Example.obstruction (p := p) (by omega) lim
    change (2*(p:ℤ)-1)*p ≤ (c+1)*p at big
    have := (mul_le_mul_iff_left₀ pos).mp big
    omega
  intro many g size
  apply (dual (by omega : 0 < g.1) size.le hc).mpr
  intro α s f ok a
  rw [size]
  exact (klein_bound size hp α s f ok a).trans (mul_le_mul_of_nonneg_right (by omega) pos.le)

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber QuotaPair QuotaPair.SmallStep

namespace QuotaMoves.Transfer

noncomputable section

variable {p : ℕ} {c L x : ℤ}

theorem bit_period : ExactPeriod 2 Model.A := by
  refine ⟨by rw [Nat.cast_ofNat,two_smul,twice],?_⟩
  intro j lo hi
  rw [show j = 1 by omega,one_smul]
  decide

theorem Every.model (h : Every Klein p c L) (hc : 0 ≤ c) (hp : 0 < p) (hx : 0 < x)
    (xp : x ≤ p) (g : Space) (size : g.1 = x) (last : g.2 1 = 0) (j : ℤ)
    (js : j*x = if x = 1 then (p:ℤ) else x)
    (few : ∀ m : ℤ, 0 < m → m < 2*x → m • project g ((p:ℤ),Model.A) ≠ 0) :
    threshold p x c ≤ L := by
  let n := (2*x-1).toNat
  have sn : (n:ℤ) = 2*x-1 := Int.toNat_of_nonneg (by omega)
  let u : Space := (p,Model.A)
  let side : Space := (0,Model.C)
  have pos : 0 < g.1 := by omega
  have ax := line pos
  have lim := (every_iff hc).mp h g pos (by omega)
  have zero : (2*x) • project g u = 0 := by
    rw [← map_zsmul,ax.kernel]
    refine ⟨2*(p:ℤ),?_⟩
    apply Prod.ext
    · change (2*x) • (p:ℤ) = (2*(p:ℤ)) • g.1
      rw [size,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]
      ring
    change (2*x) • Model.A = (2*(p:ℤ)) • g.2
    rw [Example.twice_zero,mul_comm (2:ℤ),mul_smul,two_smul,twice,smul_zero]
  have extra (k : ℕ) : project g (u+side)+ k • project g u ≠ 0 := by
    intro z
    rw [← map_nsmul,← map_add,ax.kernel] at z
    obtain ⟨a,e⟩ := z
    have at_one := congrArg (fun y : Space => y.2 1) e
    simp [u,side,Model.A,Model.C,last] at at_one
  have pair : project g (u+side) + project g (j • g-side) = project g u := by
    rw [map_add,map_sub,map_zsmul,ax.vanish,smul_zero]
    abel
  have amount : step Klein (j • g-side) = if x = 1 then (p:ℤ) else x := by
    rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,first,size,js]
    exact sub_zero _
  have ok : 0 < step Klein u ∧ step Klein u ≤ p := ⟨by change 0 < (p:ℤ); omega,le_rfl⟩
  have okV : step Klein (u+side) = (p:ℤ) := by change (p:ℤ)+0 = p; omega
  have info := lim.model ax n u (u+side) (j • g-side) ok (by rw [okV]; omega)
    (by rw [amount]; split <;> omega) pair
    (by rw [← natCast_zsmul,Nat.cast_add,Nat.cast_one,sn,sub_add_cancel]; exact zero)
    (fun k lo hi => by rw [← natCast_zsmul]; exact few _ (by omega) (by omega)) (fun k _ => extra k)
  rw [okV,sn,amount,show step Klein u = (p:ℤ) from rfl,first,size,
    show (p:ℤ)+(2*x-1)*p = 2*p*x by ring,add_comm (if x = 1 then (p:ℤ) else x)] at info
  exact (threshold_iff (by omega : 0 < (p:ℤ)) hx).mpr info

theorem Every.klein_low (h : Every Klein p c L) (hp : 0 < p) (hc : 0 ≤ c) :
    kleinLevel p c ≤ L := by
  unfold kleinLevel
  by_cases small : p ≤ 2
  · rw [max_eq_left (by omega)]
    apply h.model hc hp (by decide) (by omega) (1,0) rfl rfl p (by simp)
    intro m lo hi z
    rw [show m = 1 by omega,one_smul,(line (g := (1,(0:Klein))) Int.one_pos).kernel] at z
    obtain ⟨j,e⟩ := z
    have tag : Model.A = j • (0:Klein) := congrArg Prod.snd e
    rw [smul_zero] at tag
    exact (by decide : Model.A ≠ 0) tag
  rw [max_eq_right (by omega)]
  let x := (p:ℤ)-1
  have pos : 0 < x := by omega
  apply h.model hc hp pos (by omega) (x,Model.A) rfl (by change Model.A 1 = 0; decide) 1
    (by rw [one_mul,ite_eq_right (by omega : x ≠ 1)])
  intro m lo hi
  have e := adjacent pos bit_period (k := m) lo (by omega)
  rw [show x+1 = p by omega] at e
  exact e

theorem klein_iff (hp : 0 < p) (hc : 0 ≤ c) :
    Every Klein p c L ↔ 2*(p:ℤ) ≤ c+1 ∧ kleinLevel p c ≤ L := by
  constructor
  · intro h
    exact ⟨by simpa using h.many hc hp bit_period,h.klein_low hp hc⟩
  exact fun h => klein_up hp h.1 h.2

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaPair

namespace QuotaMoves.Transfer

noncomputable section

variable {ι H : Type} [AddCommGroup H] {s : Finset ι} {f : ι → H}
variable {p k : ℕ} {c : ℤ}

theorem grow_all (free : Clean s f k) (few : ∀ z, rowCount s f z ≤ k) :
    s.card + 1 ≤ (reach s f k).card := by
  induction k generalizing s with
  | zero =>
    have empty : s = ∅ := by
      by_contra bad
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr bad
      have pos : 0 < rowCount s f (f i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      have := few (f i)
      omega
    have := card_pos.mpr (show (reach s f 0).Nonempty from ⟨0,origin ..⟩)
    rw [empty,card_empty]
    rw [empty] at this
    omega
  | succ k ih =>
    obtain ⟨t,ts,eq,size⟩ := representatives s f
    have old := ih (s := s \ t) (fun u sub live le =>
      free u (sub.trans sdiff_subset) live (by omega)) (remove_row ts eq few)
    have step := grow free (s := s) (r := s \ t) sdiff_subset ts sdiff_disjoint
    rw [card_sdiff_of_subset ts] at old
    rw [eq] at step
    have := card_le_card ts
    omega

theorem brief_exponent [Fintype H] (hk : 0 < k) (kill : ∀ a : H, k • a = 0) :
    Brief H k (Fintype.card H) := by
  intro α s f many
  by_contra! bad
  have free : Clean s f k := by
    intro t sub live small z
    exact small.not_gt (bad t sub live z)
  have few (z : H) : rowCount s f z ≤ k := by
    by_contra! high
    obtain ⟨t,sub,size⟩ := exists_subset_card_eq high.le
    have ts : t ⊆ s := sub.trans (filter_subset _ _)
    have live : t.Nonempty := card_pos.mp (by omega)
    apply free t ts live size.le
    rw [sum_eq_card_nsmul (fun i hi => (mem_filter.mp (sub hi)).2),size,kill]
  have := (grow_all free few).trans (card_le_univ _)
  omega

theorem finite_iff [Fintype H] (hp : 0 < p) (hc : 0 ≤ c) (hk : 0 < k)
    (kill : ∀ a : H, k • a = 0) {b : H} (per : ExactPeriod k b) :
    (∃ L : ℤ, 1 ≤ L ∧ Every H p c L) ↔ (k:ℤ)*p ≤ c+1 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.many hc hp per
  intro many
  have hd := Fintype.card_pos (α := H)
  have last := brief_exponent hk kill
  by_cases one : p = 1
  · subst p
    exact ⟨max 1 ((Fintype.card H:ℤ)-1),le_max_left _ _,
      upper_one hd last (by simpa using many) (le_max_right _ _)⟩
  exact ⟨max 1 (((p:ℤ)-1)*(p*(Fintype.card H:ℤ)-2)),le_max_left _ _,
    upper (by omega) hd last many (le_max_right _ _)⟩

end

end QuotaMoves.Transfer
end

theorem Conjectures.Goldbach.SharpAvoidedMultipleWeights :
  (by
  classical
  exact ∀ (p : ℕ) (c : ℤ), 0 < p → 0 ≤ c →
    let bound := fun (H : Type) [AddCommGroup H] (L : ℤ) =>
      ∀ g : ℤ × H, 0 < g.1 → g.1 ≤ p →
      ∀ (ι : Type) (s : Finset ι) (f : ι → ℤ × H),
        (∀ i ∈ s, 0 < (f i).1 ∧ (f i).1 ≤ p) →
        (∀ u ⊆ s, ∀ j : ℤ, 0 < j → j ≤ c+1 → (∑ i ∈ u, f i) ≠ j • g) →
        (∑ i ∈ s, f i).1 < L + g.1
    (∀ (H : Type) [AddCommGroup H] [Fintype H] (e : ℕ) (b : H),
      0 < e → (∀ a : H, e • a = 0) → (e:ℤ) • b = 0 →
      (∀ k : ℤ, 0 < k → k < e → k • b ≠ 0) →
      ((∃ L, 1 ≤ L ∧ bound H L) ↔ (e:ℤ)*p ≤ c+1)) ∧
    (∀ (d : ℕ) (L : ℤ), 0 < d →
      (bound (ZMod d) L ↔ (d:ℤ)*p ≤ c+1 ∧
        (if p = 1 then (d:ℤ)-1 else ((p:ℤ)-1)*(p*(d:ℤ)-2)) ≤ L)) ∧
    (∀ L : ℤ, let x := max 1 ((p:ℤ)-1)
              let W := 2*p*x + (if x = 1 then (p:ℤ) else x)
              bound (Fin 2 → ZMod 2) L ↔ 2*(p:ℤ) ≤ c+1 ∧
                (if (c+1)*x < W then W-x+1 else 2*p*x-x+1) ≤ L)) := by
  classical
  intro p c hp hc bound
  have eq (H : Type) [AddCommGroup H] (L : ℤ) :
      bound H L ↔ QuotaMoves.Transfer.Every H p c L :=
    (QuotaMoves.Transfer.every_iff hc).symm
  refine ⟨?_,?_,?_⟩
  · intro H _ _ e b he kill z per
    have a := QuotaMoves.Transfer.finite_iff hp hc he kill (b := b) ⟨z,per⟩
    exact (exists_congr fun L => and_congr_right (fun _ => eq H L)).trans a
  · intro d L hd
    rw [eq]
    by_cases one : p = 1
    · subst p
      simpa using QuotaMoves.Transfer.cyclic_one_iff (L := L) hd hc
    rw [if_neg one]
    exact QuotaMoves.Transfer.cyclic_iff (by omega) hd hc
  · intro L x W
    exact (eq _ L).trans (QuotaMoves.Transfer.klein_iff hp hc)
