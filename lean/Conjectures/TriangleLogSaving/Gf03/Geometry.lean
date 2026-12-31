import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finsupp.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Conjectures.TriangleLogSaving.Gc05.Core
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval

namespace GF03
open Finset
noncomputable section

def R (m : ℕ) : ℤ := 1000 * (m:ℤ)^2
def e (m i l : ℕ) : ℤ := R m ^ (i*m+l)
def D (m i : ℕ) : ℤ := R m ^ (3*m+i)
def signs : Finset ℤ := {-1,1}
def action (m i : ℕ) (g : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ a ∈ signs, ((∑ l ∈ range m, ∑ b ∈ signs, g (z-(a*D m i+2*b*e m i l))) - g (z-a*D m i))

def s (m : ℕ) := 9*m+1
def tag (m t : ℕ) : ℤ := R m ^ (3*m+4+t)

def corner (m l : ℕ) (v : ℤ × ℤ × ℤ) :=
  v.1*e m 0 l + v.2.1*e m 1 l + v.2.2*e m 2 l

def X (m l : ℕ) : Finset ℤ := (signs ×ˢ signs ×ˢ signs).image (corner m l)

def Y (m i l : ℕ) : Finset ℤ :=
  if i = 3 then X m l else
  ((X m l).biUnion fun x => (range m).biUnion fun a =>
    signs.image (fun b => x+2*b*e m i a)) \ X m l

def cls (m a : ℕ) := if a < s m then a % m else 0

def label (m a : ℕ) := if a < s m then a else s m + (a - s m) / 4

def arm (m a : ℕ) : ℕ :=
  if a < s m then 4 else
    let j := a - s m
    if j % 4 ≥ 2 then 3
    else if j < 4 then j % 4
    else if j < 8 then 2 * (j % 4)
    else 1 + j % 4

def orient (m a : ℕ) : ℤ :=
  if a < s m then 0 else if (a-s m) % 4 = 3 then 1 else -1

def u (m : ℕ) : ℤ := corner m 0 (1,1,1)

def offset (m a : ℕ) : ℤ :=
  if a < s m then 0 else
  if arm m a = 3 then orient m a * u m
  else -u m - 2 * e m (arm m a) 0

def center (m a : ℕ) : ℤ :=
  tag m (label m a) + (if a < s m then 0 else orient m a * D m (arm m a)) + offset m a

def block (m a : ℕ) : Finset ℤ :=
  (X m (cls m a)).image fun x => center m a + x

def sheet (m i a : ℕ) (b : ℤ) : Finset ℤ :=
  (Y m i (cls m a)).image fun y => center m a + b*D m i + y

def P (m : ℕ) : Finset ℤ := (range (s m+10)).biUnion (block m)

def W (m i : ℕ) : Finset ℤ := (range (s m+10)).biUnion fun a =>
  signs.biUnion (sheet m i a)

def plus (m : ℕ) : Finset ℤ := (P m).image fun x => x+D m 3
def minus (m : ℕ) : Finset ℤ := (P m).image fun x => x-D m 3
def E (m : ℕ) : Finset ℤ := (range 4).biUnion (W m)
def ind (A : Finset ℤ) (z : ℤ) := if z ∈ A then (1:ℝ) else 0

@[simp] lemma mem_signs {b : ℤ} : b ∈ signs ↔ b = -1 ∨ b = 1 := by simp [signs]

lemma cls_lt {m a : ℕ} (hm : 2 ≤ m) : cls m a < m := by
  unfold cls
  split
  · exact Nat.mod_lt _ (by omega)
  · omega

lemma center_single {m a : ℕ} (ha : a < s m) : center m a = tag m a := by
  simp [center,label,offset,ha]

end
end GF03

namespace GF03
open Finset
noncomputable section

structure Board (m : ℕ) where
  k : ℕ
  hp : 0 < k
  small : ∀ z ∈ P m ∪ E m, -(k:ℤ) < 4*z ∧ 4*z < (k:ℤ)

theorem mkBoard (m : ℕ) : Nonempty (Board m) := by
  let S := P m ∪ E m
  let k := 4 * (∑ z ∈ S, z.natAbs) + 1
  refine ⟨⟨k, by unfold k; omega, ?_⟩⟩
  intro z hz
  have h : z.natAbs ≤ ∑ x ∈ S, x.natAbs := single_le_sum (f := Int.natAbs)
    (fun _ _ => Nat.zero_le _) hz
  unfold k
  omega

theorem w_subset (m : ℕ) {i : ℕ} (hi : i < 4) : W m i ⊆ E m :=
  subset_biUnion_of_mem (W m) (mem_range.mpr hi)

namespace Board
variable {m : ℕ} (G : Board m)

def put (j : ℕ) (z : ℤ) := (↑(j*G.k : ℕ) + z).toNat
def pp := (P m).image (G.put 1)
def qq := G.pp.image (fun x => x+2*G.k)
def ee := (E m).image (G.put 2)
def nn := 4*G.k
def ww (i : Fin 3) := (W m i.val).image (G.put 2)
def dp := (plus m).image (G.put 2)
def dn := (minus m).image (G.put 2)

theorem put_cast {j : ℕ} (hj : 1 ≤ j) {z : ℤ} (hz : z ∈ P m ∪ E m) :
    (G.put j z:ℤ) = ↑(j*G.k : ℕ) + z := by
  have hs := G.small z hz
  have hm : G.k ≤ j*G.k := by simpa using Nat.mul_le_mul_right G.k hj
  rw [put, Int.toNat_of_nonneg (by omega)]

theorem putP {z : ℤ} (hz : z ∈ P m) : (G.put 1 z:ℤ) = G.k + z := by
  rw [G.put_cast (by decide) (mem_union_left _ hz), one_mul]

theorem putE {z : ℤ} (hz : z ∈ E m) : (G.put 2 z:ℤ) = 2 * G.k + z := by
  rw [G.put_cast (by decide) (mem_union_right _ hz)]
  simp

theorem pinj : Set.InjOn (G.put 1) ↑(P m) := by
  intro x hx y hy he
  have h := congrArg (fun n : ℕ => (n:ℤ)) he
  rw [G.putP hx, G.putP hy] at h
  omega

theorem einj : Set.InjOn (G.put 2) ↑(E m) := by
  intro x hx y hy he
  have h := congrArg (fun n : ℕ => (n:ℤ)) he
  rw [G.putE hx, G.putE hy] at h
  omega

theorem pBounds {x : ℕ} (hx : x ∈ G.pp) : 3*G.k < 4*x ∧ 4*x < 5*G.k := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have := G.small z (mem_union_left _ hz)
  have := G.putP hz
  omega

theorem eBounds {x : ℕ} (hx : x ∈ G.ee) : 7*G.k < 4*x ∧ 4*x < 9*G.k := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have := G.small z (mem_union_right _ hz)
  have := G.putE hz
  omega

theorem qBounds {x : ℕ} (hx : x ∈ G.qq) : 11*G.k < 4*x ∧ 4*x < 13*G.k := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have := G.pBounds hz
  omega

theorem subsetAll : G.pp ∪ G.qq ∪ G.ee ⊆ Icc 0 G.nn := by
  intro x hx
  rw [mem_Icc,nn]
  rcases mem_union.mp hx with hh|hh
  · rcases mem_union.mp hh with hp|hq
    · have := G.pBounds hp
      omega
    · have := G.qBounds hq
      omega
  · have := G.eBounds hh
    omega

theorem pqDis : Disjoint G.pp G.qq := by
  refine disjoint_left.mpr fun x hp hq => ?_
  have := G.pBounds hp
  have := G.qBounds hq
  omega

theorem eDis : Disjoint (G.pp ∪ G.qq) G.ee := by
  refine disjoint_left.mpr fun x hp he => ?_
  have := G.eBounds he
  rcases mem_union.mp hp with h|h
  · have := G.pBounds h
    omega
  · have := G.qBounds h
    omega

theorem shiftQ : ∃ b : ℤ, b ≠ 0 ∧ ∀ z : ℤ,
    (∃ x ∈ G.pp, z = (x:ℤ)+b) ↔ ∃ y ∈ G.qq, z = (y:ℤ) := by
  have := G.hp
  refine ⟨2 * (G.k:ℤ),by omega,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x+2*G.k,mem_image_of_mem _ hx,by omega⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,by omega⟩

theorem wsub (i : Fin 3) : G.ww i ⊆ G.ee :=
  image_subset_image (w_subset m (show i.val < 4 by omega))

theorem imageE {F : Finset ℤ} (hf : F ⊆ E m) {x : ℤ} (hx : x ∈ E m) :
    G.put 2 x ∈ F.image (G.put 2) ↔ x ∈ F := by
  refine ⟨fun h => ?_,mem_image_of_mem _⟩
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  exact (G.einj (hf hz) hx he) ▸ hz

theorem pcard : G.pp.card = (P m).card := card_image_of_injOn G.pinj

theorem imgP : G.pp.image (fun x : ℕ => (x:ℤ)) = (P m).image (fun z => (G.k:ℤ)+z) := by
  rw [pp,image_image]
  exact image_congr fun _ hz => G.putP hz

end Board
end
end GF03

namespace GF03
open Finset
noncomputable section

def matchRows (m : ℕ) (w : ℤ → ℝ) : Prop :=
  ∀ z : ℤ, (∑ p ∈ P m, w (p+z)) = ∑ p ∈ P m, w (p-z)

theorem self_rows (m : ℕ) : matchRows m (ind (P m)) := by
  have aux (x : ℤ) : ind (P m) x = ∑ y ∈ P m, if x = y then (1:ℝ) else 0 := by
    by_cases h : x ∈ P m
    · rw [sum_eq_single_of_mem x h (fun y _ hy => ite_eq_right (Ne.symm hy))]
      simp [ind,h]
    · rw [sum_eq_zero (fun y hy => ite_eq_right (fun he : x = y => h (he.symm ▸ hy)))]
      simp [ind,h]
  intro z
  simp_rw [aux]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    split_ifs <;> first | rfl | omega

theorem sum_flip (f : ℤ → ℝ) : (∑ b ∈ signs, f b) = ∑ b ∈ signs, f (-b) := by
  simp [signs,add_comm]

theorem row_action {m : ℕ} {w : ℤ → ℝ} (hw : matchRows m w) (i : ℕ) :
    matchRows m (action m i w) := by
  intro z
  have pair (v : ℤ) : (∑ p ∈ P m, w (p+z-v)) = ∑ p ∈ P m, w (p-z-(-v)) := by
    refine Eq.trans (sum_congr rfl (fun p _ => congrArg w (show p+z-v=p+(z-v) by omega))) ?_
    rw [hw]
    exact sum_congr rfl fun p _ => congrArg w (by omega)
  unfold action
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm, sum_flip]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_sub_distrib, sum_sub_distrib, pair (a*D m i), neg_mul]
  congr 1
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm, sum_flip]
  refine sum_congr rfl fun b _ => ?_
  rw [pair]
  refine sum_congr rfl fun _ _ => ?_
  congr 1
  ring

theorem mem_pm {m : ℕ} {z : ℤ} :
    (z ∈ plus m ↔ z - D m 3 ∈ P m) ∧ (z ∈ minus m ↔ z + D m 3 ∈ P m) := by
  constructor
  · constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      simpa using hp
    · intro h
      exact mem_image.mpr ⟨_,h,by omega⟩
  · constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      simpa using hp
    · intro h
      exact mem_image.mpr ⟨_,h,by omega⟩

theorem rows_pm (m : ℕ) :
    matchRows m (fun x => ind (plus m) x + ind (minus m) x) := by
  have pos (x : ℤ) : ind (plus m) x = ind (P m) (x-D m 3) := by
    simp only [ind, (mem_pm (m:=m) (z:=x)).1]
  have neg (x : ℤ) : ind (minus m) x = ind (P m) (x+D m 3) := by
    simp only [ind, (mem_pm (m:=m) (z:=x)).2]
  intro z
  simp only [pos,neg,sum_add_distrib]
  rw [add_comm]
  have hs := self_rows m
  have h₁ := hs (z+D m 3)
  have h₂ := hs (z-D m 3)
  simp only [← add_assoc, ← sub_sub] at h₁
  simp only [← add_sub_assoc, show ∀ p : ℤ, p - (z-D m 3) = p-z+D m 3 from fun _ => by omega] at h₂
  exact congrArg₂ (· + ·) h₁ h₂

end
end GF03

namespace GF03
open Finset
noncomputable section

theorem signs_pm (m : ℕ) (b : ℤ) :
    (P m).image (fun z => z + b*D m 3) =
      (range (s m+10)).biUnion (fun a => sheet m 3 a b) := by
  ext x
  simp only [P,mem_image,mem_biUnion,block,sheet,Y]
  constructor
  · rintro ⟨_,⟨a,ha,z,hz,rfl⟩,rfl⟩
    exact ⟨a,ha,z,hz,by ring⟩
  · rintro ⟨a,ha,z,hz,rfl⟩
    exact ⟨_,⟨a,ha,z,hz,rfl⟩,by ring⟩

theorem plus_eq (m : ℕ) : plus m = (range (s m+10)).biUnion (fun a => sheet m 3 a 1) := by
  simpa [plus] using signs_pm m 1

theorem minus_eq (m : ℕ) : minus m = (range (s m+10)).biUnion (fun a => sheet m 3 a (-1)) := by
  simpa [minus,sub_eq_add_neg] using signs_pm m (-1)

theorem W_three (m : ℕ) : W m 3 = plus m ∪ minus m := by
  rw [plus_eq,minus_eq]
  ext x
  simp only [W,mem_biUnion,mem_signs,mem_union]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    rcases hb with rfl|rfl
    · exact Or.inr ⟨a,ha,h⟩
    · exact Or.inl ⟨a,ha,h⟩
  · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
    · exact ⟨a,ha,1,Or.inr rfl,h⟩
    · exact ⟨a,ha,-1,Or.inl rfl,h⟩

theorem psu (m : ℕ) : plus m ⊆ E m := by
  have h := w_subset m (show 3 < 4 by decide)
  rw [W_three] at h
  exact subset_union_left.trans h

theorem msu (m : ℕ) : minus m ⊆ E m := by
  have h := w_subset m (show 3 < 4 by decide)
  rw [W_three] at h
  exact subset_union_right.trans h

end
end GF03

namespace GF03
open Finset
noncomputable section

namespace Board
variable {m : ℕ} (G : Board m)

def pull (w : ℕ → ℝ) (z : ℤ) :=
  GQ1.extW G.ee w (2*(G.k:ℤ)+z)
def dw (x : ℕ) := GCfive.one G.dp x + GCfive.one G.dn x

theorem pull_at (w : ℕ → ℝ) {z : ℤ} (hz : z ∈ E m) :
    G.pull w z = w (G.put 2 z) := by
  rw [pull,GQ1.extW,← G.putE hz,ite_eq_left ⟨_,mem_image_of_mem _ hz,rfl⟩,Int.toNat_natCast]

theorem pull_zero (w : ℕ → ℝ) (z : ℤ) (hz : z ∉ E m) : G.pull w z = 0 := by
  rw [pull,GQ1.extW,ite_eq_right]
  rintro ⟨x,hx,h⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [G.putE hy] at h
  exact hz ((add_left_cancel h).symm ▸ hy)

theorem pull_ind {F : Finset ℤ} (hf : F ⊆ E m) :
    G.pull (GCfive.one (F.image (G.put 2))) = ind F := by
  funext z
  by_cases hz : z ∈ E m
  · simp only [G.pull_at _ hz,GCfive.one,ind,G.imageE hf hz]
  rw [G.pull_zero _ _ hz,ind,ite_eq_right (fun e => hz (hf e))]

theorem pull_W (i : Fin 3) : G.pull (GCfive.one (G.ww i)) = ind (W m i.val) :=
  G.pull_ind (w_subset m (by omega))

theorem sum_pull (w : ℕ → ℝ) (z : ℤ) :
    (∑ p ∈ G.pp, GQ1.extW G.ee w ((p:ℤ)+z)) =
      ∑ p ∈ P m, G.pull w (p+(z-G.k)) := by
  rw [pp,sum_image G.pinj]
  refine sum_congr rfl fun p hp => ?_
  rw [G.putP hp,pull]
  congr 1
  omega

theorem balance (w : ℕ → ℝ) :
    GCfive.balanced G.pp G.qq G.ee G.nn w ↔ matchRows m (G.pull w) := by
  change (∀ d ∈ Icc 1 G.nn, ∑ x ∈ G.ee, GCfive.M G.pp G.qq d x * w x = 0) ↔ _
  refine Iff.trans (GQ1.balance (s := 2*G.k) (by have := G.hp; omega)
    (P := G.pp) (Q := G.qq) rfl G.subsetAll w) ?_
  unfold GQ1.Sym
  simp only [G.sum_pull]
  constructor
  · intro h z
    specialize h (z+G.k)
    rw [show z+G.k-(G.k:ℤ)=z by ring,
      show ((↑(2*G.k:ℕ):ℤ) - (z+G.k) - G.k) = -z by omega] at h
    simpa only [sub_eq_add_neg] using h
  · intro h z
    have h' := h (z-G.k)
    refine h'.trans (sum_congr rfl fun _ _ => ?_)
    congr 1
    omega

theorem wLegal (i : Fin 3)
    (hc : matchRows m (ind (W m i.val))) : GCfive.legal G.pp G.qq G.ee G.nn (G.ww i) := by
  apply GCfive.oneLegal (G.wsub i)
  rw [G.balance,G.pull_W]
  exact hc

theorem pull_d : G.pull G.dw = fun z => ind (plus m) z + ind (minus m) z := by
  have hp : G.pull (GCfive.one G.dp) = ind (plus m) := G.pull_ind (psu m)
  have hn : G.pull (GCfive.one G.dn) = ind (minus m) := G.pull_ind (msu m)
  rw [← hp,← hn]
  funext z
  simp only [pull,dw,GQ1.extW]
  split <;> simp

theorem dbal : GCfive.balanced G.pp G.qq G.ee G.nn G.dw := by
  rw [G.balance,G.pull_d]
  exact rows_pm m

theorem dbox (x : ℕ) : 0 ≤ G.dw x ∧ G.dw x ≤ 2 := by
  unfold dw GCfive.one
  split_ifs <;> norm_num

theorem span (hrig : ∀ w : ℤ → ℝ, (∀ x, x ∉ E m → w x = 0) → matchRows m w →
    ∃ c : ℕ → ℝ, ∀ x, w x = c 3 * (ind (plus m) x + ind (minus m) x) +
      ∑ i ∈ range 3, c i * ind (W m i) x) (w : ℕ → ℝ)
    (hw : GCfive.balanced G.pp G.qq G.ee G.nn w) :
    ∃ (a : ℝ) (y : Fin 3 → ℝ), ∀ x ∈ G.ee, w x = a * G.dw x + ∑ i, y i * GCfive.one (G.ww i) x := by
  obtain ⟨c,hc⟩ := hrig (G.pull w) (G.pull_zero w) ((G.balance w).mp hw)
  refine ⟨c 3,fun i => c i.val,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rw [← G.pull_at w hz, ← G.pull_at G.dw hz, G.pull_d, hc]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← G.pull_at (GCfive.one (G.ww i)) hz,G.pull_W]

end Board
end
end GF03

namespace GF03
open Finset
noncomputable section

def Slot (m k : ℕ) (x b t : ℤ) : Prop :=
  |b| ≤ t ∧ ∃ q r : ℤ, x = (q * R m + b) * R m ^ k + r ∧
    1000 * |r| ≤ t * R m ^ k

def Fits (m : ℕ) (x t : ℤ) := ∀ k : ℕ, ∃ b : ℤ, Slot m k x b t

open scoped Classical in
def dig (m k : ℕ) (x : ℤ) : ℤ :=
  if h : ∃ b : ℤ, Slot m k x b 100 then Classical.choose h else 0

lemma radix_lower {m : ℕ} (hm : 2 ≤ m) : 1000 ≤ R m := by
  have h : (2:ℤ) ≤ m := by exact_mod_cast hm
  unfold R
  nlinarith

lemma radix_pos {m : ℕ} (hm : 2 ≤ m) : 0 < R m := by
  have := radix_lower hm
  omega

variable {m k : ℕ} {x y a b t r : ℤ}

lemma Slot.mono (hx : Slot m k x a t) (ht : t ≤ r) : Slot m k x a r := by
  obtain ⟨ha,q,w,eq,hw⟩ := hx
  exact ⟨ha.trans ht,q,w,eq,hw.trans (mul_le_mul_of_nonneg_right ht (by unfold R; positivity))⟩

lemma Slot.add (hx : Slot m k x a t) (hy : Slot m k y b r) :
    Slot m k (x+y) (a+b) (t+r) := by
  obtain ⟨ha,q,w,eq,hw⟩ := hx
  obtain ⟨hb,q',w',eq',hw'⟩ := hy
  refine ⟨(abs_add_le a b).trans (add_le_add ha hb),q+q',w+w',?_,?_⟩
  · rw [eq,eq']; ring
  · rw [add_mul]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide : (0:ℤ) ≤ 1000)).trans
      (by rw [mul_add]; exact add_le_add hw hw')

lemma Slot.mul (hx : Slot m k x a t) (c : ℤ) : Slot m k (c*x) (c*a) (|c| *t) := by
  obtain ⟨ha,q,w,eq,hw⟩ := hx
  refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _),c*q,c*w,?_,?_⟩
  · rw [eq]; ring
  · rw [abs_mul,mul_left_comm,mul_assoc |c| t]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg c)

lemma Slot.neg (hx : Slot m k x a t) : Slot m k (-x) (-a) t := by
  simpa using hx.mul (-1)

lemma Slot.sub (hx : Slot m k x a t) (hy : Slot m k y b r) :
    Slot m k (x-y) (a-b) (t+r) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Slot.unique (hm : 2 ≤ m) (hx : Slot m k x a 100) (hy : Slot m k x b 100) : a = b := by
  obtain ⟨ha,q,w,eq,hw⟩ := hx
  obtain ⟨hb,q',w',eq',hw'⟩ := hy
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 : -(R m ^ k) < w - w' ∧ w - w' < R m ^ k := by
    have hpos : 0 < R m ^ k := pow_pos (radix_pos hm) _
    have hu := le_abs_self w
    have hv := neg_le_abs w
    have hu' := le_abs_self w'
    have hv' := neg_le_abs w'
    omega
  have h4 : q * R m + a = q' * R m + b := by
    have hpos : 0 < R m ^ k := pow_pos (radix_pos hm) _
    rcases lt_trichotomy (q * R m + a) (q' * R m + b) with he|he|he
    · have hh := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr he) hpos.le
      rw [add_mul _ 1,one_mul] at hh
      omega
    · exact he
    · have hh := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr he) hpos.le
      rw [add_mul _ 1,one_mul] at hh
      omega
  have hR := radix_lower hm
  rcases lt_trichotomy q q' with h|h|h
  · have hh := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr h) (radix_pos hm).le
    rw [add_mul,one_mul] at hh
    omega
  · subst q'; omega
  · have hh := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr h) (radix_pos hm).le
    rw [add_mul,one_mul] at hh
    omega

lemma slot_dig (hm : 2 ≤ m) (hx : Slot m k x a t) (ht : t ≤ 100) : dig m k x = a := by
  have h : ∃ b : ℤ, Slot m k x b 100 := ⟨a,hx.mono ht⟩
  unfold dig
  rw [dite_eq_left h]
  exact Slot.unique hm (Classical.choose_spec h) (hx.mono ht)

lemma Fits.nonneg (hx : Fits m x a) : 0 ≤ a := by
  obtain ⟨b,hb⟩ := hx 0
  exact (abs_nonneg _).trans hb.1

lemma Fits.mono (hx : Fits m x a) (h : a ≤ b) : Fits m x b := by
  intro k
  obtain ⟨t,ht⟩ := hx k
  exact ⟨t,ht.mono h⟩

lemma Fits.add (hx : Fits m x a) (hy : Fits m y b) : Fits m (x+y) (a+b) := by
  intro k
  obtain ⟨t,ht⟩ := hx k
  obtain ⟨r,hr⟩ := hy k
  exact ⟨t+r,ht.add hr⟩

lemma Fits.sub (hx : Fits m x a) (hy : Fits m y b) : Fits m (x-y) (a+b) := by
  intro k
  obtain ⟨t,ht⟩ := hx k
  obtain ⟨r,hr⟩ := hy k
  exact ⟨t-r,ht.sub hr⟩

lemma Fits.mul (hx : Fits m x a) (c : ℤ) : Fits m (c*x) (|c| *a) := by
  intro k
  obtain ⟨t,ht⟩ := hx k
  exact ⟨c*t,ht.mul c⟩

lemma Fits.neg (hx : Fits m x a) : Fits m (-x) a := by
  intro k
  obtain ⟨t,ht⟩ := hx k
  exact ⟨-t,ht.neg⟩

lemma dig_add (hm : 2 ≤ m) (hx : Fits m x a) (hy : Fits m y b) (h : a+b ≤ 100) (k : ℕ) :
    dig m k (x+y) = dig m k x + dig m k y := by
  have := hx.nonneg
  have := hy.nonneg
  obtain ⟨t,ht⟩ := hx k
  obtain ⟨r,hr⟩ := hy k
  rw [slot_dig hm ht (by omega),slot_dig hm hr (by omega)]
  exact slot_dig hm (ht.add hr) h

lemma dig_sub (hm : 2 ≤ m) (hx : Fits m x a) (hy : Fits m y b) (h : a+b ≤ 100) (k : ℕ) :
    dig m k (x-y) = dig m k x - dig m k y := by
  have := hx.nonneg
  have := hy.nonneg
  obtain ⟨t,ht⟩ := hx k
  obtain ⟨r,hr⟩ := hy k
  rw [slot_dig hm ht (by omega),slot_dig hm hr (by omega)]
  exact slot_dig hm (ht.sub hr) h

lemma dig_mul (hm : 2 ≤ m) (hx : Fits m x a) (c : ℤ) (h : |c| *a ≤ 100) (k : ℕ) :
    dig m k (c*x) = c * dig m k x := by
  obtain ⟨t,ht⟩ := hx k
  by_cases h0 : c = 0
  · rw [slot_dig hm (ht.mul c) h,h0,zero_mul,zero_mul]
  have hc : 1 ≤ |c| := by have := abs_pos.mpr h0; omega
  have ha := (le_mul_of_one_le_left hx.nonneg hc).trans h
  rw [slot_dig hm ht ha]
  exact slot_dig hm (ht.mul c) h

lemma slot_pow (hm : 2 ≤ m) (i k : ℕ) :
    Slot m k (R m ^ i) (if k = i then 1 else 0) 1 := by
  have hR := radix_lower hm
  have hpos := radix_pos hm
  rcases lt_trichotomy i k with h|h|h
  · rw [ite_eq_right h.ne']
    refine ⟨by decide,0,R m^i,by ring,?_⟩
    rw [abs_of_pos (pow_pos hpos i),one_mul]
    calc
      _ ≤ R m * R m ^ i := mul_le_mul_of_nonneg_right hR (by positivity)
      _ = R m ^ (i+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by omega) h
  · subst i
    rw [ite_eq_left rfl]
    exact ⟨by decide,0,0,by ring,by simp [hpos.le,pow_nonneg]⟩
  · rw [ite_eq_right h.ne]
    refine ⟨by decide,R m ^ (i-1-k),0,?_,by simp [hpos.le,pow_nonneg]⟩
    rw [add_zero,add_zero,← pow_succ,← pow_add,show i-1-k+1+k=i by omega]

lemma fits_e (hm : 2 ≤ m) (i l : ℕ) : Fits m (e m i l) 1 :=
  fun k => ⟨_,slot_pow hm (i*m+l) k⟩
lemma fits_D (hm : 2 ≤ m) (i : ℕ) : Fits m (D m i) 1 :=
  fun k => ⟨_,slot_pow hm (3*m+i) k⟩
lemma fits_tag (hm : 2 ≤ m) (i : ℕ) : Fits m (tag m i) 1 :=
  fun k => ⟨_,slot_pow hm (3*m+4+i) k⟩
lemma dig_e (hm : 2 ≤ m) (i l k : ℕ) :
    dig m k (e m i l) = if k = i*m+l then 1 else 0 :=
  slot_dig hm (slot_pow hm _ _) (by decide)
lemma dig_D (hm : 2 ≤ m) (i k : ℕ) :
    dig m k (D m i) = if k = 3*m+i then 1 else 0 :=
  slot_dig hm (slot_pow hm _ _) (by decide)
lemma dig_tag (hm : 2 ≤ m) (i k : ℕ) :
    dig m k (tag m i) = if k = 3*m+4+i then 1 else 0 :=
  slot_dig hm (slot_pow hm _ _) (by decide)

lemma sign_abs {b : ℤ} (hb : b ∈ signs) : |b| = 1 := by
  rcases mem_signs.mp hb with rfl|rfl <;> decide

lemma fits_sign (hx : Fits m x a) (hb : b ∈ signs) : Fits m (b*x) a := by
  simpa only [sign_abs hb,one_mul] using hx.mul b

lemma fits_X (hm : 2 ≤ m) {l : ℕ} (hx : x ∈ X m l) : Fits m x 3 := by
  obtain ⟨⟨a,b,c⟩,hh,rfl⟩ := mem_image.mp hx
  simp only [mem_product] at hh
  exact ((fits_sign (fits_e hm 0 l) hh.1).add
    (fits_sign (fits_e hm 1 l) hh.2.1)).add (fits_sign (fits_e hm 2 l) hh.2.2)

lemma mem_Y_of_ne {l i : ℕ} (h : i ≠ 3) :
    x ∈ Y m i l ↔ (∃ y ∈ X m l, ∃ r ∈ range m, ∃ c ∈ signs, y+2*c*e m i r = x) ∧ x ∉ X m l := by
  simp only [Y,ite_eq_right h,mem_sdiff,mem_biUnion,mem_image]

lemma fits_Y (hm : 2 ≤ m) {l i : ℕ} (hx : x ∈ Y m i l) : Fits m x 5 := by
  by_cases h : i = 3
  · rw [Y,ite_eq_left h] at hx
    exact (fits_X hm hx).mono (by decide)
  obtain ⟨y,hy,r,_,c,hc,eq⟩ := ((mem_Y_of_ne h).mp hx).1
  rw [← eq,mul_assoc]
  have hf := (fits_X hm hy).add ((fits_sign (fits_e hm i r) hc).mul 2)
  norm_num at hf
  exact hf

end
end GF03

namespace GF03
open Finset
noncomputable section

variable {m l i r : ℕ} {x b : ℤ}

lemma dig_sign {a : ℤ} (hm : 2 ≤ m) (hx : Fits m x a) (hb : b ∈ signs)
    (ha : a ≤ 100) (k : ℕ) : dig m k (b*x) = b * dig m k x :=
  dig_mul hm hx b (by rw [sign_abs hb,one_mul]; exact ha) k

def readSign (v : ℤ × ℤ × ℤ) (i : ℕ) : ℤ :=
  if i=0 then v.1 else if i=1 then v.2.1 else v.2.2

lemma readSign_mem {v : ℤ × ℤ × ℤ} (hv : v ∈ signs ×ˢ signs ×ˢ signs) (i : ℕ) :
    readSign v i ∈ signs := by
  simp only [mem_product] at hv
  unfold readSign
  split
  · exact hv.1
  split
  · exact hv.2.1
  · exact hv.2.2

lemma dig_corner (hm : 2 ≤ m) (l : ℕ) {v : ℤ × ℤ × ℤ}
    (hv : v ∈ signs ×ˢ signs ×ˢ signs) (k : ℕ) :
    dig m k (corner m l v) =
    v.1 * (if k = 0*m+l then 1 else 0) +
    v.2.1 * (if k = 1*m+l then 1 else 0) +
    v.2.2 * (if k = 2*m+l then 1 else 0) := by
  simp only [mem_product] at hv
  have ha := fits_sign (fits_e hm 0 l) hv.1
  have hb := fits_sign (fits_e hm 1 l) hv.2.1
  have hc := fits_sign (fits_e hm 2 l) hv.2.2
  rw [corner,dig_add hm (ha.add hb) hc (by decide),
    dig_add hm ha hb (by decide),
    dig_sign hm (fits_e hm 0 l) hv.1 (by decide),
    dig_sign hm (fits_e hm 1 l) hv.2.1 (by decide),
    dig_sign hm (fits_e hm 2 l) hv.2.2 (by decide),
    dig_e hm,dig_e hm,dig_e hm]

lemma read_corner (hm : 2 ≤ m) (hl : l < m) {v : ℤ × ℤ × ℤ}
    (hv : v ∈ signs ×ˢ signs ×ˢ signs) (i r : ℕ) (hi : i < 3) (hr : r < m) :
    dig m (i*m+r) (corner m l v) = if r = l then readSign v i else 0 := by
  rw [dig_corner hm l hv]
  interval_cases i <;> simp only [readSign] <;> split_ifs <;> first | contradiction | omega

lemma dig_X (hm : 2 ≤ m) (hl : l < m) (hx : x ∈ X m l) (i r : ℕ)
    (hi : i < 3) (hr : r < m) :
    ∃ b ∈ signs, dig m (i*m+r) x = if r = l then b else 0 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact ⟨_,readSign_mem hv i,read_corner hm hl hv i r hi hr⟩

end
end GF03

namespace GF03
open Finset
noncomputable section
variable {m i j a l : ℕ} {x b : ℤ}

lemma fits_zero (m : ℕ) : Fits m 0 0 :=
  fun _ => ⟨0,by simp [Slot]; exact ⟨0,0,by simp⟩⟩

lemma dig_zero (hm : 2 ≤ m) (k : ℕ) : dig m k 0 = 0 :=
  slot_dig hm (t := 0) (by exact ⟨by decide,0,0,by ring,by simp⟩) (by decide)

lemma arm_le (m a : ℕ) (ha : s m ≤ a) : arm m a < 4 := by
  simp only [arm,not_lt.mpr ha,ite_false]
  split_ifs <;> omega

lemma orient_mem (m a : ℕ) (ha : s m ≤ a) : orient m a ∈ signs := by
  simp only [orient,not_lt.mpr ha,ite_false,mem_signs]
  split <;> omega

lemma mem_u (m : ℕ) : u m ∈ X m 0 :=
  mem_image.mpr ⟨(1,1,1),by simp,rfl⟩

lemma fits_offset (hm : 2 ≤ m) (a : ℕ) : Fits m (offset m a) 5 := by
  unfold offset
  split
  · exact (fits_zero m).mono (by decide)
  next ha =>
    split
    · exact (fits_sign (fits_X hm (mem_u m)) (orient_mem _ _ (by omega))).mono (by decide)
    · have h := (fits_X hm (mem_u m)).neg.sub ((fits_e hm (arm m a) 0).mul 2)
      norm_num at h
      exact h

lemma fits_center (hm : 2 ≤ m) (a : ℕ) : Fits m (center m a) 7 := by
  by_cases ha : a < s m
  · rw [center_single ha]
    exact (fits_tag hm a).mono (by decide)
  rw [center,ite_eq_right ha]
  exact ((fits_tag hm _).add (fits_sign (fits_D hm _) (orient_mem _ _ (by omega)))).add
    (fits_offset hm a)

lemma fits_block (hm : 2 ≤ m) (hx : x ∈ block m a) : Fits m x 10 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (fits_center hm a).add (fits_X hm hy)

lemma fits_sheet (hm : 2 ≤ m) (hb : b ∈ signs) (hx : x ∈ sheet m i a b) : Fits m x 13 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ((fits_center hm a).add (fits_sign (fits_D hm i) hb)).add (fits_Y hm hy)

lemma hi_X (hm : 2 ≤ m) (hl : l < m) (hx : x ∈ X m l) (k : ℕ) (hk : 3*m ≤ k) :
    dig m k x = 0 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  rw [dig_corner hm l hv, ite_eq_right (by omega : k ≠ 0*m+l),
    ite_eq_right (by omega : k ≠ 1*m+l),ite_eq_right (by omega : k ≠ 2*m+l)]
  ring

lemma e_lt (hi : i < 3) (hl : l < m) : i*m+l < 3*m := by
  have hh := Nat.mul_le_mul_right m (show i+1 ≤ 3 by omega)
  rw [Nat.add_mul,one_mul] at hh
  omega

lemma hi_Y (hm : 2 ≤ m) (hi : i < 4) (hl : l < m) (hx : x ∈ Y m i l)
    (k : ℕ) (hk : 3*m ≤ k) : dig m k x = 0 := by
  by_cases h : i = 3
  · rw [Y,ite_eq_left h] at hx
    exact hi_X hm hl hx k hk
  obtain ⟨y,hy,r,hr,c,hc,eq⟩ := ((mem_Y_of_ne h).mp hx).1
  rw [← eq]
  have hlt := e_lt (show i < 3 by omega) (mem_range.mp hr)
  have h₁ := fits_sign (fits_e hm i r) hc
  rw [mul_assoc,dig_add hm (fits_X hm hy) (h₁.mul 2) (by decide),
    hi_X hm hl hy k hk,dig_mul hm h₁ 2 (by decide),
    dig_sign hm (fits_e hm i r) hc (by decide),dig_e hm,
    ite_eq_right (by omega : k ≠ i*m+r)]
  ring

lemma hi_offset (hm : 2 ≤ m) (a k : ℕ) (hk : 3*m ≤ k) :
    dig m k (offset m a) = 0 := by
  have hu := fits_X hm (mem_u m)
  have hd := hi_X hm (by omega) (mem_u m) k hk
  unfold offset
  split
  · exact dig_zero hm k
  next ha =>
    split
    · rw [dig_sign hm hu (orient_mem _ _ (by omega)) (by decide),hd,mul_zero]
    next hne =>
      have h := arm_le m a (by omega)
      have hlt := e_lt (show arm m a < 3 by omega) (show 0 < m by omega)
      rw [dig_sub hm hu.neg ((fits_e hm (arm m a) 0).mul 2) (by decide),
        ← neg_one_mul (u m),dig_mul hm hu (-1) (by decide),hd,
        dig_mul hm (fits_e hm (arm m a) 0) 2 (by decide),dig_e hm,
        ite_eq_right (by omega : k ≠ arm m a*m+0)]
      ring

lemma hi_center (hm : 2 ≤ m) (a k : ℕ) (hk : 3*m ≤ k) :
    dig m k (center m a) = (if k = 3*m+4+label m a then 1 else 0) +
    (if k = 3*m+arm m a then orient m a else 0) := by
  by_cases h : a < s m
  · rw [center_single h,dig_tag hm]
    simp [orient,label,h]
  have ho := orient_mem m a (by omega)
  have ht := fits_tag hm (label m a)
  have hd := fits_D hm (arm m a)
  rw [center,ite_eq_right h,dig_add hm (ht.add (fits_sign hd ho)) (fits_offset hm a) (by decide),
    hi_offset hm a k hk,add_zero,dig_add hm ht (fits_sign hd ho) (by decide),
    dig_tag hm,dig_sign hm hd ho (by decide),dig_D hm]
  split_ifs <;> ring

lemma hi_block (hm : 2 ≤ m) (hx : x ∈ block m a) (k : ℕ) (hk : 3*m ≤ k) :
    dig m k x = dig m k (center m a) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [dig_add hm (fits_center hm a) (fits_X hm hy) (by decide),
    hi_X hm (cls_lt hm) hy k hk,add_zero]

lemma hi_sheet (hm : 2 ≤ m) (hj : j < 4) (hb : b ∈ signs) (hx : x ∈ sheet m j a b)
    (k : ℕ) (hk : 3*m ≤ k) :
    dig m k x = dig m k (center m a) + if k = 3*m+j then b else 0 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hs := fits_sign (fits_D hm j) hb
  rw [dig_add hm ((fits_center hm a).add hs) (fits_Y hm hy) (by decide),
    hi_Y hm hj (cls_lt hm) hy k hk,add_zero,
    dig_add hm (fits_center hm a) hs (by decide),
    dig_sign hm (fits_D hm j) hb (by decide),dig_D hm]
  split_ifs <;> ring

lemma tag_center (hm : 2 ≤ m) (a k : ℕ) :
    dig m (3*m+4+k) (center m a) = if k = label m a then 1 else 0 := by
  rw [hi_center hm _ _ (by omega)]
  by_cases h : a < s m
  · simp [orient,h]
  have hh := arm_le m a (by omega)
  rw [ite_eq_right (by omega : 3*m+4+k ≠ 3*m+arm m a)]
  simp

lemma tag_block (hm : 2 ≤ m) (hx : x ∈ block m a) (k : ℕ) :
    dig m (3*m+4+k) x = if k = label m a then 1 else 0 := by
  rw [hi_block hm hx _ (by omega),tag_center hm]

lemma tag_sheet (hm : 2 ≤ m) (hj : j < 4) (hb : b ∈ signs) (hx : x ∈ sheet m j a b) (k : ℕ) :
    dig m (3*m+4+k) x = if k = label m a then 1 else 0 := by
  rw [hi_sheet hm hj hb hx _ (by omega),tag_center hm,
    ite_eq_right (by omega : 3*m+4+k ≠ 3*m+j),add_zero]

lemma D_center (hm : 2 ≤ m) (a i : ℕ) (hi : i < 4) :
    dig m (3*m+i) (center m a) = if i = arm m a then orient m a else 0 := by
  rw [hi_center hm _ _ (by omega),ite_eq_right (by omega : 3*m+i ≠ 3*m+4+label m a)]
  simp

lemma D_block_all (hm : 2 ≤ m) (hx : x ∈ block m a) (i : ℕ) (hi : i < 4) :
    dig m (3*m+i) x = if i = arm m a then orient m a else 0 := by
  rw [hi_block hm hx _ (by omega),D_center hm a i hi]

lemma D_sheet_all (hm : 2 ≤ m) (hj : j < 4) (hb : b ∈ signs)
    (hx : x ∈ sheet m j a b) (i : ℕ) (hi : i < 4) :
    dig m (3*m+i) x = (if i = arm m a then orient m a else 0) +
      (if i = j then b else 0) := by
  rw [hi_sheet hm hj hb hx _ (by omega),D_center hm a i hi]
  simp

lemma D_block (hm : 2 ≤ m) (ha : a < s m) (hx : x ∈ block m a) (i : ℕ) (hi : i < 4) :
    dig m (3*m+i) x = 0 := by
  rw [D_block_all hm hx i hi]
  simp [orient,ha]

lemma D_sheet (hm : 2 ≤ m) (ha : a < s m) (hj : j < 4)
    (hb : b ∈ signs) (hx : x ∈ sheet m j a b) (i : ℕ) (hi : i < 4) :
    dig m (3*m+i) x = if i = j then b else 0 := by
  rw [D_sheet_all hm hj hb hx i hi]
  simp [orient,ha]

end
end GF03

namespace GF03
open Finset
noncomputable section
variable {m i j l a a' : ℕ} {x b b' : ℤ}

lemma labels_single (ha : a < s m) (he : label m a = label m a') : a = a' := by
  simp only [label,ha,ite_true] at he
  split at he <;> omega

theorem sheet_disjoint (hm : 2 ≤ m) (hi : i < 4) (hj : j < 4)
    (ha : a < s m) (_ha' : a' < s m+10) (hb : b ∈ signs) (hb' : b' ∈ signs)
    (hne : i ≠ j ∨ a ≠ a' ∨ b ≠ b') : Disjoint (sheet m i a b) (sheet m j a' b') := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hh := (tag_sheet hm hi hb hx (label m a)).symm.trans (tag_sheet hm hj hb' hy _)
  have he : label m a = label m a' := by split_ifs at hh <;> first | assumption | contradiction
  have hea := labels_single ha he
  subst a'
  have dd := (D_sheet hm ha hi hb hx i hi).symm.trans (D_sheet hm ha hj hb' hy i hi)
  rw [ite_eq_left rfl] at dd
  have := mem_signs.mp hb
  split at dd <;> omega

lemma corner_inj (hm : 2 ≤ m) (hl : l < m) :
    Set.InjOn (corner m l) ↑(signs ×ˢ signs ×ˢ signs) := by
  intro v hv w hw he
  have hh (i : ℕ) (hi : i < 3) : readSign v i = readSign w i := by
    have h := congrArg (dig m (i*m+l)) he
    rw [read_corner hm hl hv _ _ hi hl, read_corner hm hl hw _ _ hi hl,
      ite_eq_left rfl,ite_eq_left rfl] at h
    exact h
  exact Prod.ext (hh 0 (by decide)) (Prod.ext (hh 1 (by decide)) (hh 2 (by decide)))

lemma X_card (hm : 2 ≤ m) (hl : l < m) : (X m l).card = 8 := by
  rw [X,card_image_of_injOn (corner_inj hm hl)]
  simp [signs]

lemma block_card (hm : 2 ≤ m) (a : ℕ) : (block m a).card = 8 := by
  rw [block,card_image_of_injective _ (add_right_injective _),X_card hm (cls_lt hm)]

lemma sheet_card (hm : 2 ≤ m) (a : ℕ) (b : ℤ) : (sheet m 3 a b).card = 8 := by
  rw [sheet,card_image_of_injective _ (add_right_injective _),
    Y,ite_eq_left rfl,X_card hm (cls_lt hm)]

lemma Y_tip (hm : 2 ≤ m) (hl : l < m) (hi : i < 3) (hb : b ∈ signs) :
    corner m l (b,b,b) + 2*b*e m i l ∈ Y m i l := by
  have hv : (b,b,b) ∈ signs ×ˢ signs ×ˢ signs :=
    mem_product.mpr ⟨hb,mem_product.mpr ⟨hb,hb⟩⟩
  have hx : corner m l (b,b,b) ∈ X m l := mem_image_of_mem _ hv
  refine (mem_Y_of_ne (by omega : i ≠ 3)).mpr ⟨⟨_,hx,l,mem_range.mpr hl,b,hb,rfl⟩,?_⟩
  intro hh
  obtain ⟨c,hc,he⟩ := dig_X hm hl hh i l hi hl
  rw [mul_assoc,dig_add hm (fits_X hm hx) ((fits_sign (fits_e hm i l) hb).mul 2) (by decide),
    read_corner hm hl hv _ _ hi hl,dig_mul hm (fits_sign (fits_e hm i l) hb) 2 (by decide),
    dig_sign hm (fits_e hm i l) hb (by decide),dig_e hm,
    ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl] at he
  have ha := mem_signs.mp hb
  have hd := mem_signs.mp hc
  simp [readSign] at he
  omega

lemma sheet_lower (hm : 2 ≤ m) (hi : i < 4) (a : ℕ) (b : ℤ) :
    2 ≤ (sheet m i a b).card := by
  by_cases h : i = 3
  · subst i; rw [sheet_card hm]; decide
  rw [sheet,card_image_of_injective _ (add_right_injective _)]
  let l := cls m a
  have hl : l < m := cls_lt hm
  have h1 := Y_tip hm hl (show i < 3 by omega) (show (1:ℤ) ∈ signs by simp)
  have h2 := Y_tip hm hl (show i < 3 by omega) (show (-1:ℤ) ∈ signs by simp)
  have hn : corner m l (1,1,1) + 2*1*e m i l ≠
      corner m l (-1,-1,-1) + 2*(-1)*e m i l := by
    have := radix_pos hm
    unfold corner e
    have h0 : 0 < R m ^ (0*m+l) := by positivity
    have h3 : 0 < R m ^ (1*m+l) := by positivity
    have h4 : 0 < R m ^ (2*m+l) := by positivity
    have h5 : 0 < R m ^ (i*m+l) := by positivity
    dsimp
    omega
  have hu := card_le_card (show {corner m l (1,1,1) + 2*1*e m i l,
    corner m l (-1,-1,-1) + 2*(-1)*e m i l} ⊆ Y m i l from
    insert_subset h1 (singleton_subset_iff.mpr h2))
  rw [card_pair hn] at hu
  exact hu

end
end GF03

namespace GF03
open Finset
noncomputable section

def side (m k : ℕ) : Finset ℤ :=
  if k < 3 then W m k else if k = 3 then plus m else minus m

def amount (m k : ℕ) : ℕ := if k < 3 then 2*s m else 8*s m

def chips (m k : ℕ) := (range (s m)).biUnion
  fun a => sheet m (min k 3) a (if k = 4 then -1 else 1)

theorem side_sub (m k : ℕ) : side m k ⊆ E m := by
  unfold side
  split
  next h => exact w_subset _ (by omega)
  split
  · exact psu _
  · exact msu _

theorem chip_holds {m k : ℕ} (hk : k < 5) : chips m k ⊆ side m k := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  have ha' : a ∈ range (s m+10) := mem_range.mpr ((mem_range.mp ha).trans_le (by omega))
  unfold side
  split
  next h =>
    rw [min_eq_left h.le] at hx
    exact mem_biUnion.mpr ⟨a,ha',mem_biUnion.mpr
      ⟨_,mem_signs.mpr (by split <;> simp),hx⟩⟩
  next h =>
    rw [min_eq_right (by omega)] at hx
    split
    next he =>
      rw [plus_eq]
      rw [ite_eq_right (show k ≠ 4 by omega)] at hx
      exact mem_biUnion.mpr ⟨a,ha',hx⟩
    next he =>
      rw [minus_eq]
      rw [ite_eq_left (show k = 4 by omega)] at hx
      exact mem_biUnion.mpr ⟨a,ha',hx⟩

theorem side_member {m j : ℕ} {x : ℤ} (hj : j < 5) (hx : x ∈ side m j) :
    ∃ a' < s m+10, ∃ b' ∈ signs, (3 ≤ j → b' = if j = 4 then -1 else 1) ∧
      x ∈ sheet m (min j 3) a' b' := by
  unfold side at hx
  split at hx
  next h =>
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact ⟨a,mem_range.mp ha,b,hb,by omega,by rwa [min_eq_left h.le]⟩
  next h =>
    rw [min_eq_right (by omega)]
    split at hx
    next he =>
      rw [plus_eq] at hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      exact ⟨a,mem_range.mp ha,1,by simp,by simp [he],hx⟩
    next he =>
      rw [minus_eq] at hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      exact ⟨a,mem_range.mp ha,-1,by simp,by simp [show j = 4 by omega],hx⟩

theorem chip_off {m k j : ℕ} (hm : 2 ≤ m) (hk : k < 5) (hj : j < 5) (hne : k ≠ j) :
    Disjoint (chips m k) (side m j) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨a',ha',b',hb',he,hy⟩ := side_member hj hy
  have hb : (if k = 4 then (-1:ℤ) else 1) ∈ signs := by split <;> simp
  have h : min k 3 ≠ min j 3 ∨ a ≠ a' ∨ (if k = 4 then (-1:ℤ) else 1) ≠ b' := by
    by_cases h' : min k 3 = min j 3
    · rw [he (by omega)]
      split_ifs <;> omega
    · exact Or.inl h'
  exact disjoint_left.mp (sheet_disjoint hm (by omega) (by omega)
    (mem_range.mp ha) ha' hb hb' h) hx hy

theorem chip_lower {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : amount m k ≤ (chips m k).card := by
  let b := if k = 4 then (-1:ℤ) else 1
  have hb : b ∈ signs := by unfold b; split <;> simp
  have hd : Set.PairwiseDisjoint ↑(range (s m)) (fun a => sheet m (min k 3) a b) := by
    intro a ha a' ha' hn
    exact sheet_disjoint hm (by omega) (by omega) (mem_range.mp ha)
      (lt_of_lt_of_le (mem_range.mp ha') (by omega)) hb hb (Or.inr (Or.inl hn))
  rw [chips,card_biUnion hd]
  unfold amount
  split
  next h =>
    calc
      _ = ∑ _ ∈ range (s m), 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun a _ => sheet_lower hm (by omega) a b
  next h =>
    simp only [min_eq_right (show 3 ≤ k by omega),sheet_card hm,sum_const,card_range,
      smul_eq_mul]
    omega

theorem side_anchor {m k : ℕ} (hm : 2 ≤ m) (hk : k < 5) :
    ∃ x ∈ side m k, ∀ j < 5, j ≠ k → x ∉ side m j := by
  have hp : 0 < amount m k := by unfold amount s; split <;> omega
  obtain ⟨x,hx⟩ := card_pos.mp (hp.trans_le (chip_lower hm k))
  exact ⟨x,chip_holds hk hx,fun _ hj hn => disjoint_left.mp
    (chip_off hm hk hj hn.symm) hx⟩

theorem mk_score {m : ℕ} (hm : 2 ≤ m) :
    ∃ B ⊆ E m, ∀ k < 5, (side m k ∩ B).card = amount m k := by
  choose F hF hsize using (fun k => exists_subset_card_eq (chip_lower hm k))
  refine ⟨(range 5).biUnion F,biUnion_subset.mpr ?_,?_⟩
  · intro k hk
    exact (hF k).trans ((chip_holds (mem_range.mp hk)).trans (side_sub _ _))
  intro k hk
  have eq : side m k ∩ (range 5).biUnion F = F k := by
    ext x
    rw [mem_inter,mem_biUnion]
    constructor
    · rintro ⟨hx,j,hj,hy⟩
      by_cases he : j = k
      · exact he ▸ hy
      exact (disjoint_left.mp (chip_off hm (mem_range.mp hj) hk he) (hF j hy) hx).elim
    · intro hx
      exact ⟨chip_holds hk (hF k hx),k,mem_range.mpr hk,hx⟩
  rw [eq,hsize]

end
end GF03

namespace GF03
open Finset
noncomputable section

def loc (m i t : ℕ) (b x : ℤ) := tag m t + b * D m i + x

def Linked (m i : ℕ) (w : ℤ → ℝ) (t a : ℕ) (b : ℤ) : Prop :=
  ∀ x ∈ X m (cls m t), ∀ y ∈ X m (cls m a),
    ∀ v ∈ Y m i (cls m t), ∀ u ∈ Y m i (cls m a),
    v + y = x + u → w (loc m i t b v) = w (loc m i a (-b) (-u))

structure Steps (m i : ℕ) (J : ℕ → ℤ → ℤ → Prop) : Prop where
  someStep : ∀ l < m, ∃ x d, J l x d
  tip : ∀ l < m, ∀ x d, J l x d →
    x ∈ X m l ∧ x-d ∈ X m l ∧ x+d ∈ Y m i l
  wing : ∀ l < m, ∀ r < m, l ≠ r → ∀ x ∈ X m l, ∀ y d, J r y d →
    x + d ∈ Y m i l
  all : ∀ l < m, ∀ v ∈ Y m i l,
    (∃ x d, J l x d ∧ v = x+d) ∨
    (∃ x ∈ X m l, ∃ r < m, l ≠ r ∧ ∃ y d, J r y d ∧ v=x+d)

variable {m i t a : ℕ} {w : ℤ → ℝ} {b : ℤ} {J : ℕ → ℤ → ℤ → Prop}

lemma Steps.tip_eq (S : Steps m i J) (hm : 2 ≤ m)
    (h : Linked m i w t a b) (hne : cls m t ≠ cls m a)
    {x y d e : ℤ} (hx : J (cls m t) x d) (hy : J (cls m a) y e) :
    w (loc m i t b (x+d)) = w (loc m i a (-b) (-(y+e))) := by
  have hl := cls_lt (a := t) hm
  have hr := cls_lt (a := a) hm
  obtain ⟨hx₁, hx₂, hx₃⟩ := S.tip _ hl _ _ hx
  obtain ⟨hy₁, hy₂, hy₃⟩ := S.tip _ hr _ _ hy
  have hx₄ := S.wing _ hl _ hr hne _ hx₁ _ _ hy
  have hy₄ := S.wing _ hr _ hl hne.symm _ hy₁ _ _ hx
  exact (h _ hx₁ _ hy₁ _ hx₃ _ hy₄ (by omega)).trans
    ((h _ hx₂ _ hy₂ _ hx₄ _ hy₄ (by omega)).symm.trans
    (h _ hx₁ _ hy₁ _ hx₄ _ hy₃ (by omega)))

lemma other_cls (hm : 2 ≤ m) (l : ℕ) : ∃ a < s m, l ≠ cls m a := by
  have h1 : 1 < s m := by unfold s; omega
  have h0 : 0 < s m := by omega
  by_cases h : l = 0
  · exact ⟨1, h1, by simp [cls, h1, Nat.mod_eq_of_lt (show 1 < m by omega), h]⟩
  exact ⟨0, h0, by simp [cls, h]⟩

lemma cls_witness (hl : t < m) : t < s m ∧ cls m t = t := by
  have h : t < s m := by unfold s; omega
  exact ⟨h, by simp [cls, h, Nat.mod_eq_of_lt hl]⟩

lemma Steps.at_tip (S : Steps m i J) (hm : 2 ≤ m)
    (L : ∀ a < s m, cls m t ≠ cls m a → Linked m i w t a b)
    {x d : ℤ} (hx : J (cls m t) x d)
    {v : ℤ} (hv : v ∈ Y m i (cls m t)) :
    w (loc m i t b v) = w (loc m i t b (x+d)) := by
  have ht := cls_lt (a := t) hm
  rcases S.all _ ht _ hv with ⟨z, f, hz, rfl⟩ | ⟨z, hz, r, hr, hne, y, e, hy, rfl⟩
  · obtain ⟨a, ha, hne⟩ := other_cls hm (cls m t)
    obtain ⟨y, e, hy⟩ := S.someStep _ (cls_lt (a := a) hm)
    exact (S.tip_eq hm (L _ ha hne) hne hz hy).trans
      (S.tip_eq hm (L _ ha hne) hne hx hy).symm
  · obtain ⟨ha, he⟩ := cls_witness hr
    have hn : cls m t ≠ cls m r := by rwa [he]
    have hy' : J (cls m r) y e := by rwa [he]
    obtain ⟨hy₁, _, hy₃⟩ := S.tip _ (cls_lt (a := r) hm) _ _ hy'
    have hz' := S.wing _ ht _ hr hne z hz y e hy
    exact (L _ ha hn _ hz _ hy₁ _ hz' _ hy₃ (by omega)).trans
      (S.tip_eq hm (L _ ha hn) hn hx hy').symm

end
end GF03

namespace GF03
open Finset
noncomputable section
variable {m i t a : ℕ} {w : ℤ → ℝ} {b : ℤ} {J : ℕ → ℤ → ℤ → Prop}

def SplitAt (m i l r : ℕ) (v y : ℤ) : Prop :=
  ∀ v' ∈ Y m i l, ∀ y' ∈ X m r, v + y = v' + y' → y = y'

def Bare (m i : ℕ) (w : ℤ → ℝ) (t a : ℕ) (b : ℤ) : Prop :=
  ∀ x ∈ X m (cls m t), ∀ y ∈ X m (cls m a),
    ∀ v ∈ Y m i (cls m t), ∀ u ∈ Y m i (cls m a),
    v + y = x + u → SplitAt m i (cls m t) (cls m a) v y →
    SplitAt m i (cls m a) (cls m t) u x →
      w (loc m i t b v) = w (loc m i a (-b) (-u))

def Unique (m i : ℕ) : Prop :=
  ∀ l < m, ∀ r < m, l ≠ r → ∀ v ∈ Y m i l, ∀ y ∈ X m r, SplitAt m i l r v y

lemma Bare.linked (h : Bare m i w t a b) (hm : 2 ≤ m) (U : Unique m i)
    (hne : cls m t ≠ cls m a) : Linked m i w t a b := by
  intro x hx y hy v hv u hu he
  have hl := cls_lt (a := t) hm
  have hr := cls_lt (a := a) hm
  exact h _ hx _ hy _ hv _ hu he (U _ hl _ hr hne _ hv _ hy)
    (U _ hr _ hl hne.symm _ hu _ hx)

lemma Steps.connect (S : Steps m i J) (hm : 2 ≤ m) (U : Unique m i)
    (h : Bare m i w t a b) :
    ∃ v ∈ Y m i (cls m t), ∃ u ∈ Y m i (cls m a),
      w (loc m i t b v) = w (loc m i a (-b) (-u)) := by
  have hl := cls_lt (a := t) hm
  have hr := cls_lt (a := a) hm
  obtain ⟨x,d,hx⟩ := S.someStep _ hl
  obtain ⟨y,e,hy⟩ := S.someStep _ hr
  by_cases he : cls m t = cls m a
  · have ht := S.tip _ hl _ _ hx
    have hX : (X m (cls m t)).Nonempty := ⟨x, ht.1⟩
    have hY : (Y m i (cls m t)).Nonempty := ⟨x+d, ht.2.2⟩
    let z := (X m (cls m t)).max' hX
    let v := (Y m i (cls m t)).max' hY
    have hz : z ∈ X m (cls m t) := max'_mem _ _
    have hv : v ∈ Y m i (cls m t) := max'_mem _ _
    have hsp : SplitAt m i (cls m t) (cls m t) v z := by
      intro p hp q hq heq
      have hvp : p ≤ v := le_max' _ _ hp
      have hzq : q ≤ z := le_max' _ _ hq
      omega
    unfold Bare at h
    rw [←he] at h ⊢
    exact ⟨v,hv,v,hv,h _ hz _ hz _ hv _ hv (by omega) hsp hsp⟩
  · exact ⟨x+d,(S.tip _ hl _ _ hx).2.2,y+e,(S.tip _ hr _ _ hy).2.2,
      S.tip_eq hm (h.linked hm U he) he hx hy⟩

lemma third_tag (hm : 2 ≤ m) (t a : ℕ) : ∃ r < s m, t ≠ r ∧ a ≠ r := by
  unfold s
  by_cases h : t = 0 ∨ a = 0
  · by_cases h' : t = 1 ∨ a = 1
    · exact ⟨2, by omega⟩
    exact ⟨1, by omega⟩
  exact ⟨0, by omega⟩

lemma rc_sign {x : ℤ} (h : x ∈ signs) : -x ∈ signs := by
  rw [mem_signs] at h ⊢
  omega

lemma rc_X {l : ℕ} {x : ℤ} (h : x ∈ X m l) : -x ∈ X m l := by
  obtain ⟨⟨a,b,c⟩, habc, rfl⟩ := mem_image.mp h
  simp only [mem_product] at habc
  exact mem_image.mpr ⟨(-a,-b,-c), mem_product.mpr ⟨rc_sign habc.1,
    mem_product.mpr ⟨rc_sign habc.2.1, rc_sign habc.2.2⟩⟩, by simp [corner]; ring⟩

lemma rc_Y {l : ℕ} {x : ℤ} (h : x ∈ Y m i l) : -x ∈ Y m i l := by
  by_cases he : i = 3
  · rw [Y,ite_eq_left he] at h ⊢
    exact rc_X h
  rw [Y,ite_eq_right he] at h ⊢
  simp only [mem_sdiff,mem_biUnion,mem_image] at h ⊢
  obtain ⟨⟨y,hy,a,ha,b,hb,rfl⟩,h'⟩ := h
  constructor
  · refine ⟨-y,rc_X hy,a,ha,-b,rc_sign hb,?_⟩
    ring
  · intro hn
    have h0 := rc_X hn
    rw [neg_neg] at h0
    exact h' h0

lemma Steps.constant (S : Steps m i J) (hm : 2 ≤ m) (U : Unique m i)
    (H : ∀ t < s m, ∀ a < s m, t ≠ a → ∀ b ∈ signs, Bare m i w t a b) :
    ∃ c : ℝ, ∀ t < s m, ∀ b ∈ signs, ∀ v ∈ Y m i (cls m t), w (loc m i t b v) = c := by
  have same : ∀ t < s m, ∀ b ∈ signs, ∀ v ∈ Y m i (cls m t), ∀ u ∈ Y m i (cls m t),
      w (loc m i t b v) = w (loc m i t b u) := by
    intro r hr d hd z hz y hy
    obtain ⟨x,e,hx⟩ := S.someStep _ (cls_lt (a := r) hm)
    have L : ∀ a < s m, cls m r ≠ cls m a → Linked m i w r a d :=
      fun a ha he => (H _ hr _ ha (fun h => he (congrArg (cls m) h)) d hd).linked hm U he
    exact (S.at_tip hm L hx hz).trans (S.at_tip hm L hx hy).symm
  have op : ∀ t < s m, ∀ a < s m, t ≠ a → ∀ b ∈ signs,
      ∀ v ∈ Y m i (cls m t), ∀ u ∈ Y m i (cls m a),
        w (loc m i t b v) = w (loc m i a (-b) u) := by
    intro r hr j hj hn d hd z hz y hy
    obtain ⟨u,hu,v,hv,he⟩ := S.connect hm U (H _ hr _ hj hn _ hd)
    exact (same _ hr _ hd _ hz _ hu).trans
      (he.trans (same _ hj _ (rc_sign hd) _ (rc_Y hv) _ hy))
  have eq : ∀ t < s m, ∀ a < s m, ∀ b ∈ signs,
      ∀ v ∈ Y m i (cls m t), ∀ u ∈ Y m i (cls m a),
        w (loc m i t b v) = w (loc m i a b u) := by
    intro r hr j hj d hd z hz y hy
    obtain ⟨f,hf,h1,h2⟩ := third_tag hm r j
    have hcl := cls_lt (a := f) hm
    obtain ⟨x,e,hx⟩ := S.someStep _ hcl
    have ht := (S.tip _ hcl _ _ hx).2.2
    exact (op _ hr _ hf h1 _ hd _ hz _ ht).trans (op _ hj _ hf h2 _ hd _ hy _ ht).symm
  have hcl := cls_lt (a := 0) hm
  obtain ⟨x,e,hx⟩ := S.someStep _ hcl
  have ht := (S.tip _ hcl _ _ hx).2.2
  have h0 : 0 < s m := by unfold s; omega
  refine ⟨w (loc m i 0 1 (x+e)), ?_⟩
  intro r hr d hd z hz
  rcases mem_signs.mp hd with rfl | rfl
  · obtain ⟨f,hf,h1,h2⟩ := third_tag hm r 0
    have hcf := cls_lt (a := f) hm
    obtain ⟨y,g,hy⟩ := S.someStep _ hcf
    have hu := (S.tip _ hcf _ _ hy).2.2
    have e1 := op _ hr _ hf h1 _ hd _ hz _ hu
    rw [neg_neg] at e1
    exact e1.trans (eq _ hf _ h0 1 (by simp) _ hu _ ht)
  exact eq _ hr _ h0 1 hd _ hz _ ht

end
end GF03

namespace GF03
open Finset
noncomputable section
variable {m i j t a t' a' : ℕ} {v p u q b c : ℤ}

lemma delta_tag (hm : 2 ≤ m) (hi : i < 4) (hb : b ∈ signs)
    (hv : v ∈ sheet m i t b) (hp : p ∈ block m a)
    (hj : j < 4) (hc : c ∈ signs) (hu : u ∈ sheet m j t' c) (hq : q ∈ block m a')
    (he : v - p = u - q) (hn : label m t ≠ label m a) :
    label m t = label m t' ∧ label m a = label m a' := by
  have h (k : ℕ) :
      (if k = label m t then (1:ℤ) else 0) - (if k = label m a then 1 else 0) =
      (if k = label m t' then 1 else 0) - (if k = label m a' then 1 else 0) := by
    rw [←tag_sheet hm hi hb hv,←tag_block hm hp,←tag_sheet hm hj hc hu,←tag_block hm hq,
      ←dig_sub hm (fits_sheet hm hb hv) (fits_block hm hp) (by decide),
      ←dig_sub hm (fits_sheet hm hc hu) (fits_block hm hq) (by decide),he]
  have h₁ := h (label m t)
  have h₂ := h (label m a)
  rw [ite_eq_left rfl,ite_eq_right hn] at h₁
  rw [ite_eq_left rfl,ite_eq_right hn.symm] at h₂
  constructor
  · split_ifs at h₁ <;> omega
  · split_ifs at h₂ <;> omega

lemma single_label (ht : t < s m) : label m t = t := by simp [label,ht]

lemma from_single (ht : t < s m) (he : label m t = label m a) : t = a := by
  rw [single_label ht,label] at he
  split at he <;> omega

lemma delta_layer (hm : 2 ≤ m) (hi : i < 4) (hb : b ∈ signs) (ht : t < s m)
    (ha : a < s m) (hv : v ∈ sheet m i t b) (hp : p ∈ block m a)
    (hj : j < 4) (hc : c ∈ signs) (hu : u ∈ sheet m j t c) (hq : q ∈ block m a)
    (he : v - p = u - q) : i = j ∧ b = c := by
  have h := congrArg (dig m (3*m+i)) he
  rw [dig_sub hm (fits_sheet hm hb hv) (fits_block hm hp) (by decide),
    dig_sub hm (fits_sheet hm hc hu) (fits_block hm hq) (by decide),
    D_sheet hm ht hi hb hv i hi,D_sheet hm ht hj hc hu i hi,
    D_block hm ha hp i hi,D_block hm ha hq i hi,ite_eq_left rfl] at h
  rw [mem_signs] at hb
  split at h <;> omega

lemma decompE (h : v ∈ E m) :
    ∃ i < 4, ∃ t < s m + 10, ∃ b ∈ signs, v ∈ sheet m i t b := by
  simpa only [E,W,mem_biUnion,mem_range] using h

lemma decompP (h : p ∈ P m) : ∃ a < s m + 10, p ∈ block m a := by
  simpa only [P, mem_biUnion,mem_range] using h

lemma loc_sheet (ht : t < s m) (hv : v ∈ Y m i (cls m t)) :
    loc m i t b v ∈ sheet m i t b :=
  mem_image.mpr ⟨v,hv,by rw [center_single ht]; rfl⟩

lemma corner_block (ha : a < s m) (hp : p ∈ X m (cls m a)) :
    tag m a - p ∈ block m a :=
  mem_image.mpr ⟨-p,rc_X hp,by rw [center_single ha,sub_eq_add_neg]⟩

lemma corner_in (ha : a < s m) (hp : p ∈ X m (cls m a)) :
    tag m a - p ∈ P m :=
  mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),corner_block ha hp⟩
end
end GF03

namespace GF03
open Finset
noncomputable section

variable {m l i r : ℕ} {x y b : ℤ}

def jump (m i l : ℕ) (x d : ℤ) : Prop :=
  x ∈ X m l ∧ (i = 3 ∧ d = 0 ∨
    i < 3 ∧ ∃ b ∈ signs, dig m (i*m+l) x = b ∧ d = 2*b*e m i l)

lemma jump_corner (hm : 2 ≤ m) (hi : i < 3) (hl : l < m) (hb : b ∈ signs) :
    ∃ x ∈ X m l, dig m (i*m+l) x = b := by
  have hv : (b,b,b) ∈ signs ×ˢ signs ×ˢ signs :=
    mem_product.mpr ⟨hb, mem_product.mpr ⟨hb,hb⟩⟩
  exact ⟨_,mem_image_of_mem _ hv,by rw [read_corner hm hl hv i l hi hl]; simp [readSign]⟩

lemma jump_flip (hm : 2 ≤ m) (hi : i < 3) (hl : l < m)
    (hx : x ∈ X m l) (hb : dig m (i*m+l) x = b) :
    x - 2*b*e m i l ∈ X m l := by
  obtain ⟨⟨p,q,r⟩,hv,rfl⟩ := mem_image.mp hx
  rw [read_corner hm hl hv i l hi hl,ite_eq_left rfl] at hb
  simp only [mem_product] at hv
  subst b
  interval_cases i
  · exact mem_image.mpr ⟨(-p,q,r),mem_product.mpr ⟨rc_sign hv.1,mem_product.mpr hv.2⟩,
      by simp [corner,readSign]; ring⟩
  · exact mem_image.mpr ⟨(p,-q,r),mem_product.mpr ⟨hv.1,mem_product.mpr
      ⟨rc_sign hv.2.1,hv.2.2⟩⟩,by simp [corner,readSign]; ring⟩
  · exact mem_image.mpr ⟨(p,q,-r),mem_product.mpr ⟨hv.1,mem_product.mpr
      ⟨hv.2.1,rc_sign hv.2.2⟩⟩,by simp [corner,readSign]; ring⟩

lemma jump_digit (hm : 2 ≤ m) (hx : x ∈ X m l) (hb : b ∈ signs) (k : ℕ) :
    dig m k (x + 2*b*e m i r) =
    dig m k x + 2*b*(if k = i*m+r then 1 else 0) := by
  have h := (fits_e hm i r).mul (2*b)
  rw [abs_mul, sign_abs hb] at h
  rw [dig_add hm (fits_X hm hx) h (by decide),
    dig_mul hm (fits_e hm i r) (2*b) (by rw [abs_mul, sign_abs hb]; decide), dig_e hm]

lemma jump_mem (hm : 2 ≤ m) (hi : i < 3) (hl : l < m) (hr : r < m)
    (hx : x ∈ X m l) (hb : b ∈ signs) (h : r = l → dig m (i*m+l) x = b) :
    x + 2*b*e m i r ∈ Y m i l := by
  rw [Y, ite_eq_right (show i ≠ 3 by omega)]
  simp only [mem_sdiff, mem_biUnion, mem_image, mem_range]
  refine ⟨⟨x,hx,r,hr,b,hb,rfl⟩, ?_⟩
  intro hy
  obtain ⟨c,hc,he⟩ := dig_X hm hl hy i r hi hr
  rw [jump_digit hm hx hb, ite_eq_left rfl] at he
  rw [mem_signs] at hc hb
  by_cases hrl : r = l
  · subst r
    rw [h rfl, ite_eq_left rfl] at he
    omega
  · obtain ⟨d,_,hd⟩ := dig_X hm hl hx i r hi hr
    rw [hd, ite_eq_right hrl] at he
    omega

lemma jump_out (hm : 2 ≤ m) (hi : i < 3) (hl : l < m) (hx : x ∈ X m l)
    (hb : b ∈ signs) (hv : x + 2*b*e m i l ∈ Y m i l) :
    dig m (i*m+l) x = b := by
  obtain ⟨c,hc,he⟩ := dig_X hm hl hx i l hi hl
  rw [ite_eq_left rfl] at he
  by_contra h
  rw [mem_signs] at hc hb
  have hbc : c = -b := by omega
  have ht := jump_flip hm hi hl hx he
  apply ((mem_Y_of_ne (show i ≠ 3 by omega)).mp hv).2
  rwa [show x + 2*b*e m i l = x - 2*c*e m i l by rw [hbc]; ring]

lemma steps_jump (hm : 2 ≤ m) (hi : i < 4) : Steps m i (jump m i) where
  someStep := by
    intro l hl
    by_cases he : i = 3
    · refine ⟨corner m l (1,1,1),0,mem_image.mpr ⟨(1,1,1),by simp,rfl⟩,Or.inl ⟨he,rfl⟩⟩
    have hi' : i < 3 := by omega
    obtain ⟨x,hx,h⟩ := jump_corner hm hi' hl (show (1:ℤ) ∈ signs by simp)
    exact ⟨x,2*1*e m i l,hx,Or.inr ⟨hi',1,by simp,h,rfl⟩⟩
  tip := by
    rintro l hl x d ⟨hx, (⟨he,rfl⟩ | ⟨hi',b,hb,hd,rfl⟩)⟩
    · simp only [sub_zero,add_zero,Y,ite_eq_left he,hx,and_self]
    exact ⟨hx, jump_flip hm hi' hl hx hd, jump_mem hm hi' hl hl hx hb (fun _ => hd)⟩
  wing := by
    rintro l hl r hr hne x hx y d ⟨_, (⟨he,rfl⟩ | ⟨hi',b,hb,_,rfl⟩)⟩
    · simpa only [Y,ite_eq_left he,add_zero] using hx
    exact jump_mem hm hi' hl hr hx hb (fun h => False.elim (hne h.symm))
  all := by
    intro l hl v hv
    by_cases he : i = 3
    · rw [Y, ite_eq_left he] at hv
      exact Or.inl ⟨v,0,⟨hv,Or.inl ⟨he,rfl⟩⟩, (add_zero _).symm⟩
    have hi' : i < 3 := by omega
    have hw := hv
    rw [mem_Y_of_ne he] at hw
    obtain ⟨⟨x,hx,r,hr,b,hb,rfl⟩,_⟩ := hw
    by_cases h : l = r
    · subst r
      exact Or.inl ⟨x,_,⟨hx,Or.inr ⟨hi',b,hb,jump_out hm hi' hl hx hb hv,rfl⟩⟩,rfl⟩
    obtain ⟨y,hy,hy'⟩ := jump_corner hm hi' (mem_range.mp hr) hb
    exact Or.inr ⟨x,hx,r,mem_range.mp hr,h,y,_,⟨hy,Or.inr ⟨hi',b,hb,hy',rfl⟩⟩,rfl⟩

end
end GF03

namespace GF03
open Finset
noncomputable section
variable {m l i r a : ℕ} {x y v b : ℤ}

lemma split_ext (hm : 2 ≤ m) (hr : r < m) {u : ℤ} (hy : y ∈ X m r) (hu : u ∈ X m r)
    (h : ∀ j < 3, dig m (j*m+r) y = dig m (j*m+r) u) : y = u := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
  have hh (j : ℕ) (hj : j < 3) : readSign p j = readSign q j := by
    simpa only [read_corner hm hr hp j r hj hr, read_corner hm hr hq j r hj hr,
      ite_true] using h j hj
  have h0 : p.1 = q.1 := hh 0 (by decide)
  have h1 : p.2.1 = q.2.1 := hh 1 (by decide)
  have h2 : p.2.2 = q.2.2 := hh 2 (by decide)
  rw [Prod.ext h0 (Prod.ext h1 h2)]

lemma split_zero (hm : 2 ≤ m) (hl : l < m) (hr : r < m) (hne : l ≠ r)
    (hx : x ∈ X m l) (j : ℕ) (hj : j < 3) : dig m (j*m+r) x = 0 := by
  obtain ⟨_,_,h⟩ := dig_X hm hl hx j r hj hr
  exact h.trans (ite_eq_right hne.symm)

lemma split_ord (hm : 2 ≤ m) (hl : l < m) (hr : r < m) (hi : i < 3)
    (hne : l ≠ r) (hv : v ∈ Y m i l) (hy : y ∈ X m r) :
    SplitAt m i l r v y := by
  intro v' hv' y' hy' he
  have hh (k : ℕ) : dig m k v + dig m k y = dig m k v' + dig m k y' := by
    rw [←dig_add hm (fits_Y hm hv) (fits_X hm hy) (by decide),
        ←dig_add hm (fits_Y hm hv') (fits_X hm hy') (by decide), he]
  have hm1 := hv
  have hm2 := hv'
  simp only [mem_Y_of_ne (show i ≠ 3 by omega),
    mem_range] at hm1 hm2
  obtain ⟨⟨x,hx,a,ha,b,hb,rfl⟩,_⟩ := hm1
  obtain ⟨⟨u,hu,c,hc,d,hd,rfl⟩,_⟩ := hm2
  have eq (k : ℕ) : dig m k x + 2*b*(if k=i*m+a then 1 else 0) + dig m k y =
      dig m k u + 2*d*(if k=i*m+c then 1 else 0) + dig m k y' := by
    rw [←jump_digit hm hx hb, ←jump_digit hm hu hd]
    exact hh k
  have same : a = r ↔ c = r := by
    constructor
    · intro har
      by_contra hn
      have h := eq (i*m+c)
      rw [ite_eq_left rfl,ite_eq_right (show i*m+c ≠ i*m+a by omega),
        split_zero hm hr hc (Ne.symm hn) hy i hi,
        split_zero hm hr hc (Ne.symm hn) hy' i hi] at h
      by_cases hec : c = l
      · subst c
        obtain ⟨p,hp,hp'⟩ := dig_X hm hl hx i l hi hl
        rw [hp',ite_eq_left rfl,jump_out hm hi hl hu hd hv'] at h
        rw [mem_signs] at hp hd
        omega
      · rw [split_zero hm hl hc (Ne.symm hec) hx i hi, split_zero hm hl hc (Ne.symm hec) hu i hi] at h
        rw [mem_signs] at hd
        omega
    · intro hcr
      by_contra hn
      have h := eq (i*m+a)
      rw [ite_eq_left rfl,ite_eq_right (show i*m+a ≠ i*m+c by omega),
        split_zero hm hr ha (Ne.symm hn) hy i hi,
        split_zero hm hr ha (Ne.symm hn) hy' i hi] at h
      by_cases hea : a = l
      · subst a
        obtain ⟨p,hp,hp'⟩ := dig_X hm hl hu i l hi hl
        rw [hp',ite_eq_left rfl,jump_out hm hi hl hx hb hv] at h
        rw [mem_signs] at hp hb
        omega
      · rw [split_zero hm hl ha (Ne.symm hea) hx i hi, split_zero hm hl ha (Ne.symm hea) hu i hi] at h
        rw [mem_signs] at hb
        omega
  apply split_ext hm hr hy hy'
  intro j hj
  have h := eq (j*m+r)
  rw [split_zero hm hl hr hne hx j hj,split_zero hm hl hr hne hu j hj] at h
  by_cases heq : j = i
  · subst j
    by_cases har : a = r
    · have hcr := same.mp har
      rw [har,hcr,ite_eq_left rfl] at h
      obtain ⟨p,hp,ep⟩ := dig_X hm hr hy i r hi hr
      obtain ⟨q,hq,eq'⟩ := dig_X hm hr hy' i r hi hr
      rw [ite_eq_left rfl] at ep eq'
      rw [mem_signs] at hp hq hb hd
      omega
    · have hcr := mt same.mpr har
      rw [ite_eq_right (show i*m+r ≠ i*m+a by omega),
        ite_eq_right (show i*m+r ≠ i*m+c by omega)] at h
      omega
  have hh' (k : ℕ) (hk : k < m) : j*m+r ≠ i*m+k := by
    interval_cases i <;> interval_cases j <;> omega
  rw [ite_eq_right (hh' a ha),ite_eq_right (hh' c hc)] at h
  omega

lemma unique_Y (hm : 2 ≤ m) (hi : i < 4) : Unique m i := by
  intro l hl r hr hne v hv y hy
  by_cases he : i = 3
  · intro v' hv' y' hy' heq
    rw [Y,ite_eq_left he] at hv hv'
    apply split_ext hm hr hy hy'
    intro j hj
    have h := congrArg (dig m (j*m+r)) heq
    rw [dig_add hm (fits_X hm hv) (fits_X hm hy) (by decide),
      dig_add hm (fits_X hm hv') (fits_X hm hy') (by decide),
      split_zero hm hl hr hne hv j hj,split_zero hm hl hr hne hv' j hj] at h
    omega
  exact split_ord hm hl hr (by omega) hne hv hy

end
end GF03

namespace GF03
open Finset
noncomputable section

variable {m i t a l r : ℕ} {x y v b z : ℤ} {w : ℤ → ℝ}

lemma SplitAt.reflect (h : SplitAt m i l r v y) : SplitAt m i l r (-v) (-y) := by
  intro u hu p hp he
  have h' := h _ (rc_Y hu) _ (rc_X hp) (by omega)
  omega

lemma local_rows (hm : 2 ≤ m) (hi : i < 4) (ht : t < s m) (ha : a < s m)
    (hne : t ≠ a) (hb : b ∈ signs) (hv : v ∈ Y m i (cls m t))
    (hy : y ∈ X m (cls m a)) (hs : ∀ x ∉ E m, w x = 0)
    (hsp : SplitAt m i (cls m t) (cls m a) v y)
    (hz : z = loc m i t b v - (tag m a - y)) :
    (∑ p ∈ P m, w (p+z)) = w (loc m i t b v) := by
  rw [sum_eq_single_of_mem _ (corner_in ha hy)]
  · congr 1
    omega
  intro q hq hn
  apply hs
  intro hu
  obtain ⟨a',_,hq'⟩ := decompP hq
  obtain ⟨j,hj,t',_,c,hc,hu'⟩ := decompE hu
  have he : loc m i t b v - (tag m a - y) = q + z - q := by omega
  have hv' := loc_sheet (b:=b) ht hv
  have hp' := corner_block ha hy
  obtain ⟨he₁,he₂⟩ := delta_tag hm hi hb hv' hp' hj hc hu' hq' he
    (by rwa [single_label ht,single_label ha])
  have et := from_single ht he₁
  have ea := from_single ha he₂
  subst a' t'
  obtain ⟨rfl,rfl⟩ := delta_layer hm hi hb ht ha hv' hp' hj hc hu' hq' he
  obtain ⟨v',hv'',ev⟩ := mem_image.mp hu'
  obtain ⟨y',hy'',eq⟩ := mem_image.mp hq'
  rw [center_single ht] at ev
  rw [center_single ha] at eq
  unfold loc at he
  have hh := hsp v' hv'' _ (rc_X hy'') (by omega)
  omega

lemma bare_rows (hm : 2 ≤ m) (hi : i < 4)
    (hs : ∀ x ∉ E m, w x = 0) (hw : matchRows m w)
    (ht : t < s m) (ha : a < s m) (hne : t ≠ a) (hb : b ∈ signs) :
    Bare m i w t a b := by
  intro x hx y hy v hv u hu he hv' hu'
  let z := loc m i t b v - (tag m a - y)
  have hz : -z = loc m i a (-b) (-u) - (tag m t - -x) := by
    unfold z loc
    rw [neg_mul]
    omega
  have hl := local_rows hm hi ht ha hne hb hv hy hs hv' (show z = _ from rfl)
  have hr := local_rows hm hi ha ht hne.symm (rc_sign hb) (rc_Y hu) (rc_X hx)
    hs hu'.reflect hz
  rw [←hl, ←hr, hw]
  simp only [sub_eq_add_neg]

theorem constant_rows (hm : 2 ≤ m) (hi : i < 4)
    (hs : ∀ x ∉ E m, w x = 0) (hw : matchRows m w) :
    ∃ c : ℝ, ∀ t < s m, ∀ b ∈ signs, ∀ y ∈ sheet m i t b, w y = c := by
  obtain ⟨c,hc⟩ := (steps_jump hm hi).constant hm (unique_Y hm hi)
    (w:=w) (fun _ ht _ ha hn _ hb => bare_rows hm hi hs hw ht ha hn hb)
  refine ⟨c,?_⟩
  intro t ht b hb y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [center_single ht]
  exact hc _ ht _ hb _ hv

end
end GF03

namespace GF03
open Finset
noncomputable section

variable {m : ℕ} {w : ℤ → ℝ}

lemma residual_zero (hm : 2 ≤ m) (hs : ∀ x ∉ E m, w x = 0)
    (hw : matchRows m w)
    (hz : ∀ i < 4, ∀ b ∈ signs, ∀ v ∈ sheet m i 0 b, w v = 0) :
    ∀ x, w x = 0 := by
  classical
  intro x
  by_contra hx
  let S := (E m).filter (fun p => w p ≠ 0)
  have hin (p : ℤ) (h : w p ≠ 0) : p ∈ S :=
    mem_filter.mpr ⟨by by_contra hn; exact h (hs p hn), h⟩
  have h0 : 0 < s m := by unfold s; omega
  let k := 3*m+4+0
  have digit (v : ℤ) (h : w v ≠ 0) : Fits m v 13 ∧ dig m k v = 0 := by
    obtain ⟨i,hi,a,_,b,hb,hv⟩ := decompE (mem_filter.mp (hin v h)).1
    have hl : 0 ≠ label m a := by
      intro hl
      have he : 0 = a := from_single h0 (by rwa [single_label h0])
      subst a
      exact h (hz _ hi _ hb _ hv)
    exact ⟨fits_sheet hm hb hv, (tag_sheet hm hi hb hv 0).trans (ite_eq_right hl)⟩
  have hS : S.Nonempty := ⟨x,hin x hx⟩
  let v := S.max' hS
  have hv : w v ≠ 0 := (mem_filter.mp (show v ∈ S from max'_mem _ _)).2
  obtain ⟨hfv,hdv⟩ := digit v hv
  have hB : (block m 0).Nonempty := card_pos.mp (by rw [block_card hm]; decide)
  let p := (block m 0).min' hB
  have hp : p ∈ block m 0 := min'_mem _ _
  have hP : p ∈ P m := mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),hp⟩
  have hdp : dig m k p = 1 := (tag_block hm hp 0).trans (ite_eq_left (single_label h0).symm)
  have h := hw (v-p)
  have pos (q : ℤ) (hq : q ∈ P m) (hne : q ≠ p) : w (q+(v-p)) = 0 := by
    by_contra hn
    have hmax : q+(v-p) ≤ v := le_max' _ _ (hin _ hn)
    obtain ⟨hfu,hdu⟩ := digit _ hn
    obtain ⟨a,_,ha⟩ := decompP hq
    have he : v - p = q + (v-p) - q := by omega
    have de := congrArg (dig m k) he
    rw [dig_sub hm hfv (fits_block hm hp) (by decide),
        dig_sub hm hfu (fits_block hm ha) (by decide),hdv,hdp,hdu,tag_block hm ha 0] at de
    have hl : 0 = label m a := by split at de <;> omega
    have h0a : 0 = a := from_single h0 (by rwa [single_label h0])
    subst a
    have hmin : p ≤ q := min'_le _ _ ha
    omega
  have neg (q : ℤ) (hq : q ∈ P m) : w (q-(v-p)) = 0 := by
    by_contra hn
    obtain ⟨hfu,hdu⟩ := digit _ hn
    obtain ⟨a,_,ha⟩ := decompP hq
    have he : v-p = q-(q-(v-p)) := by omega
    have de := congrArg (dig m k) he
    rw [dig_sub hm hfv (fits_block hm hp) (by decide),
      dig_sub hm (fits_block hm ha) hfu (by decide),hdv,hdp,hdu,tag_block hm ha 0] at de
    split at de <;> omega
  rw [sum_eq_single_of_mem p hP pos, sum_eq_zero neg, show p+(v-p)=v by omega] at h
  exact hv h
end
end GF03

namespace GF03
open Finset
noncomputable section

variable {m i : ℕ} {x b : ℤ}

lemma initial_W (hm : 2 ≤ m) (hi : i < 4) (hb : b ∈ signs)
    (hx : x ∈ sheet m i 0 b) (j : ℕ) (hj : j < 4) :
    ind (W m j) x = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    have h' : x ∈ W m i := mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨b,hb,hx⟩⟩
    simp only [ind, ite_eq_left h', ite_true]
  have h' : x ∉ W m j := by
    intro hw
    obtain ⟨a,ha,hx'⟩ := mem_biUnion.mp hw
    obtain ⟨c,hc,hy⟩ := mem_biUnion.mp hx'
    exact disjoint_left.mp (sheet_disjoint hm hi hj (by unfold s; omega)
      (mem_range.mp ha) hb hc (Or.inl (Ne.symm h))) hx hy
  rw [ind,ite_eq_right h',ite_eq_right h]

lemma initial_pm (hm : 2 ≤ m) (hi : i < 4) (hb : b ∈ signs)
    (hx : x ∈ sheet m i 0 b) :
    ind (plus m) x + ind (minus m) x = if i = 3 then 1 else 0 := by
  have test (c : ℤ) (hc : c ∈ signs) :
      x ∈ (range (s m+10)).biUnion (fun t => sheet m 3 t c) ↔ i = 3 ∧ b = c := by
    constructor
    · intro h
      obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp h
      by_contra hn
      have hne : i ≠ 3 ∨ (0:ℕ) ≠ a ∨ b ≠ c := by omega
      exact disjoint_left.mp (sheet_disjoint hm hi (by decide) (by unfold s; omega)
        (mem_range.mp ha) hb hc hne) hx ha'
    · rintro ⟨rfl,rfl⟩
      exact mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),hx⟩
  rw [plus_eq,minus_eq]
  simp only [ind, test 1 (by simp), test (-1) (by simp)]
  rcases mem_signs.mp hb with rfl | rfl <;> simp

def combination (m : ℕ) (c : ℕ → ℝ) (x : ℤ) :=
  c 3 * (ind (plus m) x + ind (minus m) x) + ∑ j ∈ range 3, c j * ind (W m j) x

lemma initial_combo (hm : 2 ≤ m) (hi : i < 4) (hb : b ∈ signs)
    (hx : x ∈ sheet m i 0 b) (c : ℕ → ℝ) : combination m c x = c i := by
  rw [combination,initial_pm hm hi hb hx]
  by_cases h : i = 3
  · subst i
    rw [sum_eq_zero]
    · simp
    intro j hj
    have hj' := mem_range.mp hj
    rw [initial_W hm hi hb hx j (by omega),ite_eq_right (by omega : j ≠ 3),mul_zero]
  · rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · rw [initial_W hm hi hb hx i hi,ite_eq_left rfl,ite_eq_right h]
      ring
    intro j hj hn
    have hj' := mem_range.mp hj
    rw [initial_W hm hi hb hx j (by omega),ite_eq_right hn,mul_zero]

lemma combo_zero (c : ℕ → ℝ) (hx : x ∉ E m) : combination m c x = 0 := by
  have hp : x ∉ plus m := fun h => hx (psu m h)
  have hn : x ∉ minus m := fun h => hx (msu m h)
  rw [combination,sum_eq_zero]
  · simp [ind,hp,hn]
  intro j hj
  have hj' := mem_range.mp hj
  have h : x ∉ W m j := fun h => hx (w_subset m (by omega) h)
  simp [ind,h]

lemma combo_match (hW : ∀ i < 3, matchRows m (ind (W m i))) (c : ℕ → ℝ) :
    matchRows m (combination m c) := by
  intro z
  simp only [combination,sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [←mul_sum,←mul_sum]
    exact congrArg (c 3 * ·) (rows_pm m z)
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j hj => by
    rw [←mul_sum,←mul_sum,hW j (mem_range.mp hj) z]

theorem rigid {m : ℕ} (hm : 2 ≤ m) (hW : ∀ i < 3, matchRows m (ind (W m i)))
    (w : ℤ → ℝ) (hs : ∀ x ∉ E m, w x = 0) (hw : matchRows m w) :
    ∃ c : ℕ → ℝ, ∀ x : ℤ, w x = c 3 * (ind (plus m) x + ind (minus m) x) +
      ∑ i ∈ range 3, c i * ind (W m i) x := by
  have h (j : ℕ) : ∃ c : ℝ, j < 4 → ∀ b ∈ signs, ∀ x ∈ sheet m j 0 b, w x = c := by
    by_cases hj : j < 4
    · obtain ⟨c,hc⟩ := constant_rows hm hj hs hw
      exact ⟨c,fun _ => hc 0 (by unfold s; omega)⟩
    exact ⟨0,fun h => (hj h).elim⟩
  let c := fun j => Classical.choose (h j)
  refine ⟨c, fun x => sub_eq_zero.mp (residual_zero (w := fun p => w p - combination m c p)
    hm ?_ ?_ ?_ x)⟩
  · intro y hy
    exact sub_eq_zero.mpr ((hs _ hy).trans (combo_zero c hy).symm)
  · intro z
    simp only [sum_sub_distrib, hw z, combo_match hW c z]
  intro j hj b hb v hv
  exact sub_eq_zero.mpr ((Classical.choose_spec (h j) hj b hb v hv).trans
    (initial_combo hm hj hb hv c).symm)
end
end GF03
