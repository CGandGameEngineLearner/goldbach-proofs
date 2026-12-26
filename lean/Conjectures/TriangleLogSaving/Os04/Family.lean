import Mathlib
import Conjectures.TriangleLogSaving.Os04.Core

namespace F
open Finset
open scoped Classical

namespace Family

def cycles : List ℕ := [0x8001,0x4002,0x2004,0x1008,0x810,0x420,0x240,0x180,0x6009,0x4821,0x2841,0x4281,0x2481,0x1881,0x9006,0x8412,0x8142,0x2442,0x1842,0x1482,0x8214,0x8124,0x4224,0x1824,0x1284,0x8118,0x4218,0x2418,0x4128,0x2148,0x690,0x960,0x16881,0x40004229,0x20002449,0x8001861,0x801681,0x29442,0x80008116,0x10001886,0x4002492,0x402942,0x49224,0x2004294,0x204924,0x86118,0x108618,0x1008168]
def tag (z : ℕ) : ℕ := z % (2^16)
def support (z : ℕ) := (range 32).filter fun i => z.testBit i = true
def balanced (J : Finset ℕ) :=
  ∀ i ∈ range 4, 2 * (J.filter fun t => (t % 16).testBit i = true).card = J.card

set_option maxHeartbeats 4000000 in
theorem valid : ∀ z ∈ cycles, balanced (support z) ∧
    ∀ t ∈ support z, (tag z).testBit (t % 16) = true := by
  unfold balanced
  decide +kernel

def cover (M : ℕ) (L : List ℕ) : ℕ :=
  L.foldr (fun z b => if tag z &&& M == tag z then tag z ||| b else b) 0

theorem in_tag {M i : ℕ} {L : List ℕ} (h : (cover M L).testBit i = true) :
    ∃ z ∈ L, tag z &&& M = tag z ∧ (tag z).testBit i = true := by
  induction L with
  | nil => simp [cover] at h
  | cons v L ih =>
    by_cases he : tag v &&& M = tag v
    · change (if tag v &&& M == tag v then tag v ||| cover M L else cover M L).testBit i = true at h
      rw [ite_eq_left (beq_iff_eq.mpr he),Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with hv | hL
      · exact ⟨v,List.mem_cons_self,he,hv⟩
      obtain ⟨z,hz,ht⟩ := ih hL
      exact ⟨z,List.mem_cons_of_mem _ hz,ht⟩
    · change (if tag v &&& M == tag v then tag v ||| cover M L else cover M L).testBit i = true at h
      rw [ite_eq_right (mt beq_iff_eq.mp he)] at h
      obtain ⟨z,hz,ht⟩ := ih h
      exact ⟨z,List.mem_cons_of_mem _ hz,ht⟩

theorem certificate {M i : ℕ} (hm : cover M cycles = M) (hi : i < 16)
    (h : M.testBit i = true) :
    ∃ J : Finset ℕ, balanced J ∧ i ∈ J ∧ ∀ t ∈ J, M.testBit (t % 16) = true := by
  obtain ⟨z,hz,he,hzi⟩ := in_tag (M := M) (L := cycles) (i := i) (by rw [hm]; exact h)
  obtain ⟨hb,ht⟩ := valid z hz
  refine ⟨support z,hb,mem_filter.mpr ⟨mem_range.mpr (show i < 32 by omega),?_⟩,?_⟩
  · rw [tag,Nat.testBit_mod_two_pow] at hzi
    simpa [hi] using hzi
  · intro t hT
    have hh := congrArg (fun u : ℕ => u.testBit (t % 16)) he
    simpa [Nat.testBit_and,ht t hT] using hh

def mass (J : Finset ℕ) (p : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∑ t ∈ J, if x = p t then (1:ℝ) else 0

theorem mass_nn {J : Finset ℕ} {p : ℕ → ℕ} {x : ℕ} : 0 ≤ mass J p x := by
  apply sum_nonneg
  intro t ht
  split <;> norm_num

theorem mass_pos {J : Finset ℕ} {p : ℕ → ℕ} {x i : ℕ} (hi : i ∈ J) (he : p i = x) :
    0 < mass J p x := by
  apply sum_pos'
  · intro t ht
    split <;> norm_num
  · exact ⟨i,hi,by simp [he]⟩

theorem mass_flat {J : Finset ℕ} {p : ℕ → ℕ} {i : ℕ} {U : Finset ℕ}
    (hb : balanced J) (hi : i < 4) (hd : ∀ t ∈ J, p t ∈ D)
    (hmem : ∀ t ∈ J, p t ∈ U ↔ (t % 16).testBit i = true) : lin U (mass J p) = 0 := by
  have hh := hb i (mem_range.mpr hi)
  have eq : lin U (mass J p) =
      ∑ t ∈ J, ((1:ℝ) - 2 * (if (t % 16).testBit i then 1 else 0)) := by
    unfold lin mass
    calc
      _ = ∑ x ∈ D, ∑ t ∈ J, if x = p t then
          (if x ∈ U then (-1:ℝ) else 1) else 0 := by
        refine sum_congr rfl fun x hx => ?_
        by_cases e : x ∈ U
        · rw [ite_eq_left e, ← sum_neg_distrib]
          exact sum_congr rfl fun t ht => by rw [ite_eq_left e]; split <;> simp
        · simp [e]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun t ht => ?_
        simp only [sum_ite_eq',ite_eq_left (hd t ht),hmem t ht]
        split <;> norm_num
  rw [eq,sum_sub_distrib,← mul_sum,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact sub_eq_zero.mpr (by exact_mod_cast hh.symm)

theorem sum_flat (U : Finset ℕ) (m : ℕ → ℕ → ℝ)
    (h : ∀ x ∈ D, lin U (m x) = 0) : lin U (fun y => ∑ x ∈ D, m x y) = 0 := by
  calc
    _ = ∑ y ∈ D, ∑ x ∈ D, if y ∈ U then -m x y else m x y := by
      refine sum_congr rfl fun y hy => ?_
      by_cases he : y ∈ U <;> simp [he,sum_neg_distrib]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero h

end Family
end F

namespace F
open Finset
namespace Family

def side (a : ℕ) (b : Bool) : ℕ := if b then a else a ^^^ full
def cell (a b c d t : ℕ) : ℕ :=
  side a (t.testBit 0) &&& side b (t.testBit 1) &&&
    side c (t.testBit 2) &&& side d (t.testBit 3) &&& full
def gather (f : ℕ → ℕ) (L : List ℕ) : ℕ :=
  L.foldr (fun t r => if f t == 0 then r else 2^t ||| r) 0
def shape (a b c d : ℕ) : ℕ := gather (cell a b c d) (List.range 16)

def atCell (a b c d t x : ℕ) : Prop :=
  x ∈ D ∧ a.testBit x = t.testBit 0 ∧ b.testBit x = t.testBit 1 ∧
    c.testBit x = t.testBit 2 ∧ d.testBit x = t.testBit 3

variable {a b c d t x : ℕ}

theorem side_mem (hx : x < 171) (a : ℕ) (u : Bool) :
    (side a u).testBit x = true ↔ a.testBit x = u := by
  cases u
  · change (a ^^^ full).testBit x = true ↔ _
    rw [Nat.testBit_xor,full,Nat.testBit_two_pow_sub_one,decide_eq_true hx]
    simp
  · rfl

theorem cell_mem (a b c d t x : ℕ) :
    (cell a b c d t).testBit x = true ↔ atCell a b c d t x := by
  rw [cell,Nat.testBit_and,full,Nat.testBit_two_pow_sub_one]
  by_cases h : x < 171
  · simp [Nat.testBit_and,side_mem h,h,atCell,D,and_assoc]
  · simp [h,atCell,D]

theorem gather_mem (f : ℕ → ℕ) (L : List ℕ) (t : ℕ) :
    (gather f L).testBit t = true ↔ t ∈ L ∧ f t ≠ 0 := by
  induction L with
  | nil => simp [gather]
  | cons s L ih =>
    change (if f s == 0 then gather f L else 2^s ||| gather f L).testBit t = true ↔ _
    by_cases he : f s = 0
    · rw [ite_eq_left (beq_iff_eq.mpr he),ih,List.mem_cons]
      by_cases h : t = s <;> simp [h,he]
    · rw [ite_eq_right (mt beq_iff_eq.mp he),Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
      by_cases h : t = s <;> simp [h,he,Ne.symm]

theorem occupied (ht : t < 16) :
    (shape a b c d).testBit t = true ↔ ∃ x, atCell a b c d t x := by
  rw [shape,gather_mem,and_iff_right (List.mem_range.mpr ht)]
  constructor
  · intro h
    by_contra h0
    apply h
    apply Nat.eq_of_testBit_eq
    intro x
    have h1 : (cell a b c d t).testBit x = false :=
      Bool.eq_false_iff.mpr (fun hx => h0 ⟨x,(cell_mem ..).mp hx⟩)
    simp [h1]
  · rintro ⟨x,hx⟩ h
    have he := (cell_mem ..).mpr hx
    simp [h] at he

theorem choices : ∀ a b c d : Bool, ∃ t ∈ range 16, a = t.testBit 0 ∧ b = t.testBit 1 ∧
    c = t.testBit 2 ∧ d = t.testBit 3 := by decide +kernel

theorem hasCell (a b c d : ℕ) (hx : x ∈ D) : ∃ t < 16, atCell a b c d t x := by
  obtain ⟨t,ht,h⟩ := choices (a.testBit x) (b.testBit x) (c.testBit x) (d.testBit x)
  exact ⟨t,mem_range.mp ht,hx,h⟩

end Family
end F

namespace F
open Finset
open scoped Classical
namespace Family

def can (a b c d : ℕ) : Bool :=
  let M := shape a b c d
  cover M cycles == M

def flat (a b c d : ℕ) (m : ℕ → ℝ) :=
  lin (paint a) m = 0 ∧ lin (paint b) m = 0 ∧ lin (paint c) m = 0 ∧ lin (paint d) m = 0

variable {a b c d : ℕ}

theorem local_flat (h : can a b c d = true) (x : ℕ) (hx : x ∈ D) :
    ∃ m : ℕ → ℝ, (∀ y : ℕ, 0 ≤ m y) ∧ 0 < m x ∧ flat a b c d m := by
  obtain ⟨t,ht,hxcell⟩ := hasCell a b c d hx
  have hM : cover (shape a b c d) cycles = shape a b c d := beq_iff_eq.mp h
  obtain ⟨J,hb,htJ,hkeys⟩ := certificate hM ht ((occupied ht).mpr ⟨x,hxcell⟩)
  have aux (s : ℕ) (hs : s ∈ J) :
      ∃ y, atCell a b c d (s % 16) y ∧ (s = t → y = x) := by
    by_cases he : s = t
    · subst s
      rw [Nat.mod_eq_of_lt ht]
      exact ⟨x,hxcell,fun _ => rfl⟩
    obtain ⟨y,hy⟩ := (occupied (Nat.mod_lt s (by decide : 0 < 16))).mp (hkeys s hs)
    exact ⟨y,hy,fun h => False.elim (he h)⟩
  choose! p hp using aux
  have hd : ∀ s ∈ J, p s ∈ D := fun s hs => (hp s hs).1.1
  refine ⟨mass J p,fun y => mass_nn,mass_pos htJ ((hp t htJ).2 rfl),?_,?_,?_,?_⟩
  · refine mass_flat (i:=0) hb (by decide) hd fun s hs => ?_
    simp only [paint,mem_filter,and_iff_right (hd s hs),(hp s hs).1.2.1]
  · refine mass_flat (i:=1) hb (by decide) hd fun s hs => ?_
    simp only [paint,mem_filter,and_iff_right (hd s hs),(hp s hs).1.2.2.1]
  · refine mass_flat (i:=2) hb (by decide) hd fun s hs => ?_
    simp only [paint,mem_filter,and_iff_right (hd s hs),(hp s hs).1.2.2.2.1]
  · refine mass_flat (i:=3) hb (by decide) hd fun s hs => ?_
    simp only [paint,mem_filter,and_iff_right (hd s hs),(hp s hs).1.2.2.2.2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem together (h : can a b c d = true) : ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ flat a b c d m := by
  choose! m hm using local_flat h
  refine ⟨fun y => ∑ x ∈ D, m x y,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact sum_pos' (fun y hy => (hm y hy).1 x) ⟨x,hx,(hm x hx).2.1⟩
  · exact sum_flat (paint a) m (fun x hx => (hm x hx).2.2.1)
  · exact sum_flat (paint b) m (fun x hx => (hm x hx).2.2.2.1)
  · exact sum_flat (paint c) m (fun x hx => (hm x hx).2.2.2.2.1)
  · exact sum_flat (paint d) m (fun x hx => (hm x hx).2.2.2.2.2)

end Family
end F

namespace F
open Finset
open scoped Classical
namespace Family

def different (a b : ℕ) : Bool :=
  let q := (a ^^^ b) &&& full
  q != 0 && q != full

def lit (a : ℕ) (v : Bool) := if v then D \ paint a else paint a

theorem lit_mem {x : ℕ} (hx : x ∈ D) (a : ℕ) (v : Bool) :
    x ∈ lit a v ↔ a.testBit x = !v := by
  cases v <;> simp [lit,paint,hx]

theorem different_ok {a b : ℕ} (h : different a b = true) (v w : Bool) : lit a v ≠ lit b w := by
  intro he
  have hq : (a ^^^ b) &&& full = if v = w then 0 else full := by
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and,Nat.testBit_xor]
    have hfull : full.testBit x = decide (x < 171) := by
      rw [full,Nat.testBit_two_pow_sub_one]
    by_cases hdx : x < 171
    · have hx : x ∈ D := mem_range.mpr hdx
      have e : x ∈ lit a v ↔ x ∈ lit b w := by rw [he]
      rw [lit_mem hx,lit_mem hx] at e
      rw [decide_eq_true hdx] at hfull
      cases v <;> cases w <;> cases ha : a.testBit x <;> cases hb : b.testBit x <;>
        simp [ha,hb,hfull] at e ⊢
    · rw [decide_eq_false hdx] at hfull
      split <;> simp [hfull]
  simp only [different,Bool.and_eq_true,bne_iff_ne] at h
  split at hq
  · exact h.1 hq
  · exact h.2 hq

end Family
end F
