import Conjectures.TriangleLogSaving.Pb04.SwBase

/- The four common linear relations are shared by all replacements
   of a given deleted row. A fifth relation is only used on the
   exceptional supports. The packed coefficient check is adapted from
   Ow05.Weights, Ow05.Basis and Ow05.Tree. -/

namespace F.Switch.Dual
open Finset
open F.Run (sig row pool lane pack fits assoc flags diff det Mix)

structure Line where
  f : ℕ → ℤ
  word : ℤ

structure Frame where
  a : Line
  b : Line
  c : Line
  d : Line

def norm (u : Line) : Bool := fits u.f && (pack u.f == u.word)
def basis (u : Line) : Bool := norm u && assoc u.f
def initial (m : Frame) := basis m.a && basis m.b && basis m.c && basis m.d

def Ortho (z : ℕ → ℝ) (u : Line) : Prop :=
  norm u = true ∧ ∑ i ∈ range 184, (u.f i : ℝ) * lin (row i) z = 0
def Valid (z : ℕ → ℝ) (m : Frame) : Prop :=
  Ortho z m.a ∧ Ortho z m.b ∧ Ortho z m.c ∧ Ortho z m.d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem correct {m : Frame} (h : initial m = true) (z : ℕ → ℝ) : Valid z m := by
  simp only [initial,basis,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨c,hc⟩⟩,⟨d,hd⟩⟩ := h
  exact ⟨⟨a,Run.rel ha z⟩,⟨b,Run.rel hb z⟩,⟨c,Run.rel hc z⟩,⟨d,Run.rel hd z⟩⟩

def comb (m : Frame) : List ℕ → Mix
| [] => ⟨1,0,0,0⟩
| [i] => ⟨m.b.f i,-m.a.f i,0,0⟩
| [i,j] => ⟨m.b.f i * m.c.f j - m.c.f i * m.b.f j,
            m.c.f i * m.a.f j - m.a.f i * m.c.f j,
            m.a.f i * m.b.f j - m.b.f i * m.a.f j,0⟩
| i::j::k::_ => ⟨det m.b.f m.c.f m.d.f i j k,-det m.a.f m.c.f m.d.f i j k,
    det m.a.f m.b.f m.d.f i j k,-det m.a.f m.b.f m.c.f i j k⟩

def val (m : Frame) (u : Mix) (i : ℕ) :=
  u.p * m.a.f i + u.q * m.b.f i + u.r * m.c.f i + u.t * m.d.f i
def word (m : Frame) (u : Mix) :=
  u.p * m.a.word + u.q * m.b.word + u.r * m.c.word + u.t * m.d.word

def check (m : Frame) (drop : ℕ) (s : List ℕ) :=
  let u := comb m s
  let S := drop :: s
  (decide (u.p.natAbs < 2^137) && decide (u.q.natAbs < 2^137) &&
    decide (u.r.natAbs < 2^137) && decide (u.t.natAbs < 2^137)) &&
  S.all (fun i => val m u i == 0) &&
  ((diff (word m u) &&& flags pool) ||| flags S) == flags S

variable {m : Frame} {z : ℕ → ℝ} {s : List ℕ} {drop : ℕ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem orthoValue (h : Valid z m) (u : Mix) :
    ∑ i ∈ range 184, (val m u i : ℝ) * lin (row i) z = 0 := by
  obtain ⟨⟨_,ha⟩,⟨_,hb⟩,⟨_,hc⟩,⟨_,hd⟩⟩ := h
  have single (i : ℕ) : (val m u i : ℝ) * lin (row i) z =
      (u.p : ℝ) * ((m.a.f i : ℝ) * lin (row i) z) + (u.q : ℝ) * ((m.b.f i : ℝ) * lin (row i) z) +
      (u.r : ℝ) * ((m.c.f i : ℝ) * lin (row i) z) + (u.t : ℝ) * ((m.d.f i : ℝ) * lin (row i) z) := by
    unfold val
    push_cast
    ring
  simp_rw [single]
  simp only [sum_add_distrib,← mul_sum,ha,hb,hc,hd,mul_zero,add_zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem combineLane (h : Valid z m) (u : Mix) : lane (val m u) = word m u := by
  have eq (v : Line) (hv : Ortho z v) : lane v.f = v.word := by
    rw [Run.pk]
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hv.1).2
  rw [word,← eq _ h.1,← eq _ h.2.1,← eq _ h.2.2.1,← eq _ h.2.2.2]
  simp only [lane,val,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem support (h : Valid z m) (hs : check m drop s = true) :
    ∀ i ∈ range 184, val m (comb m s) i = 0 ↔ i ∈ drop :: s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,hr⟩,ht⟩,hs⟩,w⟩ := hs
  have bnd : ∀ i ∈ range 184, |val m (comb m s) i| < (2:ℤ)^190 := by
    intro i hi
    have fit (v : Line) (hv : Ortho z v) : fits v.f = true := (Bool.and_eq_true_iff.mp hv.1).1
    have u := Run.scale hp (fit _ h.1) hi
    have v := Run.scale hq (fit _ h.2.1) hi
    have y := Run.scale hr (fit _ h.2.2.1) hi
    have t := Run.scale ht (fit _ h.2.2.2) hi
    rw [abs_le] at u v y t
    rw [abs_lt]
    unfold val
    omega
  intro i hi
  constructor
  · intro eq
    have hb := Run.bit bnd hi eq
    rw [combineLane h] at hb
    have e := congrArg (fun n : ℕ => n.testBit (192*i+191)) w
    have ht := (Run.flags_iff pool i).mpr (List.mem_range.mpr (mem_range.mp hi))
    apply (Run.flags_iff (drop::s) i).mp
    simpa only [Nat.testBit_or,Nat.testBit_and,hb,ht,Bool.true_and,Bool.true_or] using e.symm
  intro mem
  exact beq_iff_eq.mp (List.all_eq_true.mp hs i mem)

def Stable (z : ℕ → ℝ) (drop : ℕ) (s : List ℕ) :=
    ∀ j ∈ range 184, j ∉ drop :: s →
      (∀ i ∈ range 184, i ∉ drop :: s → i ≠ j → lin (row i) z = 0) → lin (row j) z = 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem stable (h : Valid z m) (hs : check m drop s = true) : Stable z drop s := by
  intro j hj hj' ho
  have e := orthoValue h (comb m s)
  rw [sum_eq_single_of_mem j hj] at e
  · have hn : (val m (comb m s) j : ℝ) ≠ 0 := by exact_mod_cast mt (support h hs j hj).mp hj'
    exact (mul_eq_zero.mp e).resolve_left hn
  intro i hi hn
  by_cases hm : i ∈ drop :: s
  · simp only [(support h hs i hi).mpr hm,Int.cast_zero,zero_mul]
  rw [ho i hi hm hn,mul_zero]

end F.Switch.Dual
