import Conjectures.TriangleLogSaving.Eg05.Zoom

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

def lowBand (A : ℕ) : Segment := ⟨A,101*A/100⟩
def highBand (A : ℕ) : Segment := ⟨110*A/100,111*A/100⟩
def panel (A F D E : ℕ) : Oct Segment :=
  ⟨highBand A, lowBand F, lowBand A, highBand D, lowBand E, highBand F, highBand E, lowBand D⟩

variable {S M W A F D E p q : ℕ} {I J : Segment} {x : Seed}

lemma Tile.lowLane (h : Tile S M W A) : Lane (lowBand A) M W A := by
  have := h.span
  have := h.high
  refine ⟨⟨?_,?_,?_⟩,le_rfl,?_,h.low,?_,?_⟩ <;>
    simp only [lowBand,Segment.base,Nat.card_Ioc] <;> omega

lemma Tile.highLane (h : Tile S M W A) : Lane (highBand A) M W A := by
  have := h.span
  have := h.high
  refine ⟨⟨?_,?_,?_⟩,?_,?_,h.low,?_,?_⟩ <;>
    simp only [highBand,Segment.base,Nat.card_Ioc] <;> omega

lemma low_bounds (hp : p ∈ (lowBand A).primes) : A < p ∧ 100*p ≤ 101*A := by
  have := mem_Ioc.mp (mem_filter.mp hp).1
  simp only [lowBand] at this
  omega

lemma high_bounds (hp : p ∈ (highBand A).primes) : 110*A < 100*p ∧ 100*p ≤ 111*A := by
  have := mem_Ioc.mp (mem_filter.mp hp).1
  simp only [highBand] at this
  omega

lemma band_gap (hp : p ∈ (lowBand A).primes) (hq : q ∈ (highBand A).primes) : p < q := by
  have := low_bounds hp
  have := high_bounds hq
  omega

lemma Lane.locate (h : Lane I M W A) (hp : p ∈ I.primes) : A < p ∧ p ≤ 2*A :=
  ⟨h.low_mem (mem_filter.mp hp).1,(mem_Ioc.mp (mem_filter.mp hp).1).2.trans h.stop⟩

lemma Lane.apart (h : Lane I M W A) (g : Lane J M W F) (hsep : 2*A ≤ F ∨ 2*F ≤ A)
    (hp : p ∈ I.primes) (hq : q ∈ J.primes) : p ≠ q := by
  have := h.locate hp
  have := g.locate hq
  omega

structure Pairing (M W A : ℕ) (I J : Segment) : Prop where
  left : Lane I M W A
  right : Lane J M W A
  cap : 2*A ≤ M
  distinct : ∀ p ∈ I.primes, ∀ q ∈ J.primes, p ≠ q

lemma Tile.lohi (h : Tile S M W A) : Pairing M W A (lowBand A) (highBand A) :=
  ⟨h.lowLane,h.highLane,h.high,fun _ hp _ hq => (band_gap hp hq).ne⟩

lemma Tile.hilo (h : Tile S M W A) : Pairing M W A (highBand A) (lowBand A) :=
  ⟨h.highLane,h.lowLane,h.high,fun _ hp _ hq => (band_gap hq hp).ne'⟩

lemma Pairing.pair (h : Pairing M W A I J) (hp : p ∈ I.primes) (hq : q ∈ J.primes) :
    Uniform.pair M p q :=
  ⟨⟨(h.left.sized hp).prime.pos,(h.left.sized hp).hi.le⟩,
    ⟨(h.right.sized hq).prime.pos,(h.right.sized hq).hi.le⟩,h.distinct _ hp _ hq⟩

lemma Pairing.valid {U V : Segment}
    (h : Pairing M W A I J) (d : Lane U M W D) (g : Lane V M W E)
    (hd : 2*D ≤ A ∨ 2*A ≤ D) (hg : 2*E ≤ A ∨ 2*A ≤ E) (he : 2*D ≤ E ∨ 2*E ≤ D) :
    Valid ⟨I.primes ∩ I.primes,⟨U.primes,V.primes,J.primes⟩,⟨U.primes,V.primes,J.primes⟩⟩
      M W := by
  have hb : ∀ p ∈ I.primes ∪ J.primes, Sized M W p := by
    intro p hp
    exact (mem_union.mp hp).elim h.left.sized h.right.sized
  have hf : ∀ p ∈ I.primes ∪ J.primes, 2*A < 2*p ∧ p ≤ 2*A := by
    intro p hp
    have hl : A < p ∧ p ≤ 2*A :=
      (mem_union.mp hp).elim h.left.locate h.right.locate
    omega
  constructor <;> simp only [Side.bs,Side.fs,Side.ds,Side.gs,union_idempotent,inter_self]
  · exact fun _ hp => d.sized hp
  · exact fun _ hp => g.sized hp
  · exact hb
  · intro p hp q hq
    exact (mem_union.mp hq).elim (d.apart h.left hd hp) (d.apart h.right hd hp)
  · intro p hp q hq
    exact (mem_union.mp hq).elim (g.apart h.left hg hp) (g.apart h.right hg hp)
  · exact fun _ hp _ hq => d.apart g he hp hq
  · exact h.distinct
  · exact ⟨2*A,h.cap,hf⟩

end EG05
end
