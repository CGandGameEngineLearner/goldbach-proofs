import Conjectures.TriangleLogSaving.Eg05.SiteMoments

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

structure Tile (S M W A : ℕ) : Prop where
  span : 100 ≤ A
  lower : S^9999 ≤ A
  high : 2*A ≤ M
  low : M < W*A

structure Scales (S M W A F D E : ℕ) : Prop where
  a : Tile S M W A
  f : Tile S M W F
  d : Tile S M W D
  e : Tile S M W E
  af : 2*A ≤ F
  fd : 2*F ≤ D
  de : 2*D ≤ E

abbrev Slot := ℕ × ℕ

namespace Site
variable {B C i j : ℕ} (s : Site C B) {u : Slot}

def slots := Ico s.h (2*s.h) ×ˢ Ico (3*s.h) (4*s.h)
def zoom (i : ℕ) := s.M/s.Y * 2^i
def leftAt (u : Slot) := s.zoom u.1
def baseAt (u : Slot) := s.zoom u.2
def downAt (u : Slot) := s.zoom (10*s.h-u.2)
def endAt (u : Slot) := s.zoom (10*s.h-u.1)

lemma slots_mem (hu : u ∈ s.slots) :
    (s.h ≤ u.1 ∧ u.1 < 2*s.h) ∧ (3*s.h ≤ u.2 ∧ u.2 < 4*s.h) :=
  ⟨mem_Ico.mp (mem_product.mp hu).1,mem_Ico.mp (mem_product.mp hu).2⟩

lemma slots_size : s.slots.card = s.h^2 := by
  rw [slots,card_product,Nat.card_Ico,Nat.card_Ico,
    show 2*s.h-s.h=s.h by omega,show 4*s.h-3*s.h=s.h by omega,sq]

lemma base_zoom : s.M/s.Y*s.Y = s.M := by
  apply Nat.div_mul_cancel
  rw [s.yBig]
  exact dvd_pow_self s.Y (by have := s.bp; omega)

lemma base_bound : s.S^9999 ≤ s.M/s.Y := by
  rw [Nat.le_div_iff_mul_le s.yp]
  exact (Nat.mul_le_mul_left _ s.yS).trans_eq ((pow_succ _ _).symm.trans s.Mpow.symm)

lemma zoom_gap (h : i < j) : 2*s.zoom i ≤ s.zoom j := by
  have he : 2*2^i ≤ (2:ℕ)^j :=
    (pow_succ' 2 i).symm.le.trans (Nat.pow_le_pow_right (by decide) h)
  unfold zoom
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ he

lemma zoom_max : s.zoom (10*s.h) = s.M := by rw [zoom,←s.Ypow,s.base_zoom]

lemma zoom_tile (hi : i < 10*s.h) : Tile s.S s.M s.W (s.zoom i) := by
  have h₁ := s.base_bound
  have h₂ : s.M/s.Y ≤ s.zoom i := Nat.le_mul_of_pos_right _ (by positivity)
  have h₃ := (s.zoom_gap hi).trans_eq s.zoom_max
  have h₄ := (s.regime.large.trans (Nat.le_pow (show 1 ≤ 9999 by decide))).trans h₁
  refine ⟨h₄.trans h₂,h₁.trans h₂,h₃,?_⟩
  have h₅ : s.Y < s.W := by have := s.kW; have := s.yK; have := s.yp; omega
  have he := Nat.mul_lt_mul_of_pos_right h₅ (by omega : 0 < s.M/s.Y)
  rw [mul_comm s.Y,s.base_zoom] at he
  exact he.trans_le (Nat.mul_le_mul_left _ h₂)

lemma scales (hu : u ∈ s.slots) :
    Scales s.S s.M s.W (s.leftAt u) (s.baseAt u) (s.downAt u) (s.endAt u) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := s.slots_mem hu
  have := s.hp
  exact ⟨s.zoom_tile (by omega),s.zoom_tile (by omega),s.zoom_tile (by omega),
    s.zoom_tile (by omega),s.zoom_gap (by omega),s.zoom_gap (by omega),s.zoom_gap (by omega)⟩

lemma reflection (hi : i ≤ 10*s.h) :
    s.zoom i * s.zoom (10*s.h-i) * s.Y = s.M^2 := by
  unfold zoom
  have he : 2^i*2^(10*s.h-i) = s.Y := by rw [←pow_add,Nat.add_sub_of_le hi,←s.Ypow]
  calc
    _ = (s.M/s.Y)^2*(2^i*2^(10*s.h-i))*s.Y := by ring
    _ = s.M^2 := by rw [he, mul_assoc, ←sq, ←mul_pow,s.base_zoom]

lemma slots_volume (hu : u ∈ s.slots) :
    s.leftAt u * s.baseAt u * s.downAt u * s.endAt u = s.K*s.T^16 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := s.slots_mem hu
  have ha := s.reflection (show u.1 ≤ 10*s.h by omega)
  have hb := s.reflection (show u.2 ≤ 10*s.h by omega)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos s.yp 2)
  rw [s.volume_identity]
  unfold leftAt baseAt downAt endAt
  exact (show _ = _ by ring).trans ((congrArg₂ (· * ·) ha hb).trans (by ring))

lemma zoom_unique {p : ℕ} (hi : s.zoom i < p) (hi' : p ≤ 2*s.zoom i)
    (hj : s.zoom j < p) (hj' : p ≤ 2*s.zoom j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj.not_ge (hi'.trans (s.zoom_gap h)))
  · exact h
  · exact False.elim (hi.not_ge (hj'.trans (s.zoom_gap h)))

end Site
end EG05
end
