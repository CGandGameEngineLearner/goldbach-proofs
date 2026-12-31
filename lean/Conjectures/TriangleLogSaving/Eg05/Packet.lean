import Conjectures.TriangleLogSaving.Eg05.Target

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

structure PrimePart where
  p : ℕ
  t : ℕ
  v : ℕ

def PrimePart.mult (x : PrimePart) := x.t*x.v

structure Packet (S k : ℕ) (I : Finset ℕ) (g i j : ℕ) (z : ℤ) (x : PrimePart) : Prop where
  t : x.t ∈ I
  p : x.p ∈ primeBand S g
  lo : S^i ≤ x.v
  hi : x.v ≤ S^j
  oddt : Odd x.t
  oddv : Odd x.v
  eq : z = ↑(2*k*x.mult*x.p:ℕ)

variable {B C i j k a b l h r g S M H t v p T : ℕ} {I : Finset ℕ} {z : ℤ}
  {s : Site C B} {u : Slot} {w : Walk}

lemma Middle.odd (m : Middle S I l h) (hs : 100 ≤ S) (ht : t ∈ I) : Odd t := by
  have ho (p : ℕ) (hp : Large (S^1000) 1 p) : Odd p := by
    have hb := hp.2
    rw [pow_one] at hb
    have hv := hs.trans ((Nat.le_pow (by decide)).trans hb)
    exact hp.1.odd_of_ne_two (by omega)
  rcases m.structureOf t ht with h|⟨a,b,ha,hb,rfl⟩
  · exact ho _ h
  · exact (ho _ ha).mul (ho _ hb)

lemma packet_range (f : Regime S M T) (h₀ : CubicBounds S M H z) (hm : Middle S I l h)
    (hk : 0 < k) (hk' : k ≤ S) (ht : t ∈ I) (hp : p ∈ primeBand S g)
    (he : z = ↑(2*k*(t*v)*p:ℕ)) (hi : 2+h+(g+1)+i ≤ 29995) (hj : 30000 ≤ l+g+j) :
    S^i ≤ v ∧ v ≤ S^j := by
  obtain ⟨ht₁,ht₂⟩ := hm.bounds _ ht
  obtain ⟨hp₁,hp₂,hpp⟩ := mem_primeBand.mp hp
  have hl : S^29995 ≤ 2*k*(t*v)*p := by
    have := h₀.short f
    rw [he] at this
    exact_mod_cast this
  have hu : 2*k*(t*v)*p ≤ 2*M^3 := by
    have := h₀.high
    rw [he] at this
    exact_mod_cast this
  have hh : 2*k ≤ S^2 := by rw [sq]; exact Nat.mul_le_mul f.two hk'
  have ht₀ := (pow_pos f.pos _).trans_le ht₁
  have hd := hpp.pos
  have hs := f.pos
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*k*t*p)
    have hv := Nat.mul_le_mul (Nat.mul_le_mul hh ht₂) hp₂
    apply (Nat.mul_le_mul_right _ hv).trans
    rw [←pow_add,←pow_add,←pow_add]
    exact (f.pow hi).trans (hl.trans_eq (by ring))
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*S^l*S^g)
    have hv := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right (2:ℕ) hk) ht₁) hp₁.le
    apply (Nat.mul_le_mul_right _ hv).trans
    apply le_trans (le_of_eq (by ring)) (hu.trans ?_)
    rw [f.size,←pow_mul,mul_assoc (2*S^l),mul_assoc 2,←pow_add,←pow_add,←add_assoc]
    exact Nat.mul_le_mul_left 2 (f.pow hj)

namespace Site
variable (s : Site C B)

lemma packet (hm : Middle s.S I l h) (hk : k ∈ s.mods) (h₀ : CubicBounds s.S s.M H z)
    (hz : TwiceOdd z) (hw : (s.tray r g I).works k z)
    (hr : 1 ≤ r) (hr' : r ≤ 4) (hg : 1 ≤ g)
    (hi : 2+h+(g+1)+i ≤ 29995) (hj : 30000 ≤ l+g+j) :
    ∃ x, Packet s.S k I g i j z x := by
  obtain ⟨u,hu,t,ht,p,hp,hd⟩ := hw
  have h₁ := s.moduli.prime k hk
  have h₂ := s.u_bounds hr hr' hu
  have h₃ : 100 ≤ u := s.wide.trans (s.yZ.trans h₂.1.le)
  have h₄ := mem_primeBand.mp hp
  have h₅ : 100 ≤ p := s.regime.large.trans ((Nat.le_pow hg).trans h₄.1.le)
  have hp₀ : 0 < z := (mem_Icc.mp (h₀.inside s.regime)).1
  obtain ⟨v,_,hv,he⟩ := decompose hz hp₀
    (h₂.2.2.odd_of_ne_two (by omega)) (h₁.odd_of_ne_two (s.mod_large hk).ne')
    (hm.odd s.regime.large ht) (h₄.2.2.odd_of_ne_two (by omega)) hd
  obtain ⟨hl,hh⟩ := packet_range s.regime h₀ hm h₁.pos ((s.mod_size hk).2.1.trans s.kS)
    ht hp he hi hj
  exact ⟨⟨p,t,v⟩,ht,hp,hl,hh,hm.odd s.regime.large ht,hv,he⟩

end Site
end EG05
end
