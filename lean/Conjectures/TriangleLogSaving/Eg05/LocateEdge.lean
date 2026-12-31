import Conjectures.TriangleLogSaving.Eg05.FrameGood

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
variable {B C k A F S M n m r a b : ℕ} {s : Site C B} {i : Fin 4}
  {u v : Slot} {e : Edge} {w w' : Walk} {x y : PrimePart} {g h : ℝ}

def Site.axes (s : Site C B) (u : Slot) : Fin 4 → Slot
  | 0 => u
  | 1 => (u.1,10*s.h-u.2)
  | 2 => (10*s.h-u.1,u.2)
  | 3 => (10*s.h-u.1,10*s.h-u.2)

def signAt : Fin 4 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

lemma Site.axes_inj (hu : u ∈ s.slots) (hv : v ∈ s.slots) (he : s.axes u i = s.axes v i) :
    u = v := by
  have h₁ := s.slots_mem hu
  have h₂ := s.slots_mem hv
  fin_cases i <;> simp only [axes,Prod.mk.injEq] at he
  · exact he
  all_goals exact Prod.ext (by omega) (by omega)

lemma Coord.recover (ha : Coord S M A a) (hb : Coord S M F b)
    (hr : 0 < r) (hr' : r < S^9999) (he : a*m = b*r) : a = b ∧ m = r := by
  have hd : a ∣ b*r := he ▸ dvd_mul_right a m
  have hl := hr'.trans_le ha.range.1
  have hc := (ha.prime.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt hr hl)
  have hp := (Nat.prime_dvd_prime_iff_eq ha.prime hb.prime).mp hc
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.prime.pos he⟩

def observed (i : Fin 4) (e : Edge) (a b m r : ℕ) :=
  ((a,b), signAt i * (2*(m:ℤ)*e.2.1), -(signAt i * (2*(r:ℤ)*e.2.2)))

def LocatedEdge (s : Site C B) (u : Slot) (w : Walk) (i : Fin 4) (e : Edge) :=
  ∃ a b m r : ℕ,
    Coord s.S s.M (s.zoom (s.axes u i).1) a ∧ Coord s.S s.M (s.zoom (s.axes u i).2) b ∧
    (0 < m ∧ m < s.S^9999) ∧ (0 < r ∧ r < s.S^9999) ∧
    e.1 = (a*m,b*r) ∧ (Seat.atEdge i).tag w = observed i e a b m r

lemma LocatedEdge.recover (h : LocatedEdge s u w i e) (g : LocatedEdge s v w' i e)
    (hu : u ∈ s.slots) (hv : v ∈ s.slots) : u = v ∧ (Seat.atEdge i).same w w' := by
  obtain ⟨a,b,m,r,ha,hb,_,_,he,ht⟩ := h
  obtain ⟨a',b',m',r',ha',hb',hm',hr',he',ht'⟩ := g
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he.symm.trans he')
  obtain ⟨rfl,rfl⟩ := ha.recover ha' hm'.1 hm'.2 h₁
  obtain ⟨rfl,rfl⟩ := hb.recover hb' hr'.1 hr'.2 h₂
  exact ⟨s.axes_inj hu hv (Prod.ext (s.zoom_unique ha.lo ha.hi ha'.lo ha'.hi)
    (s.zoom_unique hb.lo hb.hi hb'.lo hb'.hi)),ht.trans ht'.symm⟩

lemma trace_edge (ha : Coord s.S s.M (s.zoom (s.axes u i).1) a)
    (hb : Coord s.S s.M (s.zoom (s.axes u i).2) b)
    (hx : Endpoint s.S n 50 80 g x) (hy : Endpoint s.S n 300 370 h y)
    (htag : (Seat.atEdge i).tag w = observed i (edge a b x y) a b x.mult y.mult) :
    LocatedEdge s u w i (edge a b x y) := by
  exact ⟨a,b,x.mult,y.mult,ha,hb,
    ⟨(pow_pos s.sp _).trans_le hx.lo,hx.hi.trans_lt (Nat.pow_lt_pow_right s.regime.two (by decide))⟩,
    ⟨(pow_pos s.sp _).trans_le hy.lo,hy.hi.trans_lt (Nat.pow_lt_pow_right s.regime.two (by decide))⟩,
    rfl,htag⟩

end EG05
end
