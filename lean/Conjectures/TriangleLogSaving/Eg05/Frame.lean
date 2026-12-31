import Conjectures.TriangleLogSaving.Eg05.Packet

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

structure Frame where
  n : ℕ
  p : PrimePart
  q : PrimePart
  r : PrimePart
  s : PrimePart

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Cycle := Fin 4 → Edge

def edge (a b : ℕ) (p q : PrimePart) : Edge := ((a*p.mult,b*q.mult),(p.p,q.p))

def Frame.cycle (f : Frame) (x : Seed) : Cycle
  | 0 => edge x.a x.b f.p f.q
  | 1 => edge x.c x.d f.p f.s
  | 2 => edge x.e x.f f.r f.q
  | 3 => edge x.g x.h f.r f.s

variable {C B : ℕ} {s : Site C B} {u : Slot} {w : Walk} {f : Frame}

structure Built (s : Site C B) (u : Slot) (w : Walk) (f : Frame) : Prop where
  take : s.Selected u w
  num : Target s.T f.n
  det : (lift w.2).det = ↑(2*w.1*f.n:ℕ)
  p : Packet s.S w.1 s.negSide 27433 50 80 (lift w.2).P f.p
  q : Packet s.S w.1 s.negSide 27160 300 370 (lift w.2).Q f.q
  r : Packet s.S w.1 s.posSide 27410 50 80 (lift w.2).Rr f.r
  s' : Packet s.S w.1 s.posSide 27130 300 370 (lift w.2).Sg f.s

lemma Site.Selected.build (h : s.Selected u w) : ∃ f : Frame, Built s u w f := by
  obtain ⟨n,hn,hd⟩ := h.number
  have z := s.scales h.slot
  have a := parities h.color
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.works
  obtain ⟨p,hp⟩ := s.packet (r:=1) (g:=27433) (i:=50) (j:=80) s.middleNegative h.mod
    (h.loc.P z) a.p h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨q,hq⟩ := s.packet (r:=2) (g:=27160) (i:=300) (j:=370) s.middleNegative h.mod
    (h.loc.Q z) a.q h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r,hr⟩ := s.packet (r:=3) (g:=27410) (i:=50) (j:=80) s.middlePositive h.mod
    (h.loc.R z) a.r h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,ht⟩ := s.packet (r:=4) (g:=27130) (i:=300) (j:=370) s.middlePositive h.mod
    (h.loc.U z) a.s h₄ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨n,p,q,r,t⟩,h,hn,hd,hp,hq,hr,ht⟩

def frameOf (s : Site C B) (u : Slot) (w : Walk) : Frame :=
  if h : s.Selected u w then h.build.choose
  else ⟨0,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩

lemma Site.Selected.frame (h : s.Selected u w) : Built s u w (frameOf s u w) := by
  rw [frameOf,dif_pos h]
  exact h.build.choose_spec

end EG05
end
