import Mathlib

/-!
# Common triple sums of affinely dissociated quadruples

For any finite integer set, consider the intersection of the triple sums of all
its affinely dissociated quadruples. Five points permit at most three common
values, attained on the five-term arithmetic progression. Six or more points
permit none. Each linear case of the finite classifications is checked by Lean.
-/


namespace Erdos963.CommonTriples

/-- On an increasing quadruple, the only possible balanced dependence is
the outer pair sum equalling the inner pair sum. -/
def QuadClaim (a b c d z : ℤ) : Prop :=
  a+d=b+c ∨ z=a+b+c ∨ z=a+b+d ∨ z=a+c+d ∨ z=b+c+d

/-- A value belonging to the triple sums of every affinely dissociated
quadruple of an ordered set. -/
def CommonValue {n : ℕ} (x : Fin n → ℤ) (z : ℤ) : Prop :=
  ∀ a b c d : Fin n, a<b → b<c → c<d → QuadClaim (x a) (x b) (x c) (x d) z

end Erdos963.CommonTriples

namespace Erdos963.CommonTriples

private def OptionsFive (x : Fin 5 → ℤ) (w : Fin 4 → ℤ) (a b c d : Fin 5) : Prop :=
  x a+x d=x b+x c ∨ (w 0=x a+x b+x c ∧ w 1=x a+x b+x d ∧ w 2=x a+x c+x d ∧ w 3=x b+x c+x d)

private structure InputFive where
  x : Fin 5 → ℤ
  w : Fin 4 → ℤ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  p0 : w 0<w 1
  p1 : w 1<w 2
  p2 : w 2<w 3
  cover : ∀ a b c d : Fin 5, a<b → b<c → c<d → OptionsFive x w a b c d

private theorem nodeFive3 (s : InputFive)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 0+s.x 2+s.x 4)
    (_h4 : s.w 3 = s.x 1+s.x 2+s.x 4)
    (_h5 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2,z3⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, s.p2, _h0, _h1, _h2, _h3, _h4, _h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, s.p2, _h0, _h1, _h2, _h3, _h4, _h5, z0, z1, z2, z3]

private theorem nodeFive2 (s : InputFive)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 0+s.x 2+s.x 4)
    (_h4 : s.w 3 = s.x 1+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2,z3⟩
  · exact nodeFive3 s _h0 _h1 _h2 _h3 _h4 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, s.p2, _h0, _h1, _h2, _h3, _h4, z0, z1, z2, z3]

private theorem nodeFive1 (s : InputFive)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2,z3⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, s.p2, _h0, z]
  · exact nodeFive2 s _h0 z0 z1 z2 z3

private theorem nodeFive5 (s : InputFive)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 0+s.x 2+s.x 3)
    (_h3 : s.w 3 = s.x 1+s.x 2+s.x 3)
    (_h4 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2,z3⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, s.p2, _h0, _h1, _h2, _h3, _h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, s.p2, _h0, _h1, _h2, _h3, _h4, z0, z1, z2, z3]

private theorem nodeFive4 (s : InputFive)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 0+s.x 2+s.x 3)
    (_h3 : s.w 3 = s.x 1+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2,z3⟩
  · exact nodeFive5 s _h0 _h1 _h2 _h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, s.p2, _h0, _h1, _h2, _h3, z0, z1, z2, z3]

private theorem nodeFive0 (s : InputFive)
    : False := by
  have cover := s.cover 0 1 2 3 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2,z3⟩
  · exact nodeFive1 s z
  · exact nodeFive4 s z0 z1 z2 z3

theorem no_five_ordered (x : Fin 5 → ℤ) (w : Fin 4 → ℤ)
    (hx : StrictMono x) (hw : StrictMono w) (hc : ∀ j, CommonValue x (w j)) : False := by
  apply nodeFive0 ⟨x,w,
    hx (by decide : (0:Fin 5)<1), hx (by decide : (1:Fin 5)<2), hx (by decide : (2:Fin 5)<3), hx (by decide : (3:Fin 5)<4), hw (by decide : (0:Fin 4)<1), hw (by decide : (1:Fin 4)<2), hw (by decide : (2:Fin 4)<3),?_⟩
  intro a b c d hab hbc hcd
  have ox0 := hx hab
  have ox1 := hx hbc
  have ox2 := hx hcd
  have ow0 := hw (by decide : (0:Fin 4)<1)
  have ow1 := hw (by decide : (1:Fin 4)<2)
  have ow2 := hw (by decide : (2:Fin 4)<3)
  have h0 := hc 0 a b c d hab hbc hcd
  have h1 := hc 1 a b c d hab hbc hcd
  have h2 := hc 2 a b c d hab hbc hcd
  have h3 := hc 3 a b c d hab hbc hcd
  unfold OptionsFive
  unfold QuadClaim at h0 h1 h2 h3
  by_cases hdep : x a+x d=x b+x c
  · exact Or.inl hdep
  · apply Or.inr
    have hz0 := h0.resolve_left hdep
    have hz1 := h1.resolve_left hdep
    have hz2 := h2.resolve_left hdep
    have hz3 := h3.resolve_left hdep
    omega


end Erdos963.CommonTriples

namespace Erdos963.CommonTriples

private def OptionsSix (x : Fin 6 → ℤ) (w : Fin 3 → ℤ) (a b c d : Fin 6) : Prop :=
  x a+x d=x b+x c ∨ (w 0=x a+x b+x c ∧ w 1=x a+x b+x d ∧ w 2=x a+x c+x d) ∨ (w 0=x a+x b+x c ∧ w 1=x a+x b+x d ∧ w 2=x b+x c+x d) ∨ (w 0=x a+x b+x c ∧ w 1=x a+x c+x d ∧ w 2=x b+x c+x d) ∨ (w 0=x a+x b+x d ∧ w 1=x a+x c+x d ∧ w 2=x b+x c+x d)

private structure InputSix where
  x : Fin 6 → ℤ
  w : Fin 3 → ℤ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  o4 : x 4<x 5
  p0 : w 0<w 1
  p1 : w 1<w 2
  cover : ∀ a b c d : Fin 6, a<b → b<c → c<d → OptionsSix x w a b c d

private theorem nodeSix2 (s : InputSix)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 0+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix3 (s : InputSix)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix5 (s : InputSix)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 2+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    (_h4 : s.w 1 = s.x 0+s.x 1+s.x 5)
    (_h5 : s.w 2 = s.x 0+s.x 2+s.x 5)
    : False := by
  have cover := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, _h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, _h5, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, _h5, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, _h5, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, _h5, z0, z1, z2]

private theorem nodeSix4 (s : InputSix)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 2+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · exact nodeSix5 s _h0 z0 _h2 _h3 z1 z2
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix6 (s : InputSix)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 4)
    (_h2 : s.w 1 = s.x 0+s.x 2+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix1 (s : InputSix)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, z]
  · exact nodeSix2 s _h0 z0 z1 z2
  · exact nodeSix3 s _h0 z0 z1 z2
  · exact nodeSix4 s _h0 z0 z1 z2
  · exact nodeSix6 s _h0 z0 z1 z2

private theorem nodeSix8 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 0+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix7 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 0+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeSix8 s _h0 _h1 _h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeSix10 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix9 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeSix10 s _h0 _h1 _h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeSix12 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix11 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeSix12 s _h0 _h1 _h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeSix14 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeSix13 (s : InputSix)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeSix14 s _h0 _h1 _h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeSix0 (s : InputSix)
    : False := by
  have cover := s.cover 0 1 2 3 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeSix1 s z
  · exact nodeSix7 s z0 z1 z2
  · exact nodeSix9 s z0 z1 z2
  · exact nodeSix11 s z0 z1 z2
  · exact nodeSix13 s z0 z1 z2

theorem no_six_ordered (x : Fin 6 → ℤ) (w : Fin 3 → ℤ)
    (hx : StrictMono x) (hw : StrictMono w) (hc : ∀ j, CommonValue x (w j)) : False := by
  apply nodeSix0 ⟨x,w,
    hx (by decide : (0:Fin 6)<1), hx (by decide : (1:Fin 6)<2), hx (by decide : (2:Fin 6)<3), hx (by decide : (3:Fin 6)<4), hx (by decide : (4:Fin 6)<5), hw (by decide : (0:Fin 3)<1), hw (by decide : (1:Fin 3)<2),?_⟩
  intro a b c d hab hbc hcd
  have ox0 := hx hab
  have ox1 := hx hbc
  have ox2 := hx hcd
  have ow0 := hw (by decide : (0:Fin 3)<1)
  have ow1 := hw (by decide : (1:Fin 3)<2)
  have h0 := hc 0 a b c d hab hbc hcd
  have h1 := hc 1 a b c d hab hbc hcd
  have h2 := hc 2 a b c d hab hbc hcd
  unfold OptionsSix
  unfold QuadClaim at h0 h1 h2
  by_cases hdep : x a+x d=x b+x c
  · exact Or.inl hdep
  · apply Or.inr
    have hz0 := h0.resolve_left hdep
    have hz1 := h1.resolve_left hdep
    have hz2 := h2.resolve_left hdep
    omega


end Erdos963.CommonTriples

namespace Erdos963.CommonTriples

private def OptionsSeven (x : Fin 7 → ℤ) (w : Fin 1 → ℤ) (a b c d : Fin 7) : Prop :=
  x a+x d=x b+x c ∨ (w 0=x a+x b+x c) ∨ (w 0=x a+x b+x d) ∨ (w 0=x a+x c+x d) ∨ (w 0=x b+x c+x d)

private structure InputSeven where
  x : Fin 7 → ℤ
  w : Fin 1 → ℤ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  o4 : x 4<x 5
  o5 : x 5<x 6
  cover : ∀ a b c d : Fin 7, a<b → b<c → c<d → OptionsSeven x w a b c d

private theorem nodeSeven3 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]

private theorem nodeSeven2 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSeven3 s _h0 _h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven4 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven6 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 2+s.x 4)
    (_h2 : s.w 0 = s.x 0+s.x 1+s.x 5)
    : False := by
  have cover := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]

private theorem nodeSeven5 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · exact nodeSeven6 s _h0 _h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven8 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 1+s.x 2+s.x 4)
    (_h2 : s.x 0+s.x 6 = s.x 3+s.x 5)
    : False := by
  have cover := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, _h2, z]

private theorem nodeSeven7 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 1+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 3 5 6 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSeven8 s _h0 _h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven1 (s : InputSeven)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · exact nodeSeven2 s _h0 z
  · exact nodeSeven4 s _h0 z
  · exact nodeSeven5 s _h0 z
  · exact nodeSeven7 s _h0 z

private theorem nodeSeven10 (s : InputSeven)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven9 (s : InputSeven)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSeven10 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]

private theorem nodeSeven12 (s : InputSeven)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven11 (s : InputSeven)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSeven12 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]

private theorem nodeSeven14 (s : InputSeven)
    (_h0 : s.w 0 = s.x 0+s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 5 = s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven13 (s : InputSeven)
    (_h0 : s.w 0 = s.x 0+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 0 2 4 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSeven14 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]

private theorem nodeSeven16 (s : InputSeven)
    (_h0 : s.w 0 = s.x 1+s.x 2+s.x 3)
    (_h1 : s.x 1+s.x 5 = s.x 2+s.x 4)
    : False := by
  have cover := s.cover 1 2 4 6 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, z]

private theorem nodeSeven15 (s : InputSeven)
    (_h0 : s.w 0 = s.x 1+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 1 2 4 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSeven16 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, z]

private theorem nodeSeven0 (s : InputSeven)
    : False := by
  have cover := s.cover 0 1 2 3 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSeven1 s z
  · exact nodeSeven9 s z
  · exact nodeSeven11 s z
  · exact nodeSeven13 s z
  · exact nodeSeven15 s z

theorem no_seven_ordered (x : Fin 7 → ℤ) (w : Fin 1 → ℤ)
    (hx : StrictMono x) (_hw : StrictMono w) (hc : ∀ j, CommonValue x (w j)) : False := by
  apply nodeSeven0 ⟨x,w,
    hx (by decide : (0:Fin 7)<1), hx (by decide : (1:Fin 7)<2), hx (by decide : (2:Fin 7)<3), hx (by decide : (3:Fin 7)<4), hx (by decide : (4:Fin 7)<5), hx (by decide : (5:Fin 7)<6),?_⟩
  intro a b c d hab hbc hcd
  have h0 := hc 0 a b c d hab hbc hcd
  unfold OptionsSeven
  unfold QuadClaim at h0
  exact h0


end Erdos963.CommonTriples

namespace Erdos963.CommonTriples

/-- Distinct subsets with the same cardinality have distinct sums. -/
def AffineQuad (a b c d : ℤ) : Prop :=
  let v : Fin 4 → ℤ := ![a, b, c, d]
  ∀ s t : Finset (Fin 4), s.card = t.card → (∑ i ∈ s, v i) = (∑ i ∈ t, v i) → s = t

/-- Every affinely dissociated ordered quadruple from S has a triple summing to z. -/
def IsCommonTo (S : Finset ℤ) (z : ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    AffineQuad a b c d → z = a+b+c ∨ z = a+b+d ∨ z = a+c+d ∨ z = b+c+d

/-- The intersection of the triple-sum sets of all affinely dissociated
quadruples in S. -/
def commonSums (S : Finset ℤ) : Set ℤ := {z | IsCommonTo S z}

private def mismatch (s t : Finset (Fin 4)) : Prop :=
  (s = {0} ∧ t = {1}) ∨
  (s = {0} ∧ t = {2}) ∨
  (s = {0} ∧ t = {3}) ∨
  (s = {1} ∧ t = {2}) ∨
  (s = {1} ∧ t = {3}) ∨
  (s = {2} ∧ t = {3}) ∨
  (s = {0, 1} ∧ t = {2, 3}) ∨
  (s = {0, 2} ∧ t = {1, 3}) ∨
  (s = {0, 3} ∧ t = {1, 2})

private instance (s t : Finset (Fin 4)) : Decidable (mismatch s t) := by
  unfold mismatch
  infer_instance

set_option maxRecDepth 6000 in
private theorem classify_quad : ∀ s t : Finset (Fin 4), s.card = t.card →
    s = t ∨ mismatch (s \ t) (t \ s) ∨ mismatch (t \ s) (s \ t) := by decide +kernel

private theorem mismatch_forbids_equality (x : Fin 4 → ℤ)
    (h01 : x 0 < x 1) (h12 : x 1 < x 2) (h23 : x 2 < x 3)
    (hne : x 0 + x 3 ≠ x 1 + x 2) (s t : Finset (Fin 4)) (h : mismatch s t)
    (he : (∑ i ∈ s, x i) = (∑ i ∈ t, x i)) : False := by
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
  all_goals rw [hs, ht] at he
  all_goals norm_num at he
  all_goals omega

/-- On an increasing integer quadruple, the outer and inner pair sums
are the sole possible collision of two distinct equal-sized subsets. -/
theorem affineQuad_of_outer_ne (a b c d : ℤ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hne : a+d ≠ b+c) : AffineQuad a b c d := by
  let x : Fin 4 → ℤ := ![a, b, c, d]
  intro s t hcard hsum
  rcases classify_quad s t hcard with hs | hd
  · exact hs
  exfalso
  have remain : (∑ i ∈ s \ t, x i) = (∑ i ∈ t \ s, x i) := by
    have h₁ := Finset.sum_inter_add_sum_sdiff s t x
    have h₂ := Finset.sum_inter_add_sum_sdiff t s x
    rw [Finset.inter_comm t s] at h₂
    change (∑ i ∈ s, x i) = (∑ i ∈ t, x i) at hsum
    linarith only [hsum, h₁, h₂]
  rcases hd with h | h
  · exact mismatch_forbids_equality x hab hbc hcd hne _ _ h remain
  · exact mismatch_forbids_equality x hab hbc hcd hne _ _ h remain.symm

theorem card_lt_of_exclusion {n m : ℕ} (S W : Finset ℤ) (hS : n ≤ S.card)
    (hW : ∀ z ∈ W, IsCommonTo S z)
    (hex : ∀ (x : Fin n → ℤ) (w : Fin m → ℤ), StrictMono x → StrictMono w →
      (∀ j, CommonValue x (w j)) → False) : W.card < m := by
  by_contra h
  have hm : m ≤ W.card := Nat.le_of_not_gt h
  let f := S.orderEmbOfFin rfl
  let g := W.orderEmbOfFin rfl
  let ix (i : Fin n) : Fin S.card := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hS⟩
  let iw (j : Fin m) : Fin W.card := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  let x (i : Fin n) : ℤ := f (ix i)
  let w (j : Fin m) : ℤ := g (iw j)
  have hx : StrictMono x := fun _ _ hij => f.strictMono (show ix _ < ix _ from hij)
  have hw : StrictMono w := fun _ _ hij => g.strictMono (show iw _ < iw _ from hij)
  have mx (i : Fin n) : x i ∈ S := S.orderEmbOfFin_mem rfl _
  have mw (j : Fin m) : w j ∈ W := W.orderEmbOfFin_mem rfl _
  apply hex x w hx hw
  intro j a b c d hab hbc hcd
  by_cases h : x a + x d = x b + x c
  · exact Or.inl h
  · exact Or.inr <| hW _ (mw j) _ (mx a) _ (mx b) _ (mx c) _ (mx d)
      (hx hab) (hx hbc) (hx hcd) (affineQuad_of_outer_ne _ _ _ _ (hx hab) (hx hbc) (hx hcd) h)

theorem card_le_three_of_five (S W : Finset ℤ) (hS : 5 ≤ S.card)
    (hW : ∀ z ∈ W, IsCommonTo S z) : W.card ≤ 3 :=
  Nat.le_of_lt_succ (card_lt_of_exclusion S W hS hW no_five_ordered)

theorem card_le_two_of_six (S W : Finset ℤ) (hS : 6 ≤ S.card)
    (hW : ∀ z ∈ W, IsCommonTo S z) : W.card ≤ 2 :=
  Nat.le_of_lt_succ (card_lt_of_exclusion S W hS hW no_six_ordered)

theorem eq_empty_of_seven (S W : Finset ℤ) (hS : 7 ≤ S.card)
    (hW : ∀ z ∈ W, IsCommonTo S z) : W = ∅ :=
  Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (card_lt_of_exclusion S W hS hW no_seven_ordered))

private theorem encard_le_by_finsets (K : Set ℤ) (n : ℕ)
    (hb : ∀ W : Finset ℤ, (↑W : Set ℤ) ⊆ K → W.card ≤ n) : K.encard ≤ n := by
  classical
  by_cases hf : K.Finite
  · rw [hf.encard_eq_coe_toFinset_card]
    exact_mod_cast hb hf.toFinset (fun _ hz => hf.mem_toFinset.mp hz)
  · obtain ⟨W, hW, he⟩ := (show K.Infinite from hf).exists_subset_card_eq (n+1)
    have := hb W hW
    omega

theorem commonSums_encard_le_three (S : Finset ℤ) (hS : 5 ≤ S.card) :
    (commonSums S).encard ≤ 3 := by
  exact encard_le_by_finsets (commonSums S) 3
    (fun W hW => card_le_three_of_five S W hS (fun _ hz => hW hz))

theorem commonSums_encard_le_two (S : Finset ℤ) (hS : 6 ≤ S.card) :
    (commonSums S).encard ≤ 2 := by
  exact encard_le_by_finsets (commonSums S) 2
    (fun W hW => card_le_two_of_six S W hS (fun _ hz => hW hz))

theorem commonSums_eq_empty (S : Finset ℤ) (hS : 7 ≤ S.card) : commonSums S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := eq_empty_of_seven S {z} hS (by simpa [commonSums] using hz)
  simp at h

#print axioms commonSums_encard_le_three
#print axioms commonSums_encard_le_two
#print axioms commonSums_eq_empty

end Erdos963.CommonTriples


namespace Erdos963.CommonTriples

private def OptionsSixSharp (x : Fin 6 → ℤ) (w : Fin 1 → ℤ) (a b c d : Fin 6) : Prop :=
  x a+x d=x b+x c ∨ (w 0=x a+x b+x c) ∨ (w 0=x a+x b+x d) ∨ (w 0=x a+x c+x d) ∨ (w 0=x b+x c+x d)

private structure InputSixSharp where
  x : Fin 6 → ℤ
  w : Fin 1 → ℤ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  o4 : x 4<x 5
  cover : ∀ a b c d : Fin 6, a<b → b<c → c<d → OptionsSixSharp x w a b c d

private theorem nodeSixSharp3 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]

private theorem nodeSixSharp2 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSixSharp3 s _h0 _h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp4 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp6 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 2+s.x 4)
    (_h2 : s.w 0 = s.x 0+s.x 1+s.x 5)
    : False := by
  have cover := s.cover 0 3 4 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]

private theorem nodeSixSharp5 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · exact nodeSixSharp6 s _h0 _h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp8 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 1+s.x 2+s.x 4)
    (_h2 : s.x 1+s.x 5 = s.x 2+s.x 3)
    : False := by
  have cover := s.cover 1 3 4 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, _h2, z]

private theorem nodeSixSharp7 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 1+s.x 2+s.x 4)
    : False := by
  have cover := s.cover 1 2 3 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSixSharp8 s _h0 _h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp1 (s : InputSixSharp)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · exact nodeSixSharp2 s _h0 z
  · exact nodeSixSharp4 s _h0 z
  · exact nodeSixSharp5 s _h0 z
  · exact nodeSixSharp7 s _h0 z

private theorem nodeSixSharp10 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp9 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSixSharp10 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]

private theorem nodeSixSharp12 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp11 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    : False := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSixSharp12 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]

private theorem nodeSixSharp14 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 0+s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 5 = s.x 2+s.x 4)
    : False := by
  have cover := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp13 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 0+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 0 2 4 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSixSharp14 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]

private theorem nodeSixSharp16 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 1+s.x 2+s.x 3)
    (_h1 : s.x 1+s.x 5 = s.x 2+s.x 4)
    : False := by
  have cover := s.cover 1 3 4 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, _h1, z]

private theorem nodeSixSharp15 (s : InputSixSharp)
    (_h0 : s.w 0 = s.x 1+s.x 2+s.x 3)
    : False := by
  have cover := s.cover 1 2 4 5 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSixSharp16 s _h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, _h0, z]

private theorem nodeSixSharp0 (s : InputSixSharp)
    : False := by
  have cover := s.cover 0 1 2 3 (by decide) (by decide) (by decide)
  rcases cover with z | z | z | z | z
  · exact nodeSixSharp1 s z
  · exact nodeSixSharp9 s z
  · exact nodeSixSharp11 s z
  · exact nodeSixSharp13 s z
  · exact nodeSixSharp15 s z

theorem no_sixsharp_ordered (x : Fin 6 → ℤ) (w : Fin 1 → ℤ)
    (hx : StrictMono x) (_hw : StrictMono w) (hc : ∀ j, CommonValue x (w j)) : False := by
  apply nodeSixSharp0 ⟨x,w,
    hx (by decide : (0:Fin 6)<1), hx (by decide : (1:Fin 6)<2), hx (by decide : (2:Fin 6)<3), hx (by decide : (3:Fin 6)<4), hx (by decide : (4:Fin 6)<5),?_⟩
  intro a b c d hab hbc hcd
  have h0 := hc 0 a b c d hab hbc hcd
  unfold OptionsSixSharp
  unfold QuadClaim at h0
  exact h0


end Erdos963.CommonTriples

namespace Erdos963.CommonTriples

theorem eq_empty_of_six (S W : Finset ℤ) (hS : 6 ≤ S.card)
    (hW : ∀ z ∈ W, IsCommonTo S z) : W = ∅ := by
  -- The common-value hypothesis restricts to the first six sorted entries.
  exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp
    (card_lt_of_exclusion S W hS hW no_sixsharp_ordered))

theorem commonSums_eq_empty_of_six (S : Finset ℤ) (hS : 6 ≤ S.card) : commonSums S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := eq_empty_of_six S {z} hS (by simpa [commonSums] using hz)
  simp at h

theorem affineQuad_outer_ne {a b c d : ℤ} (hf : AffineQuad a b c d) : a+d ≠ b+c := by
  intro he
  have hset := hf {0,3} {1,2} (by decide) (by simpa using he)
  exact (by decide : ({0,3} : Finset (Fin 4)) ≠ {1,2}) hset

/-- The five-point upper bound is attained on an arithmetic progression. -/
theorem commonSums_five_progression :
    commonSums ({0,1,2,3,4} : Finset ℤ) = ({5,6,7} : Set ℤ) := by
  ext z
  constructor
  · intro h
    change IsCommonTo _ z at h
    have h₁ := h 0 (by decide) 1 (by decide) 2 (by decide) 4 (by decide)
      (by decide) (by decide) (by decide) (affineQuad_of_outer_ne _ _ _ _
        (by decide) (by decide) (by decide) (by decide))
    have h₂ := h 0 (by decide) 2 (by decide) 3 (by decide) 4 (by decide)
      (by decide) (by decide) (by decide) (affineQuad_of_outer_ne _ _ _ _
        (by decide) (by decide) (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · intro hz a ha b hb c hc d hd hab hbc hcd hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    have hn := affineQuad_outer_ne hf
    omega

#print axioms commonSums_eq_empty_of_six
#print axioms commonSums_five_progression

end Erdos963.CommonTriples
