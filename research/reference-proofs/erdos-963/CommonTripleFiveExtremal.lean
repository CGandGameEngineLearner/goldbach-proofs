import CommonTripleIntersections

namespace Erdos963.CommonTriples

private def OptionsFiveExtremal (x : Fin 5 → ℤ) (w : Fin 3 → ℤ) (a b c d : Fin 5) : Prop :=
  x a+x d=x b+x c ∨ (w 0=x a+x b+x c ∧ w 1=x a+x b+x d ∧ w 2=x a+x c+x d) ∨ (w 0=x a+x b+x c ∧ w 1=x a+x b+x d ∧ w 2=x b+x c+x d) ∨ (w 0=x a+x b+x c ∧ w 1=x a+x c+x d ∧ w 2=x b+x c+x d) ∨ (w 0=x a+x b+x d ∧ w 1=x a+x c+x d ∧ w 2=x b+x c+x d)

private structure InputFiveExtremal where
  x : Fin 5 → ℤ
  w : Fin 3 → ℤ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  p0 : w 0<w 1
  p1 : w 1<w 2
  cover : ∀ a b c d : Fin 5, a<b → b<c → c<d → OptionsFiveExtremal x w a b c d

def EqualFiveGaps (x : Fin 5 → ℤ) : Prop :=
  x 1-x 0 = x 2-x 1 ∧ x 2-x 1 = x 3-x 2 ∧ x 3-x 2 = x 4-x 3

private theorem nodeFiveExtremal3 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 0+s.x 2+s.x 4)
    (_h4 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]

private theorem nodeFiveExtremal2 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 0+s.x 2+s.x 4)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal3 s _h0 _h1 _h2 _h3 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal5 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    (_h4 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]

private theorem nodeFiveExtremal4 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 1+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal5 s _h0 _h1 _h2 _h3 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal7 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 2+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    (_h4 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]

private theorem nodeFiveExtremal6 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h2 : s.w 1 = s.x 0+s.x 2+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal7 s _h0 _h1 _h2 _h3 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal9 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 4)
    (_h2 : s.w 1 = s.x 0+s.x 2+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    (_h4 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z]
  · unfold EqualFiveGaps
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, _h4, z0, z1, z2]

private theorem nodeFiveExtremal8 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    (_h1 : s.w 0 = s.x 0+s.x 1+s.x 4)
    (_h2 : s.w 1 = s.x 0+s.x 2+s.x 4)
    (_h3 : s.w 2 = s.x 1+s.x 2+s.x 4)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal9 s _h0 _h1 _h2 _h3 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal1 (s : InputFiveExtremal)
    (_h0 : s.x 0+s.x 3 = s.x 1+s.x 2)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, z]
  · exact nodeFiveExtremal2 s _h0 z0 z1 z2
  · exact nodeFiveExtremal4 s _h0 z0 z1 z2
  · exact nodeFiveExtremal6 s _h0 z0 z1 z2
  · exact nodeFiveExtremal8 s _h0 z0 z1 z2

private theorem nodeFiveExtremal11 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 0+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal10 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 0+s.x 2+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal11 s _h0 _h1 _h2 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeFiveExtremal13 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal12 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 1+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal13 s _h0 _h1 _h2 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeFiveExtremal15 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal14 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 2)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal15 s _h0 _h1 _h2 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeFiveExtremal17 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    (_h3 : s.x 0+s.x 4 = s.x 1+s.x 2)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, _h3, z0, z1, z2]

private theorem nodeFiveExtremal16 (s : InputFiveExtremal)
    (_h0 : s.w 0 = s.x 0+s.x 1+s.x 3)
    (_h1 : s.w 1 = s.x 0+s.x 2+s.x 3)
    (_h2 : s.w 2 = s.x 1+s.x 2+s.x 3)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal17 s _h0 _h1 _h2 z
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]
  · exfalso
    linarith only [s.o0, s.o1, s.o2, s.o3, s.p0, s.p1, _h0, _h1, _h2, z0, z1, z2]

private theorem nodeFiveExtremal0 (s : InputFiveExtremal)
    : EqualFiveGaps s.x := by
  have cover := s.cover 0 1 2 3 (by decide) (by decide) (by decide)
  rcases cover with z | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩ | ⟨z0,z1,z2⟩
  · exact nodeFiveExtremal1 s z
  · exact nodeFiveExtremal10 s z0 z1 z2
  · exact nodeFiveExtremal12 s z0 z1 z2
  · exact nodeFiveExtremal14 s z0 z1 z2
  · exact nodeFiveExtremal16 s z0 z1 z2

theorem three_common_values_force_equal_gaps (x : Fin 5 → ℤ) (w : Fin 3 → ℤ)
    (hx : StrictMono x) (hw : StrictMono w) (hc : ∀ j, CommonValue x (w j)) : EqualFiveGaps x := by
  apply nodeFiveExtremal0 ⟨x,w,
    hx (by decide : (0:Fin 5)<1), hx (by decide : (1:Fin 5)<2), hx (by decide : (2:Fin 5)<3), hx (by decide : (3:Fin 5)<4), hw (by decide : (0:Fin 3)<1), hw (by decide : (1:Fin 3)<2),?_⟩
  intro a b c d hab hbc hcd
  have ox0 := hx hab
  have ox1 := hx hbc
  have ox2 := hx hcd
  have ow0 := hw (by decide : (0:Fin 3)<1)
  have ow1 := hw (by decide : (1:Fin 3)<2)
  have h0 := hc 0 a b c d hab hbc hcd
  have h1 := hc 1 a b c d hab hbc hcd
  have h2 := hc 2 a b c d hab hbc hcd
  unfold OptionsFiveExtremal
  unfold QuadClaim at h0 h1 h2
  by_cases hdep : x a+x d=x b+x c
  · exact Or.inl hdep
  · apply Or.inr
    have hz0 := h0.resolve_left hdep
    have hz1 := h1.resolve_left hdep
    have hz2 := h2.resolve_left hdep
    omega

#print axioms three_common_values_force_equal_gaps

end Erdos963.CommonTriples
