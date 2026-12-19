import Erdos963Fourteen

namespace Erdos963.OrderedAffine

/-- The two five-subsets can be chosen with strictly ordered total sums. -/
private structure BadEight where
  x : Fin 8 → ℝ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  o4 : x 4<x 5
  o5 : x 5<x 6
  o6 : x 6<x 7
  blocked : ∀ a b c d e f g h i j : Fin 8, a < b → b < c → c < d → d < e →
    f < g → g < h → h < i → i < j →
    x a+x b+x c+x d+x e < x f+x g+x h+x i+x j →
    CollisionFive x a b c d e ∨ CollisionFive x f g h i j

private theorem coverEight9 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h4 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h5 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 5 7 0 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, h5, z]

private theorem coverEight10 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    (_h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    (_h4 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h5 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 1 4 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, _h4, h5, z]

private theorem coverEight24 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (_h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h4 : s.x 0+s.x 7=s.x 3+s.x 4)
    (h5 : s.x 1+s.x 7=s.x 2+s.x 6)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, h5, z]

private theorem coverEight124 (s : BadEight)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (_h3 : s.x 1+s.x 7=s.x 4+s.x 5)
    (_h4 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h5 : s.x 0+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, _h3, _h4, h5, z]

private theorem coverEight129 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (_h4 : s.x 0+s.x 6=s.x 2+s.x 3)
    (h5 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, _h4, h5, z]

private theorem coverEight209 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 1+s.x 7=s.x 3+s.x 6)
    (h4 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h5 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 1 2 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, h5, z]

private theorem coverEight5 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (_h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h4 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]

private theorem coverEight8 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h4 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight9 s h0 h1 h2 h3 h4 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight9 s h0 h1 h2 h3 h4 z
  · exact coverEight10 s h0 h1 h2 h3 h4 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight13 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h4 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 5 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight20 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    (_h3 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h4 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]

private theorem coverEight23 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h4 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 4 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight24 s h0 h1 h2 h3 h4 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight40 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (_h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    (h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h4 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]

private theorem coverEight67 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    (h4 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight73 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 1 2 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight24 s h1 (by linarith only [h0, h1, h2, h3, h4, z]) h4 (by linarith only [h0, h1, h2, h3, h4, z]) (by linarith only [h0, h1, h2, h3, h4, z]) (by linarith only [h0, h1, h2, h3, h4, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight74 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h4 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 1 2 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight76 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h4 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight87 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (_h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]

private theorem coverEight105 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight106 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h4 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight123 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 1+s.x 7=s.x 4+s.x 5)
    (h4 : s.x 2+s.x 7=s.x 3+s.x 6)
    : False := by
  have h := s.blocked 0 3 4 5 6 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight124 s h0 h1 h2 h3 h4 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight124 s h0 h1 h2 h3 h4 (by linarith only [h0, h1, h2, h3, h4, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight128 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 0 1 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight129 s h0 h1 h2 h3 h4 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight130 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (_h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]

private theorem coverEight132 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h4 : s.x 1+s.x 7=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 3 7 0 1 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight143 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 3+s.x 5)
    (h3 : s.x 4+s.x 7=s.x 5+s.x 6)
    (h4 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 0 2 5 6 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight24 s (by linarith only [h0, h1, h2, h3, h4, z]) (by linarith only [h0, h1, h2, h3, h4, z]) (by linarith only [h0, h1, h2, h3, h4, z]) h0 (by linarith only [h0, h1, h2, h3, h4, z]) h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight155 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h3 : s.x 1+s.x 7=s.x 3+s.x 5)
    (h4 : s.x 0+s.x 7=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight193 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, _h3, h4, z]

private theorem coverEight194 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]

private theorem coverEight195 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, _h3, h4, z]

private theorem coverEight198 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h4 : s.x 1+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]

private theorem coverEight199 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h4 : s.x 2+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, h4, z]

private theorem coverEight204 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h4 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight208 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 1+s.x 7=s.x 3+s.x 6)
    (h4 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 2 4 5 6 0 4 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight209 s h0 h1 h2 h3 h4 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight217 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 1+s.x 7=s.x 3+s.x 5)
    (h4 : s.x 0+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 5 6 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · exact coverEight24 s (by linarith only [h0, h1, h2, h3, h4, z]) h0 (by linarith only [h0, h1, h2, h3, h4, z]) (by linarith only [h0, h1, h2, h3, h4, z]) h4 (by linarith only [h0, h1, h2, h3, h4, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, h4, z]

private theorem coverEight223 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (_h3 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h4 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, _h3, h4, z]

private theorem coverEight4 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight5 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight7 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 2 4 5 6 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s h0 h1 h2 h3 z

private theorem coverEight12 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight13 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight15 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight19 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 2 4 5 6 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight20 s h0 h1 h2 h3 z

private theorem coverEight22 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight23 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight35 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 2 4 5 6 0 2 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight39 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    (h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 0 1 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight40 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight42 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (_h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 3)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight44 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 3)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 4 5 7 0 2 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight49 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (_h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem coverEight50 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight52 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight53 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight66 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight67 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight68 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s h1 z h3 h2 (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight69 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]

private theorem coverEight72 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight73 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight74 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight75 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 0 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight76 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight77 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 5 6 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem coverEight81 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 5 6 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight82 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 7=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight83 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 5 6 0 1 3 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight86 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 6 1 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight87 s h0 h1 h2 h3 z
  · exact coverEight8 s h3 h2 z (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s h3 h2 z (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z])
  · exact coverEight87 s h0 h1 h2 h3 (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight88 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s (by linarith only [h0, h1, h2, h3, z]) h2 (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight89 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight91 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s (by linarith only [h0, h1, h2, h3, z]) z (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight92 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (_h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 2 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem coverEight100 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight101 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 4 6 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight104 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight105 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight106 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight107 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight108 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 2+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem coverEight113 (s : BadEight)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]

private theorem coverEight114 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight119 (s : BadEight)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]

private theorem coverEight122 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 1+s.x 7=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 1 2 3 5 7 2 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight123 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight127 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight128 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight130 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight131 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight132 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight135 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 4 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight136 (s : BadEight)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]

private theorem coverEight138 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 2 3 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight73 s (by linarith only [h0, h1, h2, h3, z]) h3 (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight73 s (by linarith only [h0, h1, h2, h3, z]) h3 (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight142 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 3+s.x 5)
    (h3 : s.x 4+s.x 7=s.x 5+s.x 6)
    : False := by
  have h := s.blocked 0 3 4 5 6 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight143 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight148 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 3 4 6 7 0 4 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight40 s (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight152 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 3+s.x 5)
    (h3 : s.x 4+s.x 7=s.x 5+s.x 6)
    : False := by
  have h := s.blocked 0 3 4 5 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight5 s (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight154 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h3 : s.x 1+s.x 7=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 2 5 6 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight155 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight156 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h3 : s.x 1+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 1 2 3 5 7 2 3 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight123 s h0 h3 z (by linarith only [h0, h1, h2, h3, z]) h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight160 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 1+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight161 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 1+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight162 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 1+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight164 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem coverEight165 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]

private theorem coverEight166 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]

private theorem coverEight171 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 4 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight172 (s : BadEight)
    (_h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (_h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]

private theorem coverEight175 (s : BadEight)
    (_h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]

private theorem coverEight176 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s h2 h0 h3 z (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s h2 h0 h3 z (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight178 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight8 s (by linarith only [h0, h1, h2, h3, z]) h0 z (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight183 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 3)
    (_h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem coverEight188 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]

private theorem coverEight189 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 7=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight190 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h3 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 2 4 5 6 0 2 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem coverEight192 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 2)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight193 s h0 h1 h2 h3 z
  · exact coverEight194 s h0 h1 h2 h3 z
  · exact coverEight195 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight197 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 2 3 4 5 1 2 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight20 s h3 h0 (by linarith only [h0, h1, h2, h3, z]) z (by linarith only [h0, h1, h2, h3, z])
  · exact coverEight198 s h0 h1 h2 h3 z
  · exact coverEight199 s h0 h1 h2 h3 z

private theorem coverEight200 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight128 s h1 (by linarith only [h0, h1, h2, h3, z]) h2 z h3
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight201 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 2 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight203 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight73 s (by linarith only [h0, h1, h2, h3, z]) h3 (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight204 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight206 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 1+s.x 7=s.x 2+s.x 6)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 3 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight143 s h1 h3 z (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight143 s h1 h3 z (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z])
  · exact coverEight123 s h1 (by linarith only [h0, h1, h2, h3, z]) h2 z (by linarith only [h0, h1, h2, h3, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight207 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 1+s.x 7=s.x 3+s.x 6)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 2 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight208 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight210 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 1+s.x 7=s.x 4+s.x 6)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 2 3 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]

private theorem coverEight214 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 2 3 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight128 s h3 (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) z
  · exact coverEight73 s (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight73 s (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) (by linarith only [h0, h1, h2, h3, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight215 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h1 : s.x 1+s.x 6=s.x 3+s.x 4)
    (_h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 1+s.x 7=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 2 5 6 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, _h2, h3, z]

private theorem coverEight216 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 1+s.x 7=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 3 4 5 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight217 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight220 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 0+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]

private theorem coverEight221 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight222 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight223 s h0 h1 h2 h3 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact coverEight223 s h0 h1 h2 h3 z
  · exact coverEight20 s (by linarith only [h0, h1, h2, h3, z]) h0 (by linarith only [h0, h1, h2, h3, z]) h3 h2
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem coverEight226 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 7=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    (h3 : s.x 3+s.x 7=s.x 4+s.x 6)
    : False := by
  have h := s.blocked 0 3 4 5 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]

private theorem coverEight3 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight4 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight6 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight7 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight7 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight11 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight12 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight12 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight14 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight15 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight18 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight19 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight21 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight22 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight25 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 7=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight26 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 2 4 5 6 0 2 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight28 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight7 s h0 z h2 h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight29 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h1 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem coverEight32 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight19 s h0 z h2 h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight33 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 7=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight34 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 4 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight35 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight35 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight38 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight39 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight41 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 3 4 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight42 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight43 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight44 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight45 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight48 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight49 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight50 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight51 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 2 3 4 5 1 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight52 s h0 h1 h2 z
  · exact coverEight53 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight55 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 7 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight56 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 3 4 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight57 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight60 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 1 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem coverEight61 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 7=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight62 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight65 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight66 s h0 h1 h2 z
  · exact coverEight68 s h0 h1 h2 z
  · exact coverEight69 s h0 h1 h2 z
  · exact coverEight66 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight70 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem coverEight71 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 3 5 6 0 1 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight72 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight75 s h0 h1 h2 z
  · exact coverEight77 s h0 h1 h2 z
  · exact coverEight72 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight78 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem coverEight80 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight81 s h0 h1 h2 z
  · exact coverEight66 s h0 h2 (by linarith only [h0, h1, h2, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight82 s h0 h1 h2 z
  · exact coverEight83 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight85 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight86 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight88 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight86 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight89 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight90 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight86 s h0 h1 (by linarith only [h0, h1, h2, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight91 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight86 s h0 h1 (by linarith only [h0, h1, h2, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight92 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight94 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 6=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight88 s h0 (by linarith only [h0, h1, h2, z]) z h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight96 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight99 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 1 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight100 s h0 h1 h2 z
  · exact coverEight101 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight101 s h0 h1 h2 z
  · exact coverEight100 s h0 h1 h2 (by linarith only [h0, h1, h2, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight102 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem coverEight103 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 4 5 1 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight104 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight107 s h0 h1 h2 z
  · exact coverEight108 s h0 h1 h2 z

private theorem coverEight109 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 1 2 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem coverEight112 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 4=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight39 s h2 z (by linarith only [h0, h1, h2, z]) h0
  · exact coverEight113 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight39 s h2 z (by linarith only [h0, h1, h2, z]) h0
  · exact coverEight114 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight115 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight116 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight39 s (by linarith only [h0, h1, h2, z]) (by linarith only [h0, h1, h2, z]) (by linarith only [h0, h1, h2, z]) h0
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight117 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight4 s z (by linarith only [h0, h1, h2, z]) h2 h0
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight4 s z (by linarith only [h0, h1, h2, z]) h2 h0
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight118 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight119 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight119 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight121 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 3 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight122 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight126 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight127 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight131 s h0 h1 h2 z

private theorem coverEight133 (s : BadEight)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 4 5 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]

private theorem coverEight134 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight22 s (by linarith only [h0, h1, h2, z]) (by linarith only [h0, h1, h2, z]) z h0
  · exact coverEight135 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight22 s (by linarith only [h0, h1, h2, z]) (by linarith only [h0, h1, h2, z]) z h0
  · exact coverEight136 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight137 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight138 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight138 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight139 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight131 s h0 h1 z (by linarith only [h0, h1, h2, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight141 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 3 5 6 7 0 4 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight142 s h0 h1 h2 z

private theorem coverEight144 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h2 : s.x 2+s.x 7=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 3 5 6 7 1 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight145 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 2+s.x 6)
    (h2 : s.x 1+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 1 2 3 5 7 2 3 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight122 s h0 h2 z (by linarith only [h0, h1, h2, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight147 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 1 2 3 5 7 2 3 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight148 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight150 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 2 5 6 7 0 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem coverEight151 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 4 5 6 7 1 4 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight152 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight152 s h0 h1 h2 z

private theorem coverEight153 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 6)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight154 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight156 s h0 h1 h2 z
  · exact coverEight154 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight159 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 1+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight160 s h0 h1 h2 z
  · exact coverEight161 s h0 h1 h2 z
  · exact coverEight162 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight163 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight164 s h0 h1 h2 z
  · exact coverEight165 s h0 h1 h2 z
  · exact coverEight166 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight170 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight4 s h2 h0 z (by linarith only [h0, h1, h2, z])
  · exact coverEight171 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight4 s h2 h0 z (by linarith only [h0, h1, h2, z])
  · exact coverEight172 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight174 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 6 1 2 3 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight175 s h0 h1 h2 z
  · exact coverEight176 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight176 s h0 h1 h2 z
  · exact coverEight175 s h0 h1 h2 (by linarith only [h0, h1, h2, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight177 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 2 3 4 5 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight178 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight53 s (by linarith only [h0, h1, h2, z]) h1 h0 (by linarith only [h0, h1, h2, z])

private theorem coverEight179 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 7=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 2 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight182 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 2 3 4 5 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight183 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight183 s h0 h1 h2 z

private theorem coverEight187 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight188 s h0 h1 h2 z
  · exact coverEight22 s h2 h0 z h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight189 s h0 h1 h2 z
  · exact coverEight190 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight191 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight192 s h0 h1 h2 z

private theorem coverEight196 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight197 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight200 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight197 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight201 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight202 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight203 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight203 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight205 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 1 2 3 6 7 1 2 4 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight206 s h0 h1 h2 z
  · exact coverEight207 s h0 h1 h2 z
  · exact coverEight206 s h0 h1 h2 (by linarith only [h0, h1, h2, z])
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight206 s h0 h1 h2 z
  · exact coverEight210 s h0 h1 h2 z
  · exact coverEight207 s h0 h1 h2 (by linarith only [h0, h1, h2, z])

private theorem coverEight212 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]

private theorem coverEight213 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 1 2 3 4 7 1 2 3 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight214 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight215 s h0 h1 h2 z
  · exact coverEight216 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight219 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 0 2 3 4 5 1 2 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight220 s h0 h1 h2 z
  · exact coverEight221 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight222 s h0 h1 h2 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem coverEight225 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 7=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 0 3 4 5 7 0 3 4 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact coverEight226 s h0 h1 h2 z

private theorem coverEight228 (s : BadEight)
    (_h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 4)
    (h2 : s.x 3+s.x 6=s.x 4+s.x 5)
    : False := by
  have h := s.blocked 0 3 4 5 7 1 3 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, z]

private theorem coverEight2 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight3 s h0 h1 z
  · exact coverEight6 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight11 s h0 h1 z
  · exact coverEight14 s h0 h1 z

private theorem coverEight16 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight17 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight18 s h0 h1 z
  · exact coverEight21 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight25 s h0 h1 z
  · exact coverEight26 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight27 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight21 s h0 (by linarith only [h0, h1, z]) z
  · exact coverEight28 s h0 h1 z
  · exact coverEight29 s h0 h1 z
  · exact coverEight21 s h0 (by linarith only [h0, h1, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight30 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight31 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 1 2 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight32 s h0 h1 z
  · exact coverEight3 s h0 (by linarith only [h0, h1, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight33 s h0 h1 z
  · exact coverEight34 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight37 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight38 s h0 h1 z
  · exact coverEight41 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight43 s h0 h1 z
  · exact coverEight45 s h0 h1 z

private theorem coverEight46 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight47 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight48 s h0 h1 z
  · exact coverEight51 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight48 s h0 h1 (by linarith only [h0, h1, z])

private theorem coverEight54 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 1+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 2 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight55 s h0 h1 z
  · exact coverEight56 s h0 h1 z
  · exact coverEight57 s h0 h1 z
  · exact coverEight55 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight58 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight59 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight60 s h0 h1 z
  · exact coverEight38 s h0 (by linarith only [h0, h1, z]) z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight61 s h0 h1 z
  · exact coverEight62 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight64 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight65 s h0 h1 z
  · exact coverEight70 s h0 h1 z
  · exact coverEight71 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight65 s h0 h1 z
  · exact coverEight78 s h0 h1 z
  · exact coverEight70 s h0 h1 (by linarith only [h0, h1, z])

private theorem coverEight79 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight80 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight80 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight84 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight85 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight90 s h0 h1 z

private theorem coverEight93 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight94 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight94 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight95 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight96 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight96 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight98 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 1 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight99 s h0 h1 z
  · exact coverEight102 s h0 h1 z
  · exact coverEight103 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight99 s h0 h1 z
  · exact coverEight109 s h0 h1 z
  · exact coverEight102 s h0 h1 (by linarith only [h0, h1, z])

private theorem coverEight111 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.blocked 0 1 2 4 6 0 2 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight112 s h0 h1 z
  · exact coverEight115 s h0 h1 z
  · exact coverEight116 s h0 h1 z
  · exact coverEight117 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight118 s h0 h1 z
  · exact coverEight117 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight120 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 1 2 3 5 7 2 3 4 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight121 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight125 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.blocked 0 1 3 5 6 0 1 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight126 s h0 h1 z
  · exact coverEight133 s h0 h1 z
  · exact coverEight134 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight137 s h0 h1 z
  · exact coverEight139 s h0 h1 z
  · exact coverEight134 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight140 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 2+s.x 6)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 3 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight141 s h0 h1 z
  · exact coverEight144 s h0 h1 z
  · exact coverEight145 s h0 h1 z
  · exact coverEight141 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight146 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 7=s.x 3+s.x 6)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 2 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight147 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight149 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 6)
    : False := by
  have h := s.blocked 1 2 3 5 7 1 2 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight150 s h0 h1 z
  · exact coverEight151 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight151 s h0 h1 (by linarith only [h0, h1, z])
  · exact coverEight150 s h0 h1 z
  · exact coverEight153 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight158 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 3 4 5 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight159 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight163 s h0 h1 z

private theorem coverEight167 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 4 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight159 s h0 z h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight169 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight170 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight170 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight173 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 6 0 1 2 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight174 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight177 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight174 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight179 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight180 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight177 s h0 (by linarith only [h0, h1, z]) h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight177 s h0 (by linarith only [h0, h1, z]) h1
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight181 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 5 6 0 1 3 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight182 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight182 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem coverEight186 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight187 s h0 h1 z
  · exact coverEight191 s h0 h1 z
  · exact coverEight196 s h0 h1 z
  · exact coverEight202 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight202 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight205 s h0 h1 z

private theorem coverEight211 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 2 4 5 6 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight21 s (by linarith only [h0, h1, z]) h0 z
  · exact coverEight212 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight213 s h0 h1 z

private theorem coverEight218 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 3 4 5 6 1 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight219 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight219 s h0 h1 z

private theorem coverEight224 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 1+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 3 4 5 6 1 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight225 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight225 s h0 h1 z

private theorem coverEight227 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h1 : s.x 2+s.x 7=s.x 3+s.x 4)
    : False := by
  have h := s.blocked 0 3 4 5 6 1 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight228 s h0 h1 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact coverEight228 s h0 h1 z

private theorem coverEight1 (s : BadEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 4 5 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight2 s h0 z
  · exact coverEight16 s h0 z
  · exact coverEight17 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight27 s h0 z
  · exact coverEight30 s h0 z
  · exact coverEight31 s h0 z

private theorem coverEight36 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight37 s h0 z
  · exact coverEight46 s h0 z
  · exact coverEight47 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight54 s h0 z
  · exact coverEight58 s h0 z
  · exact coverEight59 s h0 z

private theorem coverEight63 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight64 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight79 s h0 z
  · exact coverEight84 s h0 z
  · exact coverEight64 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight93 s h0 z
  · exact coverEight95 s h0 z

private theorem coverEight97 (s : BadEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight98 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight98 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]

private theorem coverEight110 (s : BadEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.blocked 1 2 3 5 6 1 2 3 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight111 s h0 z
  · exact coverEight120 s h0 z
  · exact coverEight125 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight140 s h0 z
  · exact coverEight146 s h0 z
  · exact coverEight149 s h0 z

private theorem coverEight157 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 2)
    : False := by
  have h := s.blocked 0 1 2 3 4 0 1 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight158 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight167 s h0 z

private theorem coverEight168 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight2 s z h0
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight169 s h0 z
  · exact coverEight173 s h0 z
  · exact coverEight2 s z h0
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight180 s h0 z
  · exact coverEight181 s h0 z

private theorem coverEight184 (s : BadEight)
    (h0 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 0 1 2 3 5 0 1 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight16 s z h0
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight16 s z h0
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]

private theorem coverEight185 (s : BadEight)
    (h0 : s.x 1+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.blocked 1 2 3 4 6 1 2 3 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight186 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight211 s h0 z
  · exact coverEight218 s h0 z
  · exact coverEight186 s h0 z
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact coverEight224 s h0 z
  · exact coverEight227 s h0 z

private theorem coverEight0 (s : BadEight)
    : False := by
  have h := s.blocked 0 1 2 3 4 0 1 2 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6])
  rcases h with (z|z|z|z|z)|(z|z|z|z|z)
  · exact coverEight1 s z
  · exact coverEight36 s z
  · exact coverEight63 s z
  · exact coverEight97 s z
  · exact coverEight110 s z
  · exact coverEight36 s z
  · exact coverEight157 s z
  · exact coverEight168 s z
  · exact coverEight184 s z
  · exact coverEight185 s z

theorem ordered_eight_two_affine_five (x : Fin 8 → ℝ) (hx : StrictMono x) :
    ∃ v w : Fin 5 → Fin 8, StrictMono v ∧ StrictMono w ∧
      AffinelyDissociatedOn (x ∘ v) ∧ AffinelyDissociatedOn (x ∘ w) ∧
      (∑ i,x (v i)) < ∑ i,x (w i) := by
  classical
  by_contra hn
  apply coverEight0
  refine ⟨x,hx (by decide : (0:Fin 8)<1), hx (by decide : (1:Fin 8)<2), hx (by decide : (2:Fin 8)<3), hx (by decide : (3:Fin 8)<4), hx (by decide : (4:Fin 8)<5), hx (by decide : (5:Fin 8)<6), hx (by decide : (6:Fin 8)<7),?_⟩
  intro a b c d e f g h i j hab hbc hcd hde hfg hgh hhi hij hlt
  by_contra! free
  apply hn
  refine ⟨pickFive a b c d e,pickFive f g h i j,strictMono_pickFive hab hbc hcd hde,
    strictMono_pickFive hfg hgh hhi hij,?_,?_,?_⟩
  · exact affine_five_of_no_collision _ (hx hab) (hx hbc) (hx hcd) (hx hde) free.1
  · exact affine_five_of_no_collision _ (hx hfg) (hx hgh) (hx hhi) (hx hij) free.2
  · simpa [pickFive,Fin.sum_univ_succ,← add_assoc] using hlt

private theorem set_with_total_eight {S : Finset ℤ} {v : Fin 5 → ℤ} (hm : ∀ i,v i∈S)
    (hv : IntegerAffinelyDissociated v) :
    ∃ D ⊆ S, D.card=5 ∧ IntegerAffineSet D ∧ (∑ x ∈ D,x)=∑ i,v i := by
  have inj : Function.Injective v := by
    intro i j h
    have same := hv {i} {j} (by simp) (by simpa using h)
    simpa using same
  let e : Fin 5 ↪ ℤ := ⟨v,inj⟩
  let D := Finset.univ.map e
  have card : D.card=5 := by simp [D]
  have hd (i : Fin 5) : v i∈D := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨E,hsub,he,ha⟩ := actual_set_of_tuple (show HasAffineTuple 5 D from ⟨v,hd,hv⟩)
  have eqED := Finset.eq_of_subset_of_card_le hsub (show D.card≤E.card by omega)
  refine ⟨D,?_,card,eqED ▸ ha,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact hm i
  · simp [D,e]

/-- Eight distinct integers suffice for two affine five-sets of different total. -/
theorem eight_affine_five_different_totals (S : Finset ℤ) (hS : 8≤S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.card=5 ∧ B.card=5 ∧ IntegerAffineSet A ∧ IntegerAffineSet B ∧
      (∑ x ∈ A,x) < ∑ x ∈ B,x := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hS
  let z : Fin 8 → ℤ := T.orderEmbOfFin hcard
  let x : Fin 8 → ℝ := fun i => (z i : ℝ)
  have hx : StrictMono x := by
    intro i j hij
    change (z i : ℝ) < (z j : ℝ)
    exact_mod_cast (T.orderEmbOfFin hcard).strictMono hij
  obtain ⟨v,w,_,_,hv,hw,hs⟩ := ordered_eight_two_affine_five x hx
  have mem (i : Fin 8) : z i∈S := hT (T.orderEmbOfFin_mem hcard _)
  have hvz := (int_affine_iff_cast (fun i => z (v i))).mpr hv
  have hwz := (int_affine_iff_cast (fun i => z (w i))).mpr hw
  have hsr : ((∑ i, z (v i) : ℤ):ℝ) < ((∑ i, z (w i) : ℤ):ℝ) := by
    simpa only [Int.cast_sum,x] using hs
  have hsz : (∑ i, z (v i)) < ∑ i,z (w i) := by exact_mod_cast hsr
  obtain ⟨A,hA,ha,had,hat⟩ := set_with_total_eight (fun i => mem (v i)) hvz
  obtain ⟨B,hB,hb,hbd,hbt⟩ := set_with_total_eight (fun i => mem (w i)) hwz
  refine ⟨A,hA,B,hB,ha,hb,had,hbd,?_⟩
  rwa [hat,hbt]

#print axioms ordered_eight_two_affine_five
#print axioms eight_affine_five_different_totals

end Erdos963.OrderedAffine
