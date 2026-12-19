import Erdos963OrdinarySigns

/-!
# Seven positive integers contain a dissociated four-set

Each node chooses four of the seven ordered labels, then branches on their six
possible collisions. The root takes no equality hypotheses. A leaf contradicts
positivity and strict order by integer linear arithmetic. The small lower
examples at the end use explicit collisions of subset sums.
-/

open Erdos963SixtyFour
namespace Erdos963OrdinarySmall
private structure Seven where
  x : Fin 7 → ℤ
  pos : 0 < x 0
  o0 : x 0 < x 1
  o1 : x 1 < x 2
  o2 : x 2 < x 3
  o3 : x 3 < x 4
  o4 : x 4 < x 5
  o5 : x 5 < x 6
  cover : ∀ a b c d : Fin 7, a<b → b<c → c<d → FourClash (x a) (x b) (x c) (x d)
private theorem node133 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (_h2 : s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node132 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node133 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node131 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node130 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (_h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node129 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node128 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node129 s h0 h1 h2 z
  · exact node130 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node131 s h0 h1 h2 z
private theorem node127 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node126 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 0 + s.x 3)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node125 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 0 + s.x 3)
    (h4 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node124 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node125 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · exact node126 s h0 h1 h2 h3 z
private theorem node123 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact node124 s h0 h1 h2 z
  · omega
private theorem node122 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node123 s h0 h1 z
  · exact node127 s h0 h1 z
  · omega
  · omega
  · exact node128 s h0 h1 z
  · exact node132 s h0 h1 z
private theorem node121 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node120 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node119 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node118 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node119 s h0 h1 h2 z
  · exact node120 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node121 s h0 h1 h2 z
private theorem node117 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · exact node118 s h0 h1 z
  · omega
  · omega
  · omega
private theorem node116 (s : Seven)
    (h0 : s.x 3 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node117 s h0 z
  · exact node122 s h0 z
  · omega
  · omega
  · omega
private theorem node115 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    (h4 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node114 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node115 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · omega
private theorem node113 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node112 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node111 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node112 s h0 h1 h2 z
  · omega
  · omega
  · exact node113 s h0 h1 h2 z
  · exact node114 s h0 h1 h2 z
private theorem node110 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    (h3 : s.x 2 = s.x 0 + s.x 1)
    (h4 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node109 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    (h3 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node110 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · omega
private theorem node108 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · exact node109 s h0 h1 h2 z
  · omega
  · omega
  · omega
private theorem node107 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node108 s h0 h1 z
  · exact node111 s h0 h1 z
  · omega
  · omega
  · omega
private theorem node106 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node105 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node106 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node104 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    (h4 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node103 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node104 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · omega
private theorem node102 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node101 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    (h4 : s.x 5 = s.x 0 + s.x 4)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node100 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact node101 s h0 h1 h2 h3 z
  · omega
private theorem node99 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node100 s h0 h1 h2 z
  · exact node102 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node103 s h0 h1 h2 z
private theorem node98 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node97 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    (h4 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node96 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node97 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · omega
private theorem node95 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node94 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node93 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node94 s h0 h1 h2 z
  · omega
  · omega
  · exact node95 s h0 h1 h2 z
  · exact node96 s h0 h1 h2 z
private theorem node92 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node93 s h0 h1 z
  · exact node98 s h0 h1 z
  · omega
  · omega
  · exact node99 s h0 h1 z
  · exact node105 s h0 h1 z
private theorem node91 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node90 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node91 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node89 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · exact node90 s h0 h1 z
  · omega
  · omega
  · omega
private theorem node88 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node87 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h4 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node86 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h4 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node85 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node86 s h0 h1 h2 h3 z
  · exact node87 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · exact node88 s h0 h1 h2 h3 z
private theorem node84 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node85 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node83 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact node84 s h0 h1 z
  · omega
private theorem node82 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node83 s h0 z
  · exact node89 s h0 z
  · exact node92 s h0 z
  · omega
  · omega
  · exact node107 s h0 z
private theorem node81 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node80 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node81 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
private theorem node79 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    (h2 : s.x 5 = s.x 1 + s.x 2)
    (h3 : s.x 6 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 3 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node78 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    (h2 : s.x 5 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node79 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node77 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node76 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    (h2 : s.x 0 + s.x 5 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node75 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node76 s h0 h1 z
  · exact node77 s h0 h1 z
  · omega
  · omega
  · omega
  · exact node78 s h0 h1 z
private theorem node74 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node73 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node72 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node71 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node72 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node73 s h0 h1 h2 z
private theorem node70 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node71 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node69 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node70 s h0 z
  · exact node74 s h0 z
  · omega
  · omega
  · exact node75 s h0 z
  · exact node80 s h0 z
private theorem node68 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 1 + s.x 3)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node67 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node68 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
private theorem node66 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 3)
    (h2 : s.x 5 = s.x 1 + s.x 3)
    (h3 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node65 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 3)
    (h2 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node66 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node64 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 3)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node63 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 3)
    (h2 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 4)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node62 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 3)
    (h2 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact node63 s h0 h1 h2 z
  · omega
private theorem node61 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node62 s h0 h1 z
  · exact node64 s h0 h1 z
  · omega
  · omega
  · omega
  · exact node65 s h0 h1 z
private theorem node60 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node59 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h2 : s.x 5 = s.x 1 + s.x 3)
    (h3 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    (h4 : s.x 6 = s.x 1 + s.x 4)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node58 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h2 : s.x 5 = s.x 1 + s.x 3)
    (h3 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · exact node59 s h0 h1 h2 h3 z
  · omega
  · omega
private theorem node57 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h2 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node58 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node56 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h2 : s.x 5 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node55 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node54 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    (h1 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node55 s h0 h1 z
  · omega
  · omega
  · exact node56 s h0 h1 z
  · exact node57 s h0 h1 z
private theorem node53 (s : Seven)
    (h0 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node54 s h0 z
  · exact node60 s h0 z
  · omega
  · omega
  · exact node61 s h0 z
  · exact node67 s h0 z
private theorem node52 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node51 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node52 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node50 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node49 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node48 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node47 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node48 s h0 h1 h2 z
  · exact node49 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node50 s h0 h1 h2 z
private theorem node46 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node45 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 0 + s.x 3)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node44 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 0 + s.x 3)
    (h4 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node43 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node44 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · exact node45 s h0 h1 h2 h3 z
private theorem node42 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact node43 s h0 h1 h2 z
  · omega
private theorem node41 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node42 s h0 h1 z
  · exact node46 s h0 h1 z
  · omega
  · omega
  · exact node47 s h0 h1 z
  · exact node51 s h0 h1 z
private theorem node40 (s : Seven)
    (h0 : s.x 3 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · exact node41 s h0 z
  · omega
  · omega
  · omega
private theorem node39 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    (h4 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node38 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node39 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · omega
private theorem node37 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node36 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node35 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node36 s h0 h1 h2 z
  · exact node37 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node38 s h0 h1 h2 z
private theorem node34 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    (h3 : s.x 2 = s.x 0 + s.x 1)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    (h5 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node33 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    (h3 : s.x 2 = s.x 0 + s.x 1)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node34 s h0 h1 h2 h3 h4 z
  · omega
  · omega
  · omega
  · omega
private theorem node32 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    (h3 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact node33 s h0 h1 h2 h3 z
  · omega
private theorem node31 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    (h2 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · exact node32 s h0 h1 h2 z
  · omega
  · omega
  · omega
private theorem node30 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node31 s h0 h1 z
  · exact node35 s h0 h1 z
  · omega
  · omega
  · omega
private theorem node29 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    (h2 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node28 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    (h2 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node27 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    (h2 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node28 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node29 s h0 h1 h2 z
private theorem node26 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node27 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node25 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 2 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node24 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node25 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node23 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node22 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node23 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
private theorem node21 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    (h4 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node20 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node21 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · omega
private theorem node19 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node18 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    (h3 : s.x 0 + s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 2 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node17 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node18 s h0 h1 h2 z
  · exact node19 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · exact node20 s h0 h1 h2 z
private theorem node16 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 4 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node15 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 1 + s.x 2)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    (h5 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node14 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 1 + s.x 2)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node15 s h0 h1 h2 h3 h4 z
  · omega
  · omega
  · omega
  · omega
private theorem node13 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 1 + s.x 2)
    (h4 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node12 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 4 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node13 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · exact node14 s h0 h1 h2 h3 z
private theorem node11 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    (h5 : s.x 6 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node10 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h4 : s.x 5 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node11 s h0 h1 h2 h3 h4 z
  · omega
  · omega
  · omega
  · omega
private theorem node9 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    (h4 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node8 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    (h3 : s.x 1 + s.x 4 = s.x 2 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node9 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · exact node10 s h0 h1 h2 h3 z
private theorem node7 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    (h2 : s.x 0 + s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node8 s h0 h1 h2 z
  · omega
  · omega
  · exact node12 s h0 h1 h2 z
  · omega
  · omega
private theorem node6 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node7 s h0 h1 z
  · exact node16 s h0 h1 z
  · omega
  · omega
  · exact node17 s h0 h1 z
  · exact node22 s h0 h1 z
private theorem node5 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 4 = s.x 1 + s.x 3)
    (h4 : s.x 5 = s.x 0 + s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
private theorem node4 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    (h3 : s.x 4 = s.x 1 + s.x 3)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 3 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node5 s h0 h1 h2 h3 z
  · omega
  · omega
  · omega
  · omega
private theorem node3 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    (h2 : s.x 2 = s.x 0 + s.x 1)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 1 2 3 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact node4 s h0 h1 h2 z
  · omega
private theorem node2 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    (h1 : s.x 4 = s.x 0 + s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · omega
  · exact node3 s h0 h1 z
  · omega
  · omega
  · omega
private theorem node1 (s : Seven)
    (h0 : s.x 0 + s.x 3 = s.x 1 + s.x 2)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 4 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · omega
  · exact node2 s h0 z
  · exact node6 s h0 z
  · exact node24 s h0 z
  · exact node26 s h0 z
  · exact node30 s h0 z
private theorem node0 (s : Seven)
    : False := by
  have p := s.pos
  have o0 := s.o0
  have o1 := s.o1
  have o2 := s.o2
  have o3 := s.o3
  have o4 := s.o4
  have o5 := s.o5
  have C := s.cover 0 1 2 3 (by decide) (by decide) (by decide)
  unfold FourClash Clash at C
  rcases C with (z|z)|z|z|z|z
  · exact node1 s  z
  · exact node40 s  z
  · exact node53 s  z
  · exact node69 s  z
  · exact node82 s  z
  · exact node116 s  z
theorem ordered_seven_has_clear_four (x : Fin 7 → ℤ) (p : 0<x 0) (h : StrictMono x) :
    ∃ a b c d : Fin 7, a<b ∧ b<c ∧ c<d ∧ ¬FourClash (x a) (x b) (x c) (x d) := by
  by_contra! bad
  exact node0 ⟨x,p,h (by decide : (0:Fin 7)<1),h (by decide : (1:Fin 7)<2),h (by decide : (2:Fin 7)<3),h (by decide : (3:Fin 7)<4),h (by decide : (4:Fin 7)<5),h (by decide : (5:Fin 7)<6),bad⟩
end Erdos963OrdinarySmall

open Erdos963SixtyFour
namespace Erdos963OrdinarySmall

theorem seven_positive (A : Finset ℤ) (pos : ∀ x ∈ A, 0<x) (big : 6<A.card) : HasSubset A 4 := by
  classical
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (show 7≤A.card by omega)
  let x : Fin 7 → ℤ := S.orderEmbOfFin hcard
  have h : StrictMono x := (S.orderEmbOfFin hcard).strictMono
  have mem (i : Fin 7) : x i∈A := hS (S.orderEmbOfFin_mem hcard i)
  obtain ⟨a,b,c,d,hab,hbc,hcd,clear⟩ := ordered_seven_has_clear_four x (pos _ (mem _)) h
  apply extract (v:=![x a,x b,x c,x d])
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> first | exact h hab | exact h hbc | exact h hcd
  · intro i
    fin_cases i <;> exact mem _
  · exact four_independent (pos _ (mem _)) (h hab) (h hbc) (h hcd) clear

end Erdos963OrdinarySmall

open Erdos963SixtyFour
namespace Erdos963OrdinarySmall

private def check (A : Finset ℤ) (k : ℕ) : Bool :=
  decide (∀ B ∈ A.powersetCard k, ∃ U ∈ B.powerset, ∃ V ∈ B.powerset,
    U ≠ V ∧ (∑ u ∈ U,u) = ∑ v ∈ V,v)

private theorem no_subset {A : Finset ℤ} {k : ℕ} (h : check A k = true) : ¬HasSubset A k := by
  intro ⟨B,hB,hk,hD⟩
  have allBad : ∀ B ∈ A.powersetCard k, ∃ U ∈ B.powerset, ∃ V ∈ B.powerset,
      U ≠ V ∧ (∑ u ∈ U,u) = ∑ v ∈ V,v := of_decide_eq_true h
  obtain ⟨U,hu,V,hv,ne,hs⟩ := allBad B (Finset.mem_powersetCard.mpr ⟨hB,hk⟩)
  exact ne (hD (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv) hs)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem six_positive_lower : ∃ A : Finset ℤ, A.card = 6 ∧ (∀ x∈A,0<x) ∧ ¬HasSubset A 4 := by
  refine ⟨{1,2,3,4,5,6},by decide,by decide, no_subset ?_⟩
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem seven_odd_lower : ∃ A : Finset ℤ, A.card = 7 ∧
    (∀ x∈A,0<x ∧ ¬ (2:ℤ)∣x) ∧ ¬HasSubset A 5 := by
  refine ⟨{1,3,5,7,9,11,13},by decide,by decide, no_subset ?_⟩
  decide +kernel

end Erdos963OrdinarySmall

#print axioms Erdos963OrdinarySmall.seven_positive
#print axioms Erdos963OrdinarySmall.six_positive_lower
#print axioms Erdos963OrdinarySmall.seven_odd_lower
