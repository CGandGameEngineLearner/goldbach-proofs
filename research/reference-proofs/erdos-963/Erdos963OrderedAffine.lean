import Mathlib

/-!
# Five-point affine dissociation and opposite-parity integer hexagons

Seven-point classification and eight-point extraction are checked by branching
on the four-element sums of ordered real labels. For two integer hexagons the
proof checks the pair-sums and positive differences of fifteen candidate
pairs of triples. All arithmetic uses the ordinary Lean kernel.

The statements and the candidate shapes for the two-hexagon lemma appear in
Plasma, Problem 963, research notes affine_eight and affine_fourteen,
commit 5c555a89c6305fa110d3280c5e3561bfaff946da.
-/

namespace Erdos963.OrderedAffine

/-- On five strictly increasing entries a balanced collision occurs exactly
when two disjoint pairs have equal sums. In increasing order, only the
outer-versus-inner pairing can give this equality on a four-subset. -/
def CollisionFive {n : ℕ} (x : Fin n → ℝ) (a b c d e : Fin n) : Prop :=
  x a+x d=x b+x c ∨ x a+x e=x b+x c ∨ x a+x e=x b+x d ∨
  x a+x e=x c+x d ∨ x b+x e=x c+x d

def AllFiveCollide {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ a b c d e : Fin n, a<b → b<c → c<d → d<e → CollisionFive x a b c d e

/-- Equal opposite pair sums at the midpoint and an additive triple of
positive radii. -/
def HexagonEquations (x : Fin 7 → ℝ) : Prop :=
  x 0+x 6=2*x 3 ∧ x 1+x 5=2*x 3 ∧ x 2+x 4=2*x 3 ∧ x 6+x 3=x 4+x 5

end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

/-- All equal-cardinality subsets have distinct sums; the indices are the labels. -/
def AffinelyDissociatedOn {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ s t : Finset (Fin n), s.card = t.card → (∑ i ∈ s, x i) = ∑ i ∈ t, x i → s=t

private def differences (s t : Finset (Fin 5)) : Prop :=
  (s={0} ∧ t={1}) ∨
  (s={0} ∧ t={2}) ∨
  (s={0} ∧ t={3}) ∨
  (s={0} ∧ t={4}) ∨
  (s={1} ∧ t={0}) ∨
  (s={1} ∧ t={2}) ∨
  (s={1} ∧ t={3}) ∨
  (s={1} ∧ t={4}) ∨
  (s={2} ∧ t={0}) ∨
  (s={2} ∧ t={1}) ∨
  (s={2} ∧ t={3}) ∨
  (s={2} ∧ t={4}) ∨
  (s={3} ∧ t={0}) ∨
  (s={3} ∧ t={1}) ∨
  (s={3} ∧ t={2}) ∨
  (s={3} ∧ t={4}) ∨
  (s={4} ∧ t={0}) ∨
  (s={4} ∧ t={1}) ∨
  (s={4} ∧ t={2}) ∨
  (s={4} ∧ t={3}) ∨
  (s={0,1} ∧ t={2,3}) ∨
  (s={0,1} ∧ t={2,4}) ∨
  (s={0,1} ∧ t={3,4}) ∨
  (s={0,2} ∧ t={1,3}) ∨
  (s={0,2} ∧ t={1,4}) ∨
  (s={0,2} ∧ t={3,4}) ∨
  (s={0,3} ∧ t={1,2}) ∨
  (s={0,3} ∧ t={1,4}) ∨
  (s={0,3} ∧ t={2,4}) ∨
  (s={0,4} ∧ t={1,2}) ∨
  (s={0,4} ∧ t={1,3}) ∨
  (s={0,4} ∧ t={2,3}) ∨
  (s={1,2} ∧ t={0,3}) ∨
  (s={1,2} ∧ t={0,4}) ∨
  (s={1,2} ∧ t={3,4}) ∨
  (s={1,3} ∧ t={0,2}) ∨
  (s={1,3} ∧ t={0,4}) ∨
  (s={1,3} ∧ t={2,4}) ∨
  (s={1,4} ∧ t={0,2}) ∨
  (s={1,4} ∧ t={0,3}) ∨
  (s={1,4} ∧ t={2,3}) ∨
  (s={2,3} ∧ t={0,1}) ∨
  (s={2,3} ∧ t={0,4}) ∨
  (s={2,3} ∧ t={1,4}) ∨
  (s={2,4} ∧ t={0,1}) ∨
  (s={2,4} ∧ t={0,3}) ∨
  (s={2,4} ∧ t={1,3}) ∨
  (s={3,4} ∧ t={0,1}) ∨
  (s={3,4} ∧ t={0,2}) ∨
  (s={3,4} ∧ t={1,2})

set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 10000 in
private instance (s t : Finset (Fin 5)) : Decidable (differences s t) := by
  unfold differences
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem classify_differences : ∀ s t : Finset (Fin 5), s.card = t.card →
    s=t ∨ differences (s \ t) (t \ s) := by decide +kernel

theorem affine_five_of_no_collision (x : Fin 5 → ℝ)
    (h01 : x 0 < x 1) (h12 : x 1 < x 2) (h23 : x 2 < x 3) (h34 : x 3 < x 4)
    (hc : ¬ CollisionFive x 0 1 2 3 4) : AffinelyDissociatedOn x := by
  intro s t hcard hsum
  rcases classify_differences s t hcard with same | different
  · exact same
  exfalso
  have eq : (∑ i ∈ s \ t, x i) = ∑ i ∈ t \ s, x i := by
    have h1 := Finset.sum_inter_add_sum_sdiff s t x
    have h2 := Finset.sum_inter_add_sum_sdiff t s x
    rw [Finset.inter_comm t s] at h2
    linarith only [hsum,h1,h2]
  simp only [CollisionFive, not_or] at hc
  obtain ⟨n0,n1,n2,n3,n4⟩ := hc
  unfold differences at different
  rcases different with ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n0
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n1
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n2
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n3
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n0
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n1
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n2
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n4
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n3
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    apply n4
    linarith only [eq]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]
  · rw [hs,ht] at eq
    norm_num at eq
    linarith only [eq,h01,h12,h23,h34]

end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

private structure InputSeven where
  x : Fin 7 → ℝ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  o4 : x 4<x 5
  o5 : x 5<x 6
  cover : AllFiveCollide x

private theorem nodeSeven24 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 1+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, _h2, h3, h4, z]

private theorem nodeSeven32 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (_h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, _h3, h4, z]

private theorem nodeSeven41 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (_h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, _h3, h4, z]

private theorem nodeSeven55 (s : InputSeven)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, h4, z]

private theorem nodeSeven4 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exact ⟨by linarith only [h0, h1, h2, h3, z], by linarith only [h0, h1, h2, h3, z],
      by linarith only [h0, h1, h2, h3, z], by linarith only [h0, h1, h2, h3, z]⟩

private theorem nodeSeven6 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]

private theorem nodeSeven14 (s : InputSeven)
    (_h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (_h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    (h3 : s.x 2+s.x 6=s.x 4+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]

private theorem nodeSeven22 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]
  · exact ⟨by linarith only [h0, h1, _h2, h3, z], by linarith only [h0, h1, _h2, h3, z],
      by linarith only [h0, h1, _h2, h3, z], by linarith only [h0, h1, _h2, h3, z]⟩
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]

private theorem nodeSeven23 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exact nodeSeven24 s h0 h1 h2 h3 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]

private theorem nodeSeven27 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, _h2, h3, z]

private theorem nodeSeven31 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exact nodeSeven32 s h0 h1 h2 h3 z
  · exact nodeSeven24 s h0 (by linarith only [h0, h1, h2, h3, z]) h2 z (by linarith only [h0, h1, h2, h3, z])

private theorem nodeSeven36 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]

private theorem nodeSeven37 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]

private theorem nodeSeven40 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exact nodeSeven41 s h0 h1 h2 h3 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]

private theorem nodeSeven45 (s : InputSeven)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, _h1, h2, h3, z]

private theorem nodeSeven47 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exact ⟨by linarith only [h0, h1, h2, h3, z], by linarith only [h0, h1, h2, h3, z],
      by linarith only [h0, h1, h2, h3, z], by linarith only [h0, h1, h2, h3, z]⟩
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]

private theorem nodeSeven51 (s : InputSeven)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]

private theorem nodeSeven54 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]
  · exact nodeSeven55 s h0 h1 h2 h3 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, h3, z]

private theorem nodeSeven58 (s : InputSeven)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, h3, z]
  · exact ⟨by linarith only [_h0, h1, h2, h3, z], by linarith only [_h0, h1, h2, h3, z],
      by linarith only [_h0, h1, h2, h3, z], by linarith only [_h0, h1, h2, h3, z]⟩

private theorem nodeSeven59 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, h3, z]

private theorem nodeSeven3 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven4 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven5 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven6 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven9 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]

private theorem nodeSeven10 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact ⟨by linarith only [h0, h1, h2, z], by linarith only [h0, h1, h2, z],
      by linarith only [h0, h1, h2, z], by linarith only [h0, h1, h2, z]⟩

private theorem nodeSeven13 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven14 s h0 h1 h2 z

private theorem nodeSeven15 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven18 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven14 s h0 (by linarith only [h0, h1, h2, z]) z (by linarith only [h0, h1, h2, z])
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven21 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven22 s h0 h1 h2 z
  · exact nodeSeven23 s h0 h1 h2 z

private theorem nodeSeven25 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]

private theorem nodeSeven26 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven27 s h0 h1 h2 z
  · exact ⟨by linarith only [h0, h1, h2, z], by linarith only [h0, h1, h2, z],
      by linarith only [h0, h1, h2, z], by linarith only [h0, h1, h2, z]⟩
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven30 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven31 s h0 h1 h2 z

private theorem nodeSeven35 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven36 s h0 h1 h2 z
  · exact nodeSeven37 s h0 h1 h2 z

private theorem nodeSeven38 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, _h1, h2, z]

private theorem nodeSeven39 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven40 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven44 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven45 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven46 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven47 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven49 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 3+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven50 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 3+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven51 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]

private theorem nodeSeven53 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven54 s h0 h1 h2 z

private theorem nodeSeven56 (s : InputSeven)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, _h0, h1, h2, z]

private theorem nodeSeven57 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, h2, z]
  · exact nodeSeven58 s h0 h1 h2 z
  · exact nodeSeven59 s h0 h1 h2 z

private theorem nodeSeven2 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exact nodeSeven3 s h0 h1 z
  · exact nodeSeven5 s h0 h1 z

private theorem nodeSeven7 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven8 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exact nodeSeven9 s h0 h1 z
  · exact nodeSeven10 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven12 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exact nodeSeven13 s h0 h1 z
  · exact nodeSeven15 s h0 h1 z

private theorem nodeSeven16 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven17 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exact nodeSeven18 s h0 h1 z

private theorem nodeSeven20 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exact nodeSeven21 s h0 h1 z
  · exact nodeSeven25 s h0 h1 z
  · exact nodeSeven26 s h0 h1 z

private theorem nodeSeven28 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven26 s h0 z (by linarith only [h0, h1, z])
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven29 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exact nodeSeven30 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven34 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exact nodeSeven35 s h0 h1 z
  · exact nodeSeven38 s h0 h1 z
  · exact nodeSeven39 s h0 h1 z

private theorem nodeSeven43 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven44 s h0 h1 z
  · exact nodeSeven46 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven48 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven49 s h0 h1 z
  · exact nodeSeven50 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven52 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven53 s h0 h1 z
  · exact nodeSeven56 s h0 h1 z
  · exact nodeSeven57 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, h1, z]

private theorem nodeSeven1 (s : InputSeven)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exact nodeSeven2 s h0 z
  · exact nodeSeven7 s h0 z
  · exact nodeSeven8 s h0 z

private theorem nodeSeven11 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exact nodeSeven12 s h0 z
  · exact nodeSeven16 s h0 z
  · exact nodeSeven17 s h0 z

private theorem nodeSeven19 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven20 s h0 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exact nodeSeven28 s h0 z
  · exact nodeSeven29 s h0 z

private theorem nodeSeven33 (s : InputSeven)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven34 s h0 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]

private theorem nodeSeven42 (s : InputSeven)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    : HexagonEquations s.x := by
  have h := s.cover 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, h0, z]
  · exact nodeSeven43 s h0 z
  · exact nodeSeven48 s h0 z
  · exact nodeSeven52 s h0 z

private theorem nodeSeven0 (s : InputSeven)
    : HexagonEquations s.x := by
  have h := s.cover 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeSeven1 s z
  · exact nodeSeven11 s z
  · exact nodeSeven19 s z
  · exact nodeSeven33 s z
  · exact nodeSeven42 s z

theorem seven_ordered_hexagon (x : Fin 7 → ℝ) (hx : StrictMono x) (h : AllFiveCollide x) :
    HexagonEquations x :=
  nodeSeven0 ⟨x, hx (by decide : (0:Fin 7)<1), hx (by decide : (1:Fin 7)<2), hx (by decide : (2:Fin 7)<3), hx (by decide : (3:Fin 7)<4), hx (by decide : (4:Fin 7)<5), hx (by decide : (5:Fin 7)<6), h⟩

/-- The ordered points form a translate of zero and the opposite
rays with radii u, v and u+v. -/
theorem seven_ordered_hexagon_coordinates (x : Fin 7 → ℝ) (hx : StrictMono x)
    (h : AllFiveCollide x) :
    ∃ t u v : ℝ, 0<u ∧ u<v ∧
      x 0=t-u-v ∧ x 1=t-v ∧ x 2=t-u ∧ x 3=t ∧
      x 4=t+u ∧ x 5=t+v ∧ x 6=t+u+v := by
  obtain ⟨h0,h1,h2,h6⟩ := seven_ordered_hexagon x hx h
  refine ⟨x 3,x 4-x 3,x 5-x 3,sub_pos.mpr (hx (by decide : (3:Fin 7)<4)),
    sub_lt_sub_right (hx (by decide : (4:Fin 7)<5)) _, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> linarith

end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

private structure InputEight where
  x : Fin 8 → ℝ
  o0 : x 0<x 1
  o1 : x 1<x 2
  o2 : x 2<x 3
  o3 : x 3<x 4
  o4 : x 4<x 5
  o5 : x 5<x 6
  o6 : x 6<x 7
  cover : AllFiveCollide x

private theorem nodeEight23 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    (h4 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 3 5 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, h4, z]

private theorem nodeEight32 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (_h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (_h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, _h3, h4, z]

private theorem nodeEight33 (s : InputEight)
    (_h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (_h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (_h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h4 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, _h2, _h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, _h2, _h3, h4, z]

private theorem nodeEight42 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h4 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, h4, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, h4, z]

private theorem nodeEight5 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 7=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 3 5 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem nodeEight17 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (_h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem nodeEight21 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem nodeEight22 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact nodeEight23 s h0 h1 h2 h3 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem nodeEight26 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.cover 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, _h2, h3, z]

private theorem nodeEight27 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem nodeEight31 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact nodeEight32 s h0 h1 h2 h3 z
  · exact nodeEight33 s h0 h1 h2 h3 z

private theorem nodeEight37 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem nodeEight38 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h3 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, h3, z]

private theorem nodeEight41 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]
  · exact nodeEight42 s h0 h1 h2 h3 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, h3, z]

private theorem nodeEight46 (s : InputEight)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, _h1, h2, h3, z]

private theorem nodeEight48 (s : InputEight)
    (_h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    (h3 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, _h0, h1, h2, h3, z]

private theorem nodeEight3 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight4 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact nodeEight5 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight8 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (_h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 1+s.x 4)
    : False := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem nodeEight9 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight12 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight13 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    (h2 : s.x 1+s.x 6=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight16 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 2+s.x 5=s.x 3+s.x 4)
    : False := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact nodeEight17 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight20 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact nodeEight21 s h0 h1 h2 z
  · exact nodeEight22 s h0 h1 h2 z

private theorem nodeEight24 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem nodeEight25 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact nodeEight26 s h0 h1 h2 z
  · exact nodeEight27 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight30 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.cover 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact nodeEight31 s h0 h1 h2 z

private theorem nodeEight36 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact nodeEight37 s h0 h1 h2 z
  · exact nodeEight38 s h0 h1 h2 z

private theorem nodeEight39 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem nodeEight40 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h2 : s.x 1+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exact nodeEight41 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight45 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeEight46 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight47 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    (h2 : s.x 0+s.x 6=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeEight48 s h0 h1 h2 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight51 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (_h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 1+s.x 7=s.x 2+s.x 5)
    : False := by
  have h := s.cover 0 2 5 6 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, _h1, h2, z]

private theorem nodeEight52 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    (h2 : s.x 1+s.x 7=s.x 3+s.x 5)
    : False := by
  have h := s.cover 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, h2, z]

private theorem nodeEight2 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight3 s h0 h1 z
  · exact nodeEight4 s h0 h1 z

private theorem nodeEight6 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight7 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 4)
    : False := by
  have h := s.cover 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight8 s h0 h1 z
  · exact nodeEight9 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight11 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 1+s.x 3)
    : False := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight12 s h0 h1 z
  · exact nodeEight13 s h0 h1 z

private theorem nodeEight14 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight15 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight16 s h0 h1 z

private theorem nodeEight19 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight20 s h0 h1 z
  · exact nodeEight24 s h0 h1 z
  · exact nodeEight25 s h0 h1 z

private theorem nodeEight28 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 0+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeEight25 s h0 z (by linarith only [h0, h1, z])
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight29 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    (h1 : s.x 1+s.x 5=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight30 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight35 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight36 s h0 h1 z
  · exact nodeEight39 s h0 h1 z
  · exact nodeEight40 s h0 h1 z

private theorem nodeEight44 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 2+s.x 5)
    : False := by
  have h := s.cover 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeEight45 s h0 h1 z
  · exact nodeEight47 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight49 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 1+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.cover 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight50 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    (h1 : s.x 2+s.x 6=s.x 3+s.x 5)
    : False := by
  have h := s.cover 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]
  · exact nodeEight51 s h0 h1 z
  · exact nodeEight52 s h0 h1 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, h1, z]

private theorem nodeEight1 (s : InputEight)
    (h0 : s.x 0+s.x 3=s.x 1+s.x 2)
    : False := by
  have h := s.cover 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact nodeEight2 s h0 z
  · exact nodeEight6 s h0 z
  · exact nodeEight7 s h0 z

private theorem nodeEight10 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 2)
    : False := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact nodeEight11 s h0 z
  · exact nodeEight14 s h0 z
  · exact nodeEight15 s h0 z

private theorem nodeEight18 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 1+s.x 3)
    : False := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeEight19 s h0 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact nodeEight28 s h0 z
  · exact nodeEight29 s h0 z

private theorem nodeEight34 (s : InputEight)
    (h0 : s.x 0+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.cover 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeEight35 s h0 z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]

private theorem nodeEight43 (s : InputEight)
    (h0 : s.x 1+s.x 4=s.x 2+s.x 3)
    : False := by
  have h := s.cover 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exfalso; linarith only [s.o0, s.o1, s.o2, s.o3, s.o4, s.o5, s.o6, h0, z]
  · exact nodeEight44 s h0 z
  · exact nodeEight49 s h0 z
  · exact nodeEight50 s h0 z

private theorem nodeEight0 (s : InputEight)
    : False := by
  have h := s.cover 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  rcases h with z|z|z|z|z
  · exact nodeEight1 s z
  · exact nodeEight10 s z
  · exact nodeEight18 s z
  · exact nodeEight34 s z
  · exact nodeEight43 s z

theorem eight_ordered_extract (x : Fin 8 → ℝ) (hx : StrictMono x) :
    ∃ a b c d e : Fin 8, a<b ∧ b<c ∧ c<d ∧ d<e ∧ ¬CollisionFive x a b c d e := by
  by_contra! h
  exact nodeEight0 ⟨x, hx (by decide : (0:Fin 8)<1), hx (by decide : (1:Fin 8)<2), hx (by decide : (2:Fin 8)<3), hx (by decide : (3:Fin 8)<4), hx (by decide : (4:Fin 8)<5), hx (by decide : (5:Fin 8)<6), hx (by decide : (6:Fin 8)<7), h⟩

end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

/-- Label an ordered five-subset by its increasing indices. -/
def pickFive {n : ℕ} (a b c d e : Fin n) : Fin 5 → Fin n := ![a,b,c,d,e]

theorem strictMono_pickFive {n : ℕ} {a b c d e : Fin n} (hab : a<b) (hbc : b<c)
    (hcd : c<d) (hde : d<e) : StrictMono (pickFive a b c d e) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> assumption

/-- The entries have distinct equal-cardinality subset sums in the integers. -/
def IntegerAffinelyDissociated {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ s t : Finset (Fin n), s.card=t.card → (∑ i ∈ s, v i)=(∑ i ∈ t, v i) → s=t

theorem int_affine_iff_cast {n : ℕ} (v : Fin n → ℤ) :
    IntegerAffinelyDissociated v ↔ AffinelyDissociatedOn (fun i => (v i : ℝ)) := by
  constructor
  · intro h s t hcard hsum
    apply h s t hcard
    apply Int.cast_injective (α := ℝ)
    simpa only [Int.cast_sum] using hsum
  · intro h s t hcard hsum
    apply h s t hcard
    simpa only [Int.cast_sum] using congrArg (fun a : ℤ => (a : ℝ)) hsum

private theorem restrict_five {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {a b c d e : Fin n} (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hc : ¬ CollisionFive x a b c d e) :
    AffinelyDissociatedOn (x ∘ pickFive a b c d e) :=
  affine_five_of_no_collision _ (hx hab) (hx hbc) (hx hcd) (hx hde) hc

/-- Any eight integers include an ordered five-tuple with distinct
equal-cardinality subset sums. -/
theorem eight_integers_extract_five (S : Finset ℤ) (hS : S.card=8) :
    ∃ v : Fin 5 → ℤ, StrictMono v ∧ (∀ i, v i ∈ S) ∧ IntegerAffinelyDissociated v := by
  let z : Fin 8 → ℤ := S.orderEmbOfFin hS
  let x : Fin 8 → ℝ := fun i => (z i : ℝ)
  have hz : StrictMono z := (S.orderEmbOfFin hS).strictMono
  have hx : StrictMono x := by
    intro i j hij
    change (z i : ℝ) < (z j : ℝ)
    exact_mod_cast hz hij
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hc⟩ := eight_ordered_extract x hx
  refine ⟨z ∘ pickFive a b c d e,hz.comp (strictMono_pickFive hab hbc hcd hde),?_,?_⟩
  · intro i
    exact S.orderEmbOfFin_mem hS _
  · apply (int_affine_iff_cast _).mpr
    exact restrict_five hx hab hbc hcd hde hc

/-- A seven-element integer set with no affinely dissociated five-tuple
is precisely a translate of the three opposite pairs with radii u, v, u+v
and their center. -/
theorem seven_integers_hexagon (S : Finset ℤ) (hS : S.card=7)
    (hno : ∀ v : Fin 5 → ℤ, StrictMono v → (∀ i, v i ∈ S) → ¬ IntegerAffinelyDissociated v) :
    ∃ t u v : ℤ, 0<u ∧ u<v ∧ S={t-u-v,t-v,t-u,t,t+u,t+v,t+u+v} := by
  let z : Fin 7 → ℤ := S.orderEmbOfFin hS
  let x : Fin 7 → ℝ := fun i => (z i : ℝ)
  have hz : StrictMono z := (S.orderEmbOfFin hS).strictMono
  have hx : StrictMono x := by
    intro i j hij
    change (z i : ℝ) < (z j : ℝ)
    exact_mod_cast hz hij
  have cover : AllFiveCollide x := by
    intro a b c d e hab hbc hcd hde
    by_contra hc
    apply hno (z ∘ pickFive a b c d e) (hz.comp (strictMono_pickFive hab hbc hcd hde))
      (fun _ => S.orderEmbOfFin_mem hS _)
    apply (int_affine_iff_cast _).mpr
    exact restrict_five hx hab hbc hcd hde hc
  obtain ⟨h0,h1,h2,h6⟩ := seven_ordered_hexagon x hx cover
  dsimp [x] at h0 h1 h2 h6
  have e0 : z 0+z 6=2*z 3 := by exact_mod_cast h0
  have e1 : z 1+z 5=2*z 3 := by exact_mod_cast h1
  have e2 : z 2+z 4=2*z 3 := by exact_mod_cast h2
  have e6 : z 6+z 3=z 4+z 5 := by exact_mod_cast h6
  have whole : ({z 0,z 1,z 2,z 3,z 4,z 5,z 6} : Finset ℤ) = S := by
    have all : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
    have h := S.image_orderEmbOfFin_univ hS
    rw [all] at h
    simpa only [z, Finset.image_insert, Finset.image_singleton] using h
  refine ⟨z 3,z 4-z 3,z 5-z 3,sub_pos.mpr (hz (by decide : (3:Fin 7)<4)),
    sub_lt_sub_right (hz (by decide : (4:Fin 7)<5)) _,?_⟩
  calc
    S = {z 0,z 1,z 2,z 3,z 4,z 5,z 6} := whole.symm
    _ = _ := by
      rw [show z 3-(z 4-z 3)-(z 5-z 3)=z 0 by omega,
        show z 3-(z 5-z 3)=z 1 by omega,
        show z 3-(z 4-z 3)=z 2 by omega,
        show z 3+(z 4-z 3)=z 4 by omega,
        show z 3+(z 5-z 3)=z 5 by omega,
        show z 4+(z 5-z 3)=z 6 by omega]


end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

/-- Signed half-distances in increasing order for a hexagon with positive
successive radii r and r+d. -/
def hexagonalRadii (r d : ℤ) : Fin 7 → ℤ :=
  ![-(2*r+d), -(r+d), -r, 0, r, r+d, 2*r+d]

/-- Positive pair-differences meet, or restricted pair-sums meet after
adding the center difference to the upper half-radii. -/
def CrossClash (x y z p q t g : ℤ) : Prop :=
  y-x=q-p ∨
  y-x=t-p ∨
  y-x=t-q ∨
  z-x=q-p ∨
  z-x=t-p ∨
  z-x=t-q ∨
  z-y=q-p ∨
  z-y=t-p ∨
  z-y=t-q ∨
  x+y=p+q+g ∨
  x+y=p+t+g ∨
  x+y=q+t+g ∨
  x+z=p+q+g ∨
  x+z=p+t+g ∨
  x+z=q+t+g ∨
  y+z=p+q+g ∨
  y+z=p+t+g ∨
  y+z=q+t+g

private structure Parameters where
  r : ℤ
  d : ℤ
  u : ℤ
  e : ℤ
  g : ℤ
  hr : 0<r
  hd : 0<d
  hu : 0<u
  he : 0<e
  hg : 0<g
  odd : g%2=1
  blocked : ∀ i j k l m n : Fin 7, i < j → j < k → l < m → m < n →
    CrossClash (hexagonalRadii r d i) (hexagonalRadii r d j) (hexagonalRadii r d k)
      (hexagonalRadii u e l) (hexagonalRadii u e m) (hexagonalRadii u e n) g

private theorem clause0 (s : Parameters) :
    -2*s.r-s.d+2*s.u+s.e=0 ∨ -2*s.r-s.d+4*s.u+2*s.e=0 ∨ -4*s.r-2*s.d+2*s.u+s.e=0 ∨ -2*s.r-s.d+2*s.u+s.e-s.g=0 ∨ -2*s.r-s.d-s.g=0 ∨ -2*s.r-s.d-2*s.u-s.e-s.g=0 ∨ -2*s.u-s.e+s.g=0 ∨ -s.g=0 ∨ -2*s.u-s.e-s.g=0 ∨ -2*s.r-s.d-2*s.u-s.e+s.g=0 ∨ -2*s.r-s.d+s.g=0 ∨ -2*s.r-s.d+2*s.u+s.e+s.g=0 := by
  have h := s.blocked 0 3 6 0 3 6 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause1 (s : Parameters) :
    -2*s.r-s.d+s.u+s.e=0 ∨ -2*s.r-s.d+2*s.u+2*s.e=0 ∨ -4*s.r-2*s.d+s.u+s.e=0 ∨ -2*s.r-s.d+s.u+s.e-s.g=0 ∨ -2*s.r-s.d-s.g=0 ∨ -2*s.r-s.d-s.u-s.e-s.g=0 ∨ -s.u-s.e+s.g=0 ∨ -s.g=0 ∨ -s.u-s.e-s.g=0 ∨ -2*s.r-s.d-s.u-s.e+s.g=0 ∨ -2*s.r-s.d+s.g=0 ∨ -2*s.r-s.d+s.u+s.e+s.g=0 := by
  have h := s.blocked 0 3 6 1 3 5 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause2 (s : Parameters) :
    -2*s.r-s.d+s.u=0 ∨ -2*s.r-s.d+2*s.u=0 ∨ -4*s.r-2*s.d+s.u=0 ∨ -2*s.r-s.d+s.u-s.g=0 ∨ -2*s.r-s.d-s.g=0 ∨ -2*s.r-s.d-s.u-s.g=0 ∨ -s.u+s.g=0 ∨ -s.g=0 ∨ -s.u-s.g=0 ∨ -2*s.r-s.d-s.u+s.g=0 ∨ -2*s.r-s.d+s.g=0 ∨ -2*s.r-s.d+s.u+s.g=0 := by
  have h := s.blocked 0 3 6 2 3 4 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause3 (s : Parameters) :
    -s.r-s.d+2*s.u+s.e=0 ∨ -s.r-s.d+4*s.u+2*s.e=0 ∨ -2*s.r-2*s.d+2*s.u+s.e=0 ∨ -s.r-s.d+2*s.u+s.e-s.g=0 ∨ -s.r-s.d-s.g=0 ∨ -s.r-s.d-2*s.u-s.e-s.g=0 ∨ -2*s.u-s.e+s.g=0 ∨ -s.g=0 ∨ -2*s.u-s.e-s.g=0 ∨ -s.r-s.d-2*s.u-s.e+s.g=0 ∨ -s.r-s.d+s.g=0 ∨ -s.r-s.d+2*s.u+s.e+s.g=0 := by
  have h := s.blocked 1 3 5 0 3 6 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause4 (s : Parameters) :
    -s.r-s.d+s.u+s.e=0 ∨ -s.r-s.d+2*s.u+2*s.e=0 ∨ -2*s.r-2*s.d+s.u+s.e=0 ∨ -s.r-s.d+s.u+s.e-s.g=0 ∨ -s.r-s.d-s.g=0 ∨ -s.r-s.d-s.u-s.e-s.g=0 ∨ -s.u-s.e+s.g=0 ∨ -s.g=0 ∨ -s.u-s.e-s.g=0 ∨ -s.r-s.d-s.u-s.e+s.g=0 ∨ -s.r-s.d+s.g=0 ∨ -s.r-s.d+s.u+s.e+s.g=0 := by
  have h := s.blocked 1 3 5 1 3 5 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause5 (s : Parameters) :
    -s.r-s.d+s.u=0 ∨ -s.r-s.d+2*s.u=0 ∨ -2*s.r-2*s.d+s.u=0 ∨ -s.r-s.d+s.u-s.g=0 ∨ -s.r-s.d-s.g=0 ∨ -s.r-s.d-s.u-s.g=0 ∨ -s.u+s.g=0 ∨ -s.g=0 ∨ -s.u-s.g=0 ∨ -s.r-s.d-s.u+s.g=0 ∨ -s.r-s.d+s.g=0 ∨ -s.r-s.d+s.u+s.g=0 := by
  have h := s.blocked 1 3 5 2 3 4 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause6 (s : Parameters) :
    -s.r+2*s.u+s.e=0 ∨ -s.r+4*s.u+2*s.e=0 ∨ -2*s.r+2*s.u+s.e=0 ∨ -s.r+2*s.u+s.e-s.g=0 ∨ -s.r-s.g=0 ∨ -s.r-2*s.u-s.e-s.g=0 ∨ -2*s.u-s.e+s.g=0 ∨ -s.g=0 ∨ -2*s.u-s.e-s.g=0 ∨ -s.r-2*s.u-s.e+s.g=0 ∨ -s.r+s.g=0 ∨ -s.r+2*s.u+s.e+s.g=0 := by
  have h := s.blocked 2 3 4 0 3 6 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause7 (s : Parameters) :
    -s.r+s.u+s.e=0 ∨ -s.r+2*s.u+2*s.e=0 ∨ -2*s.r+s.u+s.e=0 ∨ -s.r+s.u+s.e-s.g=0 ∨ -s.r-s.g=0 ∨ -s.r-s.u-s.e-s.g=0 ∨ -s.u-s.e+s.g=0 ∨ -s.g=0 ∨ -s.u-s.e-s.g=0 ∨ -s.r-s.u-s.e+s.g=0 ∨ -s.r+s.g=0 ∨ -s.r+s.u+s.e+s.g=0 := by
  have h := s.blocked 2 3 4 1 3 5 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause8 (s : Parameters) :
    -s.r+s.u=0 ∨ -s.r+2*s.u=0 ∨ -2*s.r+s.u=0 ∨ -s.r+s.u-s.g=0 ∨ -s.r-s.g=0 ∨ -s.r-s.u-s.g=0 ∨ -s.u+s.g=0 ∨ -s.g=0 ∨ -s.u-s.g=0 ∨ -s.r-s.u+s.g=0 ∨ -s.r+s.g=0 ∨ -s.r+s.u+s.g=0 := by
  have h := s.blocked 2 3 4 2 3 4 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))

private theorem clause9 (s : Parameters) :
    -s.r+2*s.u+s.e=0 ∨ -s.r+4*s.u+2*s.e=0 ∨ -s.r-s.d+2*s.u+s.e=0 ∨ -s.r-s.d+4*s.u+2*s.e=0 ∨ -s.d+2*s.u+s.e=0 ∨ -s.d+4*s.u+2*s.e=0 ∨ -3*s.r-2*s.d+2*s.u+s.e-s.g=0 ∨ -3*s.r-2*s.d-s.g=0 ∨ -3*s.r-2*s.d-2*s.u-s.e-s.g=0 ∨ -3*s.r-s.d+2*s.u+s.e-s.g=0 ∨ -3*s.r-s.d-s.g=0 ∨ -3*s.r-s.d-2*s.u-s.e-s.g=0 ∨ -2*s.r-s.d+2*s.u+s.e-s.g=0 ∨ -2*s.r-s.d-s.g=0 ∨ -2*s.r-s.d-2*s.u-s.e-s.g=0 := by
  have h := s.blocked 0 1 2 0 3 6 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))

private theorem clause10 (s : Parameters) :
    -s.r+s.u+s.e=0 ∨ -s.r+2*s.u+2*s.e=0 ∨ -s.r-s.d+s.u+s.e=0 ∨ -s.r-s.d+2*s.u+2*s.e=0 ∨ -s.d+s.u+s.e=0 ∨ -s.d+2*s.u+2*s.e=0 ∨ -3*s.r-2*s.d+s.u+s.e-s.g=0 ∨ -3*s.r-2*s.d-s.g=0 ∨ -3*s.r-2*s.d-s.u-s.e-s.g=0 ∨ -3*s.r-s.d+s.u+s.e-s.g=0 ∨ -3*s.r-s.d-s.g=0 ∨ -3*s.r-s.d-s.u-s.e-s.g=0 ∨ -2*s.r-s.d+s.u+s.e-s.g=0 ∨ -2*s.r-s.d-s.g=0 ∨ -2*s.r-s.d-s.u-s.e-s.g=0 := by
  have h := s.blocked 0 1 2 1 3 5 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))

private theorem clause11 (s : Parameters) :
    -s.r+s.u=0 ∨ -s.r+2*s.u=0 ∨ -s.r-s.d+s.u=0 ∨ -s.r-s.d+2*s.u=0 ∨ -s.d+s.u=0 ∨ -s.d+2*s.u=0 ∨ -3*s.r-2*s.d+s.u-s.g=0 ∨ -3*s.r-2*s.d-s.g=0 ∨ -3*s.r-2*s.d-s.u-s.g=0 ∨ -3*s.r-s.d+s.u-s.g=0 ∨ -3*s.r-s.d-s.g=0 ∨ -3*s.r-s.d-s.u-s.g=0 ∨ -2*s.r-s.d+s.u-s.g=0 ∨ -2*s.r-s.d-s.g=0 ∨ -2*s.r-s.d-s.u-s.g=0 := by
  have h := s.blocked 0 1 2 2 3 4 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))

private theorem clause12 (s : Parameters) :
    -2*s.r-s.d+s.e=0 ∨ -2*s.r-s.d+s.u+s.e=0 ∨ -2*s.r-s.d+s.u=0 ∨ -4*s.r-2*s.d+s.e=0 ∨ -4*s.r-2*s.d+s.u+s.e=0 ∨ -4*s.r-2*s.d+s.u=0 ∨ -2*s.r-s.d-2*s.u-s.e-s.g=0 ∨ -2*s.r-s.d-3*s.u-s.e-s.g=0 ∨ -2*s.r-s.d-3*s.u-2*s.e-s.g=0 ∨ -2*s.u-s.e-s.g=0 ∨ -3*s.u-s.e-s.g=0 ∨ -3*s.u-2*s.e-s.g=0 ∨ -2*s.r-s.d+2*s.u+s.e+s.g=0 ∨ -2*s.r-s.d+3*s.u+s.e+s.g=0 ∨ -2*s.r-s.d+3*s.u+2*s.e+s.g=0 := by
  have h := s.blocked 0 3 6 4 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))

private theorem clause13 (s : Parameters) :
    -s.r-s.d+s.e=0 ∨ -s.r-s.d+s.u+s.e=0 ∨ -s.r-s.d+s.u=0 ∨ -2*s.r-2*s.d+s.e=0 ∨ -2*s.r-2*s.d+s.u+s.e=0 ∨ -2*s.r-2*s.d+s.u=0 ∨ -s.r-s.d-2*s.u-s.e-s.g=0 ∨ -s.r-s.d-3*s.u-s.e-s.g=0 ∨ -s.r-s.d-3*s.u-2*s.e-s.g=0 ∨ -2*s.u-s.e-s.g=0 ∨ -3*s.u-s.e-s.g=0 ∨ -3*s.u-2*s.e-s.g=0 ∨ -s.r-s.d+2*s.u+s.e+s.g=0 ∨ -s.r-s.d+3*s.u+s.e+s.g=0 ∨ -s.r-s.d+3*s.u+2*s.e+s.g=0 := by
  have h := s.blocked 1 3 5 4 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold CrossClash at h
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inl (by omega))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inl (by omega)))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · dsimp [hexagonalRadii] at z
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))

private theorem branch20 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -2*s.r+2*s.u+s.e=0)
    (h3 : -2*s.r-s.d+2*s.u+2*s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch32 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    (h2 : -s.r-s.d-s.u+s.g=0)
    (h3 : -s.r+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch33 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    (h2 : -s.r-s.d-s.u+s.g=0)
    (h3 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch36 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    (h2 : -s.r-s.d+s.u+s.g=0)
    (h3 : -2*s.r-2*s.d+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch39 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    (h2 : -s.r-s.d+s.u=0)
    (h3 : -s.r-s.d+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch40 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    (h2 : -s.r-s.d+s.u=0)
    (h3 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause7 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch42 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    (h3 : -2*s.r-2*s.d+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch43 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    (h3 : -s.r-s.d+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch44 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    (h3 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause4 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch48 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    (h3 : -s.r+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch49 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    (h3 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause4 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch3 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -2*s.r-s.d+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause9 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch4 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -2*s.r-s.d+4*s.u+2*s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch5 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -4*s.r-2*s.d+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch6 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -2*s.r-s.d+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause10 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch7 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -2*s.r-s.d+2*s.u+s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause13 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch10 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -s.r+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause9 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch11 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause9 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch12 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -s.r-2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause4 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch14 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -s.r+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause9 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch15 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause12 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch16 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -s.r-2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch19 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -2*s.r+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · exact branch20 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch21 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -s.u+s.g=0)
    (h2 : -s.r+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch25 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -2*s.r+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause12 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch26 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -s.r+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch27 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch28 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -s.r-2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch31 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    (h2 : -s.r-s.d-s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · exact branch32 s h0 h1 h2 z
  · omega
  · omega
  · exact branch33 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch34 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    (h2 : -s.r-s.d+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch35 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    (h2 : -s.r-s.d+s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · exact branch36 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch38 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    (h2 : -s.r-s.d+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · exact branch39 s h0 h1 h2 z
  · omega
  · omega
  · exact branch40 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch41 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · exact branch42 s h0 h1 h2 z
  · exact branch43 s h0 h1 h2 z
  · omega
  · omega
  · exact branch44 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch46 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -s.r-s.d+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch47 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · exact branch48 s h0 h1 h2 z
  · omega
  · omega
  · exact branch49 s h0 h1 h2 z
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch51 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -s.r-s.d+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch52 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -s.r-s.d+2*s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch59 (s : Parameters)
    (h0 : -s.u+s.g=0)
    (h1 : -2*s.r+2*s.u+s.e=0)
    (h2 : -2*s.r-s.d+2*s.u+2*s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch67 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+s.g=0)
    (h2 : -s.r-s.d+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch69 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -2*s.r-2*s.d+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch70 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -s.r-s.d+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch71 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    (h2 : -2*s.u-s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch75 (s : Parameters)
    (h0 : -s.r+s.g=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    (h2 : -2*s.r-2*s.d+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch2 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · exact branch3 s h0 h1 z
  · exact branch4 s h0 h1 z
  · exact branch5 s h0 h1 z
  · exact branch6 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch7 s h0 h1 z

private theorem branch8 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause5 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch9 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · exact branch10 s h0 h1 z
  · omega
  · omega
  · exact branch11 s h0 h1 z
  · omega
  · omega
  · exact branch12 s h0 h1 z
  · omega
  · omega

private theorem branch13 (s : Parameters)
    (h0 : -s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · exact branch14 s h0 h1 z
  · omega
  · omega
  · exact branch15 s h0 h1 z
  · omega
  · omega
  · exact branch16 s h0 h1 z
  · omega
  · omega

private theorem branch18 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · exact branch19 s h0 h1 z
  · exact branch21 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch22 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause5 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch23 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause5 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch24 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · exact branch25 s h0 h1 z
  · exact branch26 s h0 h1 z
  · omega
  · omega
  · exact branch27 s h0 h1 z
  · omega
  · omega
  · exact branch28 s h0 h1 z
  · omega
  · omega

private theorem branch30 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause5 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch31 s h0 h1 z
  · exact branch34 s h0 h1 z
  · exact branch35 s h0 h1 z

private theorem branch37 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d-s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause5 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · exact branch38 s h0 h1 z
  · exact branch41 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch45 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause5 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · exact branch46 s h0 h1 z
  · exact branch47 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch50 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause11 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · exact branch51 s h0 h1 z
  · exact branch52 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch54 (s : Parameters)
    (h0 : -s.r+s.u-s.g=0)
    (h1 : -s.r+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause2 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · exact branch35 s (by omega) z (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch51 s (by omega) z (by omega)

private theorem branch56 (s : Parameters)
    (h0 : -s.u+s.g=0)
    (h1 : -s.r+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch57 (s : Parameters)
    (h0 : -s.u+s.g=0)
    (h1 : -s.r+4*s.u+2*s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch58 (s : Parameters)
    (h0 : -s.u+s.g=0)
    (h1 : -2*s.r+2*s.u+s.e=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · exact branch59 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch60 (s : Parameters)
    (h0 : -s.u+s.g=0)
    (h1 : -s.r+2*s.u+s.e-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause1 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch61 (s : Parameters)
    (h0 : -s.u+s.g=0)
    (h1 : -s.r+2*s.u+s.e+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch63 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch64 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause5 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch34 s (by omega) h1 z
  · omega

private theorem branch65 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -4*s.r-2*s.d+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch66 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · exact branch67 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch68 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · exact branch69 s h0 h1 z
  · exact branch70 s h0 h1 z
  · omega
  · omega
  · exact branch71 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch73 (s : Parameters)
    (h0 : -s.r+s.g=0)
    (h1 : -2*s.r-s.d+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch74 (s : Parameters)
    (h0 : -s.r+s.g=0)
    (h1 : -2*s.r-s.d+2*s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · exact branch75 s h0 h1 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch76 (s : Parameters)
    (h0 : -s.r+s.g=0)
    (h1 : -4*s.r-2*s.d+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch77 (s : Parameters)
    (h0 : -s.r+s.g=0)
    (h1 : -2*s.r-s.d+s.u-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause0 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch78 (s : Parameters)
    (h0 : -s.r+s.g=0)
    (h1 : -2*s.r-s.d+s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause3 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch1 (s : Parameters)
    (h0 : -s.r+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause2 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch2 s h0 z
  · omega
  · omega
  · exact branch8 s h0 z
  · exact branch9 s h0 z
  · exact branch13 s h0 z

private theorem branch17 (s : Parameters)
    (h0 : -s.r+2*s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause2 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch18 s h0 z
  · omega
  · omega
  · exact branch22 s h0 z
  · exact branch23 s h0 z
  · exact branch24 s h0 z

private theorem branch29 (s : Parameters)
    (h0 : -2*s.r+s.u=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause2 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · exact branch30 s h0 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch37 s h0 z
  · exact branch45 s h0 z
  · exact branch50 s h0 z

private theorem branch53 (s : Parameters)
    (h0 : -s.r+s.u-s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch54 s h0 z
  · omega

private theorem branch55 (s : Parameters)
    (h0 : -s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause6 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · exact branch56 s h0 z
  · exact branch57 s h0 z
  · exact branch58 s h0 z
  · exact branch60 s h0 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch2 s (by omega) h0
  · exact branch61 s h0 z

private theorem branch62 (s : Parameters)
    (h0 : -s.r-s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause2 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · exact branch63 s h0 z
  · exact branch64 s h0 z
  · exact branch65 s h0 z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch66 s h0 z
  · exact branch68 s h0 z

private theorem branch72 (s : Parameters)
    (h0 : -s.r+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause2 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · exact branch73 s h0 z
  · exact branch74 s h0 z
  · exact branch76 s h0 z
  · exact branch77 s h0 z
  · omega
  · omega
  · exact branch2 s (by omega) z
  · omega
  · omega
  · omega
  · omega
  · exact branch78 s h0 z

private theorem branch79 (s : Parameters)
    (h0 : -s.r+s.u+s.g=0)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause2 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact branch18 s (by omega) z
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem branch0 (s : Parameters)
    : False := by
  have hr := s.hr
  have hd := s.hd
  have hu := s.hu
  have he := s.he
  have hg := s.hg
  have odd := s.odd
  have h := clause8 s
  rcases h with z | z | z | z | z | z | z | z | z | z | z | z
  · exact branch1 s z
  · exact branch17 s z
  · exact branch29 s z
  · exact branch53 s z
  · omega
  · omega
  · exact branch55 s z
  · omega
  · omega
  · exact branch62 s z
  · exact branch72 s z
  · exact branch79 s z

/-- Two integer hexagons with centers separated by a positive odd distance
admit three points each with disjoint positive differences and restricted sums.
The radii are twice r, r+d, 2r+d and twice u, u+e, 2u+e. -/
theorem opposite_hexagons_compatible (r d u e g : ℤ) (hr : 0<r) (hd : 0<d)
    (hu : 0<u) (he : 0<e) (hg : 0<g) (ho : g%2=1) :
    ∃ i j k l m n : Fin 7, i < j ∧ j < k ∧ l < m ∧ m < n ∧
      ¬ CrossClash (hexagonalRadii r d i) (hexagonalRadii r d j) (hexagonalRadii r d k)
        (hexagonalRadii u e l) (hexagonalRadii u e m) (hexagonalRadii u e n) g := by
  by_contra! allClash
  exact branch0 ⟨r,d,u,e,g,hr,hd,hu,he,hg,ho,allClash⟩


end Erdos963.OrderedAffine

#print axioms Erdos963.OrderedAffine.eight_integers_extract_five
#print axioms Erdos963.OrderedAffine.seven_integers_hexagon
#print axioms Erdos963.OrderedAffine.opposite_hexagons_compatible
