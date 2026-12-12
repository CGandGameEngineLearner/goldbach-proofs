import Erdos963AdjacentClasses

/-! Successor representatives for four points in one signed residue class and
    one point in its opposite class modulo sixteen. -/

open Erdos963AdjacentHexagon

namespace Erdos963.Successor

def TripleValue (p q s t z : ℤ) : Prop :=
  z=p+q+s ∨ z=p+q+t ∨ z=p+s+t ∨ z=q+s+t

def AvoidsSix (W : Finset ℤ) : Prop :=
  ∀ D ⊆ W, D.card=6 → ¬AddDissociated (D : Set ℤ)

theorem avoids_tuple {W : Finset ℤ} (h : AvoidsSix W) {p q s t y z : ℤ}
    (hp : p∈W) (hq : q∈W) (hs : s∈W) (ht : t∈W) (hy : y∈W) (hz : z∈W) :
    ¬SixFree p q s t y z := by
  classical
  intro hf
  obtain ⟨hc,hd⟩ := hf.finset
  apply h (Finset.univ.image (sixLetters p q s t y z)) _ hc hd
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  fin_cases i <;> assumption

/-- On a strictly increasing four-tuple a nontrivial balanced relation must
    equate the outer pair to the inner pair. -/
theorem ordered_quad {p q s t : ℤ} (hp : p<q) (hq : q<s) (hs : s<t)
    (hn : p+t≠q+s) : Erdos963AdjacentHexagon.AffineQuad p q s t := by
  intro i j k l hi hj hk hl hbal hsum
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    norm_num at hbal <;> norm_num at hsum <;> norm_num <;> omega

private def digit (x : Fin 3) : ℤ := (x.val : ℤ)-1

private def pattern (i j k l m n : ℤ) : Prop :=
  (16 : ℤ) ∣ i+j+k+l+9*m+3*n →
    (m=0 ∧ n=0 ∧ i+j+k+l=0) ∨ ((n= -1 ∨ n=1) ∧
      ((m=0 ∧ ((i=0 ∧ j= -n ∧ k= -n ∧ l= -n) ∨
        (i= -n ∧ j=0 ∧ k= -n ∧ l= -n) ∨ (i= -n ∧ j= -n ∧ k=0 ∧ l= -n) ∨
        (i= -n ∧ j= -n ∧ k= -n ∧ l=0))) ∨
      (m=n ∧ i=n ∧ j=n ∧ k=n ∧ l=n)))

private instance (i j k l m n : ℤ) : Decidable (pattern i j k l m n) := by
  unfold pattern
  infer_instance

set_option maxRecDepth 10000 in
private theorem congruences : ∀ i j k l m n : Fin 3,
    pattern (digit i) (digit j) (digit k) (digit l) (digit m) (digit n) := by decide +kernel

private theorem encode {z : ℤ} (h : Sign z) : ∃ k : Fin 3, digit k=z := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem classify {i j k l m n : ℤ} (hi : Sign i) (hj : Sign j) (hk : Sign k)
    (hl : Sign l) (hm : Sign m) (hn : Sign n) : pattern i j k l m n := by
  obtain ⟨i',rfl⟩ := encode hi
  obtain ⟨j',rfl⟩ := encode hj
  obtain ⟨k',rfl⟩ := encode hk
  obtain ⟨l',rfl⟩ := encode hl
  obtain ⟨m',rfl⟩ := encode hm
  obtain ⟨n',rfl⟩ := encode hn
  exact congruences i' j' k' l' m' n'

private theorem reduce {p q s t y z r i j k l m n : ℤ} (hr : IsCoprime (16 : ℤ) r)
    (hp : 16 ∣ p-r) (hq : 16 ∣ q-r) (hs : 16 ∣ s-r) (ht : 16 ∣ t-r)
    (hy : 16 ∣ y-9*r) (hz : 16 ∣ z-3*r) (he : i*p+j*q+k*s+l*t+m*y+n*z=0) :
    16 ∣ i+j+k+l+9*m+3*n := by
  obtain ⟨p',hp'⟩ := hp
  obtain ⟨q',hq'⟩ := hq
  obtain ⟨s',hs'⟩ := hs
  obtain ⟨t',ht'⟩ := ht
  obtain ⟨y',hy'⟩ := hy
  obtain ⟨z',hz'⟩ := hz
  apply cancel16 hr
  refine ⟨-(i*p'+j*q'+k*s'+l*t'+m*y'+n*z'),?_⟩
  linear_combination he - i*hp' - j*hq' - k*hs' - l*ht' - m*hy' - n*hz'

/-- One point of the opposite class leaves four triple sums and one exception. -/
theorem successor_value {p q s t y z r : ℤ} (hr : IsCoprime (16 : ℤ) r)
    (hp : 16 ∣ p-r) (hq : 16 ∣ q-r) (hs : 16 ∣ s-r) (ht : 16 ∣ t-r)
    (hy : 16 ∣ y-9*r) (hz : 16 ∣ z-3*r) (hquad : Erdos963AdjacentHexagon.AffineQuad p q s t)
    (hno : ¬SixFree p q s t y z) : TripleValue p q s t z ∨ z= -(p+q+s+t)-y := by
  by_contra! hn
  apply hno
  intro i j k l m n hi hj hk hl hm hn' he
  obtain hzero|hrest := classify hi hj hk hl hm hn' (reduce hr hp hq hs ht hy hz he)
  · obtain ⟨rfl,rfl,hbal⟩ := hzero
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hquad i j k l hi hj hk hl hbal (by simpa using he)
    exact ⟨h₁,h₂,h₃,h₄,rfl,rfl⟩
  · obtain ⟨hn',htype⟩ := hrest
    exfalso
    rcases hn' with rfl|rfl <;>
      rcases htype with ⟨rfl,hcases⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
    all_goals first
      | (rcases hcases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
          ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
          apply hn.1 <;> unfold TripleValue <;> norm_num at he <;> omega)
      | (apply hn.2; norm_num at he; omega)

/-- Two distinct opposite representatives cannot both realize the exceptional value. -/
theorem two_opposite_values {p q s t y y' z r : ℤ} (hr : IsCoprime (16 : ℤ) r)
    (hp : 16 ∣ p-r) (hq : 16 ∣ q-r) (hs : 16 ∣ s-r) (ht : 16 ∣ t-r)
    (hy : 16 ∣ y-9*r) (hy' : 16 ∣ y'-9*r) (hyy : y≠y') (hz : 16 ∣ z-3*r)
    (hquad : Erdos963AdjacentHexagon.AffineQuad p q s t)
    (h₁ : ¬SixFree p q s t y z) (h₂ : ¬SixFree p q s t y' z) : TripleValue p q s t z := by
  rcases successor_value hr hp hq hs ht hy hz hquad h₁ with h|h
  · exact h
  rcases successor_value hr hp hq hs ht hy' hz hquad h₂ with h'|h'
  · exact h'
  omega

/-- An ambient set without a six-element solution and two specified signed
    residue classes modulo sixteen. -/
structure Classes (W S Z : Finset ℤ) (r : ℤ) : Prop where
  avoids : AvoidsSix W
  base_subset : S⊆W
  successor_subset : Z⊆W
  unit : IsCoprime (16 : ℤ) r
  base_residue : ∀ p ∈ S, 16 ∣ p-r
  successor_residue : ∀ z ∈ Z, 16 ∣ z-3*r

/-- The successor class fits the five candidates of any one specified
    increasing quadruple as soon as there is an opposite representative. -/
theorem single_opposite_cover {W S Z : Finset ℤ} {r y : ℤ} (h : Classes W S Z r)
    (hy : y∈W) (hyr : 16 ∣ y-9*r) {p q s t : ℤ}
    (hp : p∈S) (hq : q∈S) (hs : s∈S) (ht : t∈S)
    (hpq : p<q) (hqs : q<s) (hst : s<t) (hn : p+t≠q+s) :
    ∀ z∈Z, TripleValue p q s t z ∨ z= -(p+q+s+t)-y := by
  intro z hz
  apply successor_value h.unit (h.base_residue _ hp) (h.base_residue _ hq)
    (h.base_residue _ hs) (h.base_residue _ ht) hyr (h.successor_residue _ hz)
    (ordered_quad hpq hqs hst hn)
  exact avoids_tuple h.avoids (h.base_subset hp) (h.base_subset hq) (h.base_subset hs)
    (h.base_subset ht) hy (h.successor_subset hz)

/-- Two opposite representatives force every successor value into the triple
    sums of each increasing nonparallelogram quadruple from the base class. -/
theorem two_opposite_cover {W S Z : Finset ℤ} {r y y' : ℤ} (h : Classes W S Z r)
    (hy : y∈W) (hyr : 16 ∣ y-9*r) (hy' : y'∈W) (hyr' : 16 ∣ y'-9*r) (hyy : y≠y')
    {p q s t : ℤ} (hp : p∈S) (hq : q∈S) (hs : s∈S) (ht : t∈S)
    (hpq : p<q) (hqs : q<s) (hst : s<t) (hn : p+t≠q+s) {z : ℤ} (hz : z∈Z) :
    TripleValue p q s t z := by
  rcases single_opposite_cover h hy hyr hp hq hs ht hpq hqs hst hn z hz with he|he
  · exact he
  rcases single_opposite_cover h hy' hyr' hp hq hs ht hpq hqs hst hn z hz with he'|he'
  · exact he'
  omega

#print axioms avoids_tuple
#print axioms successor_value
#print axioms two_opposite_values
#print axioms single_opposite_cover
#print axioms two_opposite_cover

end Erdos963.Successor
