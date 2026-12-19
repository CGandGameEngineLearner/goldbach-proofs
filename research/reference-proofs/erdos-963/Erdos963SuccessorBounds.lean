import SuccessorRepresentation
import CommonTripleIntersections
import IntegerBinaryFibers

/-! Quantitative successor-class bounds for Erdős problem 963, including a
    partition of the original successor set after dividing the first class
    into two nonempty integer congruence classes. -/

/-! Two members of the opposite residue class place the whole successor
    class in the common three-sum intersection of the base class. -/

namespace Erdos963.Successor

open Erdos963.CommonTriples

/-- Affine dissociation in the equal-cardinality subset formulation excludes
    the single potentially colliding pair partition on increasing labels. -/
theorem outer_ne_of_affine {p q s t : ℤ} (h : CommonTriples.AffineQuad p q s t) :
    p+t≠q+s := by
  intro he
  have wrong := h ({0,3} : Finset (Fin 4)) {1,2} (by decide) (by
    norm_num [Finset.sum_insert]; exact he)
  exact (by decide : ({0,3} : Finset (Fin 4))≠{1,2}) wrong

/-- Actual finite input classes, two or more opposite values, and absence of an
    ordinary independent six-set imply membership in every affine triple-sum set. -/
theorem successors_are_common {W S Y Z : Finset ℤ} {r : ℤ} (h : Classes W S Z r)
    (hY : Y⊆W) (hrY : ∀ y∈Y, 16∣y-9*r) (hcard : 2≤Y.card) :
    ∀ z∈Z, CommonTriples.IsCommonTo S z := by
  obtain ⟨y,y',hy,hy',hne⟩ := Finset.one_lt_card_iff.mp (show 1<Y.card by omega)
  intro z hz p hp q hq s hs t ht hpq hqs hst hA
  exact two_opposite_cover h (hY hy) (hrY _ hy) (hY hy') (hrY _ hy') hne
    hp hq hs ht hpq hqs hst (outer_ne_of_affine hA) hz

/-- The complete successor bounds for base classes of size five, six and seven. -/
theorem successor_bounds {W S Y Z : Finset ℤ} {r : ℤ} (h : Classes W S Z r)
    (hY : Y⊆W) (hrY : ∀ y∈Y, 16∣y-9*r) (hcard : 2≤Y.card) :
    (5≤S.card → Z.card≤3) ∧ (6≤S.card → Z.card≤2) ∧ (7≤S.card → Z=∅) := by
  have common := successors_are_common h hY hrY hcard
  exact ⟨fun hs => card_le_three_of_five S Z hs common,
    fun hs => card_le_two_of_six S Z hs common,
    fun hs => eq_empty_of_seven S Z hs common⟩

/-- The six-point common-triple intersection is already empty. -/
theorem successor_empty_of_six {W S Y Z : Finset ℤ} {r : ℤ} (h : Classes W S Z r)
    (hY : Y⊆W) (hrY : ∀ y∈Y, 16∣y-9*r) (hcard : 2≤Y.card) (hs : 6≤S.card) : Z=∅ :=
  eq_empty_of_six S Z hs (successors_are_common h hY hrY hcard)

#print axioms outer_ne_of_affine
#print axioms successors_are_common
#print axioms successor_bounds
#print axioms successor_empty_of_six

end Erdos963.Successor

/-! Splitting a single occupied class at its first nonconstant binary digit
    partitions the next class into two common-triple intersections. -/

open Erdos963AdjacentHexagon

namespace Erdos963.Successor

private theorem sum_zero_mod16 {p q s t y z r i j k l m n : ℤ}
    (hr : IsCoprime (16 : ℤ) r) (hp : 16 ∣ p-r) (hq : 16 ∣ q-r) (hs : 16 ∣ s-r)
    (ht : 16 ∣ t-r) (hy : 16 ∣ y-r) (hz : 16 ∣ z-3*r) (hi : Sign i) (hj : Sign j)
    (hk : Sign k) (hl : Sign l) (hm : Sign m) (hn : Sign n)
    (he : i*p+j*q+k*s+l*t+m*y+n*z=0) : i+j+k+l+m+3*n=0 := by
  obtain ⟨p',hp'⟩ := hp
  obtain ⟨q',hq'⟩ := hq
  obtain ⟨s',hs'⟩ := hs
  obtain ⟨t',ht'⟩ := ht
  obtain ⟨y',hy'⟩ := hy
  obtain ⟨z',hz'⟩ := hz
  have hd : (16 : ℤ) ∣ i+j+k+l+m+3*n := by
    apply cancel16 hr
    refine ⟨-(i*p'+j*q'+k*s'+l*t'+m*y'+n*z'),?_⟩
    linear_combination he - i*hp' - j*hq' - k*hs' - l*ht' - m*hy' - n*hz'
  obtain ⟨v,hv⟩ := hd
  have range {v : ℤ} (hv : Sign v) : -1 ≤ v ∧ v ≤ 1 := by
    rcases hv with rfl|rfl|rfl <;> decide
  obtain ⟨hi₀,hi₁⟩ := range hi
  obtain ⟨hj₀,hj₁⟩ := range hj
  obtain ⟨hk₀,hk₁⟩ := range hk
  obtain ⟨hl₀,hl₁⟩ := range hl
  obtain ⟨hm₀,hm₁⟩ := range hm
  obtain ⟨hn₀,hn₁⟩ := range hn
  have bound : -8 ≤ i+j+k+l+m+3*n ∧ i+j+k+l+m+3*n ≤ 8 := by omega
  omega

private theorem binary_residue {p q s t y z a g i j k l m n : ℤ}
    (hp : 2*g ∣ p-a) (hq : 2*g ∣ q-a) (hs : 2*g ∣ s-a) (ht : 2*g ∣ t-a)
    (hy : 2*g ∣ y-(a+g)) (hzero : i+j+k+l+m+3*n=0)
    (he : i*p+j*q+k*s+l*t+m*y+n*z=0) : 2*g ∣ m*g+n*(z-3*a) := by
  obtain ⟨p',hp'⟩ := hp
  obtain ⟨q',hq'⟩ := hq
  obtain ⟨s',hs'⟩ := hs
  obtain ⟨t',ht'⟩ := ht
  obtain ⟨y',hy'⟩ := hy
  refine ⟨-(i*p'+j*q'+k*s'+l*t'+m*y'),?_⟩
  linear_combination he - i*hp' - j*hq' - k*hs' - l*ht' - m*hy' - a*hzero

private theorem coefficient_zero {a g z m n : ℤ} (hg : g≠0) (hm : Sign m) (hn : Sign n)
    (hd : 2*g ∣ m*g+n*(z-3*a)) (hnz : ¬2*g ∣ z-(3*a+g)) : m=0 := by
  obtain ⟨v,hv⟩ := hd
  by_cases h₀ : n=0
  · rw [h₀] at hv
    have he : (m-2*v)*g=0 := by linear_combination hv
    have := (mul_eq_zero.mp he).resolve_right hg
    unfold Sign at hm
    omega
  by_contra hne
  have hms : m= -1 ∨ m=1 := by unfold Sign at hm; omega
  have hns : n= -1 ∨ n=1 := by unfold Sign at hn; omega
  apply hnz
  rcases hms with rfl|rfl <;> rcases hns with rfl|rfl
  · exact ⟨-v-1,by linear_combination -hv⟩
  · exact ⟨v,by linear_combination hv⟩
  · exact ⟨-v,by linear_combination -hv⟩
  · exact ⟨v-1,by linear_combination hv⟩

/-- Any successor outside the one exceptional fine residue is a triple sum
    of the four points on the same side of the binary split. -/
theorem binary_successor_value {p q s t y z r a g : ℤ} (hg : g≠0) (hr : IsCoprime (16 : ℤ) r)
    (hp : 16∣p-r) (hq : 16∣q-r) (hs : 16∣s-r) (ht : 16∣t-r) (hy : 16∣y-r) (hz : 16∣z-3*r)
    (hp' : 2*g∣p-a) (hq' : 2*g∣q-a) (hs' : 2*g∣s-a) (ht' : 2*g∣t-a) (hy' : 2*g∣y-(a+g))
    (hquad : Erdos963AdjacentHexagon.AffineQuad p q s t) (hno : ¬SixFree p q s t y z) :
    TripleValue p q s t z ∨ 2*g∣z-(3*a+g) := by
  by_contra! hbad
  apply hno
  intro i j k l m n hi hj hk hl hm hn he
  have hzero := sum_zero_mod16 hr hp hq hs ht hy hz hi hj hk hl hm hn he
  have hm' := coefficient_zero hg hm hn (binary_residue hp' hq' hs' ht' hy' hzero he) hbad.2
  subst m
  rcases hn with rfl|rfl|rfl
  · exfalso
    apply hbad.1
    unfold TripleValue
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
      norm_num at hzero <;> norm_num at he <;> omega
  · obtain ⟨hi',hj',hk',hl'⟩ := hquad i j k l hi hj hk hl (by simpa using hzero) (by simpa using he)
    exact ⟨hi',hj',hk',hl',rfl,rfl⟩
  · exfalso
    apply hbad.1
    unfold TripleValue
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
      norm_num at hzero <;> norm_num at he <;> omega

/-- The two sides of the first nonconstant binary digit inside one coarse class. -/
structure BinaryClasses (W X Y Z : Finset ℤ) (r a g : ℤ) : Prop where
  coarse : Classes W (X∪Y) Z r
  width_ne : g≠0
  first : ∀ x∈X, 2*g∣x-a
  second : ∀ y∈Y, 2*g∣y-(a+g)

theorem BinaryClasses.swap {W X Y Z : Finset ℤ} {r a g : ℤ} (h : BinaryClasses W X Y Z r a g) :
    BinaryClasses W Y X Z r (a+g) g := by
  refine ⟨by simpa only [Finset.union_comm Y X] using h.coarse,h.width_ne,h.second,?_⟩
  intro x hx
  obtain ⟨v,hv⟩ := h.first x hx
  exact ⟨v-1,by linear_combination hv⟩

private theorem before_exception {W X Y Z : Finset ℤ} {r a g z : ℤ}
    (h : BinaryClasses W X Y Z r a g) (hY : Y.Nonempty) (hz : z∈Z)
    (hn : ¬2*g ∣ z-(3*a+g)) : CommonTriples.IsCommonTo X z := by
  obtain ⟨y,hy⟩ := hY
  intro p hp q hq s hs t ht hpq hqs hst hA
  have hp' : p∈X∪Y := Finset.mem_union_left _ hp
  have hq' : q∈X∪Y := Finset.mem_union_left _ hq
  have hs' : s∈X∪Y := Finset.mem_union_left _ hs
  have ht' : t∈X∪Y := Finset.mem_union_left _ ht
  have hy' : y∈X∪Y := Finset.mem_union_right _ hy
  have hno := avoids_tuple h.coarse.avoids (h.coarse.base_subset hp') (h.coarse.base_subset hq')
    (h.coarse.base_subset hs') (h.coarse.base_subset ht') (h.coarse.base_subset hy') (h.coarse.successor_subset hz)
  exact (binary_successor_value h.width_ne h.coarse.unit (h.coarse.base_residue _ hp')
    (h.coarse.base_residue _ hq') (h.coarse.base_residue _ hs') (h.coarse.base_residue _ ht')
    (h.coarse.base_residue _ hy') (h.coarse.successor_residue _ hz) (h.first _ hp) (h.first _ hq)
    (h.first _ hs) (h.first _ ht) (h.second _ hy)
    (ordered_quad hpq hqs hst (outer_ne_of_affine hA)) hno).resolve_right hn

/-- Splitting the successor set by a single congruence gives two disjoint
    parts, each lying in the common triple sums of its corresponding fiber. -/
theorem binary_successor_partition {W X Y Z : Finset ℤ} {r a g : ℤ}
    (h : BinaryClasses W X Y Z r a g) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ U V : Finset ℤ, Disjoint U V ∧ U∪V=Z ∧
      (∀ z∈U, CommonTriples.IsCommonTo X z) ∧ (∀ z∈V, CommonTriples.IsCommonTo Y z) := by
  classical
  let U := Z.filter (fun z => ¬2*g∣z-(3*a+g))
  let V := Z.filter (fun z => 2*g∣z-(3*a+g))
  refine ⟨U,V,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hu hv
    exact (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  · ext z
    by_cases hz : 2*g∣z-(3*a+g) <;> simp [U,V,hz]
  · intro z hu
    obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hu
    exact before_exception h hY hz hn
  · intro z hv
    obtain ⟨hz,v,hv⟩ := Finset.mem_filter.mp hv
    apply before_exception h.swap hX hz
    rintro ⟨w,hw⟩
    have he : (3-2*(v-w))*g=0 := by linear_combination hv - hw
    have := (mul_eq_zero.mp he).resolve_right h.width_ne
    omega

/-- Quantitative consequence of the partition and the sharp common-sum
    bounds at cardinalities five and six. -/
theorem binary_successor_count {W X Y Z : Finset ℤ} {r a g : ℤ}
    (h : BinaryClasses W X Y Z r a g) (hX : 5≤X.card) (hY : 5≤Y.card) :
    Z.card ≤ (if X.card=5 then 3 else 0) + (if Y.card=5 then 3 else 0) := by
  obtain ⟨U,V,hd,he,hU,hV⟩ := binary_successor_partition h
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have bound (S A : Finset ℤ) (hs : 5≤S.card) (hA : ∀ z∈A, CommonTriples.IsCommonTo S z) :
      A.card ≤ if S.card=5 then 3 else 0 := by
    by_cases h5 : S.card=5
    · simpa [h5] using CommonTriples.card_le_three_of_five S A hs hA
    · simp [h5,CommonTriples.eq_empty_of_six S A (by omega) hA]
  rw [← he,Finset.card_union_of_disjoint hd]
  exact Nat.add_le_add (bound X U hX hU) (bound Y V hY hV)

#print axioms binary_successor_value
#print axioms binary_successor_partition
#print axioms binary_successor_count

end Erdos963.Successor

/-! Every nontrivial finite integer base class has the binary split required
    by the successor theorem. The gcd of its differences gives a direct construction. -/

namespace Erdos963.Successor

/-- The gcd of all differences from one base point has a nonzero multiple of
    odd quotient among the differences. This separates the set into two fibers. -/
theorem exists_binary_classes {W A Z : Finset ℤ} {r : ℤ} (h : Classes W A Z r) (hA : 2≤A.card) :
    ∃ (X Y : Finset ℤ) (a g : ℤ), X∪Y=A ∧ Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      Y.card≤X.card ∧ BinaryClasses W X Y Z r a g := by
  obtain ⟨X,Y,a,g,hXY,hd,hX,hY,hyx,hg,hfirst,hsecond⟩ :=
    Erdos963.IntegerSplit.exists_binary_fibers hA
  exact ⟨X,Y,a,g,hXY,hd,hX,hY,hyx,hXY ▸ h,hg,hfirst,hsecond⟩

/-- Starting with the original two occupied classes, select the nonempty
    binary fibers and partition all successors into their two common-sum sets. -/
theorem exists_binary_successor_partition {W A Z : Finset ℤ} {r : ℤ}
    (h : Classes W A Z r) (hA : 2≤A.card) :
    ∃ X Y U V : Finset ℤ, X∪Y=A ∧ Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      Y.card≤X.card ∧ U∪V=Z ∧ Disjoint U V ∧ (∀ z∈U, CommonTriples.IsCommonTo X z) ∧
      (∀ z∈V, CommonTriples.IsCommonTo Y z) ∧
      (5≤Y.card → Z.card ≤ (if X.card=5 then 3 else 0) + (if Y.card=5 then 3 else 0)) := by
  obtain ⟨X,Y,a,g,he,hd,hX,hY,hyx,hb⟩ := exists_binary_classes h hA
  obtain ⟨U,V,hd',he',hu,hv⟩ := binary_successor_partition hb hX hY
  exact ⟨X,Y,U,V,he,hd,hX,hY,hyx,he',hd',hu,hv,fun h5 => binary_successor_count hb (h5.trans hyx) h5⟩

#print axioms exists_binary_classes
#print axioms exists_binary_successor_partition

end Erdos963.Successor
