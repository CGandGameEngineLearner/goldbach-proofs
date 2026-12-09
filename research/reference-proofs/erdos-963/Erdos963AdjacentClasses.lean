import ShortRelationTransfer

/-! Reference lemmas for Erdős problem 963. The signed-residue obstructions
    use the checked labelled-subset-sum bridge from `ShortRelationTransfer`.
    The last section classifies the seventeen-point occupancy profiles given
    the numerical inequalities proved in the companion mathematical argument. -/

/-! The positive balanced differences needed by two adjacent classes modulo sixteen. -/

namespace Erdos963AdjacentHexagon

abbrev Sign (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

def BalancedValue (x y z w v : ℤ) : Prop :=
  ∃ i j k l : ℤ, Sign i ∧ Sign j ∧ Sign k ∧ Sign l ∧
    i+j+k+l = 0 ∧ i*x+j*y+k*z+l*w = v

/-- The possible coefficient totals on two and four adjacent signed residue classes. -/
theorem residue_balance {i j : ℤ} (hi : -2 ≤ i ∧ i ≤ 2) (hj : -4 ≤ j ∧ j ≤ 4)
    (h : (16 : ℤ) ∣ i+3*j) : i=0 ∧ j=0 := by
  obtain ⟨k,hk⟩ := h
  have hz : k=0 := by omega
  subst k
  rcases lt_trichotomy j 0 with hn|he|hp <;> omega

private theorem first_values {a b t v : ℤ} (ha : 0 < a) (hab : a < b) (hv : 0 < v)
    (h : BalancedValue (t-a) t (t+a) (t+a+b) v) :
    v=a ∨ v=b ∨ v=a+b ∨ v=2*a+b ∨ v=b-a ∨ v=2*a ∨ v=3*a+b := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,hbal,hval⟩ := h
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    norm_num at hbal <;> norm_num at hval <;> omega

private theorem second_values {a b t v : ℤ} (ha : 0 < a) (hab : a < b) (hv : 0 < v)
    (h : BalancedValue (t-a-b) t (t+a) (t+a+b) v) :
    v=a ∨ v=b ∨ v=a+b ∨ v=2*a+b ∨ v=a+2*b ∨ v=2*a+2*b ∨ v=3*a+2*b := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,hbal,hval⟩ := h
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    norm_num at hbal <;> norm_num at hval <;> omega

/-- Distinct positive gaps admitted by both selected quads belong to these five values. -/
theorem common_gap {a b t v : ℤ} (ha : 0 < a) (hab : a < b) (hv : 0 < v)
    (h₁ : BalancedValue (t-a) t (t+a) (t+a+b) v)
    (h₂ : BalancedValue (t-a-b) t (t+a) (t+a+b) v) :
    v=a ∨ v=b ∨ v=a+b ∨ v=2*a+b ∨ v=3*a+b := by
  have h := first_values ha hab hv h₁
  have h' := second_values ha hab hv h₂
  omega

/-- Among six distinct positive differences at least one is forbidden for a chosen quad. -/
theorem exists_missing_gap {a b t : ℤ} (ha : 0 < a) (hab : a < b)
    (g : Fin 6 → ℤ) (hinj : Function.Injective g) (hpos : ∀ i, 0 < g i) :
    ∃ i, ¬ (BalancedValue (t-a) t (t+a) (t+a+b) (g i) ∧
      BalancedValue (t-a-b) t (t+a) (t+a+b) (g i)) := by
  classical
  by_contra! h
  let allowed : Fin 5 → ℤ := ![a,b,a+b,2*a+b,3*a+b]
  have cover : Finset.univ.image g ⊆ Finset.univ.image allowed := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have hc := common_gap ha hab (hpos i) (h i).1 (h i).2
    rcases hc with h0|h1|h2|h3|h4
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,h0.symm⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,h1.symm⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,h2.symm⟩
    · exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,h3.symm⟩
    · exact Finset.mem_image.mpr ⟨4,Finset.mem_univ _,h4.symm⟩
  have hc := (Finset.card_le_card cover).trans Finset.card_image_le
  have impossible : (6 : ℕ) ≤ 5 := by
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] using hc
  omega

#print axioms residue_balance
#print axioms common_gap
#print axioms exists_missing_gap

end Erdos963AdjacentHexagon

/-! Three-mod-sixteen adjacent residue classes force a dissociated six-tuple. -/

namespace Erdos963AdjacentHexagon

def AffineQuad (p q s t : ℤ) : Prop :=
  ∀ k l m n : ℤ, Sign k → Sign l → Sign m → Sign n → k+l+m+n=0 →
    k*p+l*q+m*s+n*t=0 → k=0 ∧ l=0 ∧ m=0 ∧ n=0

def SixFree (x y p q s t : ℤ) : Prop :=
  ∀ i j k l m n : ℤ, Sign i → Sign j → Sign k → Sign l → Sign m → Sign n →
    i*x+j*y+k*p+l*q+m*s+n*t=0 → i=0 ∧ j=0 ∧ k=0 ∧ l=0 ∧ m=0 ∧ n=0

private lemma first_quad {a b : ℤ} (t : ℤ) (ha : 0<a) (hab : a<b) :
    AffineQuad (t-a) t (t+a) (t+a+b) := by
  intro i j k l hi hj hk hl hbal hval
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    norm_num at hbal <;> norm_num at hval <;> norm_num <;> omega

private lemma second_quad {a b : ℤ} (t : ℤ) (ha : 0<a) (hab : a<b) :
    AffineQuad (t-a-b) t (t+a) (t+a+b) := by
  intro i j k l hi hj hk hl hbal hval
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    norm_num at hbal <;> norm_num at hval <;> norm_num <;> omega

private lemma neg_sign {x : ℤ} (h : Sign x) : Sign (-x) := by
  rcases h with rfl|rfl|rfl <;> norm_num [Sign]

theorem cancel16 {r n : ℤ} (hcop : IsCoprime (16 : ℤ) r) (hz : 16 ∣ r*n) :
    16 ∣ n := by
  obtain ⟨s,t,hst⟩ := hcop
  obtain ⟨k,hk⟩ := hz
  refine ⟨s*n+t*k,?_⟩
  calc
    n = (s*16+t*r)*n := by rw [hst,one_mul]
    _ = 16*(s*n+t*k) := by linear_combination t*hk

private lemma integral_mod_relation {x y p q s t r i j k l m n : ℤ}
    (hcop : IsCoprime (16 : ℤ) r) (hx : 16 ∣ x-r) (hy : 16 ∣ y-r)
    (hp : 16 ∣ p-3*r) (hq : 16 ∣ q-3*r) (hs : 16 ∣ s-3*r) (ht : 16 ∣ t-3*r)
    (h : i*x+j*y+k*p+l*q+m*s+n*t=0) : 16 ∣ i+j+3*(k+l+m+n) := by
  obtain ⟨x',hx'⟩ := hx
  obtain ⟨y',hy'⟩ := hy
  obtain ⟨p',hp'⟩ := hp
  obtain ⟨q',hq'⟩ := hq
  obtain ⟨s',hs'⟩ := hs
  obtain ⟨t',ht'⟩ := ht
  apply cancel16 hcop
  refine ⟨-(i*x'+j*y'+k*p'+l*q'+m*s'+n*t'),?_⟩
  linear_combination h-i*hx'-j*hy'-k*hp'-l*hq'-m*hs'-n*ht'

private lemma six_of_gap {x y p q s t r : ℤ} (hcop : IsCoprime (16 : ℤ) r)
    (hx : 16 ∣ x-r) (hy : 16 ∣ y-r) (hp : 16 ∣ p-3*r) (hq : 16 ∣ q-3*r)
    (hs : 16 ∣ s-3*r) (ht : 16 ∣ t-3*r) (hquad : AffineQuad p q s t)
    (hgap : ¬BalancedValue p q s t (y-x)) : SixFree x y p q s t := by
  intro i j k l m n hi hj hk hl hm hn hsum
  have hd := integral_mod_relation hcop hx hy hp hq hs ht hsum
  have ib : -2 ≤ i+j ∧ i+j ≤ 2 := by unfold Sign at hi hj; omega
  have jb : -4 ≤ k+l+m+n ∧ k+l+m+n ≤ 4 := by unfold Sign at hk hl hm hn; omega
  obtain ⟨hij,hkl⟩ := residue_balance ib jb hd
  rcases hi with rfl | rfl | rfl
  · have hj' : j=1 := by omega
    subst j
    exfalso
    apply hgap
    exact ⟨-k,-l,-m,-n,neg_sign hk,neg_sign hl,neg_sign hm,neg_sign hn,by omega,
      by linear_combination -hsum⟩
  · have hj' : j=0 := by omega
    subst j
    exact ⟨rfl,rfl,hquad k l m n hk hl hm hn hkl (by simpa using hsum)⟩
  · have hj' : j= -1 := by omega
    subst j
    exact (hgap ⟨k,l,m,n,hk,hl,hm,hn,hkl,by linear_combination hsum⟩).elim

/-- Seven distinct first-class points encoded as the minimum and its six gaps,
    and the two specified affine quads in the adjacent class, force an ordinary
    dissociated six-tuple. -/
theorem adjacent_six {x a b t r : ℤ} (ha : 0<a) (hab : a<b)
    (hcop : IsCoprime (16 : ℤ) r) (hx : 16 ∣ x-r)
    (h₀ : 16 ∣ t-3*r) (h₁ : 16 ∣ (t-a)-3*r) (h₂ : 16 ∣ (t-a-b)-3*r)
    (h₃ : 16 ∣ (t+a)-3*r) (h₄ : 16 ∣ (t+a+b)-3*r)
    (g : Fin 6 → ℤ) (hi : Function.Injective g) (hg : ∀ i, 0 < g i)
    (hX : ∀ i, 16 ∣ (x+g i)-r) :
    ∃ i, SixFree x (x+g i) (t-a) t (t+a) (t+a+b) ∨
      SixFree x (x+g i) (t-a-b) t (t+a) (t+a+b) := by
  obtain ⟨i,hn⟩ := exists_missing_gap (t:=t) ha hab g hi hg
  refine ⟨i,?_⟩
  by_cases hq : BalancedValue (t-a) t (t+a) (t+a+b) (g i)
  · right
    apply six_of_gap hcop hx (hX i) h₂ h₀ h₃ h₄ (second_quad t ha hab)
    simpa using (show ¬BalancedValue (t-a-b) t (t+a) (t+a+b) (g i) from fun h => hn ⟨hq,h⟩)
  · left
    apply six_of_gap hcop hx (hX i) h₁ h₀ h₃ h₄ (first_quad t ha hab)
    simpa using hq

#print axioms adjacent_six

end Erdos963AdjacentHexagon

/-! Converting a ternary-free six-tuple to mathlib's dissociated six-element set. -/

open scoped BigOperators
open Erdos963FiniteModel

namespace Erdos963AdjacentHexagon

def sixLetters (x y p q s t : ℤ) : Fin 6 → ℤ := ![x,y,p,q,s,t]

theorem SixFree.label {x y p q s t : ℤ} (h : SixFree x y p q s t) :
    LabelDissociated Finset.univ (sixLetters x y p q s t) := by
  classical
  let v := sixLetters x y p q s t
  intro A _ B _ hAB
  let c (i : Fin 6) : ℤ := (if i ∈ A then 1 else 0) - (if i ∈ B then 1 else 0)
  have ht (i : Fin 6) : Sign (c i) := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [c,ha,hb,Sign]
  have weighted (D : Finset (Fin 6)) :
      (∑ i : Fin 6, if i ∈ D then v i else 0) = ∑ i ∈ D, v i := by
    rw [← Finset.sum_filter]
    simp
  have hzero : (∑ i : Fin 6, c i * v i) = 0 := by
    change (∑ i ∈ A, v i) = ∑ i ∈ B, v i at hAB
    simp only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, weighted,
      hAB, sub_self]
  have hv : c 0*x+c 1*y+c 2*p+c 3*q+c 4*s+c 5*t=0 := by
    simpa [v,sixLetters,Fin.sum_univ_succ,← add_assoc] using hzero
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h _ _ _ _ _ _ (ht 0) (ht 1) (ht 2) (ht 3) (ht 4) (ht 5) hv
  have hc (i : Fin 6) : c i = 0 := by fin_cases i <;> assumption
  ext i
  have hz := hc i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    norm_num [c,ha,hb] at hz <;> simp [ha,hb]

/-- All subset sums are distinct, and hence the six labels take six distinct values. -/
theorem SixFree.finset {x y p q s t : ℤ} (h : SixFree x y p q s t) :
    let D := Finset.univ.image (sixLetters x y p q s t)
    D.card = 6 ∧ AddDissociated (D : Set ℤ) := by
  classical
  let v := sixLetters x y p q s t
  change (Finset.univ.image v).card = 6 ∧ AddDissociated (↑(Finset.univ.image v) : Set ℤ)
  have hl : LabelDissociated Finset.univ v := h.label
  have hv : Function.Injective v := by
    intro i j hij
    have hsingle := hl {i} (Finset.subset_univ _) {j} (Finset.subset_univ _)
      (by simpa using hij)
    simpa using hsingle
  let e : Fin 6 ↪ ℤ := ⟨v,hv⟩
  refine ⟨by simp [Finset.card_image_of_injective _ hv],?_⟩
  have heq : Finset.univ.map e = Finset.univ.image v := by
    ext z
    simp [e]
  rw [← heq]
  exact (labelDissociated_iff_map e Finset.univ).mp hl

/-- The actual integer points in two indicated quads and the first class
    contain a six-element `AddDissociated` set. -/
theorem adjacent_six_finset {x a b t r : ℤ} (ha : 0<a) (hab : a<b)
    (hcop : IsCoprime (16 : ℤ) r) (hx : 16 ∣ x-r)
    (h₀ : 16 ∣ t-3*r) (h₁ : 16 ∣ (t-a)-3*r) (h₂ : 16 ∣ (t-a-b)-3*r)
    (h₃ : 16 ∣ (t+a)-3*r) (h₄ : 16 ∣ (t+a+b)-3*r)
    (g : Fin 6 → ℤ) (hi : Function.Injective g) (hg : ∀ i, 0 < g i)
    (hX : ∀ i, 16 ∣ (x+g i)-r) :
    ∃ i, ∃ D : Finset ℤ, D ⊆ {x,x+g i,t-a,t-a-b,t,t+a,t+a+b} ∧
      D.card = 6 ∧ AddDissociated (D : Set ℤ) := by
  classical
  obtain ⟨i,h⟩ := adjacent_six ha hab hcop hx h₀ h₁ h₂ h₃ h₄ g hi hg hX
  refine ⟨i,?_⟩
  have pick (u : ℤ) (hu : u=t-a ∨ u=t-a-b) (hf : SixFree x (x+g i) u t (t+a) (t+a+b)) :
      ∃ D : Finset ℤ, D ⊆ {x,x+g i,t-a,t-a-b,t,t+a,t+a+b} ∧
        D.card = 6 ∧ AddDissociated (D : Set ℤ) := by
    refine ⟨_,?_,hf.finset⟩
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    rcases hu with rfl|rfl <;> fin_cases j <;> simp [sixLetters]
  exact h.elim (pick _ (Or.inl rfl)) (pick _ (Or.inr rfl))

#print axioms SixFree.finset
#print axioms adjacent_six_finset

end Erdos963AdjacentHexagon

/-! Four triples of positions in the two arithmetic progressions of sizes six and seven. -/

namespace Erdos963AdjacentHexagon

def apOffsets : Fin 4 → Fin 6 → ℤ :=
  ![![0,1,2,0,3,6], ![3,4,5,0,3,6], ![0,2,4,0,1,6], ![1,3,5,0,1,6]]

private def options : Fin 4 → Finset ℤ :=
  ![{-6,-3,0,3,6},{3,6,9,12,15},{-1,0,1,5,6,11},{2,3,4,8,9,14}]

private def digit (x : Fin 3) : ℤ := (x.val : ℤ)-1

private def classification (o : Fin 4) (i j k l m n : ℤ) : Prop :=
  let A := i+j+k
  let B := l+m+n
  let C := i*apOffsets o 0+j*apOffsets o 1+k*apOffsets o 2+
    l*apOffsets o 3+m*apOffsets o 4+n*apOffsets o 5
  (16 : ℤ) ∣ A+3*B → (i=0 ∧ j=0 ∧ k=0 ∧ l=0 ∧ m=0 ∧ n=0) ∨
    (A=0 ∧ B=0 ∧ C≠0) ∨ (A= -3*B ∧ (B= -1 ∨ B=1) ∧ -B*C ∈ options o)

private instance (o : Fin 4) (i j k l m n : ℤ) : Decidable (classification o i j k l m n) := by
  unfold classification
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem checked : ∀ (o : Fin 4) (i j k l m n : Fin 3),
    classification o (digit i) (digit j) (digit k) (digit l) (digit m) (digit n) := by
  decide +kernel

private lemma to_digit {z : ℤ} (h : Sign z) : ∃ i : Fin 3, digit i = z := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem classify (o : Fin 4) {i j k l m n : ℤ}
    (hi : Sign i) (hj : Sign j) (hk : Sign k) (hl : Sign l) (hm : Sign m) (hn : Sign n) :
    classification o i j k l m n := by
  obtain ⟨i', rfl⟩ := to_digit hi
  obtain ⟨j', rfl⟩ := to_digit hj
  obtain ⟨k', rfl⟩ := to_digit hk
  obtain ⟨l', rfl⟩ := to_digit hl
  obtain ⟨m', rfl⟩ := to_digit hm
  obtain ⟨n', rfl⟩ := to_digit hn
  exact checked o i' j' k' l' m' n'

theorem progression_residue {u v a r A B C : ℤ} (hcop : IsCoprime (16 : ℤ) r)
    (hu : 16 ∣ u-r) (hv : 16 ∣ v-3*r) (ha : 16 ∣ a) (he : A*u+B*v+C*a=0) :
    16 ∣ A+3*B := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨z,hz⟩ := ha
  apply cancel16 hcop
  refine ⟨-(A*x+B*y+C*z),?_⟩
  linear_combination he - A*hx - B*hy - C*hz

def sixAP (u v a : ℤ) (o : Fin 4) : Prop :=
  SixFree (u+apOffsets o 0*a) (u+apOffsets o 1*a) (u+apOffsets o 2*a)
    (v+apOffsets o 3*a) (v+apOffsets o 4*a) (v+apOffsets o 5*a)

private theorem option_forced (o : Fin 4) {u v a r : ℤ} (ha : a≠0)
    (hcop : IsCoprime (16 : ℤ) r) (hu : 16 ∣ u-r) (hv : 16 ∣ v-3*r) (hs : 16 ∣ a)
    (hn : ¬sixAP u v a o) : ∃ p ∈ options o, v-3*u=p*a := by
  by_contra! hnone
  apply hn
  intro i j k l m n hi hj hk hl hm hn hsum
  let A := i+j+k
  let B := l+m+n
  let C := i*apOffsets o 0+j*apOffsets o 1+k*apOffsets o 2+
    l*apOffsets o 3+m*apOffsets o 4+n*apOffsets o 5
  have he : A*u+B*v+C*a=0 := by
    dsimp [A,B,C]
    linear_combination hsum
  obtain hzero | hbalanced | hother := classify o hi hj hk hl hm hn (progression_residue hcop hu hv hs he)
  · exact hzero
  · obtain ⟨hA,hB,hC⟩ := hbalanced
    change A=0 at hA
    change B=0 at hB
    change C≠0 at hC
    simp only [hA,hB,zero_mul,zero_add] at he
    exact ((mul_ne_zero hC ha) he).elim
  · obtain ⟨hA,hB,hC⟩ := hother
    change A= -3*B at hA
    change B= -1 ∨ B=1 at hB
    change -B*C ∈ options o at hC
    exfalso
    apply hnone (-B*C) hC
    rcases hB with hB|hB
    · rw [hA,hB] at he
      rw [hB]
      linear_combination -he
    · rw [hA,hB] at he
      rw [hB]
      linear_combination he

/-- At least one of the four indicated six-point choices is ordinarily dissociated. -/
theorem adjacent_progressions {u v a r : ℤ} (ha : a≠0) (hcop : IsCoprime (16 : ℤ) r)
    (hu : 16 ∣ u-r) (hv : 16 ∣ v-3*r) (hs : 16 ∣ a) : ∃ o, sixAP u v a o := by
  classical
  by_contra! hn
  have force (o : Fin 4) := option_forced o ha hcop hu hv hs (hn o)
  obtain ⟨c,hc,he⟩ := force 0
  have mem (o : Fin 4) : c ∈ options o := by
    obtain ⟨d,hd,he'⟩ := force o
    have hprod : (c-d)*a=0 := by linear_combination he' - he
    have hcd : c=d := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right ha)
    exact hcd ▸ hd
  have h₁ := mem 1
  have h₂ := mem 2
  have h₃ := mem 3
  simp [options] at hc h₁ h₂ h₃
  omega

#print axioms adjacent_progressions

end Erdos963AdjacentHexagon

/-! The occupancy consequences of the signed-residue inequalities for seventeen odd points. -/

namespace Erdos963SeventeenOccupancy

def tripleCap (n : ℕ) : ℕ := if n=5 then 3 else if n=6 then 2 else 0

/-- The new fourth clause is the successor bound when the opposite is nonempty. -/
def constraints (a b c d : ℕ) : Prop :=
  a+c≤13 ∧ (0<c ∨ 2≤d → a≤7) ∧ (0<d → a≤8) ∧
    (5≤a → 0<c → b≤4) ∧ (5≤a → 2≤c → b≤tripleCap a)

def profile (a b c d : ℕ) : Prop :=
  constraints a b c d ∧ constraints b c d a ∧ constraints c d a b ∧ constraints d a b c

def allowed (a b c d : ℕ) : Prop :=
  a=0 ∧ ((b=0 ∧ 10≤c ∧ c≤13 ∧ c+d=17) ∨ (b=3 ∧ c=7 ∧ d=7) ∨
    (b=4 ∧ c=6 ∧ d=7) ∨ (b=4 ∧ c=7 ∧ d=6))

def rotated (a b c d : ℕ) : Prop :=
  allowed a b c d ∨ allowed b c d a ∨ allowed c d a b ∨ allowed d a b c

private instance (a b c d : ℕ) : Decidable (constraints a b c d) := by unfold constraints; infer_instance
private instance (a b c d : ℕ) : Decidable (profile a b c d) := by unfold profile; infer_instance
private instance (a b c d : ℕ) : Decidable (allowed a b c d) := by unfold allowed; infer_instance
private instance (a b c d : ℕ) : Decidable (rotated a b c d) := by unfold rotated; infer_instance

set_option maxRecDepth 10000 in
private theorem table : ∀ a b c : Fin 14,
    let d := 17-(a.val+b.val+c.val)
    a.val+b.val+c.val+d=17 → profile a.val b.val c.val d → rotated a.val b.val c.val d := by
  decide +kernel

/-- The seven remaining profiles of seventeen points, up to cyclic rotation. -/
theorem seventeen_profiles {a b c d : ℕ} (hn : a+b+c+d=17) (hp : profile a b c d) :
    rotated a b c d := by
  have hu := hp.1.1
  have hv := hp.2.1.1
  have hd : 17-(a+b+c)=d := by omega
  simpa only [hd] using table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
    (by simpa only [hd] using hn) (by simpa only [hd] using hp)

/-- With two adjacent occupied classes the first nonconstant binary split of
    the earlier class leaves exactly three possible size patterns. -/
theorem adjacent_splits {a b x y : ℕ} (hn : a+b=17) (hl : 10≤a) (hu : a≤13)
    (hs : x+y=a) (hyx : y≤x) (hx : x≤7)
    (hk : 5≤y → b≤tripleCap x+tripleCap y) :
    (x=7 ∧ y=4 ∧ b=6) ∨ (x=6 ∧ y=4 ∧ b=7) ∨ (x=7 ∧ y=3 ∧ b=7) := by
  by_cases h₅ : 5≤y
  · specialize hk h₅
    unfold tripleCap at hk
    split_ifs at hk <;> omega
  · omega

#print axioms seventeen_profiles
#print axioms adjacent_splits

end Erdos963SeventeenOccupancy
