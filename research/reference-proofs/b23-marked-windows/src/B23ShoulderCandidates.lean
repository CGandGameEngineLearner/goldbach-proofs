import B23ShoulderEnumeration

/-! Independent factors for the same sharp shoulder records. -/
namespace B23ShoulderCandidates

open Finset B23ShoulderSigned B23ShoulderRecords B23ShoulderEnumeration
open scoped BigOperators Classical
noncomputable section

def markRange (α : ℝ) (n : ℕ) : Finset ℕ :=
  range ⌊(1/2-α/4)*Real.log (Real.log (n:ℝ))/Real.log 2⌋₊

def chooseGroup (J : Finset ℕ) (k : ℕ) : Finset ℕ :=
  if h : ∃ S, admissible J k S then h.choose else ∅

def validMode (α : ℝ) (k n : ℕ) (P : Pattern) : Prop :=
  admissible (markRange α n) k P.selected ∧ P.inCutoff ⊆ P.selected ∧
    P = pattern P.selected P.inCutoff k

def readsProduct (α : ℝ) (n : ℕ) (K : Finset ℕ) (v : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ∈ K, eligible α n i (f i)) ∧ indexedProd K f = v

def roughCut (n : ℕ) : ℕ := ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊

def activePool (α : ℝ) (k n : ℕ) (P : Pattern) : Finset ℕ :=
  (Icc 1 n).filter fun u => validMode α k n P ∧ readsProduct α n P.active u

def roughPool (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (rough (roughCut n))

def leftPool (α : ℝ) (k n : ℕ) (P : Pattern) : Finset Left :=
  let D := Icc 1 n
  ((D ×ˢ D ×ˢ D ×ˢ D ×ˢ D).image fun t => Left.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).filter
    (fun l => l.key ≤ n ∧ l.p.Prime ∧ cutoff n < l.p ∧
      inactiveEncoding α n P l ∧ l.inactive*l.h ∣ l.a₀ ∧
      chooseGroup (markedIndices α n l.a₀ ∪ P.active) k = P.selected)

def rightPool (dir : Direction) (α : ℝ) (k n : ℕ) : Finset Right :=
  let D := Icc 1 n
  ((D ×ˢ D ×ˢ D).image fun t => Right.mk t.1 t.2.1 t.2.2).filter
    (fun r => r.key ≤ n ∧ r.ℓ.Prime ∧ cutoff n < r.ℓ ∧ smooth (roughCut n) r.s ∧
      (dir = .reversed → ¬marked α k n (r.s*r.b₀)))

def candidatePool (dir : Direction) (α : ℝ) (k n : ℕ) (P : Pattern) : Finset Record :=
  factorPool (activePool α k n P) (roughPool n) (leftPool α k n P) (rightPool dir α k n)

theorem mem_leftPool {α : ℝ} {k n : ℕ} {P : Pattern} {l : Left} :
    l ∈ leftPool α k n P ↔
      l.a₀ ∈ Icc 1 n ∧ l.p ∈ Icc 1 n ∧ l.inactive ∈ Icc 1 n ∧
      l.inactiveCutoff ∈ Icc 1 n ∧ l.h ∈ Icc 1 n ∧ l.key ≤ n ∧
      l.p.Prime ∧ cutoff n < l.p ∧ inactiveEncoding α n P l ∧
      l.inactive*l.h ∣ l.a₀ ∧ chooseGroup (markedIndices α n l.a₀ ∪ P.active) k = P.selected := by
  rw [leftPool,mem_filter]
  have h : l ∈ ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).image
      fun t => Left.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ↔
      l.a₀ ∈ Icc 1 n ∧ l.p ∈ Icc 1 n ∧ l.inactive ∈ Icc 1 n ∧
      l.inactiveCutoff ∈ Icc 1 n ∧ l.h ∈ Icc 1 n := by
    constructor
    · rintro h
      obtain ⟨⟨a,p,v,c,d⟩,hm,rfl⟩ := mem_image.mp h
      simpa only [mem_product] using hm
    · intro h
      exact mem_image.mpr ⟨(l.a₀,l.p,l.inactive,l.inactiveCutoff,l.h),
        by simpa only [mem_product] using h, by cases l; rfl⟩
  rw [h]
  tauto

theorem mem_rightPool {dir : Direction} {α : ℝ} {k n : ℕ} {r : Right} :
    r ∈ rightPool dir α k n ↔
      r.s ∈ Icc 1 n ∧ r.b₀ ∈ Icc 1 n ∧ r.ℓ ∈ Icc 1 n ∧ r.key ≤ n ∧
      r.ℓ.Prime ∧ cutoff n < r.ℓ ∧ smooth (roughCut n) r.s ∧
      (dir = .reversed → ¬marked α k n (r.s*r.b₀)) := by
  rw [rightPool,mem_filter]
  have h : r ∈ ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).image
      fun t => Right.mk t.1 t.2.1 t.2.2) ↔
      r.s ∈ Icc 1 n ∧ r.b₀ ∈ Icc 1 n ∧ r.ℓ ∈ Icc 1 n := by
    constructor
    · intro h
      obtain ⟨⟨s,b,p⟩,hm,rfl⟩ := mem_image.mp h
      simpa only [mem_product] using hm
    · intro h
      exact mem_image.mpr ⟨(r.s,r.b₀,r.ℓ),by simpa only [mem_product] using h,
        by cases r; rfl⟩
  rw [h]
  tauto

theorem mem_candidatePool {dir : Direction} {α : ℝ} {k n : ℕ} {P : Pattern} {z : Record} :
    z ∈ candidatePool dir α k n P ↔
      z.activeProduct ∈ activePool α k n P ∧ (decode z).1.2 ∈ leftPool α k n P ∧
      z.roughDivisor ∈ roughPool n ∧ (decode z).2.2 ∈ rightPool dir α k n := by
  unfold candidatePool factorPool
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨hu,hl⟩,hm,hr⟩ := by simpa only [mem_product] using ht
    rw [decode_encode]
    exact ⟨hu,hl,hm,hr⟩
  · intro hz
    obtain ⟨hu,hl,hm,hr⟩ := hz
    refine mem_image.mpr ⟨decode z,mem_product.mpr ⟨mem_product.mpr ⟨hu,hl⟩,?_⟩,encode_decode z⟩
    exact mem_product.mpr ⟨hm,hr⟩

private theorem product_split (J K : Finset ℕ) (f : ℕ → ℕ) (hK : K ⊆ J) :
    indexedProd K f * indexedProd (J \ K) f = indexedProd J f := by
  unfold indexedProd
  rw [← prod_union (disjoint_sdiff : Disjoint K (J \ K)), union_sdiff_of_subset hK]

private theorem marked_of_admissible {α : ℝ} {k n a : ℕ} {J : Finset ℕ}
    (hJ : admissible (markedIndices α n a) k J) : marked α k n a := by
  refine ⟨J,?_,hJ.2.1,hJ.2.2⟩
  intro i hi
  obtain ⟨hr,p,hp⟩ := mem_filter.mp (hJ.1 hi)
  obtain ⟨hd,he⟩ := mem_filter.mp hp
  exact ⟨mem_range.mp hr,p,he.1,he.2.1,Nat.dvd_of_mem_primeFactors hd,he.2.2⟩

private theorem markedIndices_active {α : ℝ} {n a₀ u : ℕ} {K : Finset ℕ}
    (ha₀ : 0 < a₀) (hK : K ⊆ markRange α n) (hu : readsProduct α n K u) :
    markedIndices α n (u*a₀) = markedIndices α n a₀ ∪ K := by
  obtain ⟨f,hf,rfl⟩ := hu
  have hu := prod_pos_marks hf
  have hfactors := primeFactors_indexedProd
    (fun i hi j hj he => eligible_unique_index (he ▸ hf i hi) (hf j hj))
    (fun i hi => (hf i hi).1)
  ext i
  simp only [markedIndices,mem_union,mem_filter,Finset.Nonempty,marks]
  constructor
  · rintro ⟨hr,p,hp,he⟩
    have hd := (he.1.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp))
    rcases hd with h | h
    · have hm := Nat.mem_primeFactors.mpr ⟨he.1,h,hu.ne'⟩
      rw [hfactors] at hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      exact Or.inr (eligible_unique_index he (hf j hj) ▸ hj)
    · exact Or.inl ⟨hr,p,Nat.mem_primeFactors.mpr ⟨he.1,h,ha₀.ne'⟩,he⟩
  · rintro (⟨hr,p,hp,he⟩ | hi)
    · exact ⟨hr,p,Nat.mem_primeFactors.mpr ⟨he.1,dvd_mul_of_dvd_right
        (Nat.dvd_of_mem_primeFactors hp) _,(Nat.mul_pos hu ha₀).ne'⟩,he⟩
    · exact ⟨hK hi,f i,Nat.mem_primeFactors.mpr ⟨(hf i hi).1,
        dvd_mul_of_dvd_left (dvd_prod_of_mem f hi) _,(Nat.mul_pos hu ha₀).ne'⟩,hf i hi⟩

private theorem rough_not_marked {dir : Direction} {α : ℝ} {k n m s b₀ : ℕ}
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hm : 0 < m) (hr : rough (roughCut n) m) :
    (dir = .reversed → ¬marked α k n (m*s*b₀)) ↔
      (dir = .reversed → ¬marked α k n (s*b₀)) := by
  rw [mul_assoc]
  have he := opposite_mark_reads_on_rough_remainder (k := k) (t := s*b₀) hL hα hα'
    (fun p hp hd => Nat.lt_of_floor_lt (hr p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩)))
  rw [he]

private theorem mem_bounds {d n : ℕ} (hd : 0 < d) (hn : d ≤ n) : d ∈ Icc 1 n :=
  mem_Icc.mpr ⟨hd,hn⟩

theorem candidate_positive {dir : Direction} {α : ℝ} {k n : ℕ} {P : Pattern} {z : Record}
    (hz : z ∈ candidatePool dir α k n P) : z.Positive := by
  obtain ⟨hu,hl,hm,hr⟩ := mem_candidatePool.mp hz
  obtain ⟨ha,hp,hi,hc,hh,_⟩ := mem_leftPool.mp hl
  obtain ⟨hs,hb,hℓ,_⟩ := mem_rightPool.mp hr
  exact ⟨(mem_Icc.mp (mem_filter.mp hu).1).1,(mem_Icc.mp (mem_filter.mp hm).1).1,
    (mem_Icc.mp ha).1,(mem_Icc.mp hp).1,(mem_Icc.mp hi).1,(mem_Icc.mp hc).1,
    (mem_Icc.mp hh).1,(mem_Icc.mp hs).1,(mem_Icc.mp hb).1,(mem_Icc.mp hℓ).1⟩

theorem candidate_active_ge_two {dir : Direction} {α : ℝ} {k n : ℕ} {P : Pattern} {z : Record}
    (hk : 1 ≤ k) (hz : z ∈ candidatePool dir α k n P) : 2 ≤ z.activeProduct := by
  obtain ⟨_,hmode,f,hf,hprod⟩ := mem_filter.mp (mem_candidatePool.mp hz).1
  have hcard : P.active.card = k := by
    rw [hmode.2.2]
    exact (pattern_spec hmode.1.2.1.ge).2.1
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hk)
  exact (hf i hi).1.two_le.trans
    (Nat.le_of_dvd (candidate_positive hz).u (hprod ▸ dvd_prod_of_mem f hi))

theorem forward_window_mem_candidate {dir : Direction} {L R : ℕ × ℕ} {α : ℝ} {k n i j : ℕ} {P : Pattern} {z : Record}
    (hLo : 1 ≤ L.1)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hz : z ∈ poolByPattern (pairAtoms α k n (markedWindowPairs dir L R α k n i j)) P) :
    z ∈ candidatePool dir α k n P := by
  obtain ⟨t,htImage,rfl⟩ := mem_image.mp hz
  obtain ⟨ht,hP⟩ := mem_filter.mp htImage
  clear htImage
  subst P
  let P := atomPattern t
  let z := atomRecord t
  let f := markAt t.2.1.1
  let J := chosen α k n t.1.1.1
  obtain ⟨hr,hatoms⟩ := mem_sigma.mp ht
  obtain ⟨hsize,hp,hℓ⟩ := markedWindowPairs_size_and_signs hLo hr
  obtain ⟨hrows,_,_,hprime,hprime',hphase,_,_,hop⟩ := mem_filter.mp hr
  obtain ⟨hlr,hrr⟩ := mem_product.mp hrows
  have ha := Nat.zero_lt_of_lt hsize.1
  have hJ := chosen_admissible ha hsize.2.1
  have hK : P.active ⊆ J := (pattern_spec (T := t.2.1.2.1) hJ.2.1.ge).1
  obtain ⟨hl,hd⟩ := mem_product.mp hatoms
  obtain ⟨_,hleft⟩ := mem_sigma.mp hl
  obtain ⟨hT,hh⟩ := mem_sigma.mp hleft
  have hTJ : P.inCutoff ⊆ J := mem_powerset.mp hT
  obtain ⟨_,_,hS,hM,_,_⟩ := rightDivisors_spec hd
  obtain ⟨hpos,ha',hb',_,_,_⟩ := atomRecord_properties ht ha hp hℓ hsize.2.1
  have hmode : validMode α k n P := by
    refine ⟨⟨?_,hJ.2⟩,hTJ,rfl⟩
    exact fun i hi => (mem_filter.mp (hJ.1 hi)).1
  have hf (i : ℕ) (hi : i ∈ J) : eligible α n i (f i) := (markAt_eligible t.2.1.1 hi).2
  have hread : readsProduct α n P.active z.activeProduct :=
    ⟨f,fun i hi => hf i (hK hi),rfl⟩
  have hreadI : inactiveEncoding α n P (decode z).1.2 :=
    ⟨f,fun i hi => hf i (mem_sdiff.mp hi).1,rfl,rfl⟩
  have hA : z.x ≤ n := by
    rw [z.physical_decode.1,ha']
    exact (mem_filter.mp hlr).2
  have hB : z.y ≤ n := by
    rw [z.physical_decode.2,hb']
    exact (mem_filter.mp hrr).2
  have hq : z.q ≤ n := (Nat.le_mul_of_pos_left _ hpos.u).trans hA
  have hv : z.v ≤ n := (Nat.le_mul_of_pos_left _ hpos.m).trans hB
  have ha₀ : z.leftRemainder ≤ n := (Nat.le_mul_of_pos_right _ hpos.p).trans hq
  have hsd : z.smoothDivisor ≤ n :=
    ((Nat.le_mul_of_pos_right _ hpos.b₀).trans (Nat.le_mul_of_pos_right _ hpos.ℓ)).trans hv
  have hbd : z.rightRemainder ≤ n :=
    ((Nat.le_mul_of_pos_left _ hpos.s).trans (Nat.le_mul_of_pos_right _ hpos.ℓ)).trans hv
  have hI : z.inactiveProduct*z.shortDivisor ∣ z.leftRemainder := by
    have hprod : indexedProd J f ∣ t.1.1.1 :=
      indexedProd_dvd (fun i hi j hj he => eligible_unique_index (he ▸ hf i hi) (hf j hj))
        (fun i hi => (markAt_eligible t.2.1.1 hi).1)
    have he : t.1.1.1 = (indexedProd J f)*(t.1.1.1/indexedProd J f) := by
      exact (Nat.mul_div_cancel' hprod).symm
    have he' : t.1.1.1 = z.activeProduct*(z.inactiveProduct*(t.1.1.1/indexedProd J f)) := by
      calc
        t.1.1.1 = indexedProd J f*(t.1.1.1/indexedProd J f) := he
        _ = (indexedProd P.active f*indexedProd (J \ P.active) f)*(t.1.1.1/indexedProd J f) :=
          congrArg (· * (t.1.1.1/indexedProd J f)) (product_split J P.active f hK).symm
        _ = _ := mul_assoc _ _ _
    have hr' : z.leftRemainder = z.inactiveProduct*(t.1.1.1/indexedProd J f) :=
      Nat.eq_of_mul_eq_mul_left hpos.u (ha'.trans he')
    rw [hr']
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (mem_filter.mp hh).1)
  have hIn : z.inactiveProduct ≤ n :=
    (Nat.le_of_dvd hpos.a₀ ((dvd_mul_right _ _).trans hI)).trans ha₀
  have hCut : z.inactiveCutoff ≤ n := by
    apply (Nat.le_of_dvd hpos.P₀ ?_).trans hIn
    exact prod_dvd_prod_of_subset _ _ f
      (fun i hi => mem_sdiff.mpr ⟨hTJ (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
  have hDiv : z.shortDivisor ≤ n :=
    (Nat.le_of_dvd hpos.a₀ ((dvd_mul_left _ _).trans hI)).trans ha₀
  have hGroup := markedIndices_active hpos.a₀ (hK.trans hmode.1.1) hread
  change markedIndices α n z.a = _ at hGroup
  rw [ha'] at hGroup
  refine mem_candidatePool.mpr ⟨mem_filter.mpr ⟨mem_bounds hpos.u ?_,hmode,hread⟩,
    mem_leftPool.mpr ⟨mem_bounds hpos.a₀ ha₀,mem_bounds hpos.p ?_,
      mem_bounds hpos.P₀ hIn,mem_bounds hpos.cut hCut,mem_bounds hpos.h hDiv,hq,
      hprime,?_,hreadI,hI,?_⟩,mem_filter.mpr ⟨mem_bounds hpos.m ?_,hM⟩,
    mem_rightPool.mpr ⟨mem_bounds hpos.s hsd,mem_bounds hpos.b₀ hbd,mem_bounds hpos.ℓ ?_,
      hv,hprime',?_,hS,?_⟩⟩
  · exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos hpos.a₀ hpos.p)).trans hA
  · exact (Nat.le_mul_of_pos_left _ hpos.a₀).trans hq
  · exact (mem_Ioc.mp (mem_product.mp (mem_filter.mp hlr).1).2).1
  · change chooseGroup (markedIndices α n z.leftRemainder ∪ P.active) k = P.selected
    rw [← hGroup]
    rfl
  · exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hpos.s hpos.b₀) hpos.ℓ)).trans hB
  · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hpos.s hpos.b₀)).trans hv
  · exact (mem_Ioc.mp (mem_product.mp (mem_filter.mp hrr).1).2).1
  · apply (rough_not_marked hL hα hα' hpos.m hM).mp
    change dir = .reversed → ¬marked α k n z.b
    rwa [hb']

theorem reverse_window_mem_forward {dir : Direction} {L R : ℕ × ℕ} {α : ℝ} {k n i j : ℕ} {P : Pattern} {z : Record}
    (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped L i).1)
    (h₂ : 0 < (clipped L i).2)
    (h₃ : 0 < (clipped R j).1)
    (h₄ : 0 < (clipped R j).2)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hz : z ∈ candidatePool dir α k n P) (ho : original α n P (boundsFor L R n i j) z) :
    z ∈ poolByPattern (pairAtoms α k n (markedWindowPairs dir L R α k n i j)) P := by
  have hpz := candidate_positive hz
  obtain ⟨hu,hl,hm,hr⟩ := mem_candidatePool.mp hz
  obtain ⟨_,hmode,hactive⟩ := mem_filter.mp hu
  obtain ⟨_,hrough⟩ := mem_filter.mp hm
  obtain ⟨_,_,_,_,_,_,hprime,hp,hI,hleft,hgroup⟩ := mem_leftPool.mp hl
  obtain ⟨_,_,_,_,hprime',hℓ,hsmooth,hop⟩ := mem_rightPool.mp hr
  obtain ⟨hvalid,hT,hcanonical⟩ := hmode
  have hclass : P.active ⊆ P.selected ∧
      (if P.activeSide then P.active ⊆ P.inCutoff else Disjoint P.active P.inCutoff) := by
    have hs := pattern_spec (T := P.inCutoff) hvalid.2.1.ge
    rw [congrArg Pattern.active hcanonical,congrArg Pattern.activeSide hcanonical]
    exact ⟨hs.1,hs.2.2⟩
  have hind := markedIndices_active hpz.a₀ (hclass.1.trans hvalid.1) hactive
  change markedIndices α n z.a = _ at hind
  have hc : chosen α k n z.a = P.selected := by
    change chooseGroup (markedIndices α n z.a) k = P.selected
    rwa [hind]
  obtain ⟨g,hg,hgprod⟩ := hactive
  obtain ⟨g',hg',hi,hic⟩ := hI
  let f (i : ℕ) := if i ∈ P.active then g i else g' i
  have hfa (i : ℕ) (hi : i ∈ P.active) : f i = g i := ite_eq_left hi
  have hfi (i : ℕ) (hi : i ∈ P.selected \ P.active) : f i = g' i :=
    ite_eq_right (mem_sdiff.mp hi).2
  have hfp (i : ℕ) (hi : i ∈ P.selected) : eligible α n i (f i) := by
    by_cases hm : i ∈ P.active
    · rw [hfa i hm]
      exact hg i hm
    · rw [hfi i (mem_sdiff.mpr ⟨hi,hm⟩)]
      exact hg' i (mem_sdiff.mpr ⟨hi,hm⟩)
  have hfu : indexedProd P.active f = z.activeProduct :=
    (prod_congr rfl hfa).trans hgprod
  have hfI : indexedProd (P.selected \ P.active) f = z.inactiveProduct :=
    (prod_congr rfl hfi).trans hi.symm
  have hfC : indexedProd (P.inCutoff \ P.active) f = z.inactiveCutoff :=
    (prod_congr rfl fun i hi => hfi i (mem_sdiff.mpr ⟨hT (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)).trans hic.symm
  have hfJ : indexedProd P.selected f = z.activeProduct*z.inactiveProduct := by
    rw [← product_split _ _ _ hclass.1,hfu,hfI]
  have ha : 0 < z.a := Nat.mul_pos hpz.u hpz.a₀
  have hb : 0 < z.b := Nat.mul_pos (Nat.mul_pos hpz.m hpz.s) hpz.b₀
  change z.inactiveProduct*z.shortDivisor ∣ z.leftRemainder at hleft
  obtain ⟨d,hd⟩ := hleft
  have hfactor : z.a = indexedProd P.selected f * (z.shortDivisor*d) := by
    simp only [Record.a,hfJ]
    rw [hd]
    ac_rfl
  have hmarkMem (i : ℕ) (hi : i ∈ P.selected) : f i ∈ marks α n z.a i := by
    have hp := hfp i hi
    have hdiv : f i ∣ z.a := by
      rw [hfactor]
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem f hi) _
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hdiv,ha.ne'⟩,hp⟩
  have hsel : P.selected ⊆ markedIndices α n z.a :=
    fun i hi => mem_filter.mpr ⟨hvalid.1 hi,⟨f i,hmarkMem i hi⟩⟩
  have hMarked : marked α k n z.a :=
    marked_of_admissible ⟨hsel,hvalid.2⟩
  let F : Choice α n z.a (chosen α k n z.a) := fun i =>
    ⟨f i,hmarkMem i (hc ▸ i.2)⟩
  have hF (i : ℕ) (hi : i ∈ P.selected) : markAt F i = f i := by
    simp only [markAt,dite_eq_left (hc.symm ▸ hi),F]
  have hJprod : indexedProd (chosen α k n z.a) (markAt F) = indexedProd P.selected f := by
    exact (congrArg (fun L => indexedProd L (markAt F)) hc).trans (prod_congr rfl hF)
  have hDvd : z.shortDivisor ∈ (z.a/indexedProd (chosen α k n z.a) (markAt F)).divisors := by
    have hquot : z.a / indexedProd P.selected f = z.shortDivisor*d := by
      conv_lhs => rw [hfactor]
      exact Nat.mul_div_cancel_left _ (prod_pos_marks hfp)
    rw [hJprod,hquot]
    have hdpos : 0 < z.shortDivisor*d := by
      rw [hfJ] at hfactor
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hfactor
      exact ha.ne' hfactor
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hdpos.ne'⟩
  obtain ⟨hrowA,hrowB,hcut,hcomp⟩ := decode_into_window_rows L R α n i j P z hpz hU h₁ h₂ h₃ h₄ hp hℓ ho
  obtain ⟨hwa,hwb,_,_⟩ := (sharp_eq_windows L R n i j P z hpz hU h₁ h₂ h₃ h₄).mp ho.2.1
  have htrunc := truncated_divisor_preserved P z f hfu.symm hfC.symm hclass.2
  have hCutProducts : indexedProd P.inCutoff (markAt F) = indexedProd P.inCutoff f :=
    prod_congr rfl fun i hi => hF i (hT hi)
  have hC : z.smoothDivisor*z.roughDivisor ∣ z.b := by
    rw [Record.b,mul_comm z.roughDivisor z.smoothDivisor]
    exact dvd_mul_right _ _
  have hop' := (rough_not_marked hL hα hα' hpz.m hrough).mpr hop
  let r : Row × Row := ((z.a,z.leftPrime),(z.b,z.rightPrime))
  have hrow : r ∈ markedWindowPairs dir L R α k n i j := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hrowA,hrowB⟩,hwa,hwb,hprime,hprime',?_,hMarked,ho.2.2,hop'⟩
    change z.a*z.leftPrime+z.b*z.rightPrime = n
    rw [← z.physical_decode.1,← z.physical_decode.2]
    exact ho.1
  let t : PairAtom α k n := ⟨r,⟨⟨F,⟨P.inCutoff,z.shortDivisor⟩⟩,z.smoothDivisor,z.roughDivisor⟩⟩
  have ht : t ∈ pairAtoms α k n (markedWindowPairs dir L R α k n i j) := by
    refine mem_sigma.mpr ⟨hrow,mem_product.mpr ⟨?_,?_⟩⟩
    · have hT' : P.inCutoff ⊆ chosen α k n z.a := by rwa [hc]
      refine mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨mem_powerset.mpr hT',?_⟩⟩
      refine mem_filter.mpr ⟨hDvd,?_⟩
      change indexedProd P.inCutoff (markAt F)*z.shortDivisor ≤ cutoff n
      rw [hCutProducts]
      exact htrunc ▸ hcut
    · exact mem_filter.mpr ⟨mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hC,hb.ne'⟩,
          Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hC,hb.ne'⟩⟩,
        hsmooth,hrough,hC,hcomp⟩
  have hP : atomPattern t = P := by
    change pattern (chosen α k n z.a) P.inCutoff k = P
    rw [hc]
    exact hcanonical.symm
  have hZ : atomRecord t = z := by
    unfold atomRecord
    rw [hP]
    change ofOriginal z.a z.leftPrime z.b z.rightPrime (indexedProd P.active (markAt F))
      (indexedProd (P.selected \ P.active) (markAt F)) (indexedProd (P.inCutoff \ P.active) (markAt F))
      z.shortDivisor z.smoothDivisor z.roughDivisor = z
    have hFu : indexedProd P.active (markAt F) = z.activeProduct :=
      (prod_congr rfl fun i hi => hF i (hclass.1 hi)).trans hfu
    have hFi : indexedProd (P.selected \ P.active) (markAt F) = z.inactiveProduct :=
      (prod_congr rfl fun i hi => hF i (mem_sdiff.mp hi).1).trans hfI
    have hFc : indexedProd (P.inCutoff \ P.active) (markAt F) = z.inactiveCutoff :=
      (prod_congr rfl fun i hi => hF i (hT (mem_sdiff.mp hi).1)).trans hfC
    rw [hFu,hFi,hFc]
    have hA : z.a / z.activeProduct = z.leftRemainder := Nat.mul_div_cancel_left _ hpz.u
    have hB : z.b / (z.smoothDivisor*z.roughDivisor) = z.rightRemainder := by
      rw [Record.b,mul_comm z.roughDivisor z.smoothDivisor,Nat.mul_div_cancel_left _ (Nat.mul_pos hpz.s hpz.m)]
    unfold ofOriginal
    rw [hA,hB]
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hP⟩,hZ⟩

private theorem forward_window_original {dir : Direction} {L R : ℕ × ℕ} {α : ℝ} {k n i j : ℕ} {P : Pattern} {z : Record}
    (hLo : 1 ≤ L.1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped L i).1)
    (h₂ : 0 < (clipped L i).2)
    (h₃ : 0 < (clipped R j).1)
    (h₄ : 0 < (clipped R j).2)
    (hz : z ∈ poolByPattern (pairAtoms α k n (markedWindowPairs dir L R α k n i j)) P) :
    original α n P (boundsFor L R n i j) z := by
  obtain ⟨t,htImage,rfl⟩ := mem_image.mp hz
  obtain ⟨ht,hP⟩ := mem_filter.mp htImage
  have hr := (mem_sigma.mp ht).1
  obtain ⟨hsize,hp,hℓ⟩ := markedWindowPairs_size_and_signs hLo hr
  obtain ⟨_,ha,hb,_,_,hEq,_,hSq,_⟩ := mem_filter.mp hr
  obtain ⟨hpz,hA,hB,_,hD,hC⟩ := atomRecord_properties ht (Nat.zero_lt_of_lt hsize.1) hp hℓ hsize.2.1
  refine ⟨?_,(sharp_eq_windows L R n i j P _ hpz hU h₁ h₂ h₃ h₄).mpr
    ⟨hA.symm ▸ ha,hB.symm ▸ hb,hP ▸ hD,hC⟩,?_⟩
  · rw [(atomRecord t).physical_decode.1,(atomRecord t).physical_decode.2,hA,hB]
    exact hEq
  · simpa only [largeSquare,rowLargeSquare,hA] using hSq

/-- The forward image and the independent product give exactly the same
records after imposing the original sharp windows and fixed target. -/
theorem forward_window_pool_eq_candidate_filter (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n i j : ℕ) (P : Pattern)
    (hLo : 1 ≤ L.1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped L i).1)
    (h₂ : 0 < (clipped L i).2)
    (h₃ : 0 < (clipped R j).1)
    (h₄ : 0 < (clipped R j).2)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1) :
    poolByPattern (pairAtoms α k n (markedWindowPairs dir L R α k n i j)) P =
      (candidatePool dir α k n P).filter (original α n P (boundsFor L R n i j)) := by
  ext z
  rw [mem_filter]
  exact ⟨fun hz => ⟨forward_window_mem_candidate hLo hL hα hα' hz,
    forward_window_original hLo hU h₁ h₂ h₃ h₄ hz⟩,
    fun hz => reverse_window_mem_forward hU h₁ h₂ h₃ h₄ hL hα hα' hz.1 hz.2⟩

theorem marked_windows_sum_independent (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n i j : ℕ)
    (δ Cβ η σ E : ℝ)
    (hLo : 1 ≤ L.1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped L i).1)
    (h₂ : 0 < (clipped L i).2)
    (h₃ : 0 < (clipped R j).1)
    (h₄ : 0 < (clipped R j).2)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hk : 1 ≤ k) (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) :
    let S := markedWindowPairs dir L R α k n i j
    let A := pairAtoms α k n S
    let T := boundsFor L R n i j
    (∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2) =
      ∑ P ∈ A.image atomPattern,
        let pool := candidatePool dir α k n P
        rectangleSum pool n P T α δ Cβ η E +
          ∑ z ∈ pool.filter (bad α n P T δ Cβ E), discrepancy pool n P T α δ Cβ η E z := by
  intro S A T
  rw [← windows_marked_sum_across_modes dir L R α k n i j hLo hU h₁ h₂ h₃ h₄]
  apply sum_congr rfl
  intro P _
  have he := forward_window_pool_eq_candidate_filter dir L R α k n i j P hLo hU h₁ h₂ h₃ h₄ hL hα hα'
  have hs : originalSum (poolByPattern A P) n P T α = originalSum (candidatePool dir α k n P) n P T α := by
    unfold originalSum
    have he' : poolByPattern A P = (candidatePool dir α k n P).filter (original α n P T) := he
    rw [he',filter_filter]
    simp only [and_self]
  rw [hs]
  have h := signed_rectangle_reconstruction_for n P T (candidatePool dir α k n P)
    α δ Cβ η σ E hn hη hδ hσ hσδ hexp hE
    (fun _ hz => ⟨candidate_positive hz,candidate_active_ge_two hk hz⟩)
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem forward_mem_candidate {dir : Direction} {α : ℝ} {k n i j : ℕ} {P : Pattern} {z : Record}
    (hLo : 1 ≤ (dir.first (Q n)).1)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hz : z ∈ poolByPattern (pairAtoms α k n (originalMarkPairs dir α k n i j)) P) :
    z ∈ candidatePool dir α k n P :=
  forward_window_mem_candidate hLo hL hα hα' hz

theorem reverse_mem_forward {dir : Direction} {α : ℝ} {k n i j : ℕ} {P : Pattern} {z : Record}
    (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped (dir.first (Q n)) i).1)
    (h₂ : 0 < (clipped (dir.first (Q n)) i).2)
    (h₃ : 0 < (clipped (dir.second (Q n)) j).1)
    (h₄ : 0 < (clipped (dir.second (Q n)) j).2)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hz : z ∈ candidatePool dir α k n P) (ho : original α n P (bounds dir n i j) z) :
    z ∈ poolByPattern (pairAtoms α k n (originalMarkPairs dir α k n i j)) P :=
  reverse_window_mem_forward hU h₁ h₂ h₃ h₄ hL hα hα' hz ho

theorem forward_pool_eq_candidate_filter (dir : Direction) (α : ℝ) (k n i j : ℕ) (P : Pattern)
    (hLo : 1 ≤ (dir.first (Q n)).1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped (dir.first (Q n)) i).1)
    (h₂ : 0 < (clipped (dir.first (Q n)) i).2)
    (h₃ : 0 < (clipped (dir.second (Q n)) j).1)
    (h₄ : 0 < (clipped (dir.second (Q n)) j).2)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1) :
    poolByPattern (pairAtoms α k n (originalMarkPairs dir α k n i j)) P =
      (candidatePool dir α k n P).filter (original α n P (bounds dir n i j)) :=
  forward_window_pool_eq_candidate_filter dir _ _ α k n i j P hLo hU h₁ h₂ h₃ h₄ hL hα hα'

theorem shoulder_marked_sum_independent (dir : Direction) (α : ℝ) (k n i j : ℕ)
    (δ Cβ η σ E : ℝ)
    (hLo : 1 ≤ (dir.first (Q n)).1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped (dir.first (Q n)) i).1)
    (h₂ : 0 < (clipped (dir.first (Q n)) i).2)
    (h₃ : 0 < (clipped (dir.second (Q n)) j).1)
    (h₄ : 0 < (clipped (dir.second (Q n)) j).2)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hk : 1 ≤ k) (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) :
    let S := originalMarkPairs dir α k n i j
    let A := pairAtoms α k n S
    let T := bounds dir n i j
    (∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2) =
      ∑ P ∈ A.image atomPattern,
        let pool := candidatePool dir α k n P
        rectangleSum pool n P T α δ Cβ η E +
          ∑ z ∈ pool.filter (bad α n P T δ Cβ E), discrepancy pool n P T α δ Cβ η E z :=
  marked_windows_sum_independent dir _ _ α k n i j δ Cβ η σ E hLo hU h₁ h₂ h₃ h₄
    hL hα hα' hk hn hη hδ hσ hσδ hexp hE

/-- At fixed physical positions, four divisors determine the left data and
three determine the right data. The inactive cutoff is read from the mode. -/
theorem candidate_physical_fibre {dir : Direction} {α : ℝ} {k n x y : ℕ} {P : Pattern} :
    ((candidatePool dir α k n P).filter (fun z => z.x=x ∧ z.y=y)).card ≤
      x.divisors.card^4 * y.divisors.card^3 := by
  let F := (candidatePool dir α k n P).filter (fun z => z.x=x ∧ z.y=y)
  let D := x.divisors
  let E := y.divisors
  let read (z : Record) := ((z.activeProduct,z.leftPrime,z.inactiveProduct,z.shortDivisor),
    (z.roughDivisor,z.smoothDivisor,z.rightRemainder))
  have hcard : F.card ≤ ((D ×ˢ (D ×ˢ (D ×ˢ D))) ×ˢ (E ×ˢ (E ×ˢ E))).card := by
    apply card_le_card_of_injOn read
    · intro z hz
      obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
      have hp := candidate_positive hz
      obtain ⟨_,hl,_,_⟩ := mem_candidatePool.mp hz
      have hdiv : z.inactiveProduct*z.shortDivisor ∣ z.leftRemainder :=
        (mem_leftPool.mp hl).2.2.2.2.2.2.2.2.2.1
      have hx₀ : x ≠ 0 := hx ▸ (Nat.mul_pos hp.u (Nat.mul_pos hp.a₀ hp.p)).ne'
      have hy₀ : y ≠ 0 := hy ▸ (Nat.mul_pos hp.m (Nat.mul_pos (Nat.mul_pos hp.s hp.b₀) hp.ℓ)).ne'
      have ha : z.leftRemainder ∣ x := hx ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hm : z.roughDivisor ∣ y := hy ▸ dvd_mul_right _ _
      have hs : z.smoothDivisor ∣ y :=
        hy ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      have hb : z.rightRemainder ∣ y :=
        hy ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      change read z ∈ ((D ×ˢ (D ×ˢ (D ×ˢ D))) ×ˢ (E ×ˢ (E ×ˢ E)))
      simp only [mem_product,read,D,E,Nat.mem_divisors]
      exact ⟨⟨⟨hx ▸ dvd_mul_right _ _,hx₀⟩,
        ⟨hx ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _,hx₀⟩,
        ⟨(dvd_mul_right _ _).trans (hdiv.trans ha),hx₀⟩,
        ⟨(dvd_mul_left _ _).trans (hdiv.trans ha),hx₀⟩⟩,
        ⟨⟨hm,hy₀⟩,⟨hs,hy₀⟩,⟨hb,hy₀⟩⟩⟩
    · intro z hz w hw he
      obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
      obtain ⟨hw,hx',hy'⟩ := mem_filter.mp hw
      have hp := candidate_positive hw
      obtain ⟨hu,hl,_,_⟩ := mem_candidatePool.mp hz
      obtain ⟨_,hl',_,_⟩ := mem_candidatePool.mp hw
      obtain ⟨⟨huv,hpp,hi,hd⟩,hm,hs,hb⟩ := by simpa only [read,Prod.mk.injEq] using he
      have hT := (mem_filter.mp hu).2.1.2.1
      have hc := inactiveCutoff_determined hT
        (mem_leftPool.mp hl).2.2.2.2.2.2.2.2.1
        (mem_leftPool.mp hl').2.2.2.2.2.2.2.2.1 hi
      have hq : z.activeProduct*(z.leftRemainder*z.leftPrime) =
          w.activeProduct*(w.leftRemainder*w.leftPrime) := hx.trans hx'.symm
      rw [huv,hpp] at hq
      have ha := Nat.eq_of_mul_eq_mul_right hp.p (Nat.eq_of_mul_eq_mul_left hp.u hq)
      have hv : z.roughDivisor*(z.smoothDivisor*z.rightRemainder*z.rightPrime) =
          w.roughDivisor*(w.smoothDivisor*w.rightRemainder*w.rightPrime) := hy.trans hy'.symm
      rw [hm,hs,hb] at hv
      have hℓ := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.s hp.b₀) (Nat.eq_of_mul_eq_mul_left hp.m hv)
      change z.inactiveCutoff = w.inactiveCutoff at hc
      cases z
      cases w
      simp_all
  simpa only [card_product,D,E,pow_succ,pow_zero,one_mul,mul_assoc] using hcard

theorem candidate_truncated_dvd {dir : Direction} {α : ℝ} {k n : ℕ} {P : Pattern} {z : Record}
    (hz : z ∈ candidatePool dir α k n P) : z.d P ∣ z.a := by
  obtain ⟨hu,hl,_,_⟩ := mem_candidatePool.mp hz
  have hT := (mem_filter.mp hu).2.1.2.1
  obtain ⟨_,_,_,_,_,_,_,_,henc,hdiv,_⟩ := mem_leftPool.mp hl
  obtain ⟨f,_,hi,hc⟩ := henc
  change z.inactiveCutoff = indexedProd (P.inCutoff \ P.active) f at hc
  change z.inactiveProduct = indexedProd (P.selected \ P.active) f at hi
  change z.inactiveProduct*z.shortDivisor ∣ z.leftRemainder at hdiv
  have hd : z.inactiveCutoff ∣ z.inactiveProduct := by
    rw [hc,hi]
    exact prod_dvd_prod_of_subset _ _ f
      (fun i hi => mem_sdiff.mpr ⟨hT (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
  have hleft := (Nat.mul_dvd_mul_right hd z.shortDivisor).trans hdiv
  unfold Record.d Record.a
  rw [mul_assoc]
  split
  · exact Nat.mul_dvd_mul_left _ hleft
  · rw [one_mul]
    exact dvd_mul_of_dvd_right hleft _

def divisorNear (x : ℕ) (t E : ℝ) : Prop :=
  ∃ d ∈ x.divisors, |Real.log (d:ℝ)-t| ≤ 2*E

def badPositions (n : ℕ) (α δ Cβ E : ℝ) (T : Tests) : Finset ℕ :=
  (Ioo 0 n).filter fun x =>
    let y := n-x
    ¬(δ*(n:ℝ) ≤ (y:ℝ) ∧ (y:ℝ) ≤ (1-δ)*(n:ℝ)) ∨
    (∃ s ∈ y.divisors, smooth (roughCut n) s ∧
      Real.exp ((Real.log (n:ℝ))^(9/10 : ℝ)) < (s:ℝ)) ∨
    (∃ p ∈ n.primeFactors, roughCut n < p ∧ p ∣ y) ∨
    (Real.log (n:ℝ))^Cβ < Real.log (n:ℝ)*(y.divisors.card:ℝ)^2 ∨
    rowLargeSquare α n x ∨
    (divisorNear x T.firstLo E ∨ divisorNear x T.firstHi E) ∨
    (divisorNear y T.secondLo E ∨ divisorNear y T.secondHi E) ∨
    divisorNear x T.cutoff E ∨ divisorNear y T.cutoff E

theorem candidate_bad_location {dir : Direction} {α δ Cβ E : ℝ} {k n : ℕ}
    {P : Pattern} {T : Tests} {z : Record}
    (hz : z ∈ candidatePool dir α k n P) (hb : bad α n P T δ Cβ E z) :
    z.x ∈ badPositions n α δ Cβ E T := by
  have hp := candidate_positive hz
  obtain ⟨ht,hbad⟩ := hb
  have hx : 0 < z.x := Nat.mul_pos hp.u (Nat.mul_pos hp.a₀ hp.p)
  have hy : 0 < z.y := Nat.mul_pos hp.m (Nat.mul_pos (Nat.mul_pos hp.s hp.b₀) hp.ℓ)
  have hxt : z.x < n := by omega
  have hyt : n-z.x = z.y := by omega
  have ha : z.a ∣ z.x := by rw [z.physical_decode.1]; exact dvd_mul_right _ _
  have hb : z.b ∣ z.y := by rw [z.physical_decode.2]; exact dvd_mul_right _ _
  have hs : z.smoothDivisor ∣ z.y := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hc : z.c ∣ z.y :=
    (by rw [Record.c,Record.b,mul_comm z.smoothDivisor z.roughDivisor]; exact dvd_mul_right _ _ : z.c ∣ z.b).trans hb
  have hv : z.v ∣ z.y := dvd_mul_left _ _
  have near {a x : ℕ} {t : ℝ} (h : a ∣ x) (hx : 0 < x)
      (ht : |Real.log (a:ℝ)-t| ≤ 2*E) : divisorNear x t E :=
    ⟨a,Nat.mem_divisors.mpr ⟨h,hx.ne'⟩,ht⟩
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨hx,hxt⟩,?_⟩
  simp only [hyt]
  rcases hbad with hBulk | hOut | hSq | hBd
  · exact Or.inl hBulk
  · right
    obtain ⟨_,_,hm,hr⟩ := mem_candidatePool.mp hz
    rcases hOut with hS | hG | hC
    · exact Or.inl ⟨_,Nat.mem_divisors.mpr ⟨hs,hy.ne'⟩,
        (mem_rightPool.mp hr).2.2.2.2.2.2.1,lt_of_not_ge hS⟩
    · right
      left
      obtain ⟨p,hp',hpm,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hG
      exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp',hpn,by omega⟩,
        (mem_filter.mp hm).2 p (Nat.mem_primeFactors.mpr ⟨hp',hpm,hp.m.ne'⟩),
        hpm.trans (dvd_mul_right _ _)⟩
    · right
      right
      left
      have hv' : z.v.divisors ⊆ z.y.divisors := by
        intro d hd
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hv,hy.ne'⟩
      have hcard : (z.v.divisors.card:ℝ) ≤ (z.y.divisors.card:ℝ) := by
        exact_mod_cast card_le_card hv'
      refine (lt_of_not_ge hC).trans_le ?_
      gcongr
  · right; right; right; right; left
    obtain ⟨p,hp,hZ,hd⟩ := hSq
    exact ⟨p,hp,hZ,hd.trans ha⟩
  · right; right; right; right; right
    rcases hBd with (ha₁ | ha₂) | (hb₁ | hb₂) | (hd | he)
    · exact Or.inl (Or.inl (near ha hx ha₁))
    · exact Or.inl (Or.inr (near ha hx ha₂))
    · exact Or.inr (Or.inl (Or.inl (near hb hy hb₁)))
    · exact Or.inr (Or.inl (Or.inr (near hb hy hb₂)))
    · exact Or.inr (Or.inr (Or.inl (near ((candidate_truncated_dvd hz).trans ha) hx hd)))
    · exact Or.inr (Or.inr (Or.inr (near hc hy he)))

theorem candidate_weight_le {dir : Direction} {α : ℝ} {k n : ℕ} {P : Pattern} {z : Record}
    (hz : z ∈ candidatePool dir α k n P) :
    ‖signedWeight α n P z‖ ≤ (Real.log (n:ℝ))^2 := by
  obtain ⟨_,hl,_,hr⟩ := mem_candidatePool.mp hz
  have hp : z.leftPrime ≤ n := (mem_Icc.mp (mem_leftPool.mp hl).2.1).2
  have hℓ : z.rightPrime ≤ n := (mem_Icc.mp (mem_rightPool.mp hr).2.2.1).2
  have hpz := candidate_positive hz
  have hΛ {p : ℕ} (h₀ : 0 < p) (h₁ : p ≤ n) :
      ArithmeticFunction.vonMangoldt p ≤ Real.log (n:ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h₀) (by exact_mod_cast h₁))
  have hμ (d : ℕ) : |μ d| ≤ 1 := by
    unfold μ
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hi : |((choiceCount α n P z.leftRemainder:ℕ):ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos (choiceCount α n P z.leftRemainder) with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  have hn := Real.log_natCast_nonneg n
  simp only [signedWeight,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ (1*1*Real.log (n:ℝ))*(1*1*Real.log (n:ℝ)) := by
      gcongr
      · exact hμ _
      · exact hΛ hpz.p hp
      · exact hμ _
      · exact hμ _
      · exact hΛ hpz.ℓ hℓ
    _ = _ := by ring

private theorem allocation_bounds {dir : Direction} {α δ Cβ η E : ℝ} {k n : ℕ}
    {P : Pattern} {T : Tests} {z : Record}
    (hk : 1 ≤ k) (hz : z ∈ candidatePool dir α k n P) :
    0 ≤ allocation (candidatePool dir α k n P) n P T α δ Cβ η E z ∧
      allocation (candidatePool dir α k n P) n P T α δ Cβ η E z ≤ 1 := by
  have hn := (mem_Icc.mp (mem_filter.mp (mem_candidatePool.mp hz).1).1).2
  have hJ := (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
  unfold allocation
  refine ⟨sum_nonneg (fun j _ => bumpAt_nonneg _ _),?_⟩
  have htotal := bumpAt_total (candidate_active_ge_two hk hz) (hn.trans hJ)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => bumpAt_nonneg _ _)).trans_eq htotal

theorem candidate_discrepancy_le {dir : Direction} {α δ Cβ η E : ℝ} {k n : ℕ}
    {P : Pattern} {T : Tests} {z : Record}
    (hk : 1 ≤ k) (hz : z ∈ candidatePool dir α k n P) :
    ‖discrepancy (candidatePool dir α k n P) n P T α δ Cβ η E z‖ ≤ (Real.log (n:ℝ))^2 := by
  let w := signedWeight α n P z
  let a := allocation (candidatePool dir α k n P) n P T α δ Cβ η E z
  obtain ⟨ha,hmax⟩ := allocation_bounds (T := T) (δ := δ) (Cβ := Cβ) (η := η) (E := E) hk hz
  have hw := candidate_weight_le hz
  unfold discrepancy
  change ‖(if original α n P T z then w else 0) - (a:ℂ)*w‖ ≤ _
  by_cases ho : original α n P T z
  · rw [ite_eq_left ho]
    have hw' : w - (a:ℂ)*w = ((1-a:ℝ):ℂ)*w := by push_cast; ring
    rw [hw',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hmax)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hw
  · rw [ite_eq_right ho,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) hmax).trans hw

theorem candidate_position_discrepancy {dir : Direction} {α δ Cβ η E : ℝ} {k n x : ℕ}
    {P : Pattern} {T : Tests} (hk : 1 ≤ k) :
    ‖positionDiscrepancy (candidatePool dir α k n P) n P T α δ Cβ η E x‖ ≤
      (Real.log (n:ℝ))^2 * ((x.divisors.card:ℝ)^4 * ((n-x).divisors.card:ℝ)^3) := by
  let C := candidatePool dir α k n P
  let A := (C.filter (bad α n P T δ Cβ E)).filter (fun z => z.x=x)
  have hsub : A ⊆ C.filter (fun z => z.x=x ∧ z.y=n-x) := by
    intro z hz
    obtain ⟨hbad,hx⟩ := mem_filter.mp hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hbad
    exact mem_filter.mpr ⟨hz,hx,by have ht := hb.1; omega⟩
  have hcard := (card_le_card hsub).trans (candidate_physical_fibre (dir := dir) (α := α) (k := k) (P := P))
  let F := discrepancy C n P T α δ Cβ η E
  change ‖∑ z ∈ A, F z‖ ≤ _
  calc
    _ ≤ ∑ z ∈ A, ‖F z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ A, (Real.log (n:ℝ))^2 :=
      sum_le_sum fun _ hz => candidate_discrepancy_le hk ((mem_filter.mp (mem_filter.mp hz).1).1)
    _ = (Real.log (n:ℝ))^2 * A.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (sq_nonneg _)

theorem candidate_window_rectangle_moment (dir : Direction) (α : ℝ) (k n : ℕ) (T : Tests)
    (P : Pattern) (δ Cβ η σ E : ℝ)
    (hk : 1 ≤ k) (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ)
    (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2) (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) :
    let C := candidatePool dir α k n P
    let A := badPositions n α δ Cβ E T
    ‖originalSum C n P T α - rectangleSum C n P T α δ Cβ η E‖^2 ≤
      (Real.log (n:ℝ))^4 * ((A.card:ℝ) *
        ((∑ x ∈ A, (x.divisors.card:ℝ)^16) +
          (∑ x ∈ A, ((n-x).divisors.card:ℝ)^12)) / 2) := by
  intro C A
  rw [signed_rectangle_reconstruction_for n P T C α δ Cβ η σ E hn hη hδ hσ hσδ hexp hE
    (fun _ hz => ⟨candidate_positive hz,candidate_active_ge_two hk hz⟩)]
  have hA : ∀ z ∈ C.filter (bad α n P T δ Cβ E), z.x ∈ A :=
    fun _ hz => candidate_bad_location (mem_filter.mp hz).1 (mem_filter.mp hz).2
  change ‖∑ z ∈ C.filter (bad α n P T δ Cβ E), discrepancy C n P T α δ Cβ η E z‖^2 ≤ _
  rw [← sum_fiberwise_of_maps_to hA (discrepancy C n P T α δ Cβ η E)]
  exact sparse_divisor_moment A n (Real.log (n:ℝ))
    (positionDiscrepancy C n P T α δ Cβ η E) (fun _ _ => candidate_position_discrepancy hk)

theorem candidate_rectangle_moment (dir : Direction) (α : ℝ) (k n i j : ℕ)
    (P : Pattern) (δ Cβ η σ E : ℝ)
    (hk : 1 ≤ k) (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ)
    (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2) (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) :
    let T := bounds dir n i j
    let C := candidatePool dir α k n P
    let A := badPositions n α δ Cβ E T
    ‖originalSum C n P T α - rectangleSum C n P T α δ Cβ η E‖^2 ≤
      (Real.log (n:ℝ))^4 * ((A.card:ℝ) *
        ((∑ x ∈ A, (x.divisors.card:ℝ)^16) +
          (∑ x ∈ A, ((n-x).divisors.card:ℝ)^12)) / 2) :=
  candidate_window_rectangle_moment dir α k n (bounds dir n i j) P δ Cβ η σ E
    hk hn hη hδ hσ hσδ hexp hE

end
end B23ShoulderCandidates
