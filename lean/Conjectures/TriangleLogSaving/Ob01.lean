import Mathlib
import Conjectures.TriangleLogSaving.Nx06.Adaptive
import Conjectures.TriangleLogSaving.Nx06.Tape

/- Uses XFour's checked NX06 incidence graph and left inverse. -/
namespace MenuProof
open XFour Finset
open XFour.PairCuts

structure Key where
  i : ℕ
  j : ℕ
  k : ℕ
deriving DecidableEq

def kids : List Key := [⟨30,36,167⟩,
 ⟨31,88,166⟩,
 ⟨35,119,165⟩,
 ⟨37,111,142⟩,
 ⟨38,119,156⟩,
 ⟨39,91,174⟩,
 ⟨40,117,157⟩,
 ⟨41,89,134⟩,
 ⟨43,112,149⟩,
 ⟨44,119,144⟩,
 ⟨44,125,127⟩,
 ⟨45,81,87⟩,
 ⟨45,109,150⟩,
 ⟨45,123,143⟩,
 ⟨46,114,132⟩,
 ⟨46,117,128⟩,
 ⟨47,79,132⟩,
 ⟨47,84,150⟩,
 ⟨47,89,169⟩,
 ⟨47,112,146⟩,
 ⟨48,83,149⟩,
 ⟨48,88,139⟩,
 ⟨49,81,135⟩,
 ⟨49,90,141⟩,
 ⟨49,114,151⟩,
 ⟨52,88,135⟩,
 ⟨52,123,128⟩,
 ⟨53,92,167⟩,
 ⟨53,114,139⟩,
 ⟨54,89,156⟩,
 ⟨55,124,166⟩,
 ⟨56,90,157⟩,
 ⟨56,125,146⟩,
 ⟨57,88,153⟩,
 ⟨57,119,131⟩,
 ⟨57,124,150⟩,
 ⟨58,116,167⟩,
 ⟨58,125,139⟩,
 ⟨59,123,149⟩,
 ⟨61,90,128⟩,
 ⟨69,80,141⟩,
 ⟨69,89,165⟩,
 ⟨69,113,144⟩,
 ⟨70,81,139⟩,
 ⟨70,111,136⟩,
 ⟨71,82,84⟩,
 ⟨71,91,133⟩,
 ⟨71,114,145⟩,
 ⟨73,90,132⟩,
 ⟨74,91,168⟩,
 ⟨74,112,135⟩,
 ⟨74,120,159⟩,
 ⟨74,124,144⟩,
 ⟨75,89,130⟩,
 ⟨75,121,166⟩,
 ⟨75,123,141⟩,
 ⟨76,88,127⟩,
 ⟨76,109,134⟩,
 ⟨76,126,147⟩,
 ⟨77,125,165⟩,
 ⟨78,117,145⟩]
def test (q : ℕ) : Finset ℕ := {48,q}

def f (q i : ℕ) : ℤ := (if i < 28 then denominator else 0) - 44*(adj 48 i + adj q i)
def minor (u v w : ℕ → ℤ) (i j k : ℕ) :=
  u i * (v j * w k - v k * w j) - u j * (v i * w k - v k * w i) +
   u k * (v i * w j - v j * w i)
def group (q : ℕ) : List ℕ :=
  if q = 67 then [49,51,52,53,55,59,60,61,63,64,65,66,68,69,70,73,80,81,82,83,84,86,87,88,89,90] else [49,51,52,53,59,60,61,62,63,64,65,66,68,83,84,88]
def J : Finset ℕ := Ico 49 91
def Base (q : ℕ) := q = 67 ∨ q = 81
def hit (q i : ℕ) : Prop :=
  if q = 67 then i ∈ ([3,8,14,16,45,70,98,109] : List ℕ)
  else i ∈ ([2,8,13,14,39,70,94,98] : List ℕ)
instance (q i : ℕ) : Decidable (hit q i) := by unfold hit; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma hitCheck : ∀ i ∈ I, (meets (test 67) i → hit 67 i) ∧ (meets (test 81) i → hit 81 i) :=
  by decide +kernel

def rule (i j k q : ℕ) : Prop :=
  (minor u v (f q) i j k ≠ 0 ∨ ⟨i,j,k⟩ ∈ kids ∨ (q = 81 ∧ i = 6 ∧ j = 17 ∧ k = 131)) ∧
  (¬ hit q i ∨ ¬ hit q j ∨ ¬ hit q k ∨ minor u v (adj 174) i j k ≠ 0)
instance (i j k q : ℕ) : Decidable (rule i j k q) := by unfold rule; infer_instance
def classify (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, rule i j k 67 ∧ rule i j k 81
instance (i : ℕ) : Decidable (classify i) := by unfold classify; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls0 : ∀ i : Fin 2, classify (0 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls1 : ∀ i : Fin 1, classify (2 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls2 : ∀ i : Fin 1, classify (3 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls3 : ∀ i : Fin 1, classify (4 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls4 : ∀ i : Fin 1, classify (5 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls5 : ∀ i : Fin 1, classify (6 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls6 : ∀ i : Fin 1, classify (7 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls7 : ∀ i : Fin 1, classify (8 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls8 : ∀ i : Fin 1, classify (9 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls9 : ∀ i : Fin 3, classify (10 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls10 : ∀ i : Fin 2, classify (13 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls11 : ∀ i : Fin 2, classify (15 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls12 : ∀ i : Fin 3, classify (17 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls13 : ∀ i : Fin 8, classify (20 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma cls14 : ∀ i : Fin 147, classify (28 + i.val) := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma cert (i : ℕ) (hi : i ∈ I) : classify i := by
  have h : i < 175 := mem_range.mp hi
  by_cases h0 : i < 2
  · exact Eq.mp (congrArg classify (show 0+(i-0) = i by omega)) (cls0 ⟨i-0,by omega⟩)
  by_cases h1 : i < 3
  · exact Eq.mp (congrArg classify (show 2+(i-2) = i by omega)) (cls1 ⟨i-2,by omega⟩)
  by_cases h2 : i < 4
  · exact Eq.mp (congrArg classify (show 3+(i-3) = i by omega)) (cls2 ⟨i-3,by omega⟩)
  by_cases h3 : i < 5
  · exact Eq.mp (congrArg classify (show 4+(i-4) = i by omega)) (cls3 ⟨i-4,by omega⟩)
  by_cases h4 : i < 6
  · exact Eq.mp (congrArg classify (show 5+(i-5) = i by omega)) (cls4 ⟨i-5,by omega⟩)
  by_cases h5 : i < 7
  · exact Eq.mp (congrArg classify (show 6+(i-6) = i by omega)) (cls5 ⟨i-6,by omega⟩)
  by_cases h6 : i < 8
  · exact Eq.mp (congrArg classify (show 7+(i-7) = i by omega)) (cls6 ⟨i-7,by omega⟩)
  by_cases h7 : i < 9
  · exact Eq.mp (congrArg classify (show 8+(i-8) = i by omega)) (cls7 ⟨i-8,by omega⟩)
  by_cases h8 : i < 10
  · exact Eq.mp (congrArg classify (show 9+(i-9) = i by omega)) (cls8 ⟨i-9,by omega⟩)
  by_cases h9 : i < 13
  · exact Eq.mp (congrArg classify (show 10+(i-10) = i by omega)) (cls9 ⟨i-10,by omega⟩)
  by_cases h10 : i < 15
  · exact Eq.mp (congrArg classify (show 13+(i-13) = i by omega)) (cls10 ⟨i-13,by omega⟩)
  by_cases h11 : i < 17
  · exact Eq.mp (congrArg classify (show 15+(i-15) = i by omega)) (cls11 ⟨i-15,by omega⟩)
  by_cases h12 : i < 20
  · exact Eq.mp (congrArg classify (show 17+(i-17) = i by omega)) (cls12 ⟨i-17,by omega⟩)
  by_cases h13 : i < 28
  · exact Eq.mp (congrArg classify (show 20+(i-20) = i by omega)) (cls13 ⟨i-20,by omega⟩)
  exact Eq.mp (congrArg classify (show 28+(i-28) = i by omega)) (cls14 ⟨i-28,by omega⟩)


section
variable {a b c d p : ℕ → ℝ} {q e i j k : ℕ}

lemma baseMem (hq : Base q) : q ∈ J := by rcases hq with rfl|rfl <;> decide
lemma groupMem (hq : Base q) (he : e ∈ group q) : e ∈ J := by
  have h : ∀ n ∈ ([67,81] : List ℕ), ∀ j ∈ group n, j ∈ J := by decide +kernel
  exact h q (by rcases hq with rfl|rfl <;> decide) _ he

lemma rangeQ (hq : q ∈ J) : q ∈ D ∧ 48 ≠ q ∧ test q ⊆ D ∧ (test q).card = 2 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hq
  have h : 48 ≠ q := by omega
  have r : q ∈ D := mem_range.mpr (by omega : q < 171)
  refine ⟨r,h,?_,card_pair h⟩
  intro x hx
  rcases mem_insert.mp hx with h'|h'
  · rw [h']; decide
  · rwa [mem_singleton.mp h']

lemma parentMoment (w : ℕ → ℝ) :
    ∑ i ∈ parents, sc w (r i) = 22 * ∑ x ∈ D, w x := by
  unfold sc
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  have term (i : ℕ) : (if x ∈ r i then -w x else w x) =
      w x - 2 * (if x ∈ r i then w x else 0) := by split <;> ring
  simp_rw [term]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,parentDegree x hx]
  norm_num [parents]
  ring

lemma scoreSub (w z : ℕ → ℝ) (B : Finset ℕ) :
    sc (w-z) B = sc w B - sc z B := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

lemma scoreAdd (w z : ℕ → ℝ) (B : Finset ℕ) :
    sc (w+z) B = sc w B + sc z B := by
  unfold sc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply]
  split <;> ring

lemma tailMoment (w : ℕ → ℝ) :
    (∑ i ∈ I, (adj 174 i : ℝ)*sc w (r i)) = 0 := by
  rw [expand_sum adj ptsOK mat _ _ (by decide),ite_eq_right (by decide : 174 ∉ D)]

lemma testMoment (w : ℕ → ℝ) (hq : q ∈ J) :
    (∑ i ∈ I, (f q i : ℝ)*sc w (r i)) = 22 * denominator * sc w (test q) := by
  obtain ⟨hqD,hn,hsub,_⟩ := rangeQ hq
  have hqi : q ∈ I := mem_range.mpr (lt_trans (mem_range.mp hqD) (by decide : 171<175))
  have hpar : I.filter (fun i => i < 28) = parents := by
    ext i
    simp only [I,parents,mem_filter,mem_range]
    omega
  simp only [f,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_add,apply_ite Int.cast,
    Int.cast_zero,sub_mul,sum_sub_distrib,mul_assoc,add_mul,ite_mul,zero_mul]
  rw [← sum_filter,hpar,← mul_sum, parentMoment,← mul_sum, sum_add_distrib,
    expand_sum adj ptsOK mat w 48 (by decide), ite_eq_left (by decide : 48 ∈ D),
    expand_sum adj ptsOK mat w q hqi,ite_eq_left hqD,measure w _ hsub]
  unfold test
  rw [sum_insert (by simp [hn]),sum_singleton]
  ring


lemma hitRow (ab : duo a b) (hq : q ∈ J) (h : sc a (test q) = -sc b (test q))
    (i : ℕ) (hi : i ∈ delta a b) : meets (test q) i := by
  have hiI := deltaSub a b hi
  have hrow := reverseRow ab hi
  have hpos (x : ℕ) (hx : x ∈ D) : 0 < (a+b) x := add_pos (ab.1 x hx) (ab.2.1 x hx)
  have ht := (rangeQ hq).2.2
  have hri := rowOK i hiI
  have zero : sc (a+b) (test q) = 0 := by rw [scoreAdd,h,neg_add_cancel]
  have zero' : sc (a+b) (r i) = 0 := by rw [scoreAdd,hrow,neg_add_cancel]
  rw [measure _ _ ht.1] at zero
  rw [measure _ _ hri.1] at zero'
  exact show meets (test q) i from by
    refine ⟨?_,fun hsub => rigid _ hpos hsub hri.1 (by linarith only [zero,zero'])⟩
    intro hd
    have hfull : r i ∪ test q = D := by
      apply rigid _ hpos (union_subset hri.1 ht.1) Subset.rfl
      rw [sum_union hd]
      linarith only [zero,zero']
    have hm := card_union_le (r i) (test q)
    rw [hfull,D,card_range,ht.2] at hm
    have hl := hri.2
    omega

def Moment (a b : ℕ → ℝ) (w : ℕ → ℤ) := (∑ i ∈ I, (w i:ℝ)*sc (a-b) (r i)) = 0

lemma tridet (ab : duo a b) (hij : i < j) (hjk : j < k)
    (he : delta a b = {i,j,k}) (w y z : ℕ → ℤ)
    (hw : Moment a b w) (hy : Moment a b y) (hz : Moment a b z) :
    minor w y z i j k = 0 := by
  have h1 := cancellation ab w hw
  have h2 := cancellation ab y hy
  have h3 := cancellation ab z hz
  rw [he, sum_insert (by simp [hij.ne,(hij.trans hjk).ne]),
    sum_insert (by simp [hjk.ne]),sum_singleton,← add_assoc] at h1 h2 h3
  by_contra hn
  have hd : ((minor w y z i j k:ℤ):ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [minor,Int.cast_add,Int.cast_mul,Int.cast_sub] at hd
  have hzz := nonsingular _ _ _ _ _ _ _ _ _ _ _ _ hd h1 h2 h3
  exact nonzeroRow ab (show i ∈ delta a b by rw [he]; simp) hzz.1


lemma vanishes (hq : q ∈ J) (h : sc a (test q) = sc b (test q)) : Moment a b (f q) := by
  unfold Moment
  rw [testMoment _ hq,scoreSub,h,sub_self,mul_zero]

lemma twoDet (ab : duo a b) (hne : i ≠ j) (he : delta a b = {i,j})
    (w z : ℕ → ℤ) (hw : Moment a b w) (hz : Moment a b z) :
    w i*z j - w j*z i = 0 := by
  have h1 := cancellation ab w hw
  have h2 := cancellation ab z hz
  rw [he,sum_insert (by simp [hne]),sum_singleton] at h1 h2
  have hh : ((w i:ℝ) * z j - (w j:ℝ) * z i) = 0 := by
    apply mul_right_cancel₀ (nonzeroRow ab (show i ∈ delta a b by rw [he]; simp))
    linear_combination (z j:ℝ)*h1 - (w j:ℝ)*h2
  exact_mod_cast hh

end

section

def Block (q e : ℕ) (s : Key) : Prop :=
  minor (adj 174) (f q) (f e) s.i s.j s.k ≠ 0 ∧
   (Disjoint (r s.i) (test e) ∨ Disjoint (r s.j) (test e) ∨ Disjoint (r s.k) (test e))
instance (q e : ℕ) (s : Key) : Decidable (Block q e s) := by unfold Block; infer_instance

set_option maxRecDepth 32768 in
lemma lone : ∀ e ∈ group 81,
    minor u v (f e) 6 17 131 ≠ 0 ∧ (Disjoint (r 6) (test e) ∨ Disjoint (r 17) (test e) ∨ Disjoint (r 131) (test e)) := by
  decide +kernel

def bc67_0 : List ℕ := [49,51,52,53,55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc67_0ok : ∀ e ∈ bc67_0, ∀ s ∈ kids, Block 67 e s := by decide +kernel
def bc67_5 : List ℕ := [59,60,61,63,64]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc67_5ok : ∀ e ∈ bc67_5, ∀ s ∈ kids, Block 67 e s := by decide +kernel
def bc67_10 : List ℕ := [65,66,68,69,70]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc67_10ok : ∀ e ∈ bc67_10, ∀ s ∈ kids, Block 67 e s := by decide +kernel
def bc67_15 : List ℕ := [73,80,81,82,83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc67_15ok : ∀ e ∈ bc67_15, ∀ s ∈ kids, Block 67 e s := by decide +kernel
def bc67_20 : List ℕ := [84,86,87,88,89]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc67_20ok : ∀ e ∈ bc67_20, ∀ s ∈ kids, Block 67 e s := by decide +kernel
def bc67_25 : List ℕ := [90]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc67_25ok : ∀ e ∈ bc67_25, ∀ s ∈ kids, Block 67 e s := by decide +kernel
def bc81_0 : List ℕ := [49,51,52,53,59]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc81_0ok : ∀ e ∈ bc81_0, ∀ s ∈ kids, Block 81 e s := by decide +kernel
def bc81_5 : List ℕ := [60,61,62,63,64]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc81_5ok : ∀ e ∈ bc81_5, ∀ s ∈ kids, Block 81 e s := by decide +kernel
def bc81_10 : List ℕ := [65,66,68,83,84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc81_10ok : ∀ e ∈ bc81_10, ∀ s ∈ kids, Block 81 e s := by decide +kernel
def bc81_15 : List ℕ := [88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma bc81_15ok : ∀ e ∈ bc81_15, ∀ s ∈ kids, Block 81 e s := by decide +kernel

lemma blocks {q e : ℕ} {s : Key} (hq : Base q) (he : e ∈ group q) (hs : s ∈ kids) :
    Block q e s := by
  rcases hq with rfl|rfl
  · rw [show group 67 = bc67_0 ++ (bc67_5 ++ (bc67_10 ++ (bc67_15 ++ (bc67_20 ++ (bc67_25))))) by rfl] at he
    simp only [List.mem_append] at he
    rcases he with he|he|he|he|he|he
    · exact bc67_0ok _ he _ hs
    · exact bc67_5ok _ he _ hs
    · exact bc67_10ok _ he _ hs
    · exact bc67_15ok _ he _ hs
    · exact bc67_20ok _ he _ hs
    · exact bc67_25ok _ he _ hs
  · rw [show group 81 = bc81_0 ++ (bc81_5 ++ (bc81_10 ++ (bc81_15))) by rfl] at he
    simp only [List.mem_append] at he
    rcases he with he|he|he|he
    · exact bc81_0ok _ he _ hs
    · exact bc81_5ok _ he _ hs
    · exact bc81_10ok _ he _ hs
    · exact bc81_15ok _ he _ hs

end

section
variable {a b c d p : ℕ → ℝ} {q e i j k : ℕ}

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16384 in
lemma trim (ab : duo a b) (size : (delta a b).card ≠ 2)
    (hq : Base q) (he : e ∈ group q)
    (mq : sc a (test q)^2 = sc b (test q)^2)
    (me : sc a (test e)^2 = sc b (test e)^2) : False := by
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,hjI,hkI,sub⟩ := coverChanges ab
  have eq : delta a b = {i,j,k} :=
    eq_of_subset_of_card_le ((subsetChanges ab.left ab.right).trans sub)
      (by rw [triCard ij jk]; have := ab.two; omega)
  have tab : rule i j k q := by
    rcases hq with rfl|rfl
    · exact (cert i hi j hj k hk).1
    · exact (cert i hi j hj k hk).2
  have nil : Moment a b (adj 174) := tailMoment _
  have tri := tridet ab ij jk eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp mq with lin|neg
  · have m := vanishes (baseMem hq) lin
    have hh := tab.1.resolve_left (not_not.mpr (tridet ab ij jk eq u v _ (avgZero _).1 (avgZero _).2 m))
    have aux (w y : ℕ → ℤ) (hw : Moment a b w) (hy : Moment a b y)
        (block : minor w y (f e) i j k ≠ 0 ∧
        (Disjoint (r i) (test e) ∨ Disjoint (r j) (test e) ∨ Disjoint (r k) (test e))) : False := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp me with hh|hh
      · exact block.1 (tri w y _ hw hy (vanishes (groupMem hq he) hh))
      · have hr := hitRow ab (groupMem hq he) hh
        rw [eq] at hr
        rcases block.2 with hd|hd|hd
        · exact (hr i (by simp)).1 hd
        · exact (hr j (by simp)).1 hd
        · exact (hr k (by simp)).1 hd
    rcases hh with mem|⟨rfl,rfl,rfl,rfl⟩
    · exact aux _ _ nil m (blocks (s:=⟨i,j,k⟩) hq he mem)
    · exact aux u v (avgZero _).1 (avgZero _).2 (lone e he)
  · have hr := hitRow ab (baseMem hq) neg
    rw [eq] at hr
    have help (x) (hx : x ∈ I) (h : x ∈ ({i,j,k} : Finset ℕ)) : hit q x := by
      rcases hq with rfl|rfl
      · exact (hitCheck x hx).1 (hr x h)
      · exact (hitCheck x hx).2 (hr x h)
    rcases tab.2 with hn|hn|hn|hn
    · exact hn (help _ hi (by simp))
    · exact hn (help _ hjI (by simp))
    · exact hn (help _ hkI (by simp))
    · exact hn (tri u v _ (avgZero _).1 (avgZero _).2 nil)

end

section
variable {a b c d p : ℕ → ℝ} {q e i j k : ℕ}

def May (q i j : ℕ) : Prop :=
  u i*v j - u j*v i = 0 ∧
  (u i*f q j - u j*f q i = 0 ∨ meets (test q) i ∧ meets (test q) j)
instance (q i j : ℕ) : Decidable (May q i j) := by unfold May; infer_instance

lemma possible (ab : duo a b) (hq : q ∈ J) (he : delta a b = {i,j})
    (hne : i ≠ j) (h : sc a (test q)^2 = sc b (test q)^2) : May q i j := by
  have det := twoDet ab hne he
  refine ⟨det u v (avgZero _).1 (avgZero _).2,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact Or.inl (det u _ (avgZero _).1 (vanishes hq h))
  · have hr := hitRow ab hq h
    rw [he] at hr
    exact Or.inr ⟨hr i (by simp),hr j (by simp)⟩

def small : Finset ℕ := {23,45,109,150}

def Adj (i j : ℕ) := i = j ∨ j ∈ nbr i ∨ i ∈ nbr j
instance (i j : ℕ) : Decidable (Adj i j) := by unfold Adj; infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32768 in
lemma reach : ∀ i ∈ I, Adj i 45 → Adj i 109 → i ∈ small := by decide +kernel

lemma adjTri (a b c : ℕ) (ab : b ∈ nbr a) (ac : c ∈ nbr a) (bc : c ∈ nbr b)
    (hi : i ∈ ({a,b,c} : Finset ℕ)) (hj : j ∈ ({a,b,c} : Finset ℕ)) : Adj i j := by
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> unfold Adj <;> tauto

def noPair (i : ℕ) : Prop := ∀ j ∈ nbr i, ¬ May 81 i j
instance (i : ℕ) : Decidable (noPair i) := by unfold noPair; infer_instance
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo0 : ∀ i : Fin 3, noPair (0+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo1 : ∀ i : Fin 2, noPair (3+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo2 : ∀ i : Fin 2, noPair (5+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo3 : ∀ i : Fin 2, noPair (7+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo4 : ∀ i : Fin 3, noPair (9+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo5 : ∀ i : Fin 2, noPair (12+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo6 : ∀ i : Fin 3, noPair (14+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo7 : ∀ i : Fin 3, noPair (17+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo8 : ∀ i : Fin 4, noPair (20+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo9 : ∀ i : Fin 3, noPair (24+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo10 : ∀ i : Fin 24, noPair (27+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo11 : ∀ i : Fin 24, noPair (51+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo12 : ∀ i : Fin 42, noPair (75+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma bcNo13 : ∀ i : Fin 58, noPair (117+i.val) := by decide +kernel

set_option maxHeartbeats 1200000 in
lemma no81 (i : ℕ) (hi : i ∈ I) : noPair i := by
  have h : i < 175 := mem_range.mp hi
  by_cases hx0 : i < 3
  · exact Eq.mp (congrArg noPair (show 0+(i-0)=i by omega)) (bcNo0 ⟨i-0,by omega⟩)
  by_cases hx1 : i < 5
  · exact Eq.mp (congrArg noPair (show 3+(i-3)=i by omega)) (bcNo1 ⟨i-3,by omega⟩)
  by_cases hx2 : i < 7
  · exact Eq.mp (congrArg noPair (show 5+(i-5)=i by omega)) (bcNo2 ⟨i-5,by omega⟩)
  by_cases hx3 : i < 9
  · exact Eq.mp (congrArg noPair (show 7+(i-7)=i by omega)) (bcNo3 ⟨i-7,by omega⟩)
  by_cases hx4 : i < 12
  · exact Eq.mp (congrArg noPair (show 9+(i-9)=i by omega)) (bcNo4 ⟨i-9,by omega⟩)
  by_cases hx5 : i < 14
  · exact Eq.mp (congrArg noPair (show 12+(i-12)=i by omega)) (bcNo5 ⟨i-12,by omega⟩)
  by_cases hx6 : i < 17
  · exact Eq.mp (congrArg noPair (show 14+(i-14)=i by omega)) (bcNo6 ⟨i-14,by omega⟩)
  by_cases hx7 : i < 20
  · exact Eq.mp (congrArg noPair (show 17+(i-17)=i by omega)) (bcNo7 ⟨i-17,by omega⟩)
  by_cases hx8 : i < 24
  · exact Eq.mp (congrArg noPair (show 20+(i-20)=i by omega)) (bcNo8 ⟨i-20,by omega⟩)
  by_cases hx9 : i < 27
  · exact Eq.mp (congrArg noPair (show 24+(i-24)=i by omega)) (bcNo9 ⟨i-24,by omega⟩)
  by_cases hx10 : i < 51
  · exact Eq.mp (congrArg noPair (show 27+(i-27)=i by omega)) (bcNo10 ⟨i-27,by omega⟩)
  by_cases hx11 : i < 75
  · exact Eq.mp (congrArg noPair (show 51+(i-51)=i by omega)) (bcNo11 ⟨i-51,by omega⟩)
  by_cases hx12 : i < 117
  · exact Eq.mp (congrArg noPair (show 75+(i-75)=i by omega)) (bcNo12 ⟨i-75,by omega⟩)
  exact Eq.mp (congrArg noPair (show 117+(i-117)=i by omega)) (bcNo13 ⟨i-117,by omega⟩)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32768 in
lemma rival : ∀ q ∈ group 67, ∀ i ∈ small, ∀ j ∈ small,
    i < j → May q i j → i = 45 ∧ j = 150 := by decide +kernel

lemma extract (ab : duo a b) (h : (delta a b).card = 2) :
    ∃ i ∈ I, ∃ j ∈ nbr i, i < j ∧ delta a b = {i,j} := by
  obtain ⟨i,j,ij,he⟩ := card_eq_two.mp h
  have edge (i j) (ij : i < j) (he : delta a b = {i,j}) :
      i ∈ I ∧ j ∈ nbr i := by
    have ii : i ∈ delta a b := by rw [he]; simp
    have jj : j ∈ delta a b := by rw [he]; simp
    have hi := deltaSub _ _ ii
    have hj := deltaSub _ _ jj
    exact ⟨hi,Extension.fromRows hi hj ij
      (closeRows (a+b) (fun x hx => add_pos (ab.1 x hx) (ab.2.1 x hx)) hi hj ij
        (middle a b hi (ab.2.2.1 i hi) (by rw [difference]; exact sub_ne_zero.mpr (mem_filter.mp ii).2))
        (middle a b hj (ab.2.2.1 j hj) (by rw [difference]; exact sub_ne_zero.mpr (mem_filter.mp jj).2)))⟩
  rcases lt_or_gt_of_ne ij with lt|lt
  · obtain ⟨hi,hj⟩ := edge _ _ lt he
    exact ⟨i,hi,j,hj,lt,he⟩
  · rw [pair_comm] at he
    obtain ⟨hj,hi⟩ := edge _ _ lt he
    exact ⟨j,hj,i,hi,lt,he⟩

end

section
variable {a b c d p : ℕ → ℝ} {q e i j k : ℕ}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma properCut {U V : Finset ℕ} (uv : U ⊂ V) (vd : V ⊆ D) (ha : ∀ x ∈ D, 0 < a x) :
    sc a V < sc a U := by
  have hs : ∑ x ∈ U, a x ≤ ∑ x ∈ V, a x :=
    sum_le_sum_of_subset_of_nonneg uv.1 (fun x hx _ => (ha x (vd hx)).le)
  have hh := lt_of_le_of_ne hs (fun h => uv.2 (rigid a ha uv.1 vd h).ge)
  rw [measure _ _ vd,measure _ _ (uv.1.trans vd)]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hh (by norm_num)) _


lemma equalAbs (ha : good p a) (hc : good p c) (hi : i ∈ I) : |sc a (r i)| = |sc c (r i)| := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((ha.2 _ hi).symm.trans (hc.2 _ hi)) with h|h
  · rw [h]
  · rw [h,abs_neg]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma focus (ab : duo a b) (hz : delta a b = {45,109})
    (mq : sc a (test 67)^2 = sc b (test 67)^2) :
    2 * |sc a (r 45)| < |sc a (r 150)| := by
  have ht := cancellation ab (adj 174) (tailMoment _)
  rw [hz,sum_insert (by decide),sum_singleton] at ht
  have q67 : 67 ∈ J := by decide
  have rev : sc a (test 67) = -sc b (test 67) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp mq with h|h
    · have hbad := twoDet ab (by decide) hz u _ (avgZero _).1 (vanishes q67 h)
      exact False.elim ((by decide +kernel : u 45*f 67 109 - u 109*f 67 45 ≠ 0) hbad)
    · exact h
  have h1 : sc a (r 150) = sc b (r 150) := by
    by_contra hh
    have h : 150 ∈ delta a b := mem_filter.mpr ⟨by decide,hh⟩
    rw [hz] at h
    exact (by decide : 150 ∉ ({45,109} : Finset ℕ)) h
  have h2 : test 67 ⊂ r 150 := by decide
  have hs := (rowOK 150 (by decide)).1
  have ha := properCut h2 hs ab.1
  have hb := properCut h2 hs ab.2.1
  rw [← h1,← neg_eq_iff_eq_neg.mpr rev] at hb
  have bound : |sc a (test 67)| < |sc a (r 150)| :=
    lt_of_lt_of_le (abs_lt.mpr ⟨by linarith only [ha],by linarith only [hb]⟩) (neg_le_abs _)
  have calcEq : ∑ i ∈ I, (f 67 i:ℝ)*sc (a-b) (r i) =
      2 * (f 67 45 * sc a (r 45) + f 67 109 * sc a (r 109)) := by
    rw [← sum_subset (deltaSub a b)]
    · have t1 := reverseRow ab (show 45 ∈ delta a b by rw [hz]; simp)
      have t2 := reverseRow ab (show 109 ∈ delta a b by rw [hz]; simp)
      rw [hz,sum_insert (by decide),sum_singleton,difference,difference,
          ← neg_eq_iff_eq_neg.mpr t1,← neg_eq_iff_eq_neg.mpr t2]
      ring
    · intro i hi hn
      have hh : sc a (r i) = sc b (r i) :=
        by_contra fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      rw [difference,hh,sub_self,mul_zero]
  rw [testMoment _ q67,scoreSub,← neg_eq_iff_eq_neg.mpr rev] at calcEq
  rw [show adj 174 45 = -7678 by decide +kernel, show adj 174 109 = -4092 by decide +kernel] at ht
  rw [show f 67 45 = -7788528 by decide +kernel,show f 67 109 = 2334816 by decide +kernel] at calcEq
  norm_num [denominator] at ht calcEq
  have rel : sc a (test 67) = -(691 / 62:ℝ) * sc a (r 45) := by linarith only [ht,calcEq]
  apply lt_of_le_of_lt _ bound
  rw [rel,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 691/62)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma mismatch (pa : good p a) (pc : good p c) (ab : duo a b) (cd : duo c d)
    (hz : delta a b = {45,109}) (hw : delta c d = {45,150})
    (mq : sc a (test 67)^2 = sc b (test 67)^2) : False := by
  have ht := cancellation cd (adj 174) (tailMoment _)
  rw [hw,sum_insert (by decide),sum_singleton,show adj 174 45 = -7678 by decide +kernel,
    show adj 174 150 = 6050 by decide +kernel] at ht
  norm_num at ht
  have he : sc c (r 150) = (349/275:ℝ) * sc c (r 45) := by linarith only [ht]
  have hb := focus ab hz mq
  rw [equalAbs pa pc (by decide : 45 ∈ I),equalAbs pa pc (by decide : 150 ∈ I),
    he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<349/275)] at hb
  exact (not_le.mpr hb) (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

end

section
variable {a b c d p : ℕ → ℝ} {q e i j k : ℕ}

lemma good.change (pa : XFour.good p a) (pc : XFour.good p c) : XFour.good a c :=
  ⟨pc.1,fun _ hi => (pa.2 _ hi).symm.trans (pc.2 _ hi)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma dual (ha : good p a) (hb : good p b) (hc : good p c) (hd : good p d)
    (ab : duo a b) (cd : duo c d) (hq : Base q) (he : e ∈ group q)
    (mq : sc a (test q)^2 = sc b (test q)^2)
    (me : sc c (test e)^2 = sc d (test e)^2) : False := by
  have sab : (delta a b).card = 2 :=
    by_contra fun hn => trim ab hn hq he mq (transport ha hb hc hd ab cd hn _ me)
  have scd : (delta c d).card = 2 :=
    by_contra fun hn => trim cd hn hq he (transport hc hd ha hb cd ab hn _ mq) me
  obtain ⟨i,hi,j,hj,ij,eq⟩ := extract cd scd
  have cand := possible cd (groupMem hq he) eq ij.ne me
  rcases hq with rfl|rfl
  · have heq := onlySecond a b ab sab mq
    obtain ⟨x,hx,y,hy,z,hz,_,_,_,_,sub⟩ := coverChanges ab
    obtain ⟨xz,yz⟩ := mem_inter.mp hz
    have fir := (subsetChanges ab.left ab.right).trans sub
    have sec := (subsetChanges (good.change ha hc) (good.change ha hd)).trans sub
    rw [heq] at fir
    rw [eq] at sec
    have h45 := fir (show 45 ∈ ({45,109} : Finset ℕ) by simp)
    have h109 := fir (show 109 ∈ ({45,109} : Finset ℕ) by simp)
    have hs (u) (hu : u ∈ I) (hm : u ∈ ({i,j} : Finset ℕ)) : u ∈ small :=
      reach u hu (adjTri x y z hy xz yz (sec hm) h45) (adjTri x y z hy xz yz (sec hm) h109)
    obtain ⟨rfl,rfl⟩ := rival _ he i (hs i hi (by simp)) j
      (hs j (deltaSub c d (by rw [eq]; simp)) (by simp)) ij cand
    exact mismatch ha hc ab cd heq eq mq
  · obtain ⟨i',hi',j',hj',lt,eq'⟩ := extract ab sab
    exact no81 i' hi' j' hj' (possible ab (by decide : 81 ∈ J) eq' lt.ne mq)

def Valid (V : Finset ℕ) :=
  ∀ p : ℕ → ℝ, (∀ x ∈ D, 0 < p x) → ∃ j ∈ V, resolves p (test j)

lemma validPair (hq : Base q) (he : e ∈ group q) : Valid {q,e} := by
  intro p _
  by_cases h : resolves p (test q)
  · exact ⟨q,by simp,h⟩
  refine ⟨e,by simp,?_⟩
  by_contra g
  unfold resolves at h g
  push Not at h g
  obtain ⟨a,b,ha,hb,mq,ne⟩ := h
  obtain ⟨c,d,hc,hd,me,nf⟩ := g
  exact dual ha hb hc hd (ha.join hb ne) (hc.join hd nf) hq he mq me

end

section

def decode (n a x : ℕ) := (a >>> (n*x)) % (2^n)
def Match (n a b w : ℕ) (U : Finset ℕ) : Prop :=
  (∑ x ∈ U, decode n a x) = (∑ x ∈ U, decode n b x) ∨
  (∑ x ∈ U, decode n a x) + (∑ x ∈ U, decode n b x) = w
instance (n a b w : ℕ) (U : Finset ℕ) : Decidable (Match n a b w U) := by
  unfold Match; infer_instance

def Check (V : List ℕ) (n x w a b : ℕ) : Prop :=
  x ∈ D ∧ decode n a x ≠ decode n b x ∧
  (∀ y ∈ D, 0 < decode n a y ∧ 0 < decode n b y) ∧
  (∑ y ∈ D, decode n a y) = w ∧ (∑ y ∈ D, decode n b y) = w ∧
  (∀ i ∈ I, Match n a b w (r i)) ∧
  ∀ j ∈ V, j ∈ J ∧ Match n a b w (test j)
instance (V : List ℕ) (n x w a b : ℕ) : Decidable (Check V n x w a b) := by
  unfold Check; infer_instance

def Spoil (V : List ℕ) := ∀ i ∈ V, ∀ j ∈ V, ¬ Valid {i,j}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma spoil (V : List ℕ) (n x w a b : ℕ) (ok : Check V n x w a b) : Spoil V := by
  obtain ⟨hx,ne,pos,aw,bw,orig,extra⟩ := ok
  let A (t : ℕ) : ℝ := decode n a t
  let B (t : ℕ) : ℝ := decode n b t
  have same (U : Finset ℕ) (hu : U ⊆ D) (h : Match n a b w U) : sc A U ^ 2 = sc B U ^ 2 := by
    have ta : (∑ t ∈ D, A t) = (w:ℝ) := by unfold A; exact_mod_cast aw
    have tb : (∑ t ∈ D, B t) = (w:ℝ) := by unfold B; exact_mod_cast bw
    rw [measure _ _ hu,measure _ _ hu,ta,tb]
    rcases h with h|h
    · have hh : (∑ t ∈ U, A t) = ∑ t ∈ U, B t := by unfold A B; exact_mod_cast h
      rw [hh]
    · have hh : (∑ t ∈ U, A t) + (∑ t ∈ U, B t) = (w:ℝ) := by unfold A B; exact_mod_cast h
      apply sq_eq_sq_iff_eq_or_eq_neg.mpr
      exact Or.inr (by linarith only [hh])
  have ha : ∀ y ∈ D, 0 < A y := by
    intro y hy
    exact Nat.cast_pos.mpr (pos y hy).1
  have hb : ∀ y ∈ D, 0 < B y := by
    intro y hy
    exact Nat.cast_pos.mpr (pos y hy).2
  have ag : good A B := ⟨hb,fun i hi => same _ (rowOK _ hi).1 (orig i hi)⟩
  intro i hi j hj valid
  obtain ⟨k,hk,win⟩ := valid A ha
  have km : k ∈ V := by
    rcases mem_insert.mp hk with rfl|h
    · exact hi
    · rwa [mem_singleton.mp h]
  obtain ⟨inJ,bad⟩ := extra k km
  have eq := win A B ⟨ha,fun _ _ => rfl⟩ ag (same _ (rangeQ inJ).2.2.1 bad)
  exact ne (Nat.cast_injective (R:=ℝ) (eq x hx))

def list0 : List ℕ := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,68,69,70,71,72,73,74,75,76,77,78,79,80,82,83,84,85,86,87,88,89,90]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose0 : Spoil list0 :=
  spoil _ 23 22 13727208 0x400a248050d5007b9200225c01f9f80653d0099b2015e8c02bd18057a300af46013364033008057a300af460133640266c8057a30099b2015e8c02bd1804cd9004e42009c8403ead807d5b00fab6009c840266c804cd900af46022444037ee808af501290e009c840389f008e3a00817800292802b5500660c00970c00dc800309f00369800ffb800e5b000b21006d5c00e0a001e23002c7b00713e012fcc0116a0025c3004b8600b1ec012e18022d4004b8600b1ec017b5002c7b005a9600b52c012798025c30058f6013b880163d8025c3004b8600970c0163d802c7b0058f600970c0662d40bb6881b4ed02ca1a071ecc0d3a981b1770293da06a724012e081817f02da6a0667140bda88186d103d72a069d4c0d18c81d0d30309ea0613d40d8bb81a99f008c4206a67c0c66681a753034ea6063c640c666818ccd03533e063c640c78c816295034ea6069d4c0e2a581b1770309ea063c640c666e75c3b00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f004bcc0097980162c00291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e 0x291ec048198053a700cd66026f940329e803f3f00af460133640266c804cd90099b2015e8c01f3d804cd90099b2015e8c02bd1804cd900af460133640266c8057a300fab601f56c01390802721004e4201f56c02bd18057a30099b2006dac01a4f801987001fea01f56c0199f00164200c7800268c8026e9003e7000b1ec01b5700219f006de400494001ac400471d00372000685800afc0025c300333e00192c017b5002c7b0058f600970c0163d802f6a0058f600970c0116a0025c30049e60093cc016a5802c7b004b86015668012e1802c7b0058f600b1ec012e18025c3004b8600b1ec0676dc0dfcd81817f03a2be05bae40c78c8184f503d8fe06328c03f5d81b4ed03926e06729c0dd8d81af9b0295ae063c640c9a98165990362ee06c5dc0c27a818ccd00bcb60633340d4cf818f19031e32069d4c0d4cf81a99f03199a069d4c0d3a981d3d7031e32063c640b8908184f50362ee069d4c0d4cfe6e34100a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f0058b000b160012f300291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e00a47c0148f80291f00523e (by decide +kernel)

end

section
def list1 : List ℕ := [50,67]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose1 : Spoil list1 :=
  spoil _ 18 15 315500 0x2a30067c028d00900025000b5c02170093802a000a8002a000a80024e0083402a000a80024e0093802a00093802a000a80024e00ab402ad00904030100c0401ed00938024e00a8001f80113002930070801ed006e401f700784036400a38029500b6001ab009a001fa00d28027400bdc02a700c2801dc00858027900004020800b6002d80085802d80082002d80085802e60085802e600b98020800b60021600b60021600b6002d800b60021600858021600b60016e0093001b6012d8022e008fc02cb00cec020000800031d00b34030700978019d008f402e40079c02e000e68039a0055044f900828026c00a0802ff00bfc01ef00a080282009b001ef007bc02cf00bfc0224004fc02cb0088e1ff300a084a5f009dc0277009dc0277009dc0277009dc477b009dc0277009dc0277009dc0277009dc0277009dc0277009dc027710a340277009dc0277009dc0277009dc0277009dc027700a480292009700277009dc0277009dc0277009dc0277009dc0277009dc0277009dc0277009dc0277 0x24b00d3c026100ab8029e0085c02d700a80024e00938024e0093802a000b84024e0093802a000a80024e00a80024e0093802a000904024100ab401ed007b4030100a8002a00093802f600288025b00cb0030100cd402f700c34018a00980025900858034300a1802f400690027a007dc024700790031200b600275013b402e600858021600b60021600b98021600b60020800b6002080082002e60085802d80085802d80085802160085802d800b6002d800858038000a880338000e002c000abc0223006cc02ee00bb801d10088401e700a40035100ac4020a00c1c020e00550015400e68450f00b900282009b001ef007bc02ff009b0026c00a0802ff00bfc021f007bc02ca00ebc022300b2e1c95009b04985009dc0277009dc0277009dc0277009dc477b009dc0277009dc0277009dc0277009dc0277009dc0277009dc027710a340277009dc0277009dc0277009dc0277009dc027700970025c00a480277009dc0277009dc0277009dc0277009dc0277009dc0277009dc0277009dc0277 (by decide +kernel)

def list2 : List ℕ := [54,67]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose2 : Spoil list2 :=
  spoil _ 20 18 1248432 0x53600e7000d4e006200092d00b0a008a0007ab0078500bff00bff00bff007ab0069e007850078500c25007ab00bff007ab00bff00bff007ab006990069900d11005b8005b800df200c2500c250078500dc100af6006d300ae500df20114200a0c00c7b00a170074000ac2008d7003b700c1b007bd0081400b250099e00420009ed00adb00ad3009e90097e00dc2008d7008d700ad3008d700dc2008d700ad3005e800ad3005e8005e800dc2008d700ad3008d700ad3008d7008d7008d700ad300ad300ad3008d700ed2007970099e0008f013a90088300e3d0067f00b350075a00a0c00b45008610070d00cbe00b7b0050500f2400d020056d0056d00e3d0089800a2b0089800b1210546005a400e0600b1200b120089800e0600e0600a8a005a48628a00d3b00e3d0056d00b2700698126a0005fa005fa00db0009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d510977009d5009d5009d5009d5009d5009d500e4f00e4f0055b1134c009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5 0xe740053a0065c00d8a00a7d008a000b0a00bff00c25007ab007ab007ab00bff00d0c00c2500c250078500bff007ab00bff007ab007ab00bff00d1100d110069900df200df2005b8007850078500c25005e9008b400cd7008c5005b8002680099e0072f0099300c6a008e800ad300ff30078f00bed00b960088500a0c00f8a009bd008cf008d7009c100a2c005e800ad300ad3008d700ad3005e800ad3008d700dc2008d700dc200dc2005e800ad3008d700ad3008d700ad300ad300ad3008d7008d7008d700ad3004d800c1300a0c0131b0000100b270056d00d2b0087500c500099e0086500b4900c9d006ec0082f00ea500486006a800e3d00e3d0056d00b120097f00b120089810da800e06005a4008980089800b12005a4005a40092000e0685c3a0066f0056d00e3d0088300d121274c00db000db0005fa009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d510977009d5009d5009d5009d5009d5009d50055b0055b00e4f1134c009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5009d5 (by decide +kernel)

def list3 : List ℕ := [56,67]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose3 : Spoil list3 :=
  spoil _ 20 9 2262216 0x10056f0168f00f8b00fef010bb01331015930145900e5900e5900e5901593015f1014590145900f930159300e590159300e5900e59015930122f0122f011bd01bf501bf5007f700f9300f930145901d5f016fb0138300c4900f4100cc701fe300be700f9b01225016310139b0166d016fd00b8b01b39014f300b53014c900f0b013b30179b016ff0148100b9300c5100c510179b00c5100b9300c510179b018591ea97018590185900b9300c51010510139b010510139b0139b0139b010510179b0179b00c510087a0108a018d601a0800dfc019fe015fe0129c0130200bb800b1600f1000f860136c00d9e019a201ba2014660181a1e0ea00dee015fe019ce00e4a019ce00a1e016ec016ec00d0000a1e1cb24019ce00d0000d00f2260016ec012b400d04015fe00dee009ee0101e21e80011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f600aac011f6011f6011f6011f6011f6011f6011f6011f6011f600bf600bf6017f6011f6011f6011f6011f6011f6011f6011f600aac01940011f6011f6011f6011f6011f6011f6011f6011f6011f6 0x23eb01e7d00d5d01461013fd01331010bb00e5900f9301593015930159300e5900dfb00f9300f930145900e590159300e59015930159300e59011bd011bd0122f007f7007f701bf5014590145900f930068d00cf101069017a3014ab01725004090180501451011c700dbb0105100d7f00cef01861008b300ef90189900f23014e10103900c5100ced00f6b018590179b0179b00c510179b018590179b00c5100b931df4d00b9300b93018590179b0139b010510139b0105101051010510139b00c5100c510179b01b720136200b16009e4015f0009ee00dee01150010ea01834018d6014dc01466010800164e00a4a0084a00f8600bd21e8fa015fe00dee00a1e015a200a1e019ce00d0000d00016ec019ce1dad400a1e016ec016ecf2cc000d0001138016e800dee015fe019fe013ce21728011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f6011f601940011f6011f6011f6011f6011f6011f6011f6011f6011f6017f6017f600bf6011f6011f6011f6011f6011f6011f6011f60194000aac011f6011f6011f6011f6011f6011f6011f6011f6011f6 (by decide +kernel)

def list4 : List ℕ := [57,58,62,67,77]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose4 : Spoil list4 :=
  spoil _ 15 11 57640 0x4026805100fe020c02380bf014a0184030806100c20294045e0fa00c23df00528061014a018403080a50136026c035806b00d6026c05280a500c20334061808100ce026c03500c001480170044008000c001b804c0060012c0320023007a010c0168074006a00dc01880300060014c01f8031007e0110029004400a40148018803f00a601440298030006000c00298044008800fc016005f00a001d001c003300c8011402e804b008a014c01a00410090014c021004f0de6007c00f806400a20104028803200840108020803200640144020804100900108021002200c8007c028005300840106020c04180830106020c04180830106020c041808300be017c04180a70106020c04180830106020c04180830106020c04180830106020c0418083010601040208083018a020c04180830106020c6a700830106020c0418083 0x41405c80b5010e020c05f804700c2029405280a5014a018403de17a014a3ce003080a500c20294052806100d601ac04d809b013601ac0308061014a00e40218085013e01ac04e004600c402a803f0086014c026003700a600e000f8060008c010002b000f009c0130029005300a600c00220052008800fc018803f006200c40290044006000c8018005300a6014c018003f007e011002b80240066003c0258050003e00f80130038007c00c00278042007600c002080340dbc0190032001f00640108019005100820104021005100a200c80210042007601040208061003e0190019803000820106020c04180830106020c04180830106020c0418083014e029c041805f0106020c04180830106020c04180830106020c04180830106020c04180830106031406280830082020c04180830106020c6a700830106020c0418083 (by decide +kernel)

def list5 : List ℕ := [50,67,71]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose5 : Spoil list5 :=
  spoil _ 17 18 294318 0xaf007dc012b016480e2c04b602430135004bc04680234011a009a8034a012f009780dbc04d402340135008d00468026a0116008b004e402720139008b006de036f009780ff401ba023501d9008b005360172024e80628037a0085012e80d4003f402ff0100807280658014e0187003b00482029b01ca80e9404ba025d012080974074a025d0120803e4048200f9007c80e9404ba0241012e8090404ba025d012e8090404820241012e80b00043c023500a1004e4024202bf014900b5406ca03ba016d8071403d2041000828007004920206fbea0077c8b6400a001be8028007fc02260113009e007fc03fe0050009e004f03f86011300484035602bf00ef80df405f2441401278093c049e024f01278093c049e024f01278093c049e024f01278093c049e024f007f0093c01fc03a001278093c049e02df016f806fc049e035401aa00528049e3c0601278093c049e024f01278093c049e024f01278093c049e024f01278093c049e024f 0x7880160037300ea8044c0486025b011a00dbc04d4026a0135008d005f2036f01b7804bc0468026a011a009a804d402340139009c80458022c0116009c8025e012f01b780284078202690076009c80406032c000080c5005c204190120805380548019f014e80b5002e4035000c800ec804ba02030084803e404820241012e8090401f20241012e80e9404ba03a501d2803e40482025d0120809740482024101208097404ba025d0120807780500026901ae00d9406fa01df010600724027200e400e180b64056a008e01cc8120804aa0298fdab00afc89a403fe009080ff801400278013c00898014000a001ff00898044c3d24013c00df405e601df015f80484034a467001278093c049e024f01278093c049e024f01278093c049e024f01278093c049e024f01d00093c074000fe01278093c049e01bf00df80b7c049e014a00a500d50049e3c0601278093c049e024f01278093c049e024f01278093c049e024f01278093c049e024f (by decide +kernel)

def list6 : List ℕ := [67,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose6 : Spoil list6 :=
  spoil _ 23 3 13393212 0x2873805593004f2001245802e1d8029da007e6800ed3000bcc802dc2005b8400b70801da6001dcc0029c800539002a15003b4c005b8400ed30016e1002dc20076980102d00205a00285a0050b400a1680205a00542a00a85400539001b10004f6e0073560154700205a0000008022f50107e601c73c0378f803d7300e7660187f40200680693f00f40e01706c0579380701f00e70a011d6c02f348031bd0068e601e7f4039d98073b300bcd201cecc03cfe8073b300bcd201607c02f3480581f00b03e01e7f4039d9805e6900e7660179a4039d98073b300e7660179a402f34805e6900e76600feec056f48073c300cdb201671400f9180766700a1ca01e15c03c2b80905701708a01b614035dc8b13df001e02016ecc0324bd9df8d00b76a016ed403b33804afd00f7a6012bf40438f80880501100a01285c0438f80871f0095fa01285c0250b8075cf01100a007c8c02e9480766700b76a02cbe45cdcc8c3cdf00d21c2df6200348700690e00d21c01a4380348700690e00d21c01a4380348700690e006e2000dc4003487009b0c00d21c01a4380348700690e00d21c01a4380348700690e00d21c01a4380348700690e00d21c01a4380348700690e00d21c01a4380348700690e00d21c01a438034870063a400c748026b2804d65006e78006ea401a4380348700690e 0xc1380137b0082fc007fe000669803f340053b400b708028ba803b4c00769800ed30016e1004b4200a8540150a800a72002dc200769800b70801da6003b4c005b8400a1680142d0040b40081680102d00142d0014e40029c80150a8019770019a0005ec6004fc80142d00690d80af27009c520181340317e8094a900bcd201c07c049078068dd00b02a01d8040117a8061fd00bd2e022b04039d980a05f013b5201607c02f34805e6900e7660179a402c0f805e6900e76601e7f4039d98079fd00f3fa01607c02f348073b300bcd201cecc02f34805e6900bcd201cecc039d98073b300bcd202498401219805e5900d68601e15c0597c805bb501026e01671402ce28041c50033ae01925c033318b151501863601d9a4036c2d9de6700ecce01d99c02dda80871f00ac92021c7c0257e804a1700942e0220140257e804afd010e3e02201404402805c4d00942e02cbe403a79805bb500ecce007c8c5afbb8c626900d21c2df6200348700690e00d21c01a4380348700690e00d21c01a4380348700690e013618026c300348700371000d21c01a4380348700690e00d21c01a4380348700690e00d21c01a4380348700690e00d21c01a4380348700690e00d21c01a4380348700690e00d21c01a43803487006e7800dcf000dd4801ba90063a401359401a4380348700690e (by decide +kernel)

def list7 : List ℕ := [67,74]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose7 : Spoil list7 :=
  spoil _ 21 9 2583624 0xbc00eaa0141b009c0802e54022560175d00a208037240288e00dc9006e4806afc02d9e00dc9006e4806afc028820144700a2080511c0288e014410078a803c54032e60197300cb9803c540357e01abf006e480a21c039f201a9b0135a802844028ba019ef127838020fc02e4a0132300798803a1c02ef6012d300e3580634c0132a014fd0107f805634028a601adb00d80804e4c0286a0143500a298050d4027260143500a298053d4028a6014f500a7a804e4c0286a019570079880655c01e6200f310079880655c028a60145300a1a804530028500176c10c0b003c2001bb0022ae006060051f00330001e8c00905003b80012bc0197600e814531600335002082002ed0017680455c0132000854004c8002ad00195a00cad003cb802ad00156800990003cb801e5c00e0a00cad004b7001e34022ae002ed006ac002ad02639400a22005110028880144400a22005110028880144400a22005110028880144400a2200511002888014440036a00652000da8021b400a22005110028880144400a22005110028880144400a22005110028880144400a22005110028880144400a2200652001e800144411bb8005110028880144400a220051100288801444 0xa164042660146d00a838073cc02eba0112b00a23806afc0288201abf00d5f8037240237201abf00d5f8037240288e0144100a23805104028820144700cb98065cc01e2a00f150078a8065cc01b9200dc900d5f8000040171e00ded000e98079dc0285600e9912430808124022c60156500cab8068040221a015b50060e803ed403de60138b003c4804bec0286a00dad006c38053d4028a60145300a1a80514c029ea0145300a1a804e4c0286a01393009c98053d4028a600f3100cab803cc4032ae0195700cab803cc40286a0143500a29805cf0028c00111c102dd00660003560005da00e3e00503001e10009fc00b3f0066a003e5400f12005c345800001dc00080601157008ab800bb40156800bf00055a00264000f2e00797006568026400132000ab4006568032b401a7e007970056b0032dc005da011570037600264025c5c00a22005110028880144400a22005110028880144400a22005110028880144400a220051100288801444010da003d0004368006d400a22005110028880144400a22005110028880144400a22005110028880144400a22005110028880144400a22003d00032900144411bb8005110028880144400a220051100288801444 (by decide +kernel)

def list8 : List ℕ := [67,75]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose8 : Spoil list8 :=
  spoil _ 22 48 8088500 0x2178012a18058a0010278034fc0059f8067e400f920030a2010068030a200c28804dc0013cc8030a200c28804dc000f9200401a00f9200401a01006803e48011c980472600dcf00373c00dcf00472601370004dc000c288058080048380588801d5200472600a7c404ff10101d467641017bec02a8500cb3c075f10000040503f0103640369d00b9c401e6700ce7403701012e4c0396901e51404de900cb3c71c2b012e4c01cd90137a401cd901862403079012e4c0307900c1e404de900cb3c04b9300cb3c04b9300cb3c032cf00cb3c04b93012e4c04b9300cb3c03594014e200744600234004c3e014be804c2a0121280481a00c89000a1c1c74e4050c800b9b807d78d93af403d0400b6680429400c8e0032380130a804cd001057804cd000c64804c7c0131f0031e601aaf006abc004e98031e600c798000f20131f003d0401015004c2a00c8e002b6800c6487659100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f31 0x5cea00cf70025c200f71004966019f900167e01006804dc000f92004dc0013700030a200bcc004dc0013700030a201006803e4801006803e4800f9200401a00dcf00373c011c9804726011c980373c00c288030a20137000265a01b150025da0024680373c0151c402e7100f7b46de15007d9c053dd012e4c0087101f98402e2300f624047c5013fc405ffb012b140476100cb3c044f900147403079012e4c734ef00cb3c0618900c1e40618900736404de900cb3c04de90137a403079012e4c032cf012e4c032cf012e4c04b93012e4c032cf00cb3c032cf012e4c048ce00ab6800a1c01d6480322400ada00323800d860036480130f8074461ad5fc02d9a013fd0000ead935ec0415e01432003bce0130a804c2a00c8e00319200f41003192013340031e600c79804c7c004e98013a601aaf004c7c0131f007d7000c7980415e00f838032380130a8052fa013340769eb00fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f3100fcc403f31 (by decide +kernel)

def list9 : List ℕ := [50,67,76]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose9 : Spoil list9 :=
  spoil _ 19 18 647140 0x18dc051d8055b00a4e01f3401fb80645009de0105402a68054d00a9a013bc023b804150082a0189c02778054d009de0153402a6804ef00c360186c021080421008420186c0313806270082a0177402458049300cee0186c01f30037800e4801308026a0036e00a240177801520059a0089c00f1003620045e009a800bd00295003e600cb801a6802890051200a5401448034d0051200a5400e880295003a20074401a6802890052a00a24014a802890051200a24014a802950052a00a24013c4031380651004120153c0210805ab00c7e01a3c0276805a900ea201a5402e5c5717004f600ba402a48882b009220124402d58033f00c3600cfc037e8055900ab20138c037e806fd0067e0138c027188a9b00ab20108402aa805ab009220186c02e289887006f800df003600051e00a3c01478028f0051e00a3c01478028f0051e006c000d80028f006dc1145401478028f0051e00a3c01478028f0051e00a3c01478028f0065600cac00f98028f0051e00a3c01478028f0051e00a3c01478028f0051e00a3c01478028f0051e00a3c01478028f0051e 0x10140000804e100a2a009bc0322803f700a9a0189c0277804ef009de0153402e28062700c4e0105402a6804ef00a9a013bc02778054d0084201084030d8061b00c3601084020a8041500c4e0117c02d8805a90078a01084032b006c400630015e802b4006ce00a540117803cc004a200bdc019e001bc005de00ad001d20028900656007c000e8802950052a00a24014a801d10052a00a2401a6802890069a00d3400e8802950051200a540144802950052a00a540144802890051200a540152c020a803eb01066013b4030d80491007fa00eb402a780493005d600e9c0238c55c500f8201d4c027988c2900b56016ac0248806fd0084201bf4019f804e3009c601564019f8033f00dfa0156402ac889b9009c60186c02738049100b5601084023b89a8100d8001b0001be0051e00a3c01478028f0051e00a3c01478028f0051e00db801b70028f003601145401478028f0051e00a3c01478028f0051e00a3c01478028f003e6007cc01958028f0051e00a3c01478028f0051e00a3c01478028f0051e00a3c01478028f0051e00a3c01478028f0051e (by decide +kernel)

def list10 : List ℕ := [62,67,78]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose10 : Spoil list10 :=
  spoil _ 21 42 3289052 0x763804acc0146c0107700a8a0037c40182201087004bd8025ec012f60097b00843803594012f60097b0084380421c012f601087004bd8025ec0210e010d0008680024c80100600803008ff80421c0210e0097b0060900283000e060085b008ff804ab2011f901a01809e2c01f7a00d1500b99808e9c050ba01c9100b0f806b5c044160178900906806014039a200f7500aa48b039402e660173300e68805ccc039620173300e68805d4c039a20175300ba98072c402e6601cd100b9980734402e660173300b99807344039a201cd100b9980591c0573601af100e5c804fec039e201e7f00a7980899c044ce01913013ccd7ee0c04a520216b00655801c3402d560114d00ac280561403cfe014210167b80508403fc60070d0038680b3dc03fc601fe300a108065c4032e2021b900d498057140357201e7f00ac2805c4c04e1e2f94700d0100680803404012d60096b0084b80340401a0200d010068080340401a0200d010a90d00340401a0200d010068080340401a0200d01006808034042d83800d010068080340401a0200d010068080340401a0200d010068080340401a0200d010068080340401a0200d010068080340401a0200d010068080340401a02 0x59d801d3c01f980098b0027700304401be20097b0084380421c0210e01087004bd8032740210e01087004bd8025ec0210e0097b0084380421c012f60093200499004340023fe011ff004018025ec012f601087006f8003fd8025fe011a700401801d560220b000008031e40488e026ef00e688041740174e0177300ef28064b4023f201c7b010fb806ffc02e660248f00f5d8aee1c039a201cd100b9980734402ea601cd100b998072c402e6601cb100e58805d4c039a20173300e68805ccc039a201cd100e68805ccc02e660173300e688076f4010d20191300ba580802402e260158500f888046740233a01af100635d86f8401db601299013ac80b3dc03ab2022b700f3f8079fc02b0a01fe300386807f8c0284202cf70167b801c34028420142100ff1806a4c035260124b00cb88078fc032960158500f3f8073c4019ea31f3100d01006808034040212e01097004b580340401a0200d010068080340401a0200d010a90d00340401a0200d010068080340401a0200d01006808034042d83800d010068080340401a0200d010068080340401a0200d010068080340401a0200d010068080340401a0200d010068080340401a0200d010068080340401a02 (by decide +kernel)

end

section
def list11 : List ℕ := [57,58,62,67,79]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose11 : Spoil list11 :=
  spoil _ 20 12 1905632 0x18e501cb50134d010390121100a310149300ef700f0d00f0d00f0d00f0d00ef7009f700f0d00f0d00ef700ef700f0d00ef700f0d00f0d00ef7012590125900bab00bab00bab0125900ef700ef700f0d0066d0039f0148b012c70125900f9a0094e012e600a520173e0030200ee20136a0065601266004b000a8e01576006800119600a2600fe200f9a014240112400e2200e2200fe200e220112400e2200fe200ce000fe200ce000ce00112400e2200fe200e2200fe200e2200e2200e2200fe200fe200fe200e22015fd00e5f014b3000010126d00bd300b93013e900b9700b9700951ccfc900d5b00ded01c7d1a20900b13010a900371012710127100b9300b61012f100b61012a300b1300b13012f101b0d01b0d002f7012f11a8270045900b1300fed0162500b93012710123100e891be4d00f0200f0200f020131c0131c00ae800f021863400f0200f0200f0200f0200f0200f0200e4200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200fc200f0200f0200f0200f0200f0200f0200f0200f0200e4200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f02 0x51f0014f00ab700dcb00bf3013d30097100f0d00ef700ef700ef700ef700f0d0140d00ef700ef700f0d00f0d00ef700f0d00ef700ef700f0d00bab00bab01259012590125900bab00f0d00f0d00ef70179701a650097900b3d00bab00e6a014b600b1e013b2006c601b0200f2200a9a017ae00b9e01954013760088e0178400c6e013de00e2200e6a009e000ce000fe200fe200e2200fe200ce000fe200e220112400e22011240112400ce000fe200e2200fe200e2200fe200fe200fe200e2200e2200e2200fe20080700fa50095101e0300b97012310127100a1b0126d0126d014b3cbf9f010a901017001871a667012f100d5b01a9300b9300b9301271012a300b13012a300b61012f1012f100b13002f7002f701b0d00b131a049019ab012f100e17007df0127100b9300bd300f7b1c62b00f0200f0200f0200ae800ae80131c00f021863400f0200f0200f0200f0200f0200f0200fc200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200e4200f0200f0200f0200f0200f0200f0200f0200f0200fc200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f0200f02 (by decide +kernel)

def list12 : List ℕ := [57,58,62,67,85]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose12 : Spoil list12 :=
  spoil _ 21 32 3264004 0x57fc0291e01b2f00abd805d640390e0164500c5c80684c0342601a1300d098062e4024f601a1300d098062e40317201a1300c5c80684c03426018b900d41806a0c030920184900c24806a0c03172018b900d09804b0c04cf6013c1006cd806a0c03186015d700c998096ac030f60195d00d468045dc0385a011c300eb7807a5c039ea013f900f0680443c0307e018c3000008054040351a01a8d00c1f806a3402a0201a8d00c1f80772c0307e01dcb00ee58054040351a0183f00d468060fc0351a01a8d00d468060fc0307e0183f00d46805100032b80151e0162600715abe0840205c01135005cc002cec2c7c200f7e007270033b4015f200d260063b002dd401a92011bd008de801ea4018b000cf00062c003438018ec00c760067800343801a1c00c58006780033c001f1600c760063b001d000205c00938009cf0034382f97a00c560062b0034400196616394006598032cc2e08e00cb3006598032cc0196600e8a007450032cc015b800cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc01966 0x733403c7a0179d00ea8806dcc02c8a01c8700d098062e403172018b900c5c80684c040a2018b900c5c80684c03426018b900d098062e40317201a1300c248061240350601a8300d418061240342601a1300c5c808024018a201f0b012988061240341201cf500ccc803484034a20196f00c1f80855402d3e0210900aae8050d402bae01ed300a5f8086f40351a01a090196580772c0307e0183f00d468060fc03b960183f00d468054040351a0150100a8080772c0307e01a8d00c1f806a340307e0183f00c1f806a340351a01a8d00c1f807a30032e001dae003400059dabd3b40127000831006e70038ac2c68e009e80058c0031e401cda00c40006780037c40183a007a9003d48046f401a1c00c7600687003160019e000cf00063b003160018b000d0e0063b0031d8013b600cf000678004898012700102e002e40031602fa6e00d10006880031580196616394006598032cc2e08e00cb3006598032cc0196600adc0056e0032cc01d1400cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc0196600cb3006598032cc01966 (by decide +kernel)

def list13 : List ℕ := [50,81]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose13 : Spoil list13 :=
  spoil _ 19 15 900500 0x1d5402248074300cb401950040d805f700d1001e2803c50078a00f1401a2002f68078a00f1401a2003440078a00d1001e2803c50068800f0e01e1c0345808e1011c2014c403440068800f1401718064b007a100a68014c4026c805bd00a520260803ab007770105c01284036e005880136001b68042a807c9011b00158002f20072f00002016d804170082e00bc8020b802db0082e00bc80217002f20085c010b8016d80417005e40105c0179004170082e0105c0179002f2005e40105c00f900331004d201b28018e803328080901216016a802c1008ed00faa022f403500045f00d32021a002aa80876014b40296801dc0c4e900b5401bd8038e008bb011760155c038e0071c00dec0155c02ab807dd011760184801c38080900c13842c4038e0d49500e1201c2403848070900e1201c2403848cc0500e1201c2403848070900e1201c2403848070900e1201c2403848070917be601c2403848070900e1201c2403848070900e1201c2403ae0075c00d6c01c2403848070900e1201c2403848070900e1201c2403848070900e1201c24038480709 0x1af404e4806cf00f7001ef802fb8081b00f1401a2003440068800d1001e2804128068800d1001e2803c50068800f1401a2003440078a00d1601a2c03c38053100a620238403c50078a00d100213000be00671011bc02384049c80855011d201240035e0069b00bc8025c4039b0088a008c401ce002de8064900a74022c80417006e301c220217002f2005e40105c01790042e005e40105c016d80417005b600b6c0217002f20082e00bc8020b802f2005e400bc8020b804170082e00bc8028b803d800940000fc01f6003d68060900a0e021a004480052500c7a0155403b9009b300ef2016a8045e8059c0077000ee0052d0c50f010d001c70037b0055700aae022ec037b006f600e38022ec045d8063500aae020000545806090101381b1c037b0d18700e1201c2403848070900e1201c2403848cc0500e1201c2403848070900e1201c2403848070900e1201c2403848070917be601c2403848070900e1201c2403848070900e1201c24035b006b600eb801c2403848070900e1201c2403848070900e1201c2403848070900e1201c24038480709 (by decide +kernel)

def list14 : List ℕ := [54,81]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose14 : Spoil list14 :=
  spoil _ 19 18 1034160 0x4b0036080a2b0093000d380446007be00bee01b20052980a53014a6017dc03c2806c800d900260802fb80a5300bee0294c0529805f7006ce00d9c0671809a50134a01a9404c10098200d9003af405e580a9b01b2201a9406e300b3000f5200fa4036d80a1800ff00097004dc805940158001a3c028d00725014e402bdc042900a88016d8029f803fc007f8010a401fe0053f007f8010a4017300429005cc00b98029f803fc0085200ff00214803fc007f800ff00214804290085200ff00292001ca007eb0000204034037a80c130024a0242001bd8085f00bbe01ec001dd007a101a52019cc05ab00e9e0086e010dc0609807ea00c9801fa804300db0400e840242004300086000fd4024200484005aa00e85bc77405fe00c130086e02554026a8f90000ad2015a40570808250104a020940412808250104a020940412808250104a020940412808250104a020940412808251b7ce020940412808250104a02094041280bb001760012687206008250104a020940412808250104a020940412808250104a020940412808250104a02094041280825 0x3c7804c48061f01764033f003df0088c014a60260802fb805f700bee0294c0462809820130401b200529805f7014a6017dc02fb80a53019c60338c01b3806a500d4a026940364006c80130400634023f805af005720269401420051a011420318404b780632010a4037b8034880ab600b14026ec05980092500bb00154c03fc005c2009bc0173004290085200ff00214802e60085200ff0029f803fc00a7e014fc017300429007f8010a401fe0042900852010a401fe003fc007f8010a401808065b0085f02092000f404aa8043701e4a01d080667807eb014d6022680648008a9006420275c027a001ac018260304c021b80860013fc0218003f50dcca0121001d0803f5007ea010c001d0803a100aa001211bb49c0227004370182601bd405ba8efac015c202b8402b4808250104a020940412808250104a020940412808250104a020940412808250104a020940412808251b7ce020940412808250104a0209404128049a0093402ec07206008250104a020940412808250104a020940412808250104a020940412808250104a02094041280825 (by decide +kernel)

def list15 : List ℕ := [55,57,58,69,70,71,73,76,77,78,79,80,81,82,86,87,89,90]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose15 : Spoil list15 :=
  spoil _ 9 32 1176 0x808010180808020180806030180c04020101006030180c06030180c06030180c08040100c06040180c08020281004020180c08020180808030200806030100c060301fd006032d00c06030180c06030180c06030180c06030180c06020180c04050100c06030180c06030200406020180c06020280808020101008040100c06040180808050081008030180c06030180c06030180c06030201006020180c06030180c0603168a806030180c06030180c06030180c06030180c06030180c0603 0x1004050181004040181006030180c08040200806030180c06030180c06030180c04020200c06020180c04040080808040180c04040181004030101006030200c060301fc006032d00c06030180c06030180c06030180c06030180c06040180c08010200c06030180c06030101406040180c06040081004040200804020200c06020181004010280804030180c06030180c06030180c06030100806040180c06030180c0603168a806030180c06030180c06030180c06030180c06030180c0603 (by decide +kernel)

def list16 : List ℕ := [56,81]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose16 : Spoil list16 :=
  spoil _ 21 9 2572176 0x40013e01879008cf803734029020145700b7f805b3c023b2011d9008ec805bfc033de016cf00b6780482402dfe011d900b7f804764023b2016ff008f48047a402dde022f50117a80178c024120120900b67808c3c03eb201a8300965802f7401f5a02443005e5803f840293601aad00b4e8053240335600d750111c8059b40151e01a0900aa3805f6c0306a01bb300b2780377c02146010a300c1a80428c01bbe010a300c1a806be44565a01af900d7c80377c021460123b00b4e8048ec02d3a0169d00b4e8048ec0306a018350085180248801f700182000fce0044d80353001900008670050a001738010b800765004be00229400bb400f6a007e8002bc0021ac11168003f600320001d40007170075000173001bae00dd70034a80173020a2400ea00034a801a55136a600dd700527801d5001900007ec0039000211c26d7800a360051b0028d80146c00a360051b0028d80146c00a360051b0028d80146c00a360051b0028d80146c00a360039c8028d80146c00a360051b0028d80146c00a360051b0028d800f76007bb006588028d80146c00a360051b0028d80146c00a360039c8034cc0146c00a360051b0028d80146c00a360051b0028d80146c 0xa35c050720105f00b9c806c2c028ae01481008ec80482402dfe016ff00b7f80476401dd20120900904805b3c023b2016ff008ec805bfc02dfe011d900b77805bbc023d2005e3002f1808bd402d9e016cf00904801724012fe00e5500b068073ec032560049500e868063dc0287a00e2b0091d80503c01e5a01b630034f8049ac03c9200ecf009c88043f40214600d2500944806be40306a01835008518060d4035f2018350085180377c4473600ddf006ef806be40306a0169d0091d805a74024760123b0091d805a7402146010a300c1a807ed803240010b80049e005e8801c8000fd800c050052c003a780182000d0700578002f1c01d24005020024e0025f00072c115fc00640001fb000b9800d55002e6003a8000d2a00695006eb803a8021bcc005cc006eb80375d13f9a006950050e80346000fd800c80006a600309425bd800a360051b0028d80146c00a360051b0028d80146c00a360051b0028d80146c00a360051b0028d80146c00a36006998028d80146c00a360051b0028d80146c00a360051b0028d80196200cb1003dd8028d80146c00a360051b0028d80146c00a3600699801ce40146c00a360051b0028d80146c00a360051b0028d80146c (by decide +kernel)

def list17 : List ℕ := [72,81]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose17 : Spoil list17 :=
  spoil _ 22 3 6675192 0x4be0014310026ae011fa80584800a1580406200ec180174800b6c802db200b6c803b06007a08013f6004fd8054c200ec1802db200ec1802db200b6c803b0600f70803dc200abd802af600abd803dc2015308054c2004fd803a7e014dd803da8016a0803dc2000004014610100dc033c700df7c01fd300e61c02e3d0081840328f01027c02c3301515c03a7b00ee94025f700bcc4019bd0074fc03c1500e61c0398700bcc40398700f0540398700bcc402ca300bcc402ca300b28c03c1500e61c02f3100e61c02f3100e61c0398700e61c02f3100bcc402f3100e61c01eb301569403b3700c21402f55003b2c03cd30088c403cdf00e58c0473b0168540367100cce45834b002d1402f2b00c91eccfc100af9402be500f34c0267d00f37c0267d0108ec04595011654023230108ec0423b0099f402323008c8c0373f01165400ecb00c12403cd300af94059ed171fbc61dc100d1705ba1000d1700345c00d1700345c00d1700345c00d1700345c00d1700345c006a8801aa200d17004e1600d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700310a00c42804e18013860037ae006a800345c00d1700345c 0x1cd8005fd00420a008338010700101880285600b6c80517000ec1803b0600ec1802db20128d8054c2015308013f600b6c803b0600b6c803b0600ec1802db200abd802af600f70803dc200f70802af6004fd8013f601530802e3a00550802b100038d802af601a2dc0545700a204034f100c364048e500bcc403a7b01215c0362900a06403c8500518402e3d00b44c042c100e61c04efb012de402ca300bcc402f3100e61c02f3100b28c02f3100e61c03c1500e61c03c1500f05402ca300bcc40398700bcc40398700bcc402f3100bcc40398700e61c0398700bcc404a05004c4c02d8100e0cc039630167b402be5011a1c02bd900bd540217d003a8c0324700d5fc5881d0175cc0398d00d9c6cc5a700f34c03cd300af940423b00af640423b0099f402323008c8c045950099f40267d0108ec0459501165403179008c8c059ed00e1bc02be500f34c00ecb16b0c4627cf00d1705ba1000d1700345c00d1700345c00d1700345c00d1700345c00d1700345c01385804e1600d17001aa200d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d1700345c00d170037ae00deb801aa0006a800310a0138600345c00d1700345c (by decide +kernel)

def list18 : List ℕ := [74,81]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose18 : Spoil list18 :=
  spoil _ 19 9 1066716 0x1ac806c70086a013fc03bd004190088a013700104003820041000820032b003760041000820032b004dc007040137001c100382009b801868030d002440048800910030d0065600cac008200339802db0025c0123c02da0020d8044f1f47202bc403cd8035500d2e02ec404b2809e500a660308405d08043f0111a00df404ac8070f00c4e0267c03b180763012b201d8c04cf80763012b201c7404ac8071d00e3a0267c03b180a2500d2e02894034b8069700d2e0289404ac8095900ec601ecc06fd809851c1ba00004028580e1901c1202534085d80ea901c72015fc054e80f5700587c7cf4059e8046f0054600a8c070c804af01432012bc0606808cb0119601fc4060680c0d0095e01fc403f880bff011960175c017980e190054602ec406068f2a7010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e001d8024a8007600fd0010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e010bc024a803c90085e1d49002178042f0085e010bc02178042f0085e 0x282801970085200d7c0072004450083200e08032b004dc00cac019580104004e800cac01958010400382009b800e08026e004dc007040091001220061a00c3401868012200208004100195800f58058300e6000f3c01550065080c6d1d6260172c049080d670144a0142c03ab806d7017120126c028d80c7d0105e034fc03b1809ad0152a01c7404ac8095900ec602564038e8095900ec60267c03b18099f0133e01c7404ac806970144a01a5c051280a250144a01a5c03b180763012b2024240160807371a476042ec05d8802a30056601dbc0000802130050602cf4030f8016501bf3cc65c02bf80c4d01c3203864015180c0d00d46030340257807f100fe20232c0257804af0181a0232c0465804bd00fe202b9406e4802a301c320142c025790361010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e01fa001e4807e8000ec010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e010bc02178042f0085e010bc01e4804950085e1d49002178042f0085e010bc02178042f0085e (by decide +kernel)

def list19 : List ℕ := [75,81]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose19 : Spoil list19 :=
  spoil _ 22 48 5223000 0x898006ed0030d0008c600119200579803bb6009870024d600ae00024d600935802cc600d080024d600935802cc600987002b8000987002b8000ae000261c00788001e2000cdf00337c00cdf001e2000b31802cc6009358041e00081a8044560141a801e2000ab3403e5700905c4241900ded40249b008b440336d00540c028c300d6dc01e77004d140243500b89c0301700bb2c0317701466c02bc7008b444995900bb2c01ccb00af1c01ccb00d344025d500bb2c025d500975402bc7008b4402ecb008b4402ecb008b44022d1008b4402ecb00bb2c02ecb008b4402693009074041b300112c03a0d00c3640337b0053f402ccf005e3c00fe911ec9c02d6b005e74039e78ca0ec02ad30090c4038e100788401e2100cdec031ad009b24031ad007fbc0317d00c5f40201f00d6e4035b9006f8c0201f00807c001f900c5f402ad300d5ac0337b007884020c3007fbc4d96300a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce 0x490400d7a0020cc00ba100400a00eed8015e600ae0002cc600987002cc600b318024d60075f002cc600b318024d600ae000261c00ae000261c00987002b8000cdf00337c00788001e200078800337c009358024d600b31800fbc00c4c800d460004c80337c009b3c0134500b6144775b00679c02d0100bb2c01e2f00f264028d9006f940332500f95c02d67008dd402185008b4402025000004025d500bb2c4a553008b44034d1009754034d100732c02bc7008b4402bc700af1c025d500bb2c022d100bb2c022d100bb2c02ecb00bb2c022d1008b44022d100bb2c02b0900b5fc00fe90135440178f00830c01e2100f27c024cd00e834041b311c7a40243100e7fc017b58be754026c900b5ac018bb00cdec0337b00788401fef00ab4c01fef00c6b40201f00807c0317d006f8c01be300d6e40317d00c5f404fa300807c026c90070c401e2100cdec030d900c6b44b6e500a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce00a338028ce (by decide +kernel)

def list20 : List ℕ := [81,85]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma lose20 : Spoil list20 :=
  spoil _ 19 32 1011028 0x400e68085d0092a004fc0402807b700e7e021f4043e8087d010fa01cfc03598087d010fa01cfc039f8087d00e7e021f4043e8073f00a3e0147c054e80a9d0153a0147c039f8073f010fa024ac071a8092700e4e0147c050700af600d600201803cb0094400fdc00ea805070027a01980021f00263007780177001a3003e700a0e005c80149003f7007ee00f9c01fb80292007ee00f9c02a6003e700a98015300149003f7007ce00fdc01f3803f7007ee00fdc01f3803e7007ce00fdc016ec0287807a7017ee02f5f66f580ca300cca01ffc01f28d9c900d460253c02fb8050f01cda021b4038e80be5014d2029a402a9808a500e9e02294038b8086d010da01d3c038b807170114a01d3c03a7806c5010da021b4030b80ca30063202fa4038b8effd00e5c01cb80447007de1b89001f7803ef0e42600fbc01f7803ef007de0152802a5003ef0052800fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de 0x3eec06f78075f0164e039f403db80805010fa01cfc039f8073f00e7e021f404848073f00e7e021f4043e8073f010fa01cfc039f8087d0153a02a74028f8051f00a3e02a74043e8087d00e7e01a4400c3806950112a02a7402d7004c60121801ed804130067800f9c0304802d700d42005f801d00057b0084400808024c003f7005ae019b002a6003e7007ce00fdc01f38054c007ce00fdc0149003f70052400a4802a6003e7007ee00f9c01fb803e7007ce00f9c01fb803f7007ee00f9c028040556808150078a00f9763b080319012ae01ef405eb8dec701232019b404e280aad0029e01d3c044f803d700aa60154c053480717010da01c5c04528074f00e9e021b40452808a500e2e021b40436808f700e9e01d3c04d2803190194600f4c04528e80b0111c022380397007de1b89001f7803ef0e42600fbc01f7803ef007de00a50014a003ef00a9400fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de00fbc01f7803ef007de (by decide +kernel)

end

section

def holes : List (List ℕ) := [list0,list1,list2,list3,list4,list5,list6,list7,list8,list9,list10,list11,list12,list13,list14,list15,list16,list17,list18,list19,list20]

lemma badAll (V : List ℕ) (hv : V ∈ holes) : Spoil V := by
  simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lose0
  · exact lose1
  · exact lose2
  · exact lose3
  · exact lose4
  · exact lose5
  · exact lose6
  · exact lose7
  · exact lose8
  · exact lose9
  · exact lose10
  · exact lose11
  · exact lose12
  · exact lose13
  · exact lose14
  · exact lose15
  · exact lose16
  · exact lose17
  · exact lose18
  · exact lose19
  · exact lose20

def setOfPairs (q : ℕ) : Finset (Finset ℕ) :=
  (group q).toFinset.image (fun e => {q,e})
def selected := setOfPairs 67 ∪ setOfPairs 81

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
lemma count :
    selected.card = 42 ∧ ∀ V ∈ selected, V ⊆ J ∧ V.card = 2 ∧ (67 ∈ V ∨ 81 ∈ V) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
lemma cover : ∀ q ∈ ([67,81] : List ℕ), ∀ e ∈ J, q = e ∨ e ∈ group q ∨
    (q = 81 ∧ e = 67) ∨ ∃ V ∈ holes, q ∈ V ∧ e ∈ V := by decide +kernel

lemma includeBase {q e : ℕ} (hq : Base q) (he : e ∈ group q) : ({q,e} : Finset ℕ) ∈ selected := by
  have H : ({q,e} : Finset ℕ) ∈ setOfPairs q :=
    mem_image.mpr ⟨e,List.mem_toFinset.mpr he,rfl⟩
  rcases hq with rfl|rfl
  · exact mem_union_left _ H
  · exact mem_union_right _ H

lemma named {q e : ℕ} (hq : Base q) (he : e ∈ J) (hne : q ≠ e)
    (hv : Valid {q,e}) : ({q,e} : Finset ℕ) ∈ selected := by
  have H := cover q (by rcases hq with rfl|rfl <;> decide) e he
  rcases H with h|h|⟨rfl,rfl⟩|⟨V,hV,hqV,heV⟩
  · exact (hne h).elim
  · exact includeBase hq h
  · rw [pair_comm]
    exact includeBase (by left; rfl) (by decide)
  · exact (badAll V hV q hqV e heV hv).elim

lemma characterize {V : Finset ℕ} (hv : V ⊆ J) (hc : V.card = 2) (win : Valid V) :
    V ∈ selected := by
  obtain ⟨q,e,ne,rfl⟩ := card_eq_two.mp hc
  have hq := hv (show q ∈ ({q,e} : Finset ℕ) by simp)
  have he := hv (show e ∈ ({q,e} : Finset ℕ) by simp)
  have out : ∀ n ∈ J, n = 67 ∨ n = 81 ∨ n ∈ list0 := by decide +kernel
  rcases out q hq with h|h|h
  · exact named (Or.inl h) he ne win
  · exact named (Or.inr h) he ne win
  rcases out e he with k|k|k
  · rw [pair_comm] at win ⊢
    exact named (Or.inl k) hq ne.symm win
  · rw [pair_comm] at win ⊢
    exact named (Or.inr k) hq ne.symm win
  exact (lose0 q h e k win).elim

lemma positive {V : Finset ℕ} (hv : V ∈ selected) : Valid V := by
  have one (q : ℕ) (hq : Base q) (h : V ∈ setOfPairs q) : Valid V := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact validPair hq (List.mem_toFinset.mp he)
  exact (mem_union.mp hv).elim (one 67 (Or.inl rfl)) (one 81 (Or.inr rfl))

lemma all (P : Finset ℕ → Prop) [DecidablePred P] (hs : ∀ V, P V ↔ Valid V) :
    (J.powersetCard 2).filter P = selected := by
  ext V
  rw [mem_filter,mem_powersetCard,hs]
  exact ⟨fun h => characterize h.1.1 h.1.2 h.2,fun h =>
    ⟨⟨(count.2 _ h).1,(count.2 _ h).2.1⟩,positive h⟩⟩

end

end MenuProof

theorem Conjectures.TriangleLogSaving.Ob01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 38086905657974679416458459674960642042429604120152930183427235069972042300920925141034520202509965471485292652143646161443788466431523250817845715439930498404139966620442262521391409417795854279646471003676840593361650723822663047211708165098205435044696935734712669698861355319560043588680053307588839762779885607883872277115220015422263550403027910391043838676820041846917164321207792012864154890817809877823718064224323343506369236982840436377248957602840987153077147395844441996667105443432536383469341163271596971347547999138285646030552434514289175899600496269371469068060223653812260960369047337954418916910255918424157098862818725971794474900279963005477665295674036957694401812506280164649153218900730101162953749033016669277461528140867097412997980097344947530945273450686232756486828975655568204309247125866653146153806465574783830421459882376476535782992209760649814539352212899388958148131178564374916188577961437752485512317206058673548559580180457488421571576339531660856056594346846818239245353258620697921255807274620932800005210190506375138340582177254891512535149821853910244466139700447347599321271147447109790518162710473711088249556043201798914409733885825942602913696044705160358396730981486766056937194722679184985831070009804025703372439067357435640346492012459996044377718936346873798427575872674483837027320934713545850076708495233188167261691052956512001525176331132641451049403160974627526644165111531423514806158617631391558873843290738024963705171399031118879786599010689962533842466908104341673920260572119829812205449829874233380089852564678587919544297505569614045147100899043121358428000742250342624994168587031324246354216706361254363419423792134347764930931390522489799052983077938678806287866743335286773416161278137627609524934947776904972900506114115647276031689794237010516109127986561372466357745711553133688228773728456046509756294916752955508304999960300572486969596975274119589165751107034614962947260936075614731943057549765567255109004170758677907358461739768616145275253924687660849817658548180307007120735875449651485472375152815752049182453987047636749045647096738700843483699315921344443440133012986188455459044718225646896366259179279234449733147083050852267502337223332566753642464822917263769867134541100928841686672712420589545165252591873364515828145100650036990024874926141634305524099412308268264414506656503808530953202132515831762829838201608127182145996901353565837823656255975277468890266128414567861917060872
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let agree := fun w v : ℕ → ℝ => ∀ i ∈ I, (lin (row i) w)^2 = (lin (row i) v)^2
let separates := fun (p : ℕ → ℝ) (C : Finset ℕ) => ∀ w v, pos w → pos v →
  agree p w → agree p v → (lin C w)^2 = (lin C v)^2 → eqD w v
let valid := fun V : Finset ℕ => ∀ p, pos p → ∃ j ∈ V, separates p {48,j}
let menus := ((Finset.Ico 49 91).powersetCard 2).filter valid
menus.card = 42 ∧ ∀ V ∈ menus, 67 ∈ V ∨ 81 ∈ V) := by
  intro D I tape row lin eqD pos agree separates valid menus
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat := Subsingleton.elim _ _
  have er : row = XFour.tapeRow := by
    funext i
    apply Finset.ext
    intro x
    simp only [row,XFour.tapeRow,Finset.mem_filter]
    rfl
  have el (U w) : lin U w = XFour.sc w U := by
    unfold lin XFour.sc
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ U <;> simp only [h, ite_true,ite_false]
  have get (i) (hi : i ∈ I) (w) : lin (row i) w = XFour.sc w (XFour.r i) := by
    rw [el,er,XFour.tapeOK i hi]
  have transport (w v : ℕ → ℝ) (hv : pos v) (hw : agree w v) : XFour.good w v := by
    refine ⟨hv,fun i hi => ?_⟩
    rw [← get i hi,← get i hi]
    exact hw i hi
  have go (w v : ℕ → ℝ) (hw : XFour.good w v) : agree w v := by
    intro i hi
    rw [get i hi,get i hi]
    exact hw.2 _ hi
  have hs (V : Finset ℕ) : valid V ↔ MenuProof.Valid V := by
    unfold valid
    rw [dn]
    constructor
    · intro h p hp
      obtain ⟨e,he,sep⟩ := h p hp
      refine ⟨e,he,?_⟩
      intro a b ha hb heq
      apply sep a b ha.1 hb.1 (go _ _ ha) (go _ _ hb)
      rw [el,el]
      exact heq
    · intro h p hp
      obtain ⟨e,he,sep⟩ := h p hp
      refine ⟨e,he,?_⟩
      intro a b ha hb aa bb heq
      rw [el,el] at heq
      exact sep a b (transport _ _ ha aa) (transport _ _ hb bb) heq
  have finalEq : menus = MenuProof.selected :=
    @MenuProof.all valid (fun V => Classical.propDecidable _) hs
  rw [finalEq]
  exact ⟨MenuProof.count.1,fun V h => (MenuProof.count.2 V h).2.2⟩
