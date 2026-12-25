import Mathlib
import Conjectures.TriangleLogSaving.Nx06.Adaptive
import Conjectures.TriangleLogSaving.Nx06.Tape

/- Uses XFour's checked NX06 incidence graph and left inverse. -/
namespace LateProbe
open XFour Finset
open XFour.PairCuts

structure Key where
  i : ℕ
  j : ℕ
  k : ℕ
deriving DecidableEq

def S (t : Key) : Finset ℕ :=
  if t.k = 175 then {t.i,t.j} else {t.i,t.j,t.k}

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
def extra : List Key := [⟨2,12,23⟩,⟨8,12,23⟩,⟨8,17,23⟩,⟨14,70,150⟩,⟨25,38,90⟩,⟨38,90,163⟩,⟨70,98,150⟩]
def pairs (q : ℕ) : List Key := if q = 49 then [⟨38,90,175⟩,⟨70,150,175⟩] else [⟨45,109,175⟩]
def shapes (q : ℕ) := pairs q ++ kids ++ (if q = 49 then extra else [])
def test (q : ℕ) : Finset ℕ := {48,q}

def f (q i : ℕ) : ℤ := (if i < 28 then denominator else 0) - 44*(adj 48 i + adj q i)
def det3 (w : ℕ → ℤ) (i j k : ℕ) :=
  u i * (v j * w k - v k * w j) - u j * (v i * w k - v k * w i) +
   u k * (v i * w j - v j * w i)

def hit (q i : ℕ) : Prop :=
  if q = 49 then i ∈ ([2,8,12,14,23,25,38,70,90,98,150,163] : List ℕ)
  else i ∈ ([3,8,14,16,45,70,98,109] : List ℕ)
instance (q i : ℕ) : Decidable (hit q i) := by unfold hit; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma hitCheck : ∀ i ∈ I, (meets (test 49) i → hit 49 i) ∧ (meets (test 67) i → hit 67 i) :=
  by decide +kernel

def rule (i j k q : ℕ) : Prop :=
  (det3 (f q) i j k ≠ 0 ∨ ⟨i,j,k⟩ ∈ kids ∨ (q = 49 ∧ ⟨i,j,k⟩ ∈ extra)) ∧
  (¬ hit q i ∨ ¬ hit q j ∨ ¬ hit q k ∨
   det3 (adj 174) i j k ≠ 0 ∨ q = 49 ∧ ⟨i,j,k⟩ ∈ extra)
instance (i j k q : ℕ) : Decidable (rule i j k q) := by unfold rule; infer_instance

def classify (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, rule i j k 49 ∧ rule i j k 67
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

variable {a b c d : ℕ → ℝ} {q e : ℕ} {s t : Key}

def Digit (q : ℕ) := q = 49 ∨ q = 67
lemma rangeQ (hq : Digit q) : q ∈ D ∧ 48 ≠ q ∧ test q ⊆ D ∧ (test q).card = 2 := by
  rcases hq with rfl|rfl <;> decide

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

lemma testMoment (w : ℕ → ℝ) (hq : Digit q) :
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

lemma hitRow (ab : duo a b) (hq : Digit q) (h : sc a (test q) = -sc b (test q))
    (i : ℕ) (hi : i ∈ delta a b) : hit q i := by
  have hiI := deltaSub a b hi
  have hrow := reverseRow ab hi
  have hpos (x : ℕ) (hx : x ∈ D) : 0 < (a+b) x := add_pos (ab.1 x hx) (ab.2.1 x hx)
  have ht := (rangeQ hq).2.2
  have hri := rowOK i hiI
  have zero : sc (a+b) (test q) = 0 := by rw [scoreAdd,h,neg_add_cancel]
  have zero' : sc (a+b) (r i) = 0 := by rw [scoreAdd,hrow,neg_add_cancel]
  rw [measure _ _ ht.1] at zero
  rw [measure _ _ hri.1] at zero'
  have mh : meets (test q) i := by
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
  rcases hq with rfl|rfl
  · exact (hitCheck i hiI).1 mh
  · exact (hitCheck i hiI).2 mh

lemma tripleDet (ab : duo a b) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (he : delta a b = {i,j,k}) (p : ℕ → ℤ)
    (hp : ∑ x ∈ I, (p x:ℝ)*sc (a-b) (r x) = 0) : det3 p i j k = 0 := by
  have h1 := cancellation ab u (avgZero (a-b)).1
  have h2 := cancellation ab v (avgZero (a-b)).2
  have h3 := cancellation ab p hp
  rw [he, sum_insert (by simp [hij.ne,(hij.trans hjk).ne]),
    sum_insert (by simp [hjk.ne]),sum_singleton,← add_assoc] at h1 h2 h3
  by_contra hn
  have hd : ((det3 p i j k:ℤ):ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [det3,Int.cast_add,Int.cast_mul,Int.cast_sub] at hd
  have hz := nonsingular _ _ _ _ _ _ _ _ _ _ _ _ hd h1 h2 h3
  exact nonzeroRow ab (show i ∈ delta a b by rw [he]; simp) hz.1


def Miss (q : ℕ) (a b : ℕ → ℝ) :=
  duo a b ∧ sc a (test q) ^ 2 = sc b (test q) ^ 2

lemma classifyMiss (h : Miss q a b) (hq : Digit q) :
    ∃ t ∈ shapes q, delta a b = S t ∧
      (t ∈ kids → sc a (test q) = sc b (test q)) := by
  obtain ⟨ab,hprobe⟩ := h
  by_cases ht : (delta a b).card = 2
  · rcases hq with rfl|rfl
    · rcases onlyFirst _ _ ab ht hprobe with h1|h1
      · exact ⟨⟨38,90,175⟩,by decide,h1,fun h => False.elim ((by decide : (⟨38,90,175⟩:Key) ∉ kids) h)⟩
      · exact ⟨⟨70,150,175⟩,by decide,h1,fun h => False.elim ((by decide : (⟨70,150,175⟩:Key) ∉ kids) h)⟩
    · exact ⟨⟨45,109,175⟩,by decide,onlySecond _ _ ab ht hprobe,
        fun h => False.elim ((by decide : (⟨45,109,175⟩:Key) ∉ kids) h)⟩
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,hjI,hkI,sub⟩ := coverChanges ab
  have eq : delta a b = {i,j,k} :=
    eq_of_subset_of_card_le ((subsetChanges ab.left ab.right).trans sub)
      (by rw [triCard ij jk]; have := ab.two; omega)
  have htab : rule i j k q := by
    rcases hq with rfl|rfl
    · exact (cert i hi j hj k hk).1
    · exact (cert i hi j hj k hk).2
  have he : delta a b = S ⟨i,j,k⟩ := by
    have ne : k ≠ 175 := (mem_range.mp hkI).ne
    simpa only [S,ite_eq_right ne] using eq
  have go (h : (⟨i,j,k⟩:Key) ∈ kids ∨ q=49 ∧ (⟨i,j,k⟩:Key) ∈ extra) :
      (⟨i,j,k⟩:Key) ∈ shapes q := by
    rcases h with h|⟨rfl,h⟩
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))
    · exact List.mem_append.mpr (Or.inr (by rw [ite_eq_left rfl]; exact h))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprobe with lin|neg
  · have hz := tripleDet ab ij jk eq (f q) (by rw [testMoment _ hq,scoreSub,lin,sub_self,mul_zero])
    exact ⟨⟨i,j,k⟩,go (htab.1.resolve_left (not_not.mpr hz)),he,fun _ => lin⟩
  · have hh := hitRow ab hq neg
    rw [eq] at hh
    have hz := tripleDet ab ij jk eq (adj 174) (tailMoment _)
    have ht := ((((htab.2.resolve_left (not_not.mpr (hh i (by simp)))).resolve_left
      (not_not.mpr (hh j (by simp)))).resolve_left (not_not.mpr (hh k (by simp))))).resolve_left
      (not_not.mpr hz)
    have ds : ∀ t ∈ extra, t ∉ kids := by decide +kernel
    exact ⟨⟨i,j,k⟩,go (Or.inr ht),he,fun hm => False.elim (ds _ ht.2 hm)⟩

end

section

variable {a b c d : ℕ → ℝ} {q e : ℕ} {s t : Key}

def dir (q : ℕ) (t : Key) (x : ℕ) : ℤ :=
  if t.k = 175 then
    if x = t.i then adj 174 t.j else -adj 174 t.i
  else
    if x = t.i then det (f q) t.j t.k
    else if x = t.j then det (f q) t.k t.i else det (f q) t.i t.j

def dot (q : ℕ) (t : Key) (w : ℕ → ℤ) := ∑ i ∈ S t, w i * dir q t i

def normal (q : ℕ) (s : Key) := s ∈ pairs q ∨ s ∈ kids
instance (q : ℕ) (s : Key) : Decidable (normal q s) := by unfold normal; infer_instance

set_option maxRecDepth 32768 in
lemma pairData : ∀ q ∈ ([49,67] : List ℕ), ∀ s ∈ pairs q,
    s.i < s.j ∧ s.k = 175 ∧ adj 174 s.j ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
lemma kidData : ∀ q ∈ ([49,67] : List ℕ), ∀ s ∈ kids,
    s.i < s.j ∧ s.j < s.k ∧ s.k < 175 ∧ det (f q) s.j s.k ≠ 0 := by decide +kernel

structure Case (q : ℕ) (t : Key) (a b : ℕ → ℝ) : Prop where
  digit : Digit q
  shape : t ∈ shapes q
  miss : Miss q a b
  eq : delta a b = S t
  same : t ∈ kids → sc a (test q) = sc b (test q)

structure Mode (q : ℕ) (t : Key) (a b : ℕ → ℝ) (g : ℝ) : Prop where
  d : duo a b
  eq : delta a b = S t
  nz : g ≠ 0
  recov : ∀ i ∈ S t, sc a (r i) = dir q t i * g

lemma Case.mode (h : Case q t a b) (hn : normal q t) : ∃ g : ℝ, Mode q t a b g := by
  have hq : q ∈ ([49,67] : List ℕ) := by rcases h.digit with rfl|rfl <;> decide
  have ab := h.miss.1
  have h₀ := cancellation ab _ (tailMoment (a-b))
  have he := h.eq
  rcases hn with hs|hs
  · obtain ⟨hij,hk,hj⟩ := pairData q hq t hs
    have hnz : (adj 174 t.j : ℝ) ≠ 0 := by exact_mod_cast hj
    unfold S at he
    rw [ite_eq_left hk] at he
    rw [he,sum_insert (by simp [hij.ne]),sum_singleton] at h₀
    have hi := nonzeroRow ab (show t.i ∈ delta a b by rw [he]; simp)
    refine ⟨sc a (r t.i) / adj 174 t.j,ab,h.eq,div_ne_zero hi hnz,?_⟩
    intro l hl
    simp only [S,ite_eq_left hk,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · simp only [dir,ite_eq_left hk,ite_true,mul_div_cancel₀ _ hnz]
    · simp only [dir,ite_eq_left hk,ite_eq_right hij.ne',Int.cast_neg]
      field_simp
      linarith only [h₀]
  · obtain ⟨hij,hjk,hk,hdet⟩ := kidData q hq t hs
    have h₁ := cancellation ab (f q) (by rw [testMoment _ h.digit,scoreSub,h.same hs,sub_self,mul_zero])
    have hnz : (det (f q) t.j t.k : ℝ) ≠ 0 := by exact_mod_cast hdet
    unfold S at he
    rw [ite_eq_right hk.ne] at he
    rw [he,sum_insert (by simp [hij.ne,(hij.trans hjk).ne]),
      sum_insert (by simp [hjk.ne]),sum_singleton] at h₀ h₁
    have hi := nonzeroRow ab (show t.i ∈ delta a b by rw [he]; simp)
    refine ⟨sc a (r t.i) / det (f q) t.j t.k,ab,h.eq,div_ne_zero hi hnz,?_⟩
    intro l hl
    simp only [S,ite_eq_right hk.ne,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · simp only [dir,ite_eq_right hk.ne,ite_true]
      field_simp
    · simp only [dir,ite_eq_right hk.ne,ite_eq_right hij.ne',ite_true]
      rw [← mul_div_assoc,eq_div_iff hnz]
      simp only [det,Int.cast_sub,Int.cast_mul]
      linear_combination (f q t.k : ℝ)*h₀ - (adj 174 t.k : ℝ)*h₁
    · simp only [dir,ite_eq_right hk.ne,ite_eq_right (hij.trans hjk).ne',ite_eq_right hjk.ne']
      rw [← mul_div_assoc,eq_div_iff hnz]
      simp only [det,Int.cast_sub,Int.cast_mul]
      linear_combination (adj 174 t.j : ℝ)*h₁ - (f q t.j : ℝ)*h₀

variable {g l : ℝ}

lemma Mode.eval (h : Mode q t a b g) (w : ℕ → ℤ) :
    (∑ i ∈ I, (w i:ℝ)*sc (a-b) (r i)) = 2*(dot q t w:ℝ)*g := by
  have hsub : S t ⊆ I := h.eq ▸ deltaSub a b
  rw [← sum_subset hsub]
  · simp only [dot,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hr := reverseRow h.d (show i ∈ delta a b by rwa [h.eq])
    rw [difference,← neg_eq_iff_eq_neg.mpr hr,h.recov i hi]
    ring
  · intro i hi hn
    have he : sc a (r i) = sc b (r i) := by
      by_contra hh
      exact hn (by rw [← h.eq]; exact mem_filter.mpr ⟨hi,hh⟩)
    rw [difference,he,sub_self,mul_zero]

lemma Mode.coord (h : Mode q t a b g) (x : ℕ) (hx : x ∈ D) :
    (denominator:ℝ)*(a x-b x) = 2*(dot q t (adj x):ℝ)*g := by
  have hh := h.eval (adj x)
  have hi : x ∈ I := mem_range.mpr ((mem_range.mp hx).trans (by decide : 171<175))
  rw [expand_sum adj ptsOK mat _ _ hi,ite_eq_left hx,Pi.sub_apply] at hh
  exact hh

end

section
variable {a b c d p : ℕ → ℝ} {q e i : ℕ} {s t : Key} {g l : ℝ}

def Quasi (e : ℕ) (p a : ℕ → ℝ) :=
  (∀ x ∈ D, 0 < a x) ∧ ∀ i ∈ I.erase e, sc p (r i)^2 = sc a (r i)^2

lemma Quasi.inherit (h : Quasi e p a) (ab : good a b) : Quasi e p b :=
  ⟨ab.1,fun j hj => (h.2 j hj).trans (ab.2 j (mem_erase.mp hj).2)⟩

lemma Quasi.abs (ha : Quasi e p a) (hb : Quasi e p b) (hi : i ∈ I) (ne : i ≠ e) :
    |sc a (r i)| = |sc b (r i)| := by
  have hi' := mem_erase.mpr ⟨ne,hi⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((ha.2 i hi').symm.trans (hb.2 i hi')) with h|h
  · rw [h]
  · rw [h,abs_neg]

section
open scoped Classical
noncomputable def vary (e : ℕ) (p : ℕ → ℝ) : Finset ℕ :=
  (I.erase e).filter fun i => ∃ a b, Quasi e p a ∧ Quasi e p b ∧ sc a (r i) ≠ sc b (r i)

lemma stable (ha : Quasi e p a) (hb : Quasi e p b) (hi : i ∈ I)
    (ne : i ≠ e) (hn : i ∉ vary e p) : sc a (r i) = sc b (r i) :=
  by_contra fun h => hn (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hi⟩,a,b,ha,hb,h⟩)

lemma variations (ha : Quasi e p a) (hc : Quasi e p c)
    {q' : ℕ} (hs : Case q s a b) (ht : Case q' t c d) :
    ((S s ∪ S t).erase e) ⊆ vary e p := by
  rw [← hs.eq,← ht.eq]
  intro j hj
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  rcases mem_union.mp hj with h|h
  · obtain ⟨ij,hn⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ij⟩,a,b,ha,ha.inherit hs.miss.1.right,hn⟩
  · obtain ⟨ij,hn⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ij⟩,c,d,hc,hc.inherit ht.miss.1.right,hn⟩

end

def Clique (R : Finset ℕ) : Prop := ∀ i ∈ R, ∀ j ∈ R, i < j → j ∈ nbr i
instance (R : Finset ℕ) : Decidable (Clique R) := by unfold Clique; infer_instance

open scoped Classical in
lemma boundVary (e : ℕ) (p : ℕ → ℝ) :
    (vary e p).card ≤ 3 ∧ Clique (vary e p) := by
  have sub : vary e p ⊆ I := fun _ h => (mem_erase.mp (mem_filter.mp h).1).2
  have near (i) (hi : i ∈ vary e p) (j) (hj : j ∈ vary e p) (ij : i < j) :
      ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i := by
    have ii := sub hi
    have jj := sub hj
    obtain ⟨ie,x,y,hx,hy,hxy⟩ := mem_filter.mp hi
    obtain ⟨je,z,w,hz,hw,hzw⟩ := mem_filter.mp hj
    have both (a b : ℕ → ℝ) (ha : Quasi e p a) (hb : Quasi e p b)
        (ine : sc a (r i) ≠ sc b (r i)) (jne : sc a (r j) ≠ sc b (r j)) :
        ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i :=
      closeRows (a+b) (fun t ht => add_pos (ha.1 t ht) (hb.1 t ht)) ii jj ij
        (middle a b ii ((ha.2 i ie).symm.trans (hb.2 i ie))
          (by rw [difference]; exact sub_ne_zero.mpr ine))
        (middle a b jj ((ha.2 j je).symm.trans (hb.2 j je))
          (by rw [difference]; exact sub_ne_zero.mpr jne))
    by_cases jxy : sc x (r j) = sc y (r j)
    · by_cases jxz : sc x (r j) = sc z (r j)
      · have jxw := mt (Eq.trans jxz.symm) hzw
        by_cases ixw : sc x (r i) = sc w (r i)
        · exact both y w hy hw (fun h => hxy (ixw.trans h.symm)) (fun h => jxw (jxy.trans h))
        · exact both x w hx hw ixw jxw
      · by_cases ixz : sc x (r i) = sc z (r i)
        · exact both y z hy hz (fun h => hxy (ixz.trans h.symm)) (fun h => jxz (jxy.trans h))
        · exact both x z hx hz ixz jxz
    · exact both x y hx hy hxy jxy
  refine ⟨?_,fun i hi j hj ij => Extension.fromRows (sub hi) (sub hj) ij (near _ hi _ hj ij)⟩
  rcases eq_empty_or_nonempty (vary e p) with h|h
  · simp [h]
  obtain ⟨i,_,j,_,k,_,ij,jk,_,_,ht⟩ := extend sub h near
  exact (card_le_card ht).trans (triCard ij jk).le

end

section

def sp : Key := ⟨45,109,150⟩
def sp' : Key := ⟨45,109,175⟩
def ws : List (ℕ × ℕ × ℕ) :=
  [(119,50,18),(49,56,9),(56,3,0),(61,48,8),(73,12,16),(45,28,6),(47,56,9),
   (57,53,2),(81,50,5),(111,138,15),(81,45,14),(123,72,2),(76,28,6)]

def Witness (q : ℕ) (s t : Key) (e j x k : ℕ) : Prop :=
  j ∈ S t ∧ j ∉ S s ∧ x ∈ r k ∧ k ∉ S s ∪ S t ∧ k ∈ I ∧
  Disjoint (r e) (r j) ∧ Disjoint (r e ∪ r j) (r k) ∧
  (denominator : ℤ) * |dir q t j| < 2 * |dot q t (adj x)|
instance (q : ℕ) (s t : Key) (e j x k : ℕ) : Decidable (Witness q s t e j x k) := by
  unfold Witness; infer_instance

def Mass (q : ℕ) (s t : Key) (e : ℕ) : Prop :=
  e ∈ S s ∧ normal q t ∧ (∀ i ∈ S s ∪ S t, 28 ≤ i) ∧
    ∃ w ∈ ws, Witness q s t e w.1 w.2.1 w.2.2
instance (q : ℕ) (s t : Key) (e : ℕ) : Decidable (Mass q s t e) := by unfold Mass; infer_instance

def Cross (s t : Key) : Prop :=
  4 < (S s ∪ S t).card ∨ (s = t ∧ s ∈ kids) ∨ (s = sp ∧ t = sp') ∨
  ((S s ∪ S t).card = 4 ∧ ∀ e ∈ S s ∪ S t, ¬ Clique ((S s ∪ S t).erase e) ∨
    Mass 67 s t e ∨ Mass 49 t s e)
instance (s t : Key) : Decidable (Cross s t) := by unfold Cross; infer_instance

def batch0 : List Key := [⟨38,90,175⟩,⟨70,150,175⟩,⟨30,36,167⟩,⟨31,88,166⟩,⟨35,119,165⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross0 : ∀ s ∈ batch0, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch1 : List Key := [⟨37,111,142⟩,⟨38,119,156⟩,⟨39,91,174⟩,⟨40,117,157⟩,⟨41,89,134⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross1 : ∀ s ∈ batch1, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch2 : List Key := [⟨43,112,149⟩,⟨44,119,144⟩,⟨44,125,127⟩,⟨45,81,87⟩,⟨45,109,150⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross2 : ∀ s ∈ batch2, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch3 : List Key := [⟨45,123,143⟩,⟨46,114,132⟩,⟨46,117,128⟩,⟨47,79,132⟩,⟨47,84,150⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross3 : ∀ s ∈ batch3, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch4 : List Key := [⟨47,89,169⟩,⟨47,112,146⟩,⟨48,83,149⟩,⟨48,88,139⟩,⟨49,81,135⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross4 : ∀ s ∈ batch4, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch5 : List Key := [⟨49,90,141⟩,⟨49,114,151⟩,⟨52,88,135⟩,⟨52,123,128⟩,⟨53,92,167⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross5 : ∀ s ∈ batch5, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch6 : List Key := [⟨53,114,139⟩,⟨54,89,156⟩,⟨55,124,166⟩,⟨56,90,157⟩,⟨56,125,146⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross6 : ∀ s ∈ batch6, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch7 : List Key := [⟨57,88,153⟩,⟨57,119,131⟩,⟨57,124,150⟩,⟨58,116,167⟩,⟨58,125,139⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross7 : ∀ s ∈ batch7, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch8 : List Key := [⟨59,123,149⟩,⟨61,90,128⟩,⟨69,80,141⟩,⟨69,89,165⟩,⟨69,113,144⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross8 : ∀ s ∈ batch8, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch9 : List Key := [⟨70,81,139⟩,⟨70,111,136⟩,⟨71,82,84⟩,⟨71,91,133⟩,⟨71,114,145⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross9 : ∀ s ∈ batch9, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch10 : List Key := [⟨73,90,132⟩,⟨74,91,168⟩,⟨74,112,135⟩,⟨74,120,159⟩,⟨74,124,144⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross10 : ∀ s ∈ batch10, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch11 : List Key := [⟨75,89,130⟩,⟨75,121,166⟩,⟨75,123,141⟩,⟨76,88,127⟩,⟨76,109,134⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross11 : ∀ s ∈ batch11, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch12 : List Key := [⟨76,126,147⟩,⟨77,125,165⟩,⟨78,117,145⟩,⟨2,12,23⟩,⟨8,12,23⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross12 : ∀ s ∈ batch12, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

def batch13 : List Key := [⟨8,17,23⟩,⟨14,70,150⟩,⟨25,38,90⟩,⟨38,90,163⟩,⟨70,98,150⟩]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma cross13 : ∀ s ∈ batch13, ∀ t ∈ shapes 67, Cross s t := by decide +kernel

lemma crossAll {s t : Key} (hs : s ∈ shapes 49) (ht : t ∈ shapes 67) : Cross s t := by
  have split : shapes 49 = batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 := by rfl
  rw [split] at hs
  simp only [List.mem_append] at hs
  rcases hs with ((((((((((((hs | hs) | hs) | hs) | hs) | hs) | hs) | hs) | hs) | hs) | hs) | hs) | hs) | hs
  · exact cross0 _ hs _ ht
  · exact cross1 _ hs _ ht
  · exact cross2 _ hs _ ht
  · exact cross3 _ hs _ ht
  · exact cross4 _ hs _ ht
  · exact cross5 _ hs _ ht
  · exact cross6 _ hs _ ht
  · exact cross7 _ hs _ ht
  · exact cross8 _ hs _ ht
  · exact cross9 _ hs _ ht
  · exact cross10 _ hs _ ht
  · exact cross11 _ hs _ ht
  · exact cross12 _ hs _ ht
  · exact cross13 _ hs _ ht

end

section
variable {a b c d p : ℕ → ℝ} {q e i : ℕ} {s t : Key} {g l : ℝ}

lemma Mode.rows (h : Mode q s a b g) : S s ⊆ I := h.eq ▸ deltaSub a b

lemma Mode.val (h : Mode q s a b g) (hi : i ∈ S s) :
    |sc a (r i)| = |(dir q s i:ℝ)| * |g| := by rw [h.recov i hi,abs_mul]

lemma shared (ha : Quasi e p a) (hc : Quasi e p c)
    (h : Mode 49 s a b g) (v : Mode 67 t c d l)
    (his : i ∈ S s) (hit : i ∈ S t) (ine : i ≠ e) :
    |(dir 49 s i:ℝ)| * |g| = |(dir 67 t i:ℝ)| * |l| := by
  rw [← h.val his,← v.val hit]
  exact ha.abs hc (h.rows his) ine

lemma ratio (ha : Quasi e p a) (hc : Quasi e p c)
    (h : Mode 49 s a b g) (v : Mode 67 t c d l)
    {j : ℕ} (his : i ∈ S s) (hit : i ∈ S t) (ine : i ≠ e)
    (hjs : j ∈ S s) (hjt : j ∈ S t) (jne : j ≠ e) :
    |dir 49 s i| * |dir 67 t j| = |dir 49 s j| * |dir 67 t i| := by
  have H : |(dir 49 s i:ℝ)| * |(dir 67 t j:ℝ)| = |(dir 49 s j:ℝ)| * |(dir 67 t i:ℝ)| := by
    apply mul_right_cancel₀ (abs_ne_zero.mpr h.nz)
    linear_combination |(dir 67 t j:ℝ)| * shared ha hc h v his hit ine -
      |(dir 67 t i:ℝ)| * shared ha hc h v hjs hjt jne
  exact_mod_cast H

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma ratioTable : ∀ s ∈ kids, (S s).card = 3 ∧
    ∀ i ∈ S s, ∀ j ∈ S s, i ≠ j →
      |dir 49 s i| * |dir 67 s j| ≠ |dir 49 s j| * |dir 67 s i| := by decide +kernel

lemma unequal (ha : Quasi e p a) (hc : Quasi e p c)
    (h : Case 49 s a b) (v : Case 67 s c d) (hs : s ∈ kids) : False := by
  obtain ⟨g,hg⟩ := h.mode (Or.inr hs)
  obtain ⟨l,hl⟩ := v.mode (Or.inr hs)
  obtain ⟨sz,tab⟩ := ratioTable _ hs
  have big : 1 < ((S s).erase e).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp big
  obtain ⟨ine,hi⟩ := mem_erase.mp hi
  obtain ⟨jne,hj⟩ := mem_erase.mp hj
  exact tab _ hi _ hj ij (ratio ha hc hg hl hi hi ine hj hj jne)

end

section
variable {a b c d p : ℕ → ℝ} {q e i : ℕ} {s t : Key} {g l : ℝ}

lemma unchanged (h : delta a b = S t) (hi : i ∈ I) (hn : i ∉ S t) :
    sc a (r i) = sc b (r i) := by
  by_contra hne
  exact hn (by rw [← h]; exact mem_filter.mpr ⟨hi,hne⟩)

lemma denpos : 0 < (denominator:ℝ) := by norm_num [denominator]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma properCut {U V : Finset ℕ} (uv : U ⊂ V) (vd : V ⊆ D) (ha : ∀ x ∈ D, 0 < a x) :
    sc a V < sc a U := by
  have hs : ∑ x ∈ U, a x ≤ ∑ x ∈ V, a x :=
    sum_le_sum_of_subset_of_nonneg uv.1 (fun x hx _ => (ha x (vd hx)).le)
  have hh := lt_of_le_of_ne hs (fun h => uv.2 (rigid a ha uv.1 vd h).ge)
  rw [measure _ _ vd,measure _ _ (uv.1.trans vd)]
  linarith only [hh]

set_option maxRecDepth 32768 in
lemma specialData :
    |dir 49 sp 45| * |dir 67 sp' 109| ≠ |dir 49 sp 109| * |dir 67 sp' 45| ∧
    dot 67 sp' (f 67) ≠ 0 ∧ test 67 ⊂ r 150 ∧
    ∀ i ∈ S sp', i ∈ S sp ∧ 0 < |dir 67 sp' i| ∧
      22 * denominator * |dir 49 sp 150| * |dir 67 sp' i| ≤
        |dot 67 sp' (f 67)| * |dir 49 sp i| := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma probeReversed (hc : Case 67 sp' c d) (hl : Mode 67 sp' c d l) :
    22 * (denominator:ℝ) * |sc c (r 150)| > |(dot 67 sp' (f 67):ℝ)| * |l| := by
  obtain ⟨_,dn,sub,_⟩ := specialData
  have hn : (dot 67 sp' (f 67):ℝ) ≠ 0 := by exact_mod_cast dn
  have hm := hl.eval (f 67)
  rw [testMoment _ hc.digit,scoreSub] at hm
  have rev : sc c (test 67) = -sc d (test 67) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc.miss.2 with hh|hh
    · rw [hh,sub_self,mul_zero] at hm
      exact False.elim ((mul_ne_zero (mul_ne_zero two_ne_zero hn) hl.nz) hm.symm)
    · exact hh
  have eq : 22 * (denominator:ℝ) * sc c (test 67) = (dot 67 sp' (f 67):ℝ) * l := by
    rw [← neg_eq_iff_eq_neg.mpr rev] at hm
    linarith only [hm]
  have hp : 0 < 22 * (denominator:ℝ) := mul_pos (by norm_num) denpos
  have ea := congrArg abs eq
  rw [abs_mul,abs_of_pos hp,abs_mul] at ea
  have hi : 150 ∈ I := by decide
  have h1 := properCut sub (rowOK _ hi).1 hc.miss.1.1
  have h2 := properCut sub (rowOK _ hi).1 hc.miss.1.2.1
  rw [← unchanged hl.eq hi (by decide),← neg_eq_iff_eq_neg.mpr rev] at h2
  rw [← ea]
  apply mul_lt_mul_of_pos_left _ hp
  exact lt_of_lt_of_le (abs_lt.mpr ⟨by linarith only [h1],by linarith only [h2]⟩)
    (neg_le_abs _)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma special (ha : Quasi e p a) (hc : Quasi e p c)
    (h : Case 49 sp a b) (v : Case 67 sp' c d) : False := by
  obtain ⟨g,hg⟩ := h.mode (by decide)
  obtain ⟨l,hl⟩ := v.mode (by decide)
  by_cases he : e = 150
  · subst e
    exact specialData.1 (ratio ha hc hg hl (i:=45) (j:=109)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have pick : ∃ i ∈ S sp', i ≠ e := by
    by_cases hi : e = 45
    · exact ⟨109,by decide,by omega⟩
    · exact ⟨45,by decide,Ne.symm hi⟩
  obtain ⟨i,hit,ine⟩ := pick
  obtain ⟨his,hpos,hm⟩ := specialData.2.2.2 i hit
  have tie := shared ha hc hg hl his hit ine
  have hp : 0 < |(dir 67 sp' i:ℝ)| := by exact_mod_cast hpos
  have ht : 22 * (denominator:ℝ) * |(dir 49 sp 150:ℝ)| * |(dir 67 sp' i:ℝ)| ≤
      |(dot 67 sp' (f 67):ℝ)| * |(dir 49 sp i:ℝ)| := by exact_mod_cast hm
  have hlt := probeReversed v hl
  rw [← ha.abs hc (by decide) (Ne.symm he),hg.val (by decide)] at hlt
  have hlt' := mul_lt_mul_of_pos_right hlt hp
  apply not_le.mpr hlt'
  linear_combination |g| * ht + |(dot 67 sp' (f 67):ℝ)| * tie

end

section
variable {a b c d p : ℕ → ℝ} {q e i : ℕ} {s t : Key} {g l : ℝ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma massEq {R : Finset ℕ} (ha : Quasi e p a) (hb : Quasi e p b)
    (he : e ∈ R) (hv : vary e p ⊆ R) (hn : ∀ i ∈ R, 28 ≤ i)
    (hi : i ∈ I) (ho : i ∉ R) :
    ∑ x ∈ r i, a x = ∑ x ∈ r i, b x := by
  have hh (j) (hj : j ∈ I) (out : j ∉ R) : sc a (r j) = sc b (r j) :=
    stable ha hb hj (fun h => out (h.symm ▸ he)) (fun h => out (hv h))
  have tot : ∑ x ∈ D, a x = ∑ x ∈ D, b x := by
    apply mul_left_cancel₀ (show (22:ℝ) ≠ 0 by norm_num)
    rw [← parentMoment,← parentMoment]
    refine sum_congr rfl fun j hj => ?_
    have small : j < 28 := mem_range.mp hj
    exact hh j (mem_range.mpr (small.trans (by decide))) (fun ht => small.not_ge (hn _ ht))
  have hs := hh i hi ho
  rw [measure a _ (rowOK _ hi).1,measure b _ (rowOK _ hi).1,tot] at hs
  exact mul_left_cancel₀ two_ne_zero (sub_right_inj.mp hs)

lemma addSubBound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : |x - y| ≤ x + y :=
  abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma budget (ab : duo a b) {j k : ℕ} (ie : e ∈ delta a b) (hj : j ∈ I)
    (sj : sc a (r j) = sc b (r j)) (hk : k ∈ I)
    (ej : Disjoint (r e) (r j)) (ejk : Disjoint (r e ∪ r j) (r k)) :
    ∑ x ∈ r k, (a+b) x ≤ sc a (r j) := by
  have he := deltaSub _ _ ie
  have z : sc (a+b) (r e) = 0 := by rw [scoreAdd,reverseRow ab ie,neg_add_cancel]
  have w : sc (a+b) (r j) = sc a (r j) + sc a (r j) := by rw [scoreAdd,← sj]
  rw [measure _ _ (rowOK _ he).1] at z
  rw [measure _ _ (rowOK _ hj).1] at w
  have sub := union_subset (union_subset (rowOK _ he).1 (rowOK _ hj).1) (rowOK _ hk).1
  have hs : ∑ x ∈ r e ∪ r j ∪ r k, (a+b) x ≤ ∑ x ∈ D, (a+b) x :=
    sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => (add_pos (ab.1 x hx) (ab.2.1 x hx)).le)
  rw [sum_union ejk,sum_union ej] at hs
  linarith only [hs,z,w]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma excess {j x : ℕ} (hl : Mode q t c d l) (hx : x ∈ D) (hj : j ∈ S t)
    (ht : denominator * |dir q t j| < 2 * |dot q t (adj x)|) :
    |sc c (r j)| < |c x - d x| := by
  have h : (denominator:ℝ) * |(dir q t j:ℝ)| < 2 * |(dot q t (adj x):ℝ)| := by
    exact_mod_cast ht
  have hc := congrArg abs (hl.coord _ hx)
  rw [abs_mul,abs_of_pos denpos,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hc
  apply lt_of_mul_lt_mul_left _ denpos.le
  rw [hc,hl.val hj,← mul_assoc]
  exact mul_lt_mul_of_pos_right h (abs_pos.mpr hl.nz)

end

section
variable {a b c d p : ℕ → ℝ} {q e i : ℕ} {s t : Key} {g l : ℝ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma impossible {q' : ℕ} (ha : Quasi e p a) (hc : Quasi e p c)
    (hs : Case q' s a b) (ht : Case q t c d)
    (hv : vary e p ⊆ S s ∪ S t) (hm : Mass q s t e) : False := by
  obtain ⟨he,hn,large,⟨j,x,k⟩,_,hj,hj',hx,hk,ki,ej,ejk,gt⟩ := hm
  obtain ⟨l,hl⟩ := ht.mode hn
  have xe := (rowOK _ ki).1 hx
  have ee : e ∈ S s ∪ S t := mem_union_left _ he
  have hb := ha.inherit hs.miss.1.right
  have hd := hc.inherit ht.miss.1.right
  have ji := hl.rows hj
  have eq : ∑ y ∈ r k, (c+d) y = ∑ y ∈ r k, (a+b) y := by
    simp only [Pi.add_apply,sum_add_distrib]
    rw [massEq hc ha ee hv large ki hk,massEq hd hb ee hv large ki hk]
  have bd := budget hs.miss.1 (by rwa [hs.eq] : e ∈ delta a b) ji (unchanged hs.eq ji hj') ki ej ejk
  apply not_le.mpr (excess hl xe hj gt)
  calc
    |c x - d x| ≤ (c+d) x := addSubBound (hc.1 x xe) (hd.1 x xe)
    _ ≤ ∑ y ∈ r k, (c+d) y := single_le_sum
      (f:=c+d) (fun y hy => (add_pos (hc.1 y ((rowOK _ ki).1 hy)) (hd.1 y ((rowOK _ ki).1 hy))).le) hx
    _ = ∑ y ∈ r k, (a+b) y := eq
    _ ≤ sc a (r j) := bd
    _ ≤ |sc a (r j)| := le_abs_self _
    _ = |sc c (r j)| := ha.abs hc ji (fun e' => hj' (e'.symm ▸ he))

lemma noOverlap (ha : Quasi e p a) (hc : Quasi e p c)
    (hs : Case 49 s a b) (ht : Case 67 t c d) : False := by
  have sub := variations ha hc hs ht
  obtain ⟨bd,cl⟩ := boundVary e p
  have sz := card_le_card sub
  have er := card_erase_eq_ite (s:=S s ∪ S t) (a:=e)
  rcases crossAll hs.shape ht.shape with big|⟨rfl,kid⟩|⟨rfl,rfl⟩|⟨sz4,tab⟩
  · split at er <;> omega
  · exact unequal ha hc hs ht kid
  · exact special ha hc hs ht
  have ee : e ∈ S s ∪ S t := by
    by_contra h
    rw [ite_eq_right h] at er
    omega
  rw [ite_eq_left ee] at er
  have eq := eq_of_subset_of_card_le sub (by omega)
  have hv : vary e p ⊆ S s ∪ S t := eq ▸ erase_subset _ _
  rcases tab e ee with hh|hm|hm
  · exact hh (eq.symm ▸ cl)
  · exact impossible ha hc hs ht hv hm
  · rw [union_comm] at hv
    exact impossible hc ha ht hs hv hm

def Wins (e : ℕ) (p : ℕ → ℝ) (q : ℕ) :=
  ∀ z : ℕ → ℝ, Quasi e p z → resolves z (test q)

lemma failure (hq : Digit q) (h : ¬ Wins e p q) :
    ∃ a b s, Quasi e p a ∧ Case q s a b := by
  unfold Wins resolves at h
  push Not at h
  obtain ⟨z,hz,a,b,ha,hb,hq',hne⟩ := h
  have m : Miss q a b := ⟨ha.join hb hne,hq'⟩
  obtain ⟨s,hs,he,hy⟩ := classifyMiss m hq
  exact ⟨a,b,s,hz.inherit ha,hq,hs,m,he,hy⟩

lemma solve (e : ℕ) (p : ℕ → ℝ) : Wins e p 49 ∨ Wins e p 67 := by
  by_contra hg
  obtain ⟨a,b,s,ha,hs⟩ := failure (q:=49) (Or.inl rfl) (not_or.mp hg).1
  obtain ⟨c,d,t,hc,ht⟩ := failure (q:=67) (Or.inr rfl) (not_or.mp hg).2
  exact noOverlap ha hc hs ht

end

end LateProbe

theorem Conjectures.TriangleLogSaving.Ob03 : (open scoped Classical in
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
let cuts : Finset (Finset ℕ) := {{48,49}, {48,67}}
∀ e ∈ I, ∀ p, pos p → ∃ C ∈ cuts, ∀ q, pos q →
  (∀ i ∈ I.erase e, (lin (row i) p)^2 = (lin (row i) q)^2) → separates q C) := by
  intro D I tape row lin eqD pos agree separates cuts e _ p _
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat := Subsingleton.elim _ _
  have df : (fun i j : Finset ℕ => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have ec : cuts = ({{48,49},{48,67}} : Finset (Finset ℕ)) := by
    unfold cuts
    rw [dn,df]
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
  obtain ⟨C,mem,hwin⟩ : ∃ C ∈ cuts, ∀ q, LateProbe.Quasi e p q → XFour.resolves q C := by
    rw [ec]
    rcases LateProbe.solve e p with h|h
    · exact ⟨{48,49},Finset.mem_insert_self _ _,h⟩
    · exact ⟨{48,67},Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩
  refine ⟨C,mem,?_⟩
  intro q hq he w v pw pv hw hv hcut
  have part : LateProbe.Quasi e p q := by
    refine ⟨hq,fun i hi => ?_⟩
    have ii := (Finset.mem_erase.mp hi).2
    rw [← get i ii,← get i ii]
    rw [dn] at he
    exact he i hi
  rw [el,el] at hcut
  exact hwin q part w v (transport q w pw hw) (transport q v pv hv) hcut
