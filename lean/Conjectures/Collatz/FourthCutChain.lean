import Mathlib
import Conjectures.Collatz.FourthFibreDecay

open Finset Filter
open scoped Classical
namespace Chain
open FourthLift
variable {b k : ℕ}

abbrev Counts (b k : ℕ) := Fin b → Fin (k+1)

def seq (a : Counts b k) (j : ℕ) : ℕ :=
  ∑ i : Fin b, if i.val < j then (a i).val else 0
def Hist (n : ℕ) (a : Counts b k) (j x : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ j → K (h*n) x = seq a h
def Same (n j x w : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ j → tag (h*n) x = tag (h*n) w
noncomputable def Row (n : ℕ) (a : Counts b k) (j y : ℕ) :=
  (fiber (fun _ => True) (seq a j) (j*n) y).filter (Hist n a j)
noncomputable def Batch (n : ℕ) (a : Counts b k) (j y x : ℕ) :=
  (Row n a j y).filter (Same n j x)
noncomputable def hits (n : ℕ) (a : Counts b k) (y : ℕ) :=
  (((Row n a b y) ×ˢ (Row n a b y)).filter (fun p => Same n b p.1 p.2)).card

def mult (a : Counts b k) (i : Fin b) : ℕ :=
  if 0 < (a i).val then wt (seq a i.val) else 1
def many (a : Counts b k) (j : ℕ) : ℕ :=
  ∏ i : Fin b, if i.val < j then mult a i else 1
def room (n s c : ℕ) : ℕ :=
  top n c + if 0 < s ∧ 0 < c then q (s+1) * Nat.choose (n+3*c) (c-1) else 0
def botProd (n : ℕ) (a : Counts b k) (j : ℕ) : ℕ :=
  ∏ i : Fin b, if i.val < j then low n (a i).val else 1
def topProd (n : ℕ) (a : Counts b k) (j : ℕ) : ℕ :=
  ∏ i : Fin b, if i.val < j then room n (seq a i.val) (a i).val else 1

def Choices (b k : ℕ) :=
  (Finset.univ : Finset (Counts b k)).filter (fun a => (∑ j, (a j).val) = k)
noncomputable def target (a : Counts b k) : ℝ :=
  ((k.factorial : ℝ) / ((b:ℝ)^k * ∏ i, (Nat.factorial (a i).val : ℝ)))^2 / many a b

lemma seqNext (a : Counts b k) (j : ℕ) (hj : j < b) :
    seq a (j+1) = seq a j + (a ⟨j,hj⟩).val := by
  let v : Fin b := ⟨j,hj⟩
  have h (i : Fin b) : (if i.val < j+1 then (a i).val else 0) =
      (if i.val < j then (a i).val else 0) + if v = i then (a v).val else 0 := by
    by_cases e : v = i
    · subst i
      simp [v]
    · have hne : i.val ≠ j := fun q => e (Fin.ext q.symm)
      rw [if_neg e,add_zero]
      split_ifs <;> omega
  unfold seq
  simp_rw [h,sum_add_distrib]
  simp [v]

lemma seqFull (a : Counts b k) (ha : a ∈ Choices b k) : seq a b = k := by
  simpa [seq] using (mem_filter.mp ha).2

lemma wtPos (s : ℕ) : 0 < wt s := by
  unfold wt q
  split <;> positivity

lemma manyPos (a : Counts b k) (j : ℕ) : 0 < many a j := by
  refine Finset.prod_pos fun i _ => ?_
  unfold mult
  split_ifs <;> first | exact wtPos _ | exact Nat.zero_lt_one

def rankAt (s x : ℕ) : ℕ :=
  if s = 0 then 0 else ((x % 3^s)/3)*2 + ((x % 3^s) % 3 - 1)

lemma rank_small (s x : ℕ) : rankAt s x < wt s := by
  cases s with
  | zero => simp [rankAt,wt]
  | succ s =>
    have h := Nat.mod_lt x (show 0 < 3^(s+1) by positivity)
    simp only [rankAt,wt,q,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [pow_succ] at *
    omega

lemma rank_inj (s x w : ℕ) (hx : 0 < s → x % 3 ≠ 0) (hw : 0 < s → w % 3 ≠ 0)
    (h : rankAt s x = rankAt s w) : x % 3^s = w % 3^s := by
  by_cases hs : s = 0
  · rw [hs,pow_zero];omega
  have hd : 3 ∣ 3^s := dvd_pow_self _ hs
  have ex : (x % 3^s) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ hd]; exact hx (by omega)
  have ew : (w % 3^s) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ hd]; exact hw (by omega)
  simp only [rankAt,if_neg hs] at h
  omega

def codes (a : Counts b k) : Finset (Fin b → ℕ) :=
  Fintype.piFinset fun i => range (mult a i)

def codeAt (a : Counts b k) (n x : ℕ) (i : Fin b) : ℕ :=
  if 0 < (a i).val then rankAt (seq a i.val) (R (i.val*n) x) else 0

lemma codeAt_mem (a : Counts b k) (n x : ℕ) : codeAt a n x ∈ codes a := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range,codeAt,mult]
  split
  · exact rank_small _ _
  · exact Nat.zero_lt_one

lemma code_size (a : Counts b k) : (codes a).card = many a b := by
  rw [codes,Fintype.card_piFinset,many]
  exact prod_congr rfl fun i _ => by rw [card_range,if_pos i.isLt]

lemma slide (a : Counts b k) (n x j : ℕ) (hj : j < b) (hx : Hist n a b x)
    (h0 : (a ⟨j,hj⟩).val = 0) :
    R (j*n) x = 2^n * R ((j+1)*n) x := by
  have hl : K ((j+1)*n) x = K (j*n) x := by
    rw [hx (j+1) hj,hx j hj.le,seqNext a j hj,h0,add_zero]
  rw [Nat.succ_mul,(block _ _ _).2] at hl
  have he : K n (R (j*n) x) = 0 := by omega
  rw [Nat.succ_mul,(block _ _ _).1]
  generalize R (j*n) x = z at *
  clear hl hx
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [visits] at he
    have h2 : R n z % 2 = 0 := by split at he <;> omega
    have h3 : 2 * R (n+1) z = R n z := by
      rw [next,T,if_pos h2]
      omega
    rw [pow_succ,mul_assoc,h3]
    exact ih (by omega)

lemma code_same (a : Counts b k) (n y x w : ℕ)
    (hx : x ∈ Row n a b y) (hw : w ∈ Row n a b y)
    (he : codeAt a n x = codeAt a n w) : Same n b x w := by
  obtain ⟨fx,px⟩ := mem_filter.mp hx
  obtain ⟨fw,pw⟩ := mem_filter.mp hw
  have e : ∀ j, j ≤ b → R (j*n) x % 3^(seq a j) = R (j*n) w % 3^(seq a j) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => rw [(FourthLift.mem.mp fx).2.2.2,(FourthLift.mem.mp fw).2.2.2]
    | of_succ j h ih =>
      by_cases hz : 0 < (a ⟨j,h⟩).val
      · have e' := congrFun he ⟨j,h⟩
        simp only [codeAt,if_pos hz] at e'
        refine rank_inj _ _ _ (fun t => indiv _ _ ?_) (fun t => indiv _ _ ?_) e'
        · rwa [px j h.le]
        · rwa [pw j h.le]
      · have z : (a ⟨j,h⟩).val = 0 := by omega
        rw [seqNext a j h,z,add_zero] at ih
        rw [slide a n x j h px z,slide a n w j h pw z]
        exact Nat.ModEq.mul_left _ (show R ((j+1)*n) x ≡ R ((j+1)*n) w [MOD 3^(seq a j)] from ih)
  intro j hj
  rw [tag,tag,label,label,px _ hj,pw _ hj,e j hj]

lemma hitsSum (n : ℕ) (a : Counts b k) (y : ℕ) :
    hits n a y = ∑ x ∈ Row n a b y, (Batch n a b y x).card := by
  unfold hits Batch
  simp only [card_filter,sum_product]

lemma leastHits (n : ℕ) (a : Counts b k) (y : ℕ) :
    (Row n a b y).card^2 ≤ many a b * hits n a y := by
  let W := Row n a b y
  let f := codeAt a n
  let D := codes a
  let count := fun u => (W.filter (fun x => f x = u)).card
  have ok : ∀ x ∈ W, f x ∈ D := fun x _ => codeAt_mem a n x
  have eq : ∑ u ∈ D, count u = W.card := by
    simpa [count] using sum_fiberwise_of_maps_to (g := f) ok (fun _ => (1:ℕ))
  have sub : (∑ u ∈ D, count u^2) ≤ hits n a y := by
    rw [hitsSum]
    calc
      _ = ∑ u ∈ D, ∑ x ∈ W.filter (fun t => f t = u), count (f x) := by
        refine sum_congr rfl fun u _ => ?_
        have e : (∑ x ∈ W.filter (fun t => f t = u), count (f x)) =
            ∑ _ ∈ W.filter (fun t => f t = u), count u :=
          sum_congr rfl fun x hx => congrArg count (mem_filter.mp hx).2
        rw [e,sum_const,smul_eq_mul,pow_two]
      _ = ∑ x ∈ W, count (f x) := sum_fiberwise_of_maps_to ok (fun x => count (f x))
      _ ≤ _ := by
        refine sum_le_sum fun x hx => card_le_card ?_
        intro w hw
        obtain ⟨hw,hw'⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hw,code_same a n y x w hx hw hw'.symm⟩
  have hs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℕ)) count
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,eq] at hs
  change W.card^2 ≤ _
  rw [← code_size]
  exact hs.trans (Nat.mul_le_mul_left _ sub)

lemma advanceProd (f : Fin b → ℕ) (j : ℕ) (hj : j < b) :
    (∏ i : Fin b, if i.val < j+1 then f i else 1) =
    (∏ i : Fin b, if i.val < j then f i else 1) * f ⟨j,hj⟩ := by
  let t : Fin b := ⟨j,hj⟩
  have e : f t = ∏ i : Fin b, if i = t then f i else 1 := by simp
  change _ = _ * f t
  rw [e, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i = t
  · subst i
    simp [t]
  · have v : i.val ≠ j := fun h' => h (Fin.ext h')
    simp [h,show i.val < j+1 ↔ i.val < j by omega]

def scaleR (s c : ℕ) := if s = 0 then wt c else 3^c

lemma wtNext (s c : ℕ) : wt (s+c) = wt s * scaleR s c := by
  cases s with
  | zero => simp [scaleR, wt]
  | succ s => simp [scaleR, wt,q,Nat.succ_add,pow_add,mul_assoc]

noncomputable def endsR (n s c y : ℕ) : Finset ℕ :=
  fiber (fun z => s = 0 ∨ z % 3 ≠ 0) c n y

noncomputable def endsB (n s c y u : ℕ) : Finset ℕ :=
  (endsR n s c y).filter fun z => z % (3^s) = u

lemma endsCount (n s c y : ℕ) (hy : y % 3 ≠ 0) :
    low n c ≤ scaleR s c * (endsR n s c y).card ∧
    scaleR s c * (endsR n s c y).card ≤ room n s c := by
  have ht : top n c ≤ room n s c := Nat.le_add_right _ _
  by_cases hs : s = 0
  · have e : endsR n s c y = fiber (fun _ => True) c n y := by
      ext z
      simp only [endsR, FourthLift.mem, hs, true_or]
    rw [e, scaleR,ite_eq_left hs]
    exact ⟨(ordinary n c y hy).1,(ordinary n c y hy).2.trans ht⟩
  · have e : endsR n s c y = fiber (fun x => x % 3 ≠ 0) c n y := by
      ext z
      simp only [endsR, FourthLift.mem, hs, false_or]
    rw [e,scaleR,ite_eq_right hs]
    exact ⟨(restricted n c y hy).1,(restricted n c y hy).2.trans ht⟩

lemma endsBCount (n s c y u : ℕ) (hy : y % 3 ≠ 0) :
    (scaleR s c * (if 0 < c then wt s else 1)) * (endsB n s c y u).card ≤ room n s c := by
  by_cases hc : 0 < s ∧ 0 < c
  · have sub : endsB n s c y u ⊆ fiber (S s u) c n y := by
      intro z hz
      obtain ⟨hz,hu⟩ := mem_filter.mp hz
      obtain ⟨hp,_,hk,hr⟩ := FourthLift.mem.mp hz
      exact FourthLift.mem.mpr ⟨hp,hu,hk,hr⟩
    have et : scaleR s c * (if 0 < c then wt s else 1) = 3^(c-1) * q (s+1) := by
      rw [scaleR, ite_eq_right hc.1.ne', ite_eq_left hc.2,wt,ite_eq_right hc.1.ne',q,q,Nat.add_sub_cancel]
      rw [show 3^c = (3:ℕ)^(c-1)*3 by rw [←pow_succ,Nat.sub_add_cancel hc.2],
        show 3^s = (3:ℕ)^(s-1)*3 by rw [←pow_succ,Nat.sub_add_cancel hc.1]]
      ring
    rw [et, room, ite_eq_left hc]
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
      (suffix_bound s u n c y hc.2 (fun a b => last_bound s u a b hc.1))
  · have hm : (if 0 < c then wt s else 1) = 1 := by
      split
      · have : s = 0 := by omega
        simp [this,wt]
      · rfl
    rw [hm,mul_one]
    exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (endsCount n s c y hy).2

lemma rowSpec (n : ℕ) (a : Counts b k) (j y x : ℕ) :
    x ∈ Row n a j y ↔ 0 < x ∧ R (j*n) x = y ∧ Hist n a j x := by
  rw [Row,mem_filter,FourthLift.mem]
  exact ⟨fun h => ⟨h.1.1,h.1.2.2.2,h.2⟩,fun h => ⟨⟨h.1,trivial,h.2.2 _ le_rfl,h.2.1⟩,h.2.2⟩⟩

lemma rowLift (n : ℕ) (a : Counts b k) (j y x : ℕ) (hj : j < b) :
    x ∈ Row n a (j+1) y ↔
    x ∈ Row n a j (R (j*n) x) ∧
    R (j*n) x ∈ endsR n (seq a j) (a ⟨j,hj⟩).val y := by
  rw [rowSpec,rowSpec,endsR,FourthLift.mem,Nat.succ_mul,(block _ _ _).1]
  constructor
  · rintro ⟨hp,hr,hh⟩
    have h0 := hh j (by omega)
    have h1 := hh (j+1) le_rfl
    rw [Nat.succ_mul,(block _ _ _).2,seqNext a j hj,h0] at h1
    refine ⟨⟨hp,rfl,fun l hl => hh l (by omega)⟩, FourthLift.pos hp,?_,Nat.add_left_cancel h1,hr⟩
    exact or_iff_not_imp_left.mpr fun hs => indiv _ _ (by omega)
  · rintro ⟨⟨hp,_,hh⟩,_,_,hk,hr⟩
    refine ⟨hp,hr,?_⟩
    intro l hl
    by_cases h : l ≤ j
    · exact hh l h
    obtain rfl : l = j+1 := by omega
    rw [Nat.succ_mul,(block _ _ _).2,seqNext a j hj,hh j le_rfl,hk]

lemma rowSum (n : ℕ) (a : Counts b k) (j y : ℕ) (hj : j < b) :
    (Row n a (j+1) y).card =
    ∑ z ∈ endsR n (seq a j) (a ⟨j,hj⟩).val y, (Row n a j z).card := by
  have h : (Row n a (j+1) y : Set ℕ).MapsTo (R (j*n))
      (endsR n (seq a j) (a ⟨j,hj⟩).val y) := fun x hx => ((rowLift n a j y x hj).mp hx).2
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun z hz => congrArg card ?_
  ext x
  rw [mem_filter,rowLift n a j y x hj]
  constructor
  · rintro ⟨⟨h1,_⟩,h2⟩
    rwa [h2] at h1
  · intro hx
    have he := ((rowSpec _ _ _ _ _).mp hx).2.1
    rw [he]
    exact ⟨⟨hx,hz⟩,rfl⟩

lemma onlyZeroU (n x z : ℕ) : K n x = 0 ∧ R n x = z ↔ x = 2^n*z := by
  induction n generalizing z with
  | zero => rw [show K 0 x = 0 from rfl, show R 0 x = x from rfl, pow_zero, one_mul, and_iff_right rfl]
  | succ n ih =>
    rw [visits,next,pow_succ,mul_assoc,← ih (2*z),T]
    by_cases h : R n x % 2 = 1
    · rw [ite_eq_left h,ite_eq_right (show R n x % 2 ≠ 0 by omega)]
      constructor
      · rintro ⟨e,_⟩
        omega
      · rintro ⟨_,e⟩
        rw [e] at h
        omega
    · rw [ite_eq_right h,ite_eq_left (show R n x % 2 = 0 by omega),add_zero]
      exact and_congr_right fun _ => by omega
lemma endsZero (n y : ℕ) (hp : 0 < y) : (endsR n 0 0 y).card = 1 := by
  have e : endsR n 0 0 y = {2^n*y} := by
    ext x
    rw [endsR,FourthLift.mem,mem_singleton]
    constructor
    · exact fun h => (onlyZeroU n x y).mp h.2.2
    · intro h
      exact ⟨h.symm ▸ (by positivity : 0 < 2^n*y),Or.inl rfl,(onlyZeroU _ _ _).mpr h⟩
  rw [e,card_singleton]

lemma rowIntro (n : ℕ) (a : Counts b k) (y : ℕ) (hy : 0 < y) :
    (Row n a 0 y).card = 1 := by
  have he : Row n a 0 y = {y} := by
    ext x
    rw [rowSpec,mem_singleton,zero_mul]
    constructor
    · intro h; exact h.2.1
    · rintro rfl
      refine ⟨hy,rfl,?_⟩
      intro h hh
      obtain rfl : h = 0 := by omega
      simp [seq,K]
  rw [he,card_singleton]

lemma countRowsAux (n : ℕ) (a : Counts b k) (j y : ℕ) (hj : j ≤ b)
    (hp : 0 < y) (hy : seq a j = 0 ∨ y % 3 ≠ 0) :
    botProd n a j ≤ wt (seq a j) * (Row n a j y).card ∧
    wt (seq a j) * (Row n a j y).card ≤ topProd n a j := by
  induction j generalizing y with
  | zero => simp [rowIntro n a y hp, seq, wt, topProd,botProd]
  | succ j ih =>
    let t : Fin b := ⟨j,hj⟩
    let s := seq a j
    let c := (a t).val
    let Z := endsR n s c y
    have zc : low n c ≤ scaleR s c * Z.card ∧ scaleR s c * Z.card ≤ room n s c := by
      by_cases h : y % 3 ≠ 0
      · exact endsCount n s c y h
      rw [seqNext a j hj] at hy
      have hz := hy.resolve_right h
      have es : s = 0 := (Nat.add_eq_zero_iff.mp hz).1
      have ec : c = 0 := (Nat.add_eq_zero_iff.mp hz).2
      unfold Z
      rw [es,ec,endsZero _ _ hp]
      simp [low,top,room,scaleR,wt]
    have aux (z : ℕ) (hz : z ∈ Z) := ih z (by omega) (FourthLift.mem.mp hz).1 (FourthLift.mem.mp hz).2.1
    have lo : Z.card * botProd n a j ≤ wt s * ∑ z ∈ Z, (Row n a j z).card := by
      rw [mul_sum,show Z.card * botProd n a j = ∑ _ ∈ Z, botProd n a j by simp]
      exact sum_le_sum (fun z hz => (aux z hz).1)
    have up : wt s * (∑ z ∈ Z, (Row n a j z).card) ≤ Z.card * topProd n a j := by
      rw [mul_sum,show Z.card * topProd n a j = ∑ _ ∈ Z, topProd n a j by simp]
      exact sum_le_sum (fun z hz => (aux z hz).2)
    rw [rowSum n a j y hj,seqNext a j hj,wtNext]
    have eb : botProd n a (j+1) = botProd n a j * low n c :=
      advanceProd (fun i => low n (a i).val) j hj
    have et : topProd n a (j+1) = topProd n a j * room n s c :=
      advanceProd (fun i => room n (seq a i.val) (a i).val) j hj
    rw [eb,et]
    change botProd n a j * low n c ≤ wt s * scaleR s c * (∑ z ∈ Z, (Row n a j z).card) ∧
      wt s * scaleR s c * (∑ z ∈ Z, (Row n a j z).card) ≤ topProd n a j * room n s c
    constructor
    · refine (Nat.mul_le_mul_left _ zc.1).trans ?_
      calc
        _ = scaleR s c * (Z.card * botProd n a j) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ lo).trans (le_of_eq (by ring))
    · refine le_trans ?_ (Nat.mul_le_mul_left _ zc.2)
      calc
        _ = scaleR s c * (wt s * ∑ z ∈ Z, (Row n a j z).card) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ up).trans (le_of_eq (by ring))

lemma countRows (n : ℕ) (a : Counts b k) (j y : ℕ) (hj : j ≤ b) (hy : y % 3 ≠ 0) :
    botProd n a j ≤ wt (seq a j) * (Row n a j y).card ∧
    wt (seq a j) * (Row n a j y).card ≤ topProd n a j :=
  countRowsAux n a j y hj (by omega) (Or.inr hy)

lemma batchSum (n : ℕ) (a : Counts b k) (j y x : ℕ) (hj : j < b) :
    (Batch n a (j+1) y x).card ≤
    ∑ z ∈ endsB n (seq a j) (a ⟨j,hj⟩).val y (tag (j*n) x).2, (Batch n a j z x).card := by
  have h : (Batch n a (j+1) y x : Set ℕ).MapsTo (R (j*n))
      (endsB n (seq a j) (a ⟨j,hj⟩).val y (tag (j*n) x).2) := by
    intro w hw
    obtain ⟨hw,hs⟩ := mem_filter.mp hw
    obtain ⟨hr,he⟩ := (rowLift n a j y w hj).mp hw
    have hK := ((rowSpec _ _ _ _ _).mp hr).2.2 j le_rfl
    refine mem_filter.mpr ⟨he,?_⟩
    rw [hs j (by omega)]
    change _ = R (j*n) (w % 2^(j*n))
    rw [label,hK]
  rw [card_eq_sum_card_fiberwise h]
  refine sum_le_sum fun z _ => card_le_card ?_
  intro w hw
  obtain ⟨hw,ez⟩ := mem_filter.mp hw
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  have hr := ((rowLift n a j y w hj).mp hw).1
  rw [ez] at hr
  exact mem_filter.mpr ⟨hr,fun l hl => hs l (by omega)⟩

lemma batchAux (n : ℕ) (a : Counts b k) (j y x : ℕ) (hj : j ≤ b)
    (hp : 0 < y) (hy : seq a j = 0 ∨ y % 3 ≠ 0) :
    wt (seq a j) * many a j * (Batch n a j y x).card ≤ topProd n a j := by
  induction j generalizing y with
  | zero =>
    have h : (Batch n a 0 y x).card ≤ (Row n a 0 y).card := card_filter_le _ _
    rw [rowIntro _ _ _ hp] at h
    simpa [many,wt,seq,topProd] using h
  | succ j ih =>
    let t : Fin b := ⟨j,hj⟩
    let s := seq a j
    let c := (a t).val
    let u := (tag (j*n) x).2
    let Z := endsB n s c y u
    have zc : scaleR s c * mult a t * Z.card ≤ room n s c := by
      by_cases h : y % 3 ≠ 0
      · exact endsBCount n s c y u h
      rw [seqNext a j hj] at hy
      have hz := hy.resolve_right h
      have es : s = 0 := (Nat.add_eq_zero_iff.mp hz).1
      have ec : c = 0 := (Nat.add_eq_zero_iff.mp hz).2
      have hZ : Z.card ≤ 1 := by
        have : Z.card ≤ (endsR n s c y).card := card_filter_le _ _
        rwa [es,ec,endsZero _ _ hp] at this
      have hm : mult a t = 1 := by
        unfold mult
        rw [ite_eq_right (show ¬ 0 < (a t).val from not_lt_of_ge ec.le)]
      rw [es,ec,hm]
      simpa [room,wt,scaleR,top] using hZ
    have up : wt s * many a j * (Batch n a (j+1) y x).card ≤ Z.card * topProd n a j := by
      apply (Nat.mul_le_mul_left _ (batchSum n a j y x hj)).trans
      rw [mul_sum,show Z.card * topProd n a j = ∑ _ ∈ Z, topProd n a j by simp]
      refine sum_le_sum fun z hz => ?_
      have hz' := FourthLift.mem.mp (mem_filter.mp hz).1
      exact ih z (by omega) hz'.1 hz'.2.1
    have et : topProd n a (j+1) = topProd n a j * room n s c :=
      advanceProd (fun i => room n (seq a i.val) (a i).val) j hj
    have em : many a (j+1) = many a j * mult a t := advanceProd (mult a) j hj
    rw [et,em,seqNext a j hj,wtNext]
    change wt s * scaleR s c * (many a j * mult a t) * (Batch n a (j+1) y x).card ≤ _
    calc
      _ = scaleR s c * mult a t * (wt s * many a j * (Batch n a (j+1) y x).card) := by ring
      _ ≤ scaleR s c * mult a t * (Z.card * topProd n a j) := Nat.mul_le_mul_left _ up
      _ = topProd n a j * (scaleR s c * mult a t * Z.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ zc

lemma countBatch (n : ℕ) (a : Counts b k) (j y x : ℕ) (hj : j ≤ b) (hy : y % 3 ≠ 0) :
    wt (seq a j) * many a j * (Batch n a j y x).card ≤ topProd n a j :=
  batchAux n a j y x hj (by omega) (Or.inr hy)

lemma compareHits (a : Counts b k) (ha : a ∈ Choices b k) (y : ℕ)
    (hy : y % 3 ≠ 0) (n : ℕ) :
    (botProd n a b)^2 ≤ (wt k)^2 * many a b * hits n a y ∧
    (wt k)^2 * many a b * hits n a y ≤ (topProd n a b)^2 := by
  obtain ⟨hl,hu⟩ := countRows n a b y le_rfl hy
  rw [seqFull _ ha] at hl hu
  have hc (x : ℕ) : wt k * many a b * (Batch n a b y x).card ≤ topProd n a b := by
    simpa only [seqFull _ ha] using countBatch n a b y x le_rfl hy
  constructor
  · calc
      _ ≤ (wt k * (Row n a b y).card)^2 := Nat.pow_le_pow_left hl _
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact Nat.mul_le_mul_left _ (leastHits n a y)
  · have h : wt k * many a b * hits n a y ≤ (Row n a b y).card * topProd n a b := by
      rw [hitsSum,mul_sum]
      simpa only [sum_const,smul_eq_mul] using
        sum_le_sum (s := Row n a b y) (fun (x : ℕ) _ => hc x)
    calc
      _ = wt k * (wt k * many a b * hits n a y) := by ring
      _ ≤ wt k * ((Row n a b y).card * topProd n a b) := Nat.mul_le_mul_left _ h
      _ ≤ _ := by
        rw [← mul_assoc,pow_two]
        exact Nat.mul_le_mul_right _ hu

lemma shiftedChooseLimit (b u v c : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (Nat.choose (b*n+u-v) c:ℝ) / (n:ℝ)^c)
      atTop (nhds ((b:ℝ)^c / c.factorial)) := by
  have hf (i : ℕ) : Tendsto (fun n : ℕ => ((b*n+u-v-i : ℕ):ℝ) / (n:ℝ))
      atTop (nhds (b:ℝ)) := by
    have hl : Tendsto (fun n : ℕ => (b:ℝ) + ((u:ℝ)-v-i)/(n:ℝ)) atTop (nhds (b:ℝ)) := by
      simpa only [add_zero] using
        (tendsto_const_div_atTop_nhds_zero_nat ((u:ℝ)-v-i)).const_add (b:ℝ)
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (v+i)] with n hn
    have hn' : n ≤ b*n := Nat.le_mul_of_pos_left n hb
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul]
    field_simp
    <;> ring
  have h := tendsto_finsetProd (f := fun i n : ℕ => ((b*n+u-v-i : ℕ):ℝ)/(n:ℝ))
    (a := fun _ => (b:ℝ)) (range c) (fun i _ => hf i)
  rw [prod_const,card_range] at h
  refine (h.div_const (c.factorial:ℝ)).congr' ?_
  filter_upwards with n
  rw [prod_div_distrib,prod_const,card_range,←Nat.cast_prod,←Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_right_comm,
    mul_div_cancel_left₀ _ (by positivity)]

lemma roomLimit (s c : ℕ) :
    Tendsto (fun n : ℕ => (room n s c:ℝ) / (n:ℝ)^c)
      atTop (nhds (1 / (c.factorial:ℝ))) := by
  have h : Tendsto (fun n : ℕ => (top n c:ℝ) / (n:ℝ)^c) atTop (nhds (1 / (c.factorial:ℝ))) := by
    simpa only [top,one_mul,Nat.sub_zero,Nat.cast_one,one_pow] using
      shiftedChooseLimit 1 (3*c) 0 c (by decide)
  by_cases hsc : 0 < s ∧ 0 < c
  · have h' := shiftedChooseLimit 1 (3*c) 0 (c-1) (by decide)
    simp only [one_mul,Nat.sub_zero,Nat.cast_one,one_pow] at h'
    have ht := (h'.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (q (s+1):ℝ)
    have L := h.add ht
    simp only [mul_zero,add_zero] at L
    refine L.congr' ?_
    filter_upwards with n
    rw [room,if_pos hsc,Nat.cast_add,Nat.cast_mul,add_div,top]
    rw [div_mul_div_comm,mul_one,←pow_succ,Nat.sub_add_cancel hsc.2,mul_div_assoc]
  · simpa only [room,if_neg hsc,add_zero] using h

lemma productLimit (a : Counts b k) (ha : a ∈ Choices b k)
    (P : ℕ → Fin b → ℕ)
    (h : ∀ i, Tendsto (fun n : ℕ => (P n i:ℝ)/(n:ℝ)^(a i).val) atTop
      (nhds (1 / (Nat.factorial (a i).val:ℝ)))) :
    Tendsto (fun n : ℕ => (↑(∏ i : Fin b, P n i):ℝ)/(n:ℝ)^k) atTop
      (nhds (1 / (∏ i, (Nat.factorial (a i).val:ℝ)))) := by
  have H := tendsto_finsetProd (f := fun i n => (P n i:ℝ)/(n:ℝ)^(a i).val)
    (a := fun i => 1 / (Nat.factorial (a i).val:ℝ)) univ (fun i _ => h i)
  rw [prod_div_distrib,prod_const_one] at H
  refine H.congr' ?_
  filter_upwards with n
  rw [prod_div_distrib,prod_pow_eq_pow_sum,(mem_filter.mp ha).2,Nat.cast_prod]

lemma twoProducts (a : Counts b k) (ha : a ∈ Choices b k) :
    Tendsto (fun n : ℕ => (botProd n a b:ℝ) / (n:ℝ)^k) atTop
      (nhds (1 / (∏ i, (Nat.factorial (a i).val:ℝ)))) ∧
    Tendsto (fun n : ℕ => (topProd n a b:ℝ) / (n:ℝ)^k) atTop
      (nhds (1 / (∏ i, (Nat.factorial (a i).val:ℝ)))) := by
  constructor
  · unfold botProd
    apply productLimit a ha
    intro i
    simpa only [if_pos i.isLt, low, one_mul,add_zero,Nat.cast_one,one_pow] using
      shiftedChooseLimit 1 0 (3*(a i).val) (a i).val (by decide)
  · unfold topProd
    apply productLimit a ha
    intro i
    simp only [if_pos i.isLt]
    exact roomLimit _ _

lemma denominatorLimit (b k y : ℕ) (hb : 3 ≤ b) (hy : y % 3 ≠ 0) :
    Tendsto (fun n : ℕ => ((wt k:ℝ) * size (fun _ => True) k (b*n) y) / (n:ℝ)^k)
      atTop (nhds ((b:ℝ)^k / k.factorial)) := by
  have h1 := shiftedChooseLimit b 0 (3*k) k (by omega)
  have h2 := shiftedChooseLimit b (3*k) 0 k (by omega)
  simp only [add_zero,Nat.sub_zero] at h1 h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 ?_ ?_
  · intro n
    exact div_le_div_of_nonneg_right (by exact_mod_cast (ordinary (b*n) k y hy).1) (by positivity)
  · intro n
    exact div_le_div_of_nonneg_right (by exact_mod_cast (ordinary (b*n) k y hy).2) (by positivity)

lemma eventuallyPos (b k y : ℕ) (hb : 3 ≤ b) (hy : y % 3 ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < size (fun _ => True) k (b*n) y := by
  refine ⟨4*k,?_⟩
  intro n hn
  have hnb : n ≤ b*n := Nat.le_mul_of_pos_left n (by omega)
  have hl : 0 < low (b*n) k := Nat.choose_pos (by omega)
  have ht := lt_of_lt_of_le hl (ordinary (b*n) k y hy).1
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at ht
  exact (lt_irrefl _) ht

lemma ratioLimit (a : Counts b k) (ha : a ∈ Choices b k) (hb : 3 ≤ b)
    (y : ℕ) (hy : y % 3 ≠ 0)
    (bounds : ∀ n : ℕ, (botProd n a b)^2 ≤ (wt k)^2 * many a b * hits n a y ∧
      (wt k)^2 * many a b * hits n a y ≤ (topProd n a b)^2) :
    Tendsto (fun n : ℕ => (hits n a y:ℝ) / (size (fun _ => True) k (b*n) y:ℝ)^2)
      atTop (nhds (target a)) := by

  obtain ⟨h1,h2⟩ := twoProducts a ha
  have hc : Tendsto (fun n : ℕ =>
      ((wt k:ℝ)^2 * many a b * hits n a y) / ((n:ℝ)^k)^2) atTop
      (nhds ((1 / (∏ i, (Nat.factorial (a i).val:ℝ)))^2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (h1.pow 2) (h2.pow 2)
    · intro n
      dsimp only
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (bounds n).1) (by positivity)
    · intro n
      dsimp only
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (bounds n).2) (by positivity)
  have hF := denominatorLimit b k y hb hy
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : 0 < (wt k:ℝ) := Nat.cast_pos.mpr (wtPos k)
  have hm : 0 < (many a b:ℝ) := Nat.cast_pos.mpr (manyPos a b)
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : target a =
      (1 / (∏ i, (Nat.factorial (a i).val:ℝ)))^2 / ((b:ℝ)^k / k.factorial)^2 / many a b := by
    unfold target
    rw [←div_pow]
    congr 2
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
    <;> ring
  rw [ht]
  refine ((hc.div (hF.pow 2) (by positivity)).div_const (many a b:ℝ)).congr' ?_
  obtain ⟨N,hN⟩ := eventuallyPos b k y hb hy
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have hs : 0 < (size (fun _ => True) k (b*n) y:ℝ) := Nat.cast_pos.mpr (hN _ hn)
  have hn'' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  simp only [Pi.div_apply,Pi.pow_apply]
  field_simp

private lemma cutMonoK (x : ℕ) {j l : ℕ} (h : j ≤ l) : K j x ≤ K l x := by
  apply card_le_card
  intro t ht
  simp only [mem_filter,mem_range] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 h, ht.2⟩

private def cutsOf (b k n x : ℕ) : Counts b k :=
  fun i => ⟨min (K ((i.val+1)*n) x - K (i.val*n) x) k, Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma cutsHist (b k n x : ℕ) (hx : K (b*n) x = k) : Hist n (cutsOf b k n x) b x := by
  intro j hj
  induction j with
  | zero => simp [K, seq]
  | succ j ih =>
    rw [seqNext _ _ hj, ← ih (by omega)]
    have h₁ := cutMonoK x (Nat.mul_le_mul_right n (show j ≤ j+1 by omega))
    have h₂ := cutMonoK x (Nat.mul_le_mul_right n hj)
    change K ((j+1)*n) x = K (j*n) x + min (K ((j+1)*n) x - K (j*n) x) k
    omega

private lemma cutsUnique (a : Counts b k) (n x : ℕ) (h : Hist n a b x) : cutsOf b k n x = a := by
  funext i
  apply Fin.ext
  change min (K ((i.val+1)*n) x - K (i.val*n) x) k = (a i).val
  rw [h _ i.isLt, h _ i.isLt.le, seqNext a _ i.isLt]
  change min (seq a i.val + (a i).val - seq a i.val) k = (a i).val
  omega

lemma sumHits (b k n y : ℕ) (hb : 3 ≤ b) :
    let S := fiber (fun _ => True) k (b*n) y
    ((S ×ˢ S).filter (fun p => ∀ h : ℕ, 1 ≤ h → h < b → tag (h*n) p.1 = tag (h*n) p.2)).card =
    ∑ a ∈ Choices b k, hits n a y := by
  intro S
  let C := ((S ×ˢ S).filter (fun p => ∀ h : ℕ, 1 ≤ h → h < b → tag (h*n) p.1 = tag (h*n) p.2))
  let F : ℕ × ℕ → Counts b k := fun p => cutsOf b k n p.1
  have hF : (C : Set (ℕ × ℕ)).MapsTo F (Choices b k) := by
    intro p hp
    have hx := FourthLift.mem.mp (mem_product.mp (mem_filter.mp hp).1).1
    have hh : K (b*n) p.1 = seq (F p) b := cutsHist b k n p.1 hx.2.2.1 b le_rfl
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simpa [seq] using hh.symm.trans hx.2.2.1
  refine (card_eq_sum_card_fiberwise hF).trans (sum_congr rfl ?_)
  intro a ha
  have hr (x : ℕ) : x ∈ Row n a b y ↔ x ∈ S ∧ Hist n a b x := by
    rw [Row, mem_filter, seqFull a ha]
  unfold hits
  congr 1
  ext p
  simp only [C,mem_filter,mem_product,hr]
  constructor
  · rintro ⟨⟨⟨hx,hw⟩,ht⟩,hf⟩
    have hX := FourthLift.mem.mp hx
    have hW := FourthLift.mem.mp hw
    have he : Same n b p.1 p.2 := by
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0,tag,K,Nat.mod_one]
      by_cases hib : i = b
      · subst i
        simp only [tag,label,hX.2.2.1,hX.2.2.2,hW.2.2.1,hW.2.2.2]
      exact ht i (by omega) (by omega)
    have hc : Hist n a b p.1 := by
      rw [← hf]
      exact cutsHist b k n p.1 hX.2.2.1
    refine ⟨⟨⟨hx,hc⟩,hw,?_⟩,he⟩
    intro j hj
    exact (congrArg Prod.fst (he j hj)).symm.trans (hc j hj)
  · rintro ⟨⟨⟨hx,hc⟩,hw,_⟩,he⟩
    exact ⟨⟨⟨hx,hw⟩,fun i _ hi => he i hi.le⟩, cutsUnique a n p.1 hc⟩

private def afterWt (a : Counts b k) (i : Fin b) :=
  if 0 < (a i).val ∧ (∃ l : Fin b, i < l ∧ 0 < (a l).val) then wt (seq a (i.val+1)) else 1

private lemma manyEqAfter (a : Counts b k) : many a b = ∏ i : Fin b, afterWt a i := by
  let D : ℕ → ℕ := fun j => if ∃ l : Fin b, j ≤ l.val ∧ 0 < (a l).val then wt (seq a j) else 1
  have hd0 : D 0 = 1 := by simp [D, seq, wt]
  have hdb : D b = 1 := by
    have h : ¬ ∃ l : Fin b, b ≤ l.val ∧ 0 < (a l).val := by
      rintro ⟨l,hl,_⟩
      exact (not_le.mpr l.isLt) hl
    exact if_neg h
  have hd : (∏ i : Fin b, D i.val) = ∏ i : Fin b, D (i.val+1) := by
    rw [Fin.prod_univ_eq_prod_range D, Fin.prod_univ_eq_prod_range (fun j => D (j+1))]
    simpa only [hd0,hdb,mul_one] using (prod_range_succ D b).symm.trans (prod_range_succ' D b)
  have ht (i : Fin b) : mult a i * D (i.val+1) = afterWt a i * D i.val := by
    by_cases hi : 0 < (a i).val
    · have h : ∃ l : Fin b, i.val ≤ l.val ∧ 0 < (a l).val := ⟨i, le_rfl, hi⟩
      unfold mult afterWt D
      rw [if_pos hi, if_pos h, mul_comm]
      by_cases hu : ∃ l : Fin b, i < l ∧ 0 < (a l).val
      · rw [if_pos (show ∃ l : Fin b, i.val + 1 ≤ l.val ∧ 0 < (a l).val from hu), if_pos ⟨hi,hu⟩]
      · rw [if_neg (show ¬ ∃ l : Fin b, i.val + 1 ≤ l.val ∧ 0 < (a l).val from hu),
          if_neg (fun hw => hu hw.2)]
    · have h : (∃ l : Fin b, i.val ≤ l.val ∧ 0 < (a l).val) ↔
          ∃ l : Fin b, i.val+1 ≤ l.val ∧ 0 < (a l).val := by
        constructor
        · rintro ⟨l,hl,hp⟩
          have hne : i ≠ l := by rintro rfl; contradiction
          exact ⟨l,by omega,hp⟩
        · rintro ⟨l,hl,hp⟩
          exact ⟨l,by omega,hp⟩
      have hseq : seq a (i.val+1) = seq a i.val := by
        rw [seqNext a _ i.isLt]
        change seq a i.val + (a i).val = seq a i.val
        omega
      simp only [mult, afterWt, if_neg hi, hi, false_and, if_false, one_mul, D, h, hseq]
  have hprod := prod_congr (s₁ := (univ : Finset (Fin b))) rfl (fun i _ => ht i)
  rw [prod_mul_distrib,prod_mul_distrib,hd] at hprod
  have hp : 0 < ∏ i : Fin b, D (i.val+1) := by
    refine Finset.prod_pos fun i _ => ?_
    unfold D
    split
    · exact wtPos _
    · exact Nat.zero_lt_one
  simpa [many] using Nat.eq_of_mul_eq_mul_right hp hprod

lemma targetEq (a : Counts b k) (ha : a ∈ Choices b k) :
    target a =
    ((Nat.factorial k : ℝ) / ((b : ℝ)^k * ∏ j, (Nat.factorial (a j).val : ℝ)))^2 *
    ∏ j : Fin b, if 0 < (a j).val ∧ (∃ l : Fin b, j < l ∧ 0 < (a l).val) then
      ((fun s : ℕ => if s = 0 then 1 else 2 * (3 : ℝ) ^ (s - 1)) (∑ l : Fin b, if l ≤ j then (a l).val else 0))⁻¹ else 1 := by
  rw [target, div_eq_mul_inv _ (many a b : ℝ), manyEqAfter, Nat.cast_prod, ← prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  have hs : seq a (i.val+1) = ∑ l : Fin b, if l ≤ i then (a l).val else 0 := by
    unfold seq
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> omega
  simp only [afterWt, hs, wt, q, Nat.cast_ite, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  split_ifs <;> simp

lemma shiftBand (m k y : ℕ) (hl : 3^k < y) (hu : y < 2*3^k) :
    ((I m).filter (fun x => R m x = y)) = fiber (fun _ => True) k m y := by
  have div (x a : ℕ) (ha : 0 < a) : x/a = 1 ↔ a ≤ x ∧ x < 2*a := by
    have q : 1 ≤ x/a ↔ 1*a ≤ x := Nat.le_div_iff_mul_le ha
    have r : x/a < 2 ↔ x < 2*a := Nat.div_lt_iff_lt_mul ha
    simp only [one_mul] at q
    omega
  ext x
  rw [mem_filter,I,mem_Ico,pow_succ',FourthLift.mem]
  have h2 : 0 < 2^m := by positivity
  have he : 2^m ≤ x ∧ x < 2*2^m ↔ 3^(K m x) ≤ R m x ∧ R m x < 2*3^(K m x) := by
    rw [← div x _ h2,← quotient,div _ _ (by positivity)]
  constructor
  · rintro ⟨hx,e⟩
    refine ⟨h2.trans_le hx.1,trivial,?_,e⟩
    obtain ⟨a,b⟩ := he.mp hx
    rcases lt_trichotomy (K m x) k with c|c|c
    · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt c)
      rw [pow_succ] at h
      omega
    · exact c
    · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt c)
      rw [pow_succ] at h
      omega
  · rintro ⟨_,_,e,f⟩
    exact ⟨he.mpr (by rw [e,f];exact ⟨hl.le,hu⟩),f⟩

end Chain
open Chain FourthLift

theorem Conjectures.Collatz.FourthCutChain : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let q : ℕ → ℝ := fun s => if s = 0 then 1 else 2 * (3 : ℝ) ^ (s - 1);
∀ b k y : ℕ, 3 ≤ b → 1 ≤ k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 →
  let S : ℕ → Finset ℕ := fun n => (I (b*n)).filter (fun x => U (b*n) x = y)
  let R : ℕ → ℝ := fun n => (((S n ×ˢ S n).filter (fun p => ∀ h : ℕ, 1 ≤ h → h < b → J (h*n) p.1 = J (h*n) p.2)).card : ℝ) / ((S n).card : ℝ)^2
  let A := (Finset.univ : Finset (Fin b → Fin (k+1))).filter (fun a => (∑ j, (a j).val) = k)
  let V : ℝ := ∑ a ∈ A, ((Nat.factorial k : ℝ) / ((b : ℝ)^k * ∏ j, (Nat.factorial (a j).val : ℝ)))^2 *
    ∏ j : Fin b, if 0 < (a j).val ∧ (∃ l : Fin b, j < l ∧ 0 < (a l).val) then
      (q (∑ l : Fin b, if l ≤ j then (a l).val else 0))⁻¹ else 1
  (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (S n).card) ∧ Filter.Tendsto R Filter.atTop (nhds V))) := by
  intro _ _ _ _ _ _ b k y hb _ hl hu hy
  let S := fun n : ℕ => (I (b*n)).filter (fun x => R (b*n) x = y)
  let f := fun n : ℕ =>
    (((S n ×ˢ S n).filter (fun p => ∀ h : ℕ, 1 ≤ h → h < b →
      tag (h*n) p.1 = tag (h*n) p.2)).card : ℝ) / ((S n).card : ℝ)^2
  let q' := fun s : ℕ => if s = 0 then 1 else 2 * (3 : ℝ) ^ (s-1)
  let val : Counts b k → ℝ := fun a =>
    ((Nat.factorial k : ℝ) / ((b : ℝ)^k * ∏ j, (Nat.factorial (a j).val : ℝ)))^2 *
    ∏ j : Fin b, if 0 < (a j).val ∧ (∃ l : Fin b, j < l ∧ 0 < (a l).val) then
      (q' (∑ l : Fin b, if l ≤ j then (a l).val else 0))⁻¹ else 1
  change (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < (S n).card) ∧
      Tendsto f atTop (nhds (∑ a ∈ Choices b k, val a))
  have hs (n : ℕ) : S n = fiber (fun _ => True) k (b*n) y := shiftBand _ _ _ hl hu
  constructor
  · obtain ⟨N,hN⟩ := eventuallyPos b k y hb hy
    exact ⟨N,fun n hn => by rw [hs];exact hN n hn⟩
  · let g := fun n (a : Counts b k) => (hits n a y:ℝ)/(size (fun _ => True) k (b*n) y:ℝ)^2
    have eq : f = fun n => ∑ a ∈ Choices b k, g n a := by
      funext n
      unfold f g size
      rw [hs, sumHits b k n y hb, Nat.cast_sum,Finset.sum_div]
    rw [eq]
    exact tendsto_finsetSum _ fun a ha => by
      rw [show val a = target a from (targetEq a ha).symm]
      exact ratioLimit a ha hb y hy (compareHits a ha y hy)
