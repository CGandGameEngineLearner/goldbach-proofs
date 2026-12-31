import Conjectures.TriangleLogSaving.Dn01.Base
namespace Pack47

lemma shiftLane (x n i : ℕ) :
    lane (x <<< (8*n)) i = if i < n then 0 else lane x (i-n) := by
  split
  · rename_i h
    rw [Nat.shiftLeft_eq, lane_eq, pow_mul]
    have he : (2:ℕ)^8 = 256 := by decide
    rw [he]
    have he' : 256^(i+1) ∣ x*256^n := dvd_mul_of_dvd_right (pow_dvd_pow 256 h) _
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_eq_zero_of_dvd he']
    simp
  · rename_i h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [Nat.shiftLeft_eq,pow_mul,lane_eq,pow_add,lane_eq,Nat.add_sub_cancel_left]
    change x * 256^n / (256^n * 256^k) % 256 = _
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]

lemma getOnes (i n : ℕ) : lane (ones n) i = if i < 2^n then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [ones,lane_eq,Nat.div_eq_of_lt (by rw [pow_succ];have := Nat.one_le_pow i 256 (by decide);omega)]
      simp
  | succ n ih =>
    rw [ones,lor,shiftLane,ih,ih,pow_succ]
    split_ifs <;> first | rfl | omega

lemma codeZero (m n i : ℕ) (hi : 2^n ≤ i) : lane (code m n) i = 0 := by
  induction n generalizing i with
  | zero => exact lzero _
  | succ n ih =>
    rw [pow_succ] at hi
    rw [code,lor,shiftLane,ite_eq_right (by omega),ih i (by omega)]
    split <;> simp [lxor,ih (i-2^n) (by omega),getOnes,show ¬ i-2^n < 2^n by omega]

lemma codeLe (m n i : ℕ) : lane (code m n) i ≤ 1 := by
  induction n generalizing i with
  | zero => simp [code,lzero]
  | succ n ih =>
    rw [code,lor,shiftLane]
    by_cases h : i < 2^n
    · simp [h,ih]
    rw [ite_eq_right h,codeZero m n i (by omega),Nat.zero_or]
    split
    · rw [lxor,getOnes]
      have h1 := ih (i-2^n)
      generalize lane (code m n) (i-2^n) = a at *
      interval_cases a <;> split <;> decide
    · exact ih _

lemma getCode (a : ℕ → ℕ) (ha : ∀ j, a j ≤ 1) (n : ℕ) :
    ∃ i < 2^n, ∀ m : ℕ, lane (code m n) i =
        sm (fun j => if m.testBit j then a j else 0) n % 2 := by
  induction n with
  | zero => exact ⟨0,by decide,fun m => rfl⟩
  | succ n ih =>
    obtain ⟨i,hi,he⟩ := ih
    rw [pow_succ]
    rcases (show a n = 0 ∨ a n = 1 by have := ha n; omega) with h|h
    · refine ⟨i,by omega,fun m => ?_⟩
      rw [code,lor,shiftLane,ite_eq_left hi,Nat.or_zero,he,sm,h]
      simp
    · refine ⟨2^n+i,by omega,fun m => ?_⟩
      rw [code,lor,shiftLane,ite_eq_right (by omega),codeZero m n _ (by omega),Nat.zero_or,
        Nat.add_sub_cancel_left,sm,h]
      split
      · rw [lxor,getOnes,ite_eq_left hi,he]
        generalize sm _ n = t
        rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with h|h <;> rw [h]
        · change 1 = _; omega
        · change 0 = _; omega
      · rw [he,add_zero]

lemma lsm (f : ℕ → ℕ) (hf : ∀ i j, lane (f i) j ≤ 4)
    (n : ℕ) (hn : n ≤ 47) (j : ℕ) :
    lane (sm f n) j = ∑ i ∈ Finset.range n, lane (f i) j := by
  induction n generalizing j with
  | zero => simp [sm,lzero]
  | succ n ih =>
    rw [sm,Finset.sum_range_succ,ladd,ih (by omega)]
    intro k
    rw [ih (by omega)]
    have h := Finset.sum_le_sum (s := Finset.range n) (f := fun i => lane (f i) k)
        (g := fun _ => 4) (fun i _ => hf i k)
    simp at h
    have := hf n k
    omega

lemma showBit (x i : ℕ) (h : lane x i = 0) : (widen x).testBit (8*i) = false := by
  have hn (k : ℕ) (hk : k < 8) : x.testBit (k+8*i) = false := by
    have e := congrArg (fun a : ℕ => a.testBit k) h
    rw [Nat.add_comm]
    simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight] at e
    simpa [hk] using e
  unfold widen
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,← Nat.add_assoc]
  simp only [show x.testBit (8*i) = false by simpa using hn 0 (by decide),
    hn 1 (by decide),hn 2 (by decide),hn 3 (by decide),hn 4 (by decide),
    hn 5 (by decide),hn 6 (by decide),hn 7 (by decide),Nat.reduceAdd,Bool.or_false]

lemma oneBit (i : ℕ) (hi : i < 2^17) : (ones 17).testBit (8*i) = true := by
  have e := congrArg (fun a : ℕ => a.testBit 0) (getOnes i 17)
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,ite_eq_left hi,
    Nat.add_zero] at e
  simpa using e

lemma tiny (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    a &&& b = a*b ∧ a ^^^ b = (a+b) % 2 := by
  interval_cases a <;> interval_cases b <;> decide

lemma diffOk (v k w : ℕ → ℕ) (d t i : ℕ) (hi : i < 2^17)
    (hv : ∀ j l, lane (v j) l ≤ 1) (hk : ∀ j, k j ≤ 2)
    (hw : ∀ j < 47, lane (v j) i * k j = w j)
    (ht : (∑ j ∈ Finset.range 47, w j * w ((j+d) % 47)) = t) :
    lane (diff v k d t) i = 0 := by
  have hb (a b j : ℕ) : lane (v a &&& v b) j * (k a*k b) ≤ 4 := by
    rw [land,(tiny _ _ (hv a j) (hv b j)).1]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hv a j) (hv b j)) (Nat.mul_le_mul (hk a) (hk b))
  have ht' : t ≤ 188 := by
    rw [← ht]
    have hh (j : ℕ) (hj : j < 47) : w j ≤ 2 := by
      rw [← hw j hj];exact Nat.mul_le_mul (hv j i) (hk j)
    calc
      _ ≤ ∑ _j ∈ Finset.range 47, 4 := Finset.sum_le_sum fun j hj =>
        Nat.mul_le_mul (hh j (Finset.mem_range.mp hj)) (hh _ (Nat.mod_lt _ (by decide)))
      _ = 188 := by simp
  unfold diff
  rw [lxor,lmul _ t, getOnes,ite_eq_left hi, one_mul]
  · rw [lsm]
    · convert Nat.xor_self t using 2
      rw [← ht]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [lmul,land,(tiny _ _ (hv j i) (hv _ i)).1,← hw j (Finset.mem_range.mp hj),
          ← hw ((j+d) % 47) (Nat.mod_lt _ (by decide))]
      · ring
      · exact fun l => lt_of_le_of_lt (hb _ _ l) (by decide)
    · intro j l
      rw [lmul _ _ (fun z => lt_of_le_of_lt (hb _ _ z) (by decide))]
      exact hb _ _ _
    · exact le_rfl
  · intro j;rw [getOnes];split <;> simp <;> omega

lemma exclude47 (b m a r t w : ℕ → ℕ) (ds : List ℕ)
    (ha : ∀ j, a j ≤ 1)
    (hw : ∀ j < 47, w j = if b j = 1 then 1 else
        (sm (fun l => if (m j).testBit l then a l else 0) 17 % 2 + par (m j >>> 17) r) % 2 * 2)
    (ht : ∀ d ∈ ds, (∑ j ∈ Finset.range 47, w j * w ((j+d) % 47)) = t d)
    (he : test b m r t ds = true) : False := by
  obtain ⟨i,hi,hi'⟩ := getCode a ha 17
  let v := fun j => if b j = 1 then ones 17 else
     code (m j) 17 ^^^ (if par (m j >>> 17) r = 1 then ones 17 else 0)
  let k := fun j => if b j = 1 then 1 else 2
  have hv (j l : ℕ) : lane (v j) l ≤ 1 := by
    dsimp only [v]
    have h := codeLe (m j) 17 l
    split
    · rw [getOnes];split <;> decide
    rw [lxor]
    generalize lane (code (m j) 17) l = z at *
    interval_cases z <;> split <;> simp only [getOnes,lzero] <;> try split
    all_goals decide
  have hk (j : ℕ) : k j ≤ 2 := by unfold k;split <;> decide
  have hw' (j : ℕ) (hj : j < 47) : lane (v j) i * k j = w j := by
    rw [hw j hj]
    dsimp only [v,k]
    split
    · rw [getOnes,ite_eq_left hi,one_mul]
    rw [lxor]
    have h : lane (if par (m j >>> 17) r = 1 then ones 17 else 0) i =
        par (m j >>> 17) r := by
      split
      · rw [getOnes,ite_eq_left hi];omega
      · rw [lzero];unfold par at *;omega
    rw [h,(tiny _ _ (codeLe _ _ _) (by unfold par;omega)).2,hi']
  let z := fun ls : List ℕ => ls.foldr (fun d u => diff v k d (t d) ||| u) 0
  have hz (ls : List ℕ) (hl : ls ⊆ ds) : lane (z ls) i = 0 := by
    induction ls with
    | nil => exact lzero _
    | cons d ls ih =>
      change lane (diff v k d (t d) ||| z ls) i = 0
      rw [lor,diffOk v k w d _ i hi hv hk hw' (ht d (hl List.mem_cons_self)),
          ih (fun x hx => hl (List.mem_cons_of_mem _ hx))]
      rfl
  change (widen (z ds) &&& ones 17 == ones 17) = true at he
  have h := congrArg (fun a : ℕ => a.testBit (8*i)) (eq_of_beq he)
  simp only [Nat.testBit_and,showBit _ _ (hz ds (by rfl)),oneBit i hi] at h
  contradiction

lemma noRows (w : ℕ → ℕ) (B H : Finset ℕ) (R : List Row) (m free : ℕ → ℕ)
    (h2 : ∀ i ∈ Finset.range 47, w i ≤ 2)
    (hb : ((Finset.range 47).filter fun i => w i = 1) = B)
    (hh : H ∈ (holeList B).toFinset)
    (ht : ∀ d < 47, ∑ i ∈ Finset.range 47, w i * w ((i+d) % 47) = target H d)
    (hc : cover (holeList B) R = true)
    (he : R.all (checkRow B m) = true)
    (hv : valid (mark B) m free)
    (hf : ∀ i ∈ Finset.range 17, free i < 47) : False := by
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc H (List.mem_toFinset.mp hh))
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp he r hr)
  have ht' (d : ℕ) (hd : d < 47) : ∑ i ∈ Finset.range 47, w i * w ((i+d) % 47) = target r.1 d := by
    rw [ht d hd]
    rcases Bool.or_eq_true_iff.mp hr' with e|e
    · rw [eq_of_beq e]
    · rw [eq_of_beq e];exact (eq_of_beq (List.all_eq_true.mp hq d (List.mem_range.mpr hd))).symm
  let x := fun i => if w i = 2 then 1 else 0
  have hx (i) : x i ≤ 1 := by unfold x;split <;> decide
  have hmk (i) (hi : i < 47) : mark B i = if w i = 1 then 1 else 0 := by
    simp [mark,← hb,hi]
  have hw (i) (hi : i < 47) : w i = mark B i + 2*x i := by
    rw [hmk i hi];unfold x
    have := h2 i (Finset.mem_range.mpr hi)
    split_ifs <;> omega
  have hxb (i) (hi : i < 47) (h : mark B i = 1) : x i = 0 := by
    have := hw i hi
    have := h2 i (Finset.mem_range.mpr hi)
    omega
  obtain ⟨hd,hp⟩ := Bool.and_eq_true_iff.mp hp
  refine exclude47 (mark B) m (fun j => x (free j)) (rhs (mark B) (target r.1))
    (target r.1) w r.2.2 (fun _ => hx _) ?_ ?_ hp
  · intro j hj
    have e := invert w (mark B) x (target r.1) m free hw ht' hx hxb
      (fun i hi => hf _ (Finset.mem_range.mpr hi)) hv j hj
    rw [← e,hw j hj]
    split
    · rename_i h;rw [h,hxb j hj h]
    · rename_i h
      have hz : mark B j = 0 := by
        rw [hmk j hj] at h ⊢
        by_cases h1 : w j = 1
        · rw [ite_eq_left h1] at h;contradiction
        · exact ite_eq_right h1
      rw [hz,zero_add,mul_comm]
  · exact fun d h => ht' d (of_decide_eq_true (List.all_eq_true.mp hd d h))

lemma corr47 (v w : ℕ → ℕ) (h0 : v 0 = 7)
    (h1 : ∀ i ∈ Finset.range 47, i ≠ 0 → v i ≤ 1)
    (hc : ∀ d ∈ Finset.range 47, ∑ i ∈ Finset.range 47, v i * v ((i+d) % 47) =
        ∑ i ∈ Finset.range 47, w i * w ((i+d) % 47))
    (d : ℕ) (hd : d < 47) :
    ∑ i ∈ Finset.range 47, w i * w ((i+d) % 47) =
      target ((Finset.range 47).filter fun i => v i = 0) d := by
  rw [← hc d (Finset.mem_range.mpr hd),target,sm_eq]
  have h (i) (hi : i ∈ Finset.range 47) :
      v i = val ((Finset.range 47).filter fun j => v j = 0) i := by
    by_cases e : i = 0
    · simp [e,h0,val]
    have := h1 i hi e
    simp only [val,ite_eq_right e,Finset.mem_filter,hi,true_and]
    split <;> omega
  exact Finset.sum_congr rfl fun i hi => congrArg₂ Nat.mul (h i hi)
    (h _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))))
end Pack47
