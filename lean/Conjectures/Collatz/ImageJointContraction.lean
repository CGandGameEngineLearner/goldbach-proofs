import Conjectures.Collatz.BasinAnchor.Cubic

open Finset
noncomputable section
namespace AnchorFusion


namespace MultiJoint

/-- Make the target width double every 75 dates. -/
def scale (a : ℕ) := 2 ^ (a / 75)
def credit (a : ℕ) := (75 + a % 75) * scale a

lemma scale_pos (a : ℕ) : 0 < scale a := by unfold scale; positivity
lemma scale_step (a : ℕ) : scale a ≤ scale (a+1) := by
  exact Nat.pow_le_pow_right (by decide) (by omega : a/75 ≤ (a+1)/75)

lemma credit_step (a : ℕ) : credit (a+1) = credit a + scale a := by
  unfold credit scale
  by_cases he : a % 75 = 74
  · rw [show (a+1) % 75 = 0 by omega, show (a+1) / 75 = a / 75 + 1 by omega, he,pow_succ]
    ring
  · rw [show (a+1) % 75 = a % 75 + 1 by omega,show (a+1) / 75 = a / 75 by omega]
    ring

lemma credit_limit (a : ℕ) : credit a + 1 ≤ 150 * scale a := by
  have e := Nat.mul_le_mul_right (scale a) (by omega : 75+a % 75+1 ≤ 150)
  rw [add_mul,one_mul] at e
  unfold credit
  have := scale_pos a
  omega

def crosses (l a z : ℕ) := 3^(Q a z) * (l * scale a) ≤ 2^a

def firstAt (l a z : ℕ) := crosses l a z ∧ ∀ j < a, ¬ crosses l j z

lemma affine_bounds {l a z : ℕ} (h : ∀ j < a, ¬ crosses l j z) :
    3^(Q a z) * z ≤ 2^a * U a z ∧
    2^a * U a z ≤ 3^(Q a z) * (z + credit a*l) := by
  induction a with
  | zero => simp [U,Q]
  | succ a ih =>
    obtain ⟨lo,hi⟩ := ih (fun j hj => h j (by omega))
    have hn : 2^a < 3^(Q a z) * (l * scale a) := Nat.lt_of_not_ge (h a (by omega))
    rw [Q_step,U_step,pow_succ (2:ℕ),credit_step,add_mul]
    by_cases he : U a z % 2 = 0
    · have hv : 2^a * 2 * T (U a z) = 2^a * U a z := by
        rw [mul_assoc,T,ite_eq_left he,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)]
      rw [hv,he,Nat.add_zero]
      exact ⟨lo, hi.trans (by gcongr; omega)⟩
    · have hd : 2 ∣ 3 * U a z + 1 := by omega
      have hv : 2^a * 2 * T (U a z) = 2^a * (3 * U a z + 1) := by
        rw [mul_assoc,T,ite_eq_right he,Nat.mul_div_cancel' hd]
      rw [hv,show U a z % 2 = 1 by omega,pow_succ]
      constructor
      · linarith only [lo,Nat.zero_le (2^a)]
      · linarith only [hi,hn,Nat.zero_le (2^a)]

lemma first_bounds {l a z : ℕ} (hl : 0 < l) (h : firstAt l a z) :
    3^(Q a z) * (l * scale a) ≤ 2^a ∧ 2^a < 2 * (3^(Q a z) * (l * scale a)) := by
  refine ⟨h.1,?_⟩
  cases a with
  | zero => simp [Q,scale]; omega
  | succ a =>
    have hn : 2^a < 3^(Q a z) * (l * scale a) := Nat.lt_of_not_ge (h.2 a (by omega))
    rw [pow_succ',Q_step]
    refine Nat.mul_lt_mul_of_pos_left (hn.trans_le ?_) (by decide)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.mul_le_mul_left _ (scale_step a))

lemma first_compare {l a z w : ℕ} (hl : 0 < l) (hz : firstAt l a z) (hw : firstAt l a w) :
    Q a z ≤ Q a w := by
  by_contra! h
  have e : 3^(Q a w+1) * (l * scale a) ≤ 3^(Q a z) * (l * scale a) := by gcongr; omega
  rw [pow_succ] at e
  linarith only [e,(first_bounds hl hz).1,(first_bounds hl hw).2,Nat.zero_le (3^(Q a w)*(l*scale a))]

lemma first_eq {l a z w : ℕ} (hl : 0 < l) (hz : firstAt l a z) (hw : firstAt l a w) :
    Q a z = Q a w := le_antisymm (first_compare hl hz hw) (first_compare hl hw hz)

lemma first_spread {l a x i j : ℕ} (hl : 0 < l) (hi : i < l)
    (hz : firstAt l a (x+i)) (hw : firstAt l a (x+j)) :
    U a (x+i) ≤ U a (x+j) + 150 := by
  have up := (affine_bounds hz.2).2
  have lo := (affine_bounds hw.2).1
  rw [first_eq hl hz hw] at up
  have e := Nat.mul_le_mul_right l (credit_limit a)
  rw [add_mul,one_mul,mul_assoc 150,mul_comm (scale a)] at e
  have hsize : x+i+credit a*l ≤ (x+j)+150*(l*scale a) := by omega
  have total := up.trans (Nat.mul_le_mul_left _ hsize)
  have ec := Nat.mul_le_mul_right 150 (first_bounds hl hw).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^a)
  linarith only [total,lo,ec]

def groupAt (l a x : ℕ) : Finset ℕ := by
  classical
  exact (range l).filter fun i => firstAt l a (x+i)

lemma group_iff {l a x i : ℕ} : i ∈ groupAt l a x ↔ i < l ∧ firstAt l a (x+i) := by
  classical
  simp [groupAt]

/-- All first crossings at a common date have the same exponent.
Count the distinct endpoints at that date before advancing the labels. -/
lemma group_card {m l a x : ℕ} (hl : 0 < l) (ha : a ≤ m) :
    ((groupAt l a x).image (fun i => label m (x+i))).card ≤ 151 := by
  let s := (groupAt l a x).image (fun i => U a (x+i))
  have hs : s.card ≤ 151 := by
    apply narrow (b := 150)
    intro v hv w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact first_spread hl (group_iff.mp hi).1 (group_iff.mp hi).2 (group_iff.mp hj).2
  let f := fun i => label m (x+i)
  have hq (p : Lab) (hp : p ∈ (groupAt l a x).image f) :
      ∃ i ∈ groupAt l a x, f i = p := mem_image.mp hp
  choose! chooseIndex hc he using hq
  apply le_trans _ hs
  apply card_le_card_of_injOn (fun p => U a (x+chooseIndex p))
  · intro p hp
    exact mem_image_of_mem (fun i => U a (x+i)) (hc p hp)
  · intro p hp q hq eq
    have v := first_eq hl (group_iff.mp (hc p hp)).2 (group_iff.mp (hc q hq)).2
    have t := label_fwd ha (show label a (x+chooseIndex p) = label a (x+chooseIndex q) from
      Prod.ext v eq)
    exact (he p hp).symm.trans (t.trans (he q hq))

def late (m l x : ℕ) : Finset ℕ := by
  classical
  exact (range l).filter (fun i => ¬ crosses l m (x+i))

lemma shapes_card {m l x : ℕ} (hl : 0 < l) :
    (shapes m l x).card ≤ (m+1)*151 + (late m l x).card := by
  classical
  let f := fun i => label m (x+i)
  let g := fun a => (groupAt l a x).image f
  have h : shapes m l x ⊆ (range (m+1)).biUnion g ∪ (late m l x).image f := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    by_cases h : crosses l m (x+i)
    · have he : ∃ a, crosses l a (x+i) := ⟨m,h⟩
      have e : firstAt l (Nat.find he) (x+i) := ⟨Nat.find_spec he, fun _ hj => Nat.find_min he hj⟩
      apply mem_union_left
      exact mem_biUnion.mpr ⟨Nat.find he, mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' he h)),
        mem_image_of_mem f (group_iff.mpr ⟨mem_range.mp hi,e⟩)⟩
    · apply mem_union_right
      exact mem_image_of_mem f (mem_filter.mpr ⟨hi,h⟩)
  have e : ((range (m+1)).biUnion g).card ≤ (m+1)*151 := by
    conv_rhs => lhs; rw [← card_range (m+1)]
    refine card_biUnion_le_card_mul _ _ _ (fun a ha => ?_)
    have u := mem_range.mp ha
    exact group_card hl (by omega : a ≤ m)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add e card_image_le))

end MultiJoint
end AnchorFusion
end


open Finset
noncomputable section
namespace AnchorFusion.MultiJoint

lemma late_bound (m l x : ℕ) :
    ((late m l x).card : ℝ) ≤ ∑ i ∈ range l, Real.sqrt (↑(l * scale m : ℕ)) * amp m (x+i) := by
  classical
  unfold late
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split
  next h =>
    rw [Nat.cast_one,amp,← Real.sqrt_mul (by positivity)]
    apply Real.one_le_sqrt.mpr
    rw [slope,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_comm]
    have e : 2^m < 3^(Q m (x+i)) * (l * scale m) := Nat.lt_of_not_ge h
    exact_mod_cast e.le
  next =>
    rw [Nat.cast_zero,amp]
    positivity

lemma mean_shapes (m l : ℕ) (hl : 0 < l)
    (h : (l:ℝ) * Real.sqrt (↑(l * scale m : ℕ)) * rho^m ≤ 1) :
    (∑ x ∈ range (2^m), ((shapes m l x).card : ℝ)) ≤
      2^m * (((m:ℝ)+1)*151+1) := by
  have lateAll : (∑ x ∈ range (2^m), ((late m l x).card : ℝ)) ≤ 2^m := by
    calc
      _ ≤ ∑ x ∈ range (2^m), ∑ i ∈ range l, Real.sqrt (↑(l * scale m : ℕ)) * amp m (x+i) :=
        sum_le_sum fun _ _ => late_bound _ _ _
      _ ≤ ∑ _i ∈ range l, Real.sqrt (↑(l * scale m : ℕ)) * (2^m * rho^m) := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (amp_sum _ _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^m)]
  calc
    _ ≤ ∑ x ∈ range (2^m), (((m:ℝ)+1)*151 + (late m l x).card) := by
      refine sum_le_sum fun x _ => ?_
      exact_mod_cast shapes_card (m := m) (x := x) hl
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      push_cast
      linarith only [lateAll]

lemma choose_prefix {l : ℕ} (hl : 0 < l) :
    ∃ m : ℕ, 0 < m ∧ l ≤ 2^m ∧ (l:ℝ) * Real.sqrt (↑(l * scale m : ℕ)) * rho^m ≤ 1 ∧
      (m:ℝ)+2 ≤ 1802 * (1 + Real.log l) := by
  let s := 1 + Real.log l
  have hs : 1 ≤ s := log_scale hl
  let w := ⌈s⌉₊
  have hw : s ≤ w := Nat.le_ceil _
  have hw' : (w:ℝ) < s+1 := Nat.ceil_lt_add_one (by linarith)
  have hwp : 0 < w := Nat.ceil_pos.mpr (by linarith)
  have e : (l:ℝ) ≤ (4:ℝ)^w := by
    calc
      _ = Real.exp (Real.log l) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((w:ℝ)*1) := by
        apply Real.exp_le_exp.mpr
        unfold s at hw
        linarith
      _ = Real.exp 1 ^ w := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  refine ⟨900*w,by omega,?_,?_,?_⟩
  · have u : l ≤ 4^w := by exact_mod_cast e
    apply u.trans
    rw [show (4:ℕ) = 2^2 from rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have u : Real.sqrt l ≤ (2:ℝ)^w := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [← pow_mul,mul_comm w,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
      exact e
    have eu := mul_le_mul e u (Real.sqrt_nonneg _) (by positivity)
    rw [← mul_pow,show (4:ℝ)*2 = 8 by norm_num] at eu
    have factor : Real.sqrt (↑(scale (900*w))) = (8:ℝ)^(2*w) := by
      unfold scale
      rw [show 900*w/75 = 12*w by omega,Nat.cast_pow,Nat.cast_ofNat]
      rw [show (2:ℝ)^(12*w) = ((8:ℝ)^(2*w))^2 by
        rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul, ← pow_mul]
        congr 1; omega]
      exact Real.sqrt_sq (by positivity)
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),factor,← mul_assoc,mul_comm]
    have v := mul_le_mul_of_nonneg_right eu (by positivity : (0:ℝ) ≤ 8^(2*w))
    rw [← pow_add,show w+2*w=3*w by omega] at v
    rw [show 900*w = 300*(3*w) by omega]
    exact (mul_le_mul_of_nonneg_left v (pow_nonneg rho_pos.le _)).trans (contraction (3*w))
  · change _ ≤ 1802*s
    push_cast
    linarith


end AnchorFusion.MultiJoint
end

open Finset
noncomputable section
namespace AnchorFusion.MultiJoint

def alt (p : Lab) := advance (high p)

def splitRisk : ℕ → Finset Lab → ℝ
  | 0, s => (s.card:ℝ) - 1
  | n+1, s => (splitRisk n (s.image advance) + splitRisk n (s.image alt)) / 2

lemma split_single (n : ℕ) (p : Lab) : splitRisk n {p} = 0 := by
  induction n generalizing p with
  | zero => simp [splitRisk]
  | succ n ih => simp [splitRisk,ih]

lemma split_insert (n : ℕ) (s : Finset Lab) (p q : Lab) (hq : q ∈ s) :
    splitRisk n (insert p s) ≤ splitRisk n s + tail n (encode p q) := by
  induction n generalizing s p q with
  | zero =>
    by_cases e : q = p
    · subst q
      rw [insert_eq_of_mem hq]
      exact le_add_of_nonneg_right (tail_bounds _ _).1
    · have h : tail 0 (encode p q) = 1 := code_live p q e
      rw [h,splitRisk,splitRisk]
      have c : ((insert p s).card:ℝ) ≤ s.card + 1 := by
        exact_mod_cast card_insert_le p s
      linarith only [c]
  | succ n ih =>
    have u := ih _ (advance p) _ (mem_image_of_mem advance hq)
    have v := ih _ (alt p) _ (mem_image_of_mem alt hq)
    have h : tail n (encode (advance p) (advance q)) + tail n (encode (alt p) (alt q))
        = 2 * tail (n+1) (encode p q) := two_lifts (tail n) p q
    rw [splitRisk,splitRisk,image_insert,image_insert]
    linarith only [h,u,v]

lemma shapes_alt (m l x : ℕ) :
    shapes (m+1) l (2^m+x) = (shapes m l x).image alt := by
  rw [Nat.add_comm (2^m) x,shapes_step,shapes_high,image_image]
  rfl

lemma agrees_small (j l x : ℕ) (hl : 0 < l) :
    agrees j l x ↔ (shapes j l x).card ≤ 1 := by
  rw [card_le_one]
  constructor
  · rintro ⟨u,v⟩ p hp q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
    exact Prod.ext ((v i (mem_range.mp hi)).trans (v k (mem_range.mp hk)).symm)
      ((u i (mem_range.mp hi)).trans (u k (mem_range.mp hk)).symm)
  · intro h
    have hx : label j x ∈ shapes j l x := by
      simpa only [Nat.add_zero,shapes] using mem_image_of_mem (fun i => label j (x+i)) (mem_range.mpr hl)
    have e (i : ℕ) (hi : i < l) : label j (x+i) = label j x :=
      h _ (mem_image_of_mem (fun a => label j (x+a)) (mem_range.mpr hi)) _ hx
    exact ⟨fun i hi => congrArg Prod.snd (e i hi), fun i hi => congrArg Prod.fst (e i hi)⟩

def excess (j l : ℕ) : ℝ :=
  ∑ x ∈ range (2^j), (((shapes j l x).card:ℝ) - 1)

lemma indicator_le (j l : ℕ) (hl : 0 < l) : (badBlock j l:ℝ) ≤ excess j l := by
  classical
  rw [badBlock,count,card_filter,Nat.cast_sum,excess]
  refine sum_le_sum fun x _ => ?_
  rw [agrees_small j l x hl]
  split
  · rename_i hi
    have c : (2:ℝ) ≤ (shapes j l x).card := by
      exact_mod_cast (show 2 ≤ (shapes j l x).card by omega)
    rw [Nat.cast_one]
    linarith
  · have hn : (shapes j l x).Nonempty := (nonempty_range_iff.mpr hl.ne').image _
    have c : (1:ℝ) ≤ (shapes j l x).card := by exact_mod_cast card_pos.mpr hn
    rw [Nat.cast_zero]
    linarith

lemma split_count (m n l : ℕ) :
    excess (m+n) l = 2^n * ∑ x ∈ range (2^m), splitRisk n (shapes m l x) := by
  induction n generalizing m with
  | zero => simp [excess,splitRisk]
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega,ih,pow_succ (2:ℕ),mul_two,sum_range_add,
      ← sum_add_distrib,pow_succ,mul_assoc]
    apply congrArg (fun v : ℝ => 2^n * v)
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [shapes_step,shapes_alt,splitRisk]
    ring

end AnchorFusion.MultiJoint
end


open Finset
noncomputable section
namespace AnchorFusion.MultiJoint

lemma mag_form (p q : Lab) (h : p.1 ≤ q.1) :
    mag (encode p q) = |(q.2:ℝ) / 3^(q.1 - p.1) - p.2| := by
  have e (j : ℕ) (c : ℤ) : |(pack j c).c| = |c| := by unfold pack; split <;> simp
  rw [encode,ite_eq_left h,mag,e]
  change ((|dev (q.1-p.1) p.2 q.2|:ℤ):ℝ) / 3^(q.1-p.1) = _
  rw [dev,Int.cast_abs]
  push_cast
  conv_lhs => rhs; rw [← abs_of_pos (pow_pos (by norm_num : (0:ℝ)<3) (q.1-p.1))]
  rw [← abs_div]
  congr 1
  field_simp

/-- For one common reference whose exponent dominates both exponents,
the larger of the two relative errors is discounted, never amplified. -/
lemma mag_triangle (p q r : Lab) (h : p.1 ≤ q.1) (hr : q.1 ≤ r.1) :
    mag (encode p q) ≤ mag (encode p r) + mag (encode q r) := by
  rw [mag_form _ _ h,mag_form _ _ (h.trans hr),mag_form _ _ hr]
  have e : (r.2:ℝ) / 3^(r.1-p.1) = r.2 / 3^(r.1-q.1) / 3^(q.1-p.1) := by
    rw [div_div,← pow_add, show r.1-q.1+(q.1-p.1) = r.1-p.1 by omega]
  have eq : (q.2:ℝ) / 3^(q.1-p.1) - p.2 =
      (r.2 / 3^(r.1-p.1) - p.2) - (r.2 / 3^(r.1-q.1) - q.2) / 3^(q.1-p.1) := by
    rw [e, sub_div]
    ring
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<3) _)]
  exact add_le_add le_rfl (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num)))

lemma size_triangle (p q r : Lab) (h : p.1 ≤ q.1) (hr : q.1 ≤ r.1) :
    size (encode p q) ≤ size (encode p r) + size (encode q r) := by
  rw [size,Real.sqrt_le_iff]
  refine ⟨add_nonneg (size_nn _) (size_nn _),(mag_triangle p q r h hr).trans ?_⟩
  rw [add_sq, sq_size, sq_size]
  linarith only [mul_nonneg (size_nn (encode p r)) (size_nn (encode q r))]

lemma gap (p q : Lab) (h : p.1 ≤ q.1) :
    height (encode p q) = (q.1:ℝ) - p.1 := by
  unfold height encode
  rw [ite_eq_left h, ← Nat.cast_sub h]
  rfl

end AnchorFusion.MultiJoint
end


open Finset
noncomputable section
namespace AnchorFusion.MultiJoint

def Price (C : ℝ) := ∀ n x, tail n x * Real.sqrt n ≤ C * (1 + height x + size x)

variable {C : ℝ}

/-- Delete a label with minimal first coordinate, and join it to the next one.
The unused endpoint cost on the next label pays for this edge. -/
lemma chain_aux (hC : 0 < C) (H : Price C) (n b : ℕ) (r : Lab) (hr : b ≤ r.1)
    (s : Finset Lab) (hb : ∀ a ∈ s, a.1 ≤ b)
    (p : Lab) (hp : p ∈ s) (low : ∀ a ∈ s, p.1 ≤ a.1) :
    splitRisk n s * Real.sqrt n ≤ C * ((b:ℝ) - p.1 + s.card +
      2 * (∑ a ∈ s, size (encode a r)) - size (encode p r)) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases ht : (s.erase p).Nonempty
    · obtain ⟨q,hq,hmin⟩ := exists_min_image (s.erase p) Prod.fst ht
      have sub := erase_subset p s
      have hq' := sub hq
      have hx := ih _ (erase_ssubset hp) (fun a h => hb a (sub h)) q hq hmin
      have ep := low q hq'
      have a := H n (encode p q)
      rw [gap p q ep] at a
      have d := mul_le_mul_of_nonneg_left (size_triangle p q r ep ((hb q hq').trans hr)) hC.le
      have u := mul_le_mul_of_nonneg_right (split_insert n (s.erase p) p q hq) (Real.sqrt_nonneg (n:ℝ))
      rw [insert_erase hp,add_mul] at u
      have cs : (s.card:ℝ) = (s.erase p).card + (1:ℝ) := by
        exact_mod_cast (card_erase_add_one hp).symm
      have ss := sum_erase_add _ (fun a => size (encode a r)) hp
      rw [cs, ← ss]
      linarith only [hx,u,a,d]
    · have e : s = {p} := by
        have he := insert_erase hp
        rw [not_nonempty_iff_eq_empty.mp ht] at he
        exact he.symm
      have ep : (p.1:ℝ) ≤ b := by exact_mod_cast hb p hp
      rw [e,split_single,zero_mul,card_singleton,Nat.cast_one,sum_singleton]
      exact mul_nonneg hC.le (by linarith only [ep,size_nn (encode p r)])

lemma chain (hC : 0 < C) (H : Price C) (n b : ℕ) (r : Lab) (hr : b ≤ r.1)
    (s : Finset Lab) (hs : s.Nonempty) (hb : ∀ a ∈ s, a.1 ≤ b) :
    splitRisk n s * Real.sqrt n ≤ C * ((b:ℝ) + s.card + 2 * ∑ a ∈ s, size (encode a r)) := by
  obtain ⟨p,hp,lo⟩ := exists_min_image s Prod.fst hs
  apply (chain_aux hC H n b r hr s hb p hp lo).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [size_nn (encode p r), Nat.cast_nonneg (α := ℝ) p.1]

end AnchorFusion.MultiJoint
end


open Finset
noncomputable section
namespace AnchorFusion.MultiJoint

def distSum (a : ℕ) (s : Finset Lab) (r : Lab) := ∑ p ∈ s, ev a size (encode p r)

lemma distSum_step (a : ℕ) (s : Finset Lab) (r : Lab) :
    distSum a (s.image advance) (advance r) +
      distSum a (s.image alt) (alt r) ≤ 2 * distSum (a+1) s r := by
  unfold distSum
  apply le_trans (add_le_add (sum_image_le_of_nonneg (fun _ _ => ev_nn size_nn _ _))
    (sum_image_le_of_nonneg (fun _ _ => ev_nn size_nn _ _)))
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun p _ => (two_lifts (ev a size) p r).le

/-- No consistency between the orders of the labels on two successive
levels is required.  Sort only after averaging the reference errors. -/
lemma fresh {C : ℝ} (hC : 0 < C) (H : Price C) (a n b : ℕ)
    (s : Finset Lab) (hs : s.Nonempty) (hb : ∀ p ∈ s, p.1 ≤ b)
    (r : Lab) (hr : b+a ≤ r.1) :
    splitRisk (a+n) s * Real.sqrt n ≤ C * ((b:ℝ) + a + s.card + 2 * distSum a s r) := by
  induction a generalizing b s r with
  | zero =>
    rw [Nat.zero_add,Nat.cast_zero,add_zero]
    exact chain hC H n b r hr s hs hb
  | succ a ih =>
    have hu : ∀ p ∈ s.image advance, p.1 ≤ b+1 := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have := hb q hq
      simp only [advance]
      omega
    have hv : ∀ p ∈ s.image alt, p.1 ≤ b+1 := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have := hb q hq
      simp only [alt,advance,high]
      omega
    have u := ih (b+1) _ (hs.image advance) hu (advance r)
      (by simp only [advance]; omega)
    have v := ih (b+1) _ (hs.image alt) hv (alt r)
      (by simp only [alt,advance,high]; omega)
    have cu : ((s.image advance).card:ℝ) ≤ s.card := by exact_mod_cast card_image_le
    have cv : ((s.image alt).card:ℝ) ≤ s.card := by exact_mod_cast card_image_le
    have j := distSum_step a s r
    rw [show a+1+n = (a+n)+1 by omega,splitRisk]
    push_cast at u v ⊢
    linarith only [u,v,mul_le_mul_of_nonneg_left j hC.le,
      mul_le_mul_of_nonneg_left cu hC.le,mul_le_mul_of_nonneg_left cv hC.le]

end AnchorFusion.MultiJoint
end


open Finset
noncomputable section
namespace AnchorFusion.MultiJoint

def pole (m : ℕ) : Lab := (m+300*m,0)

lemma pole_sum (m l x : ℕ) (hm : 0 < m) (hl : l ≤ 2^m) (hx : x < 2^m) :
    distSum (300*m) (shapes m l x) (pole m) ≤ (shapes m l x).card * (101:ℝ) := by
  have h (p : Lab) (hp : p ∈ shapes m l x) :
      ev (300*m) size (encode p (pole m)) ≤ 101 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hi' := mem_range.mp hi
    have he : (U m (x+i) : ℝ) ≤ ((8:ℝ)^m)^2 := by
      suffices e : U m (x+i) ≤ ((8:ℕ)^m)^2 by exact_mod_cast e
      calc
        _ ≤ 2^m * (2*2^m) := (U_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * (4:ℕ)^m := by rw [show 4 = 2*2 from rfl,mul_pow]; ring
        _ ≤ 2^m * (4:ℕ)^m := by
          gcongr
          exact Nat.le_self_pow hm.ne' 2
        _ = 8^m := by rw [← mul_pow]; rfl
        _ ≤ _ := le_self_pow₀ (one_le_pow₀ (by decide)) (by decide)
    have pe : (label m (x+i)).1 ≤ (pole m).1 := (Q_le m _).trans (Nat.le_add_right _ _)
    have hs : size (encode (label m (x+i)) (pole m)) ≤ 8^m := by
      rw [size, Real.sqrt_le_iff,mag_form _ _ pe]
      refine ⟨by positivity,?_⟩
      simpa only [pole,label,Nat.cast_zero,zero_div,zero_sub,abs_neg, Nat.abs_cast] using he
    have e := (mul_le_mul_of_nonneg_left hs (pow_nonneg rho_pos.le (300*m))).trans (contraction m)
    linarith only [e,size_after (300*m) (encode (label m (x+i)) (pole m))]
  exact (sum_le_sum h).trans (by rw [sum_const,nsmul_eq_mul])

lemma split_prefix {C : ℝ} (hC : 0 < C) (H : Price C) (m n l : ℕ)
    (hm : 0 < m) (hl : 0 < l) (hlm : l ≤ 2^m) (x : ℕ) (hx : x < 2^m) :
    splitRisk (300*m+n) (shapes m l x) * Real.sqrt n ≤
      C * (301*(m:ℝ) + 203*(shapes m l x).card) := by
  have hs : (shapes m l x).Nonempty := (nonempty_range_iff.mpr hl.ne').image _
  have hb : ∀ a ∈ shapes m l x, a.1 ≤ m := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Q_le _ _
  apply (fresh hC H (300*m) n m _ hs hb (pole m) le_rfl).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  push_cast
  linarith only [pole_sum m l x hm hlm hx]

lemma block_price {C : ℝ} (hC : 0 < C) (H : Price C) (m n l : ℕ)
    (hm : 0 < m) (hl : 0 < l) (hlm : l ≤ 2^m)
    (hw : (l:ℝ) * Real.sqrt (↑(l * scale m : ℕ)) * rho^m ≤ 1) :
    excess (m+(300*m+n)) l * Real.sqrt n ≤
      2^(m+(300*m+n)) * (31000*C*((m:ℝ)+2)) := by
  rw [split_count m _ l,mul_assoc,sum_mul,pow_add (2:ℝ) m (300*m+n)]
  have e := mean_shapes m l hl hw
  calc
    _ ≤ 2^(300*m+n) * ∑ x ∈ range (2^m), C * (301*(m:ℝ) + 203*(shapes m l x).card) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun x hx => split_prefix hC H m n l hm hl hlm x (mem_range.mp hx)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
      push_cast
      have hx : (∑ x ∈ range (2^m), ((shapes m l x).card:ℝ)) ≤
          2^m * (151*((m:ℝ)+2)) := e.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hy := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^(300*m+n) * C)
      linarith only [hy,show (0:ℝ) ≤ 2^(300*m+n) * C * 2^m * m by positivity,
        show (0:ℝ) ≤ 2^(300*m+n) * C * 2^m by positivity]


end AnchorFusion.MultiJoint
end

open Finset
noncomputable section
namespace AnchorFusion.MultiJoint

def odds (h x : ℕ) := ((range h).filter (fun i => U i x % 2 = 1)).card
def pair (h x : ℕ) := (U h x,odds h x)
def types (h l x : ℕ) := ((range l).image (fun i => pair h (x+i))).card

lemma swap (h x : ℕ) : pair h x = Prod.swap (label h x) := by
  have e : odds h x = Q h x := by
    rw [odds,Q,card_filter]
    refine sum_congr rfl fun i _ => ?_
    split <;> omega
  rw [pair,e]
  rfl

lemma type_eq (h l x : ℕ) : types h l x = (shapes h l x).card := by
  have e : (range l).image (fun i => pair h (x+i)) = (shapes h l x).image Prod.swap := by
    rw [shapes,image_image]
    exact image_congr fun i _ => swap h (x+i)
  rw [types,e,card_image_of_injective _ Prod.swap_injective]

lemma probability (h l : ℕ) (hl : 0 < l) :
    ((range (2^h)).filter (fun x => 1 < types h l x)).card = badBlock h l := by
  classical
  rw [badBlock,count]
  congr 1
  ext x
  simp only [mem_filter,type_eq,agrees_small h l x hl,not_le]

lemma expected (h l : ℕ) :
    (∑ x ∈ range (2^h), ((types h l x:ℝ) - 1)) = excess h l := by
  simp only [type_eq,excess]

/-- Both estimates are obtained unconditionally using the two-label bound proved in BasinAnchor.
The second estimate charges every distinct label beyond the first one. -/
theorem direct :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h l : ℕ, 2 ≤ l →
      (((range (2^h)).filter (fun x => 1 < types h l x)).card:ℝ) * Real.sqrt h ≤
        B * 2^h * (1 + Real.log l) ∧
      (A * (1 + Real.log l) ≤ h →
        (∑ x ∈ range (2^h), ((types h l x:ℝ) - 1)) * Real.sqrt h ≤
          B * 2^h * (1 + Real.log l)) := by
  obtain ⟨C,hC,H⟩ := scalar_bound
  refine ⟨602*1802,(25+62000*C)*1802,by norm_num,by positivity,fun h l h2 => ?_⟩
  have hl : 0 < l := by omega
  rw [probability h l hl,expected]
  obtain ⟨m,hm,hlm,hw,hs⟩ := choose_prefix hl
  have finish : (2:ℝ)^h * ((25+62000*C) * ((m:ℝ)+2)) ≤
      (25+62000*C)*1802 * 2^h * (1 + Real.log l) := by
    calc
      _ ≤ 2^h * ((25+62000*C) * (1802 * (1 + Real.log l))) := by gcongr
      _ = _ := by ring
  by_cases small : h ≤ 602*m
  · have e : (h:ℝ) ≤ 602*m := by exact_mod_cast small
    have s : Real.sqrt h ≤ 25*((m:ℝ)+2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      nlinarith [sq_nonneg (m:ℝ)]
    refine ⟨?_,fun hh => False.elim (by linarith only [e,hs,hh])⟩
    exact (mul_le_mul (trivial_bound _ _) (s.trans (by gcongr; linarith))
      (by positivity) (by positivity)).trans finish
  let n := h-(m+300*m)
  have eq : h = m+(300*m+n) := by unfold n; omega
  have e : (h:ℝ) ≤ 4*n := by exact_mod_cast (show h ≤ 4*n by omega)
  have s : Real.sqrt h ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith⟩
  have v := block_price hC H m n l hm hl hlm hw
  rw [← eq] at v
  have lo := indicator_le h l hl
  have pos : 0 ≤ excess h l := (Nat.cast_nonneg _).trans lo
  have u := mul_le_mul_of_nonneg_left s pos
  have high : excess h l * Real.sqrt h ≤ (25+62000*C)*1802 * 2^h * (1 + Real.log l) := by
    apply le_trans _ finish
    linarith only [v,u,show (0:ℝ) ≤ 2^h * ((m:ℝ)+2) by positivity]
  exact ⟨(mul_le_mul_of_nonneg_right lo (by positivity)).trans high,fun _ => high⟩

end AnchorFusion.MultiJoint
end

theorem Conjectures.Collatz.ImageJointContraction : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); let Q : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ := fun l a u y => (V l (a + 3 ^ u * y), u + J l (a + 3 ^ u * y)); let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun l a b u v => ((Finset.range (2 ^ l)).filter (fun y => Q l a u y ≠ Q l b v y)).card; let n : ℕ → ℕ → ℕ → ℕ := fun h D x => ((Finset.range D).image (fun i => P h (x + i))).card; (∃ C : ℝ, 0 < C ∧ ∀ l a b u v : ℕ, 0 < l → u ≤ v → (F l a b u v : ℝ) * Real.sqrt l ≤ C * 2 ^ l * (1 + ((v - u : ℕ) : ℝ) + Real.sqrt |(b : ℝ) / 3 ^ (v - u) - a|)) → (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h D : ℕ, 2 ≤ D → (((((Finset.range (2 ^ h)).filter (fun x => 1 < n h D x)).card : ℝ) * Real.sqrt h ≤ B * 2 ^ h * (1 + Real.log D)) ∧ (A * (1 + Real.log D) ≤ h → (∑ x ∈ Finset.range (2 ^ h), ((n h D x : ℝ) - 1)) * Real.sqrt h ≤ B * 2 ^ h * (1 + Real.log D)))))) := by
  classical
  intro T V J P Q F n _
  exact AnchorFusion.MultiJoint.direct
