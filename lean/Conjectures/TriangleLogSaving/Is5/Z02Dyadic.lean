import Conjectures.TriangleLogSaving.Is5.Z01Damp

section PartDyadic
noncomputable section
namespace Swing
open Shape Extend BH04 Finset
open scoped Classical
variable {R : ℕ → Bool}

def q := (beta + 1/2)/2
def sigma := (q + beta)/2
def size (R : ℕ → Bool) (m : ℕ) := ((sectionAt R (2^m)).card:ℝ)
def pile (R : ℕ → Bool) (m : ℕ) := ∑ n ∈ sectionAt R (2^m), w sigma n
def rate := (2:ℝ)^q
def frac := (2:ℝ)^(q-sigma)
lemma q_lower : 1/2 < q := by unfold q;linarith [beta_above]
lemma q_upper : q < beta := by unfold q;linarith [beta_above]
lemma sigma_lower : q < sigma := by unfold sigma;linarith [q_upper]
lemma sigma_upper : sigma < beta := by unfold sigma;linarith [q_upper]
lemma sigma_pos : 0 < sigma := by linarith [q_lower,sigma_lower]
lemma rate_one : 1 ≤ rate := Real.one_le_rpow (by norm_num) (by linarith [q_lower])
lemma rate_two : rate ≤ 2 := by
  simpa only [rate,Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ 2 by norm_num) (show q ≤ 1 by linarith [q_upper,beta_one]))
lemma rate_pos : 0 < rate := zero_lt_one.trans_le rate_one
lemma frac_pos : 0 < frac := Real.rpow_pos_of_pos (by norm_num) _
lemma frac_lt : frac < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr sigma_lower)
lemma size_le (R : ℕ → Bool) (m : ℕ) : size R m ≤ 2^m := by
  have hh : (sectionAt R (2^m)).card ≤ 2^m := (card_filter_le ..).trans (by
    rw [Nat.card_Icc];exact (Nat.sub_le_sub_left (by decide : 1 ≤ 2) _).trans_eq (Nat.add_sub_cancel ..))
  unfold size;exact_mod_cast hh
lemma subsec {i j : ℕ} (R : ℕ → Bool) (h : i ≤ j) : sectionAt R i ⊆ sectionAt R j :=
  fun _ hn => mem_section.mpr ⟨(mem_section.mp hn).1,(mem_section.mp hn).2.1.trans h,
    (mem_section.mp hn).2.2⟩
lemma pile_step {m : ℕ} (hm : size R (m+1) ≤ rate^(m+1)) :
    pile R (m+1) ≤ pile R m + rate*frac^m := by
  have hh : sectionAt R (2^m) ⊆ sectionAt R (2^(m+1)) :=
    subsec R (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  unfold pile
  rw [←sum_sdiff hh,add_comm]
  apply add_le_add le_rfl
  apply le_trans (b:=∑ _n ∈ sectionAt R (2^(m+1)) \ sectionAt R (2^m), w sigma (2^m))
  · refine sum_le_sum fun n hn => w_mono sigma_pos (Nat.one_le_pow m 2 (by decide)) ?_
    have ⟨hu,hv⟩ := mem_sdiff.mp hn
    have ⟨hi,_,he⟩ := mem_section.mp hu
    exact le_of_not_gt fun h => hv (mem_section.mpr ⟨hi,h.le,he⟩)
  rw [sum_const,nsmul_eq_mul]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (show sectionAt R (2^(m+1)) \ sectionAt R (2^m) ⊆ sectionAt R (2^(m+1)) from sdiff_subset))
  apply (mul_le_mul_of_nonneg_right (hc.trans hm) (show 0 ≤ w sigma (2^m) by unfold w;positivity)).trans_eq
  rw [w,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast_mul (by norm_num),mul_comm (m:ℝ),
    Real.rpow_mul_natCast (by norm_num),pow_succ',mul_assoc,←mul_pow,rate,←Real.rpow_add (by norm_num)]
  rfl
end Swing
end
end PartDyadic

section PartOften
noncomputable section
namespace Swing
open Shape Extend BH04 Finset Filter
open scoped Classical Topology
variable {R : ℕ → Bool}

lemma ample (hv : value (quotient R) < 0) (k : ℕ) :
    ∃ m, k ≤ m ∧ rate^m < size R m := by
  by_contra! hu
  have ub (m : ℕ) : pile R m ≤ pile R k + rate * ∑ i ∈ range m, frac^i := by
    induction m with
    | zero =>
      simpa only [pile,range_zero,sum_empty,mul_zero,add_zero] using
        (sum_le_sum_of_subset_of_nonneg (subsec R (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (Nat.zero_le k))) fun n hn _ => (w_pos sigma_pos (mem_section.mp hn).1).le)
    | succ m ih =>
      rcases le_total (m+1) k with hm|hm
      · apply le_trans (b:=pile R k)
        · exact sum_le_sum_of_subset_of_nonneg (subsec R (Nat.pow_le_pow_right (by decide) hm))
            fun n hn _ => (w_pos sigma_pos (mem_section.mp hn).1).le
        · exact le_add_of_nonneg_right (mul_nonneg rate_pos.le
            (sum_nonneg fun _ _ => pow_nonneg frac_pos.le _))
      rw [sum_range_succ,mul_add,←add_assoc]
      exact (pile_step (hu _ hm)).trans (add_le_add ih le_rfl)
  obtain ⟨N,hN⟩ := exceed hv sigma_pos sigma_upper (pile R k + rate*(1-frac)⁻¹)
  have hh : (∑ i ∈ range N, frac^i) ≤ (1-frac)⁻¹ :=
    ((summable_geometric_of_lt_one frac_pos.le frac_lt).sum_le_tsum _
      (fun _ _ => pow_nonneg frac_pos.le _)).trans_eq (tsum_geometric_of_lt_one frac_pos.le frac_lt)
  have he : (∑ n ∈ sectionAt R N, w sigma n) ≤ pile R N :=
    sum_le_sum_of_subset_of_nonneg (subsec R (Nat.lt_two_pow_self (n:=N)).le)
      fun n hn _ => (w_pos sigma_pos (mem_section.mp hn).1).le
  exact hN.not_ge (he.trans ((ub N).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh rate_pos.le))))

theorem often (hv : value (quotient R) < 0) (k : ℕ) :
    ∃ m, k ≤ m ∧ rate^m < size R m ∧ size R (m+1) ≤ 4*size R m := by
  obtain ⟨m,hm,hs⟩ := ample hv k
  by_contra! hu
  have gr (i : ℕ) : rate^(m+i) < size R (m+i) ∧ 4^i * size R m ≤ size R (m+i) := by
    induction i with
    | zero => simp [hs]
    | succ i ih =>
      have hn := hu (m+i) (hm.trans (Nat.le_add_right _ _)) ih.1
      rw [←Nat.add_assoc,pow_succ',pow_succ',mul_assoc]
      constructor
      · have h4 : rate ≤ 4 := rate_two.trans (by norm_num)
        exact (mul_le_mul h4 ih.1.le (pow_nonneg rate_pos.le _) (by norm_num)).trans_lt hn
      exact (mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans hn.le
  have hh := (gr m).2.trans (size_le _ _)
  rw [pow_add,←mul_pow,show (2:ℝ)*2 = 4 by norm_num] at hh
  exact (mul_lt_mul_of_pos_left ((one_le_pow₀ rate_one).trans_lt hs)
    (show (0:ℝ) < 4^m by positivity)).not_ge (by simpa using hh)
end Swing
end
end PartOften

section PartComposite
noncomputable section
namespace Swing
open Shape Shape.Fill Extend BH04 Finset
open scoped Classical
variable {K N n : ℕ} {a : ℝ} {R : ℕ → Bool}

def reserve := (1:ℝ)/100 + fixedB
lemma reserve_pos : 0 < reserve := add_pos (by norm_num) fixed_pos
def added (R : ℕ → Bool) (n : ℕ) : Bool := decide (R n = true ∧ ¬n.Prime)
lemma add_sub (R : ℕ → Bool) (N : ℕ) : sectionAt (added R) N ⊆ sectionAt R N := by
  intro n hn
  have ⟨h1,h2,h3⟩ := mem_section.mp hn
  exact mem_section.mpr ⟨h1,h2,(of_decide_eq_true h3).1⟩

lemma slots (N : ℕ) : (∑ n ∈ (range N).image Fill.slot, increase n) ≤ fixedB := by
  rw [sum_image slot_mono.injective.injOn]
  have hp := (decay_pos (show 2 ≤ 2 by decide)).le
  have hu := decay_lt (show 2 ≤ 2 by decide)
  apply le_trans (b:=∑ i ∈ range N, (decayB 2)^i)
  · refine sum_le_sum fun i _ => le_trans ?_ (slot_decay i)
    rw [increase,ite_eq_right (slot_comp i),light,decayB,Real.rpow_def_of_pos
      (show 0 < (Fill.slot i:ℝ) by have := slot_ok i;positivity),Real.exp_le_exp]
    nlinarith [Real.log_natCast_nonneg (Fill.slot i),thetaB_lt]
  exact ((summable_geometric_of_lt_one hp hu).sum_le_tsum _
    (fun _ _ => pow_nonneg hp _)).trans_eq (tsum_geometric_of_lt_one hp hu)

lemma spent (h : Stack K R) (a : ℝ) (N : ℕ) :
    (∑ n ∈ sectionAt (addSet R a) N, increase n) ≤ reserve := by
  have ht : sectionAt (addSet R a) N ⊆ insert 7 (sectionAt R N ∪ (range N).image Fill.slot) := by
    intro n hn
    obtain ⟨h1,h2,he⟩ := mem_section.mp hn
    rw [addSet,decide_eq_true_eq] at he
    rcases he with he|rfl|⟨j,hj,rfl⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_section.mpr ⟨h1,h2,he⟩))
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨j,mem_range.mpr ((slot_gt j).trans_le h2),rfl⟩))
  apply (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => increase_nn _)).trans
  let u := sectionAt R N ∪ (range N).image Fill.slot
  have he : (∑ n ∈ insert 7 u, increase n) = ∑ n ∈ u, increase n := by
    by_cases hs : 7 ∈ u
    · rw [insert_eq_of_mem hs]
    rw [sum_insert hs,show increase 7 = 0 by rw [increase,ite_eq_left (by decide)],zero_add]
  rw [he]
  apply le_trans _ (add_le_add (h.added N) (slots N))
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => increase_nn _)

lemma light_half (hl : 2 ≤ n) (hn : n ≤ N) : 1 ≤ Real.sqrt N * light n := by
  have hn0 : 0 < (n:ℝ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn)) (light_pos _).le)
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn0,light,←Real.exp_add,Real.one_le_exp_iff]
  linarith [Real.log_natCast_nonneg n]

lemma few (h : (∑ n ∈ sectionAt R N, increase n) ≤ reserve) :
    ((sectionAt (added R) N).card:ℝ) ≤ Real.sqrt N * reserve := by
  have hu := (sum_le_sum_of_subset_of_nonneg (add_sub R N)
    (fun _ _ _ => increase_nn _)).trans h
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
  rw [mul_sum]
  simpa using (sum_le_sum (s:=sectionAt (added R) N) (f:=fun _ => (1:ℝ))
    (g:=fun n => Real.sqrt N * increase n) (fun n hn => by
      have ⟨h1,h2,h3⟩ := mem_section.mp hn
      rw [increase,ite_eq_right (of_decide_eq_true h3).2]
      exact light_half h1 h2))
end Swing
end
end PartComposite
