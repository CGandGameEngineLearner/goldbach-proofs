import Conjectures.TriangleLogSaving.Am15.Z04Envelope
import Conjectures.TriangleLogSaving.Br01.Z11Unity

section PartTuneCost
noncomputable section
namespace Many
open Osc Finset
variable {Q K : ℕ}

lemma ticket_weight {u v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) (hl : v ≤ 2*Real.log u) :
    (Real.sqrt u)⁻¹*(1+v)^3 ≤ 4913*(eighth u)⁻¹ := by
  have he := eighth_one hu
  have hn : 0 < eighth u := by linarith
  rw [← eighth_four]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1+v)
    (by linarith [eighth_log hu] : 1+v ≤ 17*eighth u) 3) (by positivity : 0 ≤ (eighth u ^ 4)⁻¹)).trans_eq ?_
  field_simp;ring

lemma choir_cost (d : Tune) (Q K : ℕ) : (choir Q K d).cost ≤ 4913*pot Q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_tickets Q K) (by norm_num : (0:ℝ) ≤ 4913))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Sound.fee,choir_norm]
  exact ticket_weight (part_real _) (part_log _) (by simp only [choir];linarith [part_log a])

lemma note_cost (d : Tune) (p : Pr Q) (K : ℕ) : (note p K d).cost ≤ 100000 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ticket_geom p K)
    (by norm_num : (0:ℝ) ≤ 4913)).trans (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Sound.fee,note_norm,decay,inv_pow,inv_pow,← root_nat (by positivity),← eighth_nat (by positivity)]
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast (prime p).two_le
  have hx : (1:ℝ)/2 ≤ Real.log p.val :=
    (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hp)
  refine ticket_weight (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) ?_
  rw [Real.log_pow];simp only [note];nlinarith [Nat.cast_nonneg (α := ℝ) a.val]

lemma note_charge (d : Tune) (p K : ℕ) (t : ℝ) (f : ℕ → ℝ)
    (h0 : f 0 = 1) (hf : costList (decay p) f K ≤ 19/20) :
    1/20 ≤ ‖∑ a : Fin (K+1), (note p K d).term t a * f a.val‖ := by
  let g := fun n : ℕ => cis (d p n)*(decay p:ℂ)^n * cis (-t*n) * (f n:ℂ)
  have he (n : ℕ) : ‖g n‖ = |f n| * decay p^n := by
    simp [g,cis_norm,abs_of_nonneg (decay_nn _),mul_comm]
  change 1/20 ≤ ‖∑ a : Fin (K+1), g a.val‖
  rw [Fin.sum_univ_eq_sum_range g,sum_range_succ']
  have ht := (norm_sum_le (range K) (fun i => g (i+1))).trans
    (by simpa only [he,costList] using hf : ∑ i ∈ range K, ‖g (i+1)‖ ≤ 19/20)
  have ha := norm_sub_norm_le (g 0) (-(∑ i ∈ range K, g (i+1)))
  rw [he,h0,pow_zero,abs_one,one_mul,norm_neg,sub_neg_eq_add,add_comm] at ha
  linarith
end Many
end
end PartTuneCost

section PartTransverse
noncomputable section
namespace Many
open Osc Complex Finset

lemma prime_cost (p : ℕ) (hp : Nat.Prime p) (d : Tune) (K : ℕ) :
    (note p K d).cost ≤ 100000 :=
  note_cost d (⟨p,PrimeRows.mem.mpr ⟨hp,le_rfl⟩⟩ : Pr p) K

lemma five (K p : ℕ) (hp : 5 ≤ p) (d : Tune) (s : ℝ) :
    1/20 ≤ ‖(note p K d).val s‖ := by
  have ht := note_charge d p K s (fun _ => 1) rfl
    (cost_decay (by omega) (by norm_num) (le_trans (by norm_num)
      (Nat.cast_le.mpr hp)) (high_sum K))
  simpa [Sound.val] using ht

lemma three (K : ℕ) (d : Tune) (s : ℝ) :
    1/20 ≤ ‖(note 3 K d).val s‖ + ‖(note 3 K d).first s‖ := by
  let A := note 3 K d
  have ht := note_charge d 3 K s midPoly (by simp [midPoly])
    (cost_decay (by decide) (by norm_num) (by norm_num) (mid_sum K))
  have he : (∑ i : Fin (K+1), A.term s i * midPoly i.val) =
      A.val s - A.first s/3 := by
    rw [Sound.val,Sound.first,Finset.sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [midPoly,A,note];push_cast;ring
  apply ht.trans
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_div,show ‖(3:ℂ)‖ = 3 by norm_num]
  exact add_le_add le_rfl (by linarith [norm_nonneg (A.first s)])

lemma two (K : ℕ) (d : Tune) (s : ℝ) :
    1/20 ≤ ‖(note 2 K d).val s‖ + ‖(note 2 K d).first s‖ + ‖(note 2 K d).second s‖ := by
  let A := note 2 K d
  have ht := note_charge d 2 K s lowPoly (by simp [lowPoly])
    (cost_decay (by decide) (by norm_num) (by norm_num) (low_sum K))
  have he : (∑ i : Fin (K+1), A.term s i * lowPoly i.val) =
      A.val s - 4*A.first s/9 + A.second s/27 := by
    rw [Sound.val,Sound.first,Sound.second,mul_sum,Finset.sum_div,← sum_sub_distrib,
      Finset.sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [lowPoly,A,note];push_cast;ring
  apply ht.trans
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_div,norm_mul,norm_div,show ‖(4:ℂ)‖ = 4 by norm_num,
    show ‖(9:ℂ)‖ = 9 by norm_num,show ‖(27:ℂ)‖ = 27 by norm_num]
  change _ ≤ ‖A.val s‖ + ‖A.first s‖ + ‖A.second s‖
  linarith [norm_nonneg (A.first s),norm_nonneg (A.second s)]
end Many
end
end PartTransverse

section PartSteps
noncomputable section
namespace Many.Sound
open Complex
variable {ι : Type} [Fintype ι] (A : Sound ι)

lemma linear (s t : ℝ) : ‖A.first s‖* |t-s| ≤
    A.cost * |t-s|^2 + (‖A.val t‖ + ‖A.val s‖) := by
  have he := norm_sub_le (A.val t - A.val s + A.first s*I*((t-s:ℝ):ℂ))
    (A.val t - A.val s)
  rw [add_sub_cancel_left,norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at he
  exact he.trans (add_le_add (A.two _ _) (norm_sub_le _ _))

def slope (s t : ℝ) := A.first s*I + A.second s*((t-s:ℝ):ℂ)/2

lemma quadratic (s t : ℝ) : ‖A.slope s t‖* |t-s| ≤
    A.cost * |t-s|^3 + (‖A.val t‖ + ‖A.val s‖) := by
  have he := norm_sub_le (A.val t-A.val s+A.first s*I*((t-s:ℝ):ℂ) +
    A.second s*((t-s:ℝ):ℂ)^2/2) (A.val t-A.val s)
  rw [show _ - (A.val t-A.val s) = A.slope s t*((t-s:ℝ):ℂ) from
    show A.val t-A.val s+A.first s*I*((t-s:ℝ):ℂ) + A.second s*((t-s:ℝ):ℂ)^2/2 -
      (A.val t-A.val s) = _ by unfold slope;ring,norm_mul,norm_real,Real.norm_eq_abs] at he
  exact he.trans (add_le_add (A.three _ _) (norm_sub_le _ _))

lemma curve (s t u : ℝ) :
    ‖A.second s‖* |t-u|/2 ≤ ‖A.slope s t‖ + ‖A.slope s u‖ := by
  have he := norm_sub_le (A.slope s t) (A.slope s u)
  rw [show A.slope s t-A.slope s u = A.second s * ((t-u:ℝ):ℂ)/2 by
    unfold slope;push_cast;ring,norm_div,norm_mul,norm_real,Real.norm_eq_abs,
      show ‖(2:ℂ)‖=2 by norm_num] at he
  exact he
end Many.Sound
end
end PartSteps

section PartSmall
noncomputable section
namespace Many
open Osc
def narrow := (1:ℝ)/10^12
def rare (K : ℕ) (d : Tune) (r t : ℝ) :=
  10^12*‖(note 2 K d).val t‖ ≤ r*(r+‖(note 2 K d).first t‖)
def scarce (K : ℕ) (d : Tune) (r t : ℝ) :=
  10^12*‖(note 3 K d).val t‖ ≤ r*(1+‖(note 3 K d).first t‖)

variable {d : Tune} {K : ℕ} {r t s u D : ℝ}

lemma scarce_value (ht : scarce K d r t) (hr : 0 < r) (h : r ≤ D) :
    ‖(note 3 K d).val t‖ ≤ D/10000 := by
  have he := ((note 3 K d).first_le t).trans (prime_cost _ Nat.prime_three d K)
  unfold scarce at ht
  nlinarith

lemma scarce_single (ht : scarce K d r t) (hs : scarce K d r s)
    (hr : 0 < r) (hu : |t-s| ≤ narrow) : |t-s| ≤ r := by
  by_contra! h
  have hd := hr.trans h
  let A := note 3 K d
  have h₁ : ‖A.val t‖ ≤ |t-s|/10000 := scarce_value ht hr h.le
  have h₂ : ‖A.val s‖ ≤ |t-s|/10000 := scarce_value hs hr h.le
  have hc : A.cost* |t-s|^2 ≤ 100000* |t-s|^2 :=
    mul_le_mul_of_nonneg_right (prime_cost _ Nat.prime_three d K) (sq_nonneg _)
  have hf : ‖A.first s‖ ≤ 1/100 := by
    refine le_of_mul_le_mul_right ?_ hd
    unfold narrow at hu
    nlinarith only [A.linear s t,hc,h₁,h₂,mul_le_mul_of_nonneg_right hu hd.le,hd]
  have he : 1/20 ≤ ‖A.val s‖+‖A.first s‖ := three .. 
  unfold narrow at hu
  linarith

lemma rare_enlarge (ht : rare K d r t) (hr : 0 < r) (h : r ≤ D) :
    10^12*‖(note 2 K d).val t‖ ≤ D*(D+‖(note 2 K d).first t‖) :=
  ht.trans (mul_le_mul h (add_le_add h le_rfl) (by positivity) (hr.le.trans h))

lemma rare_pair (ht : rare K d r t) (hs : rare K d r s) (hr : 0 < r) (hd : r ≤ |t-s|) :
    ‖(note 2 K d).val t‖+‖(note 2 K d).val s‖ ≤ |t-s|^2/10000 := by
  let A := note 2 K d
  have h₁ : 10^12*‖A.val t‖ ≤ |t-s| *(|t-s|+‖A.first t‖) := rare_enlarge ht hr hd
  have h₂ : 10^12*‖A.val s‖ ≤ |t-s| *(|t-s|+‖A.first s‖) := rare_enlarge hs hr hd
  have he := A.linear t s
  rw [abs_sub_comm s t] at he
  have hc : A.cost* |t-s|^2 ≤ 100000* |t-s|^2 :=
    mul_le_mul_of_nonneg_right (prime_cost _ Nat.prime_two d K) (sq_nonneg _)
  change ‖A.val t‖ + ‖A.val s‖ ≤ _
  linarith only [h₁,h₂,hc,he,A.linear s t,sq_nonneg |t-s|]
end Many
end
end PartSmall

section PartTriple
noncomputable section
namespace Many
variable {d : Tune} {K : ℕ} {r t s u D : ℝ}

lemma rare_slope (ht : rare K d r t) (hs : rare K d r s) (hr : 0 < r)
    (hd : r ≤ |t-s|) (hu : |t-s| ≤ narrow) :
    let A := note 2 K d
    ‖A.slope s t‖ ≤ |t-s|/1000 ∧ ‖A.val s‖+‖A.first s‖ ≤ 1/100 := by
  let A := note 2 K d
  have hc : A.cost ≤ 100000 := prime_cost _ Nat.prime_two d K
  have he : ‖A.val t‖+‖A.val s‖ ≤ |t-s|^2/10000 := rare_pair ht hs hr hd
  have hp := hr.trans_le hd
  unfold narrow at hu
  constructor
  · refine le_of_mul_le_mul_right ?_ hp
    have hh := mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le 3)
    have hn := mul_le_mul_of_nonneg_right hu (sq_nonneg |t-s|)
    linarith only [he,A.quadratic s t,hh,hn,sq_nonneg |t-s|]
  have hf : ‖A.first s‖ ≤ 1/1000 := by
    refine le_of_mul_le_mul_right ?_ hp
    linarith only [he,A.linear s t,mul_le_mul_of_nonneg_right hc (sq_nonneg |t-s|),
      mul_le_mul_of_nonneg_right hu hp.le,hp]
  change ‖A.val s‖+‖A.first s‖ ≤ _
  linarith only [he,hf,norm_nonneg (A.val t),pow_le_pow_left₀ hp.le hu 2]

lemma rare_triple (ht : rare K d r t) (hs : rare K d r s) (hu : rare K d r u)
    (hr : 0 < r) (h₁ : t ≤ s) (h₂ : s ≤ u) (hw : u-t ≤ narrow) :
    s-t ≤ r ∨ u-s ≤ r := by
  by_contra! h
  have hst : |t-s| = s-t := by rw [abs_sub_comm,abs_of_nonneg (by linarith)]
  have hsu : |u-s| = u-s := abs_of_nonneg (by linarith)
  have htu : |t-u| = u-t := by rw [abs_sub_comm,abs_of_nonneg (by linarith)]
  obtain ⟨h₃,h₄⟩ := rare_slope ht hs hr (by linarith) (by linarith)
  have h₅ := (rare_slope hu hs hr (by linarith) (by linarith)).1
  have h₆ := (note 2 K d).curve s t u
  rw [hst] at h₃
  rw [hsu] at h₅
  rw [htu] at h₆
  have h₇ : ‖(note 2 K d).second s‖ ≤ 1/100 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < u-t by linarith)
    linarith
  linarith [two K d s]
end Many
end
end PartTriple

section PartDegree
noncomputable section
namespace Many
open Finset

def degree (p : ℕ) : ℕ := (if p = 2 then 2 else 0) + (if p = 3 then 1 else 0)

structure Safe (K : ℕ) (d : Tune) (r s : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  two : ¬ rare K d r (s*Real.log 2)
  three : ¬ scarce K d r (s*Real.log 3)

lemma sum_degree (Q : ℕ) : ∑ p : Pr Q, degree p.val ≤ 3 := by
  have ht (n m : ℕ) : (∑ p : Pr Q, if p.val = n then m else 0) ≤ m := by
    by_cases h : n ∈ PrimeRows.P Q
    · let p : Pr Q := ⟨n,h⟩
      rw [sum_eq_single_of_mem p (mem_univ _)]
      · simp [p]
      exact fun q _ hq => if_neg (fun he => hq (Subtype.ext he))
    have he : ∀ p : Pr Q, p.val ≠ n := fun p he => h (he ▸ p.property)
    simp [he]
  simp only [degree,sum_add_distrib]
  exact add_le_add (ht 2 2) (ht 3 1)

variable {Q K : ℕ} {d : Tune} {r s : ℝ}

lemma Safe.prime (h : Safe K d r s) (p : ℕ) (hp : Nat.Prime p) :
    r ^ degree p + r*‖(note p K d).first (s*Real.log p)‖ ≤
      10^12*‖(note p K d).val (s*Real.log p)‖ := by
  rcases eq_or_ne p 2 with rfl|h₂
  · have he := lt_of_not_ge h.two
    norm_num [degree] at *
    linarith
  rcases eq_or_ne p 3 with rfl|h₃
  · have he := lt_of_not_ge h.three
    norm_num [degree] at *
    linarith
  have hh : 5 ≤ p := by
    have := hp.two_le
    have : p ≠ 4 := fun e => by subst p;norm_num at hp
    omega
  simp only [degree,if_neg h₂,if_neg h₃,add_zero,pow_zero]
  have hl := ((note p K d).first_le (s*Real.log p)).trans (prime_cost _ hp d K)
  have hu := (mul_le_of_le_one_left (norm_nonneg _) h.le).trans hl
  linarith only [hu,five K p hh d (s*Real.log p)]

def guardCost (Q : ℕ) : ℝ := (10^12)^Fintype.card (Pr Q)

lemma Safe.lower (h : Safe K d r s) (Q : ℕ) :
    r^3 ≤ guardCost Q*‖(choir Q K d).val s‖ := by
  rw [guardCost,choir_prod,norm_prod,← card_univ,← prod_const,← prod_mul_distrib]
  apply (pow_le_pow_of_le_one h.pos.le h.le (sum_degree Q)).trans
  rw [← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => pow_nonneg h.pos.le _) fun p _ => ?_
  exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (norm_nonneg _))).trans
    (h.prime p (Many.prime p))
end Many
end
end PartDegree

section PartLocalCount
noncomputable section
namespace Many
open Osc Finset

def box (H : ℝ) (i : ℤ) := ⌊10^14*(i:ℝ)/H⌋
def clock (H c t : ℝ) (i : ℤ) := c+((i:ℝ)+t)/H
variable {H c t r v : ℝ} {s : Finset ℤ} {a b i j : ℤ}

lemma same_box (hh : 0 < H) (he : box H a = box H b) : |(a:ℝ)-b|/H ≤ narrow/2 := by
  have ha := Int.floor_le (10^14*(a:ℝ)/H)
  have hb := Int.floor_le (10^14*(b:ℝ)/H)
  have hc := Int.lt_floor_add_one (10^14*(a:ℝ)/H)
  have hd := Int.lt_floor_add_one (10^14*(b:ℝ)/H)
  unfold box at he
  rw [he] at ha hc
  rw [← abs_of_pos hh,← abs_div,abs_le]
  unfold narrow
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

lemma box_size (hh : 0 < H) (ha : |(a:ℝ)| ≤ 20*H) :
    |(box H a:ℝ)| ≤ 3*10^15 := by
  have hl := Int.floor_le (10^14*(a:ℝ)/H)
  have hu := Int.lt_floor_add_one (10^14*(a:ℝ)/H)
  have hn : |10^14*(a:ℝ)/H| ≤ 2*10^15 := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10^14)]
    linarith
  unfold box;rw [abs_le];constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2]

lemma clock_gap (hh : 0 < H) (hv : 1/2 ≤ v) (hc : v ≤ 2) (c t : ℝ) (hab : a ≤ b)
    (he : box H a = box H b) :
    ((b:ℝ)-a)/H/2 ≤ clock H c t b*v - clock H c t a*v ∧
      clock H c t b*v-clock H c t a*v ≤ narrow := by
  have hn : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hu := same_box hh he.symm
  rw [abs_of_nonneg hn] at hu
  rw [← sub_mul,clock,clock,add_sub_add_left_eq_sub,← sub_div,add_sub_add_right_eq_sub]
  have hs := div_nonneg hn hh.le
  constructor
  · linarith [mul_le_mul_of_nonneg_left hv hs]
  linarith [mul_le_mul_of_nonneg_left hc hs]

lemma split_count (hr : 0 < r) (hh : 0 < H)
    (he : ∀ a ∈ s, ∀ i ∈ s, ∀ b ∈ s, a ≤ i → i ≤ b →
      (i:ℝ)-a ≤ 2*r*H ∨ (b:ℝ)-i ≤ 2*r*H) :
    (s.card:ℝ) ≤ 2*(4*r*H+1) := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero];positivity
  let a := s.min' h
  let b := s.max' h
  let l := s.filter (fun i : ℤ => (i:ℝ)-a ≤ 2*r*H)
  let u := s.filter (fun i : ℤ => (b:ℝ)-i ≤ 2*r*H)
  have hl (i : ℤ) (hi : i ∈ s) : a ≤ i := s.min'_le _ hi
  have hu (i : ℤ) (hi : i ∈ s) : i ≤ b := s.le_max' _ hi
  have hs : s ⊆ l ∪ u := by
    intro i hi
    rcases he _ (s.min'_mem h) i hi _ (s.max'_mem h) (hl i hi) (hu i hi) with h₁|h₂
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h₁⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h₂⟩)
  have hcard := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcard
  apply hcard.trans
  rw [two_mul]
  refine add_le_add (card_diam (by positivity) ?_) (card_diam (by positivity) ?_)
  · intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rw [abs_le];constructor <;> linarith [Int.cast_le (R := ℝ) |>.mpr (hl i hi),
      Int.cast_le (R := ℝ) |>.mpr (hl j hj),show 0 ≤ r*H by positivity]
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  rw [abs_le];constructor <;> linarith [Int.cast_le (R := ℝ) |>.mpr (hu i hi),
    Int.cast_le (R := ℝ) |>.mpr (hu j hj),show 0 ≤ r*H by positivity]
end Many
end
end PartLocalCount

section PartBoxCount
noncomputable section
namespace Many
open Finset Osc
variable {H c t r v : ℝ} {s : Finset ℤ} {P : ℝ → Prop}

lemma box_count (hh : 0 < H) (hr : 0 < r) (hv : 1/2 ≤ v) (hc : v ≤ 2)
    (hu : ∀ x y z, P x → P y → P z → x ≤ y → y ≤ z → z-x ≤ narrow → y-x ≤ r ∨ z-y ≤ r)
    (hs : ∀ i ∈ s, |(i:ℝ)| ≤ 20*H)
    (hp : ∀ i ∈ s, P (clock H c t i*v)) :
    (s.card:ℝ) ≤ 10^16 * (2*(4*r*H+1)) := by
  have ht : ((s.image (box H)).card:ℝ) ≤ 10^16 := by
    apply (card_diam (M := 6*10^15) (by norm_num) ?_).trans (by norm_num)
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact (abs_sub _ _).trans ((add_le_add (box_size hh (hs a ha))
      (box_size hh (hs b hb))).trans_eq (by norm_num))
  rw [card_eq_sum_card_fiberwise (s := s) (f := box H) (t := s.image (box H))
    (fun _ hi => mem_image_of_mem _ hi),Nat.cast_sum]
  refine le_trans (b := ∑ _ ∈ s.image (box H), (2*(4*r*H+1))) ?_ ?_
  · refine sum_le_sum fun j hj => split_count hr hh ?_
    intro a ha i hi b hb hai hib
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have h₁ := (clock_gap hh hv hc c t hai (ha'.trans hi'.symm)).1
    have h₂ := (clock_gap hh hv hc c t hib (hi'.trans hb'.symm)).1
    have h₃ := (clock_gap hh hv hc c t (hai.trans hib) (ha'.trans hb'.symm)).2
    have h₄ : (0:ℝ) ≤ ((i:ℝ)-a)/H/2 :=
      div_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hai)) hh.le) (by norm_num)
    have h₅ : (0:ℝ) ≤ ((b:ℝ)-i)/H/2 :=
      div_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hib)) hh.le) (by norm_num)
    rcases hu _ _ _ (hp _ ha) (hp _ hi) (hp _ hb) (by linarith) (by linarith) h₃ with h|h
    · left;exact (div_le_iff₀ hh).mp (by linarith)
    right;exact (div_le_iff₀ hh).mp (by linarith)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht (by positivity)
end Many
end
end PartBoxCount
