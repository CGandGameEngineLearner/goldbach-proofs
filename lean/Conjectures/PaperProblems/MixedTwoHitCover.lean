import Mathlib
import Conjectures.PaperProblems.FractionalCoverPairs
import Conjectures.PaperProblems.SummableTwoDomination

/-!
# Two-hit covers with compulsory and optional lists

An incidence bound developed for E. DeLaViña's Written on the Wall II,
Conjecture 389a, in its exact and ceiling forms. For the rank conventions
and prior results see S. Fang and AI Assistant, Quartile Bounds for
Two-Domination and Rings of Regular Graphs, v2, Section 1 (December 2026).
The incidence theorem is our own. Applying it to the independent part and
the clique of a split graph settles that class, leaving the original
problem open for general graphs.

We use the fractional weights of FractionalCoverPairs and the covering
inequality and sampling calculus proved in SummableTwoDomination.
Only the intermediate library results are needed. We estimate the
joint benefit of repairing pairs of deficient lists at a common choice
without assuming the lists independent. For small universes we give a separate
fixed-cardinality argument.
-/

/-!
# Simultaneous one-hit events in an arbitrary incidence system
-/

namespace HitCover
open Finset TwoDemand
open scoped Classical
noncomputable section

variable {V I J : Type*} {A B C S T X : Finset V} {x : V} {p : ℝ}

/-- Probability factors for real scores on disjoint observations. -/
theorem independent (a : A ⊆ X) (b : B ⊆ X) (h : Disjoint A B) (p : ℝ)
    (f g : Finset V → ℝ) :
    samp X p (fun S => f (S ∩ A) * g (S ∩ B)) = samp A p f * samp B p g := by
  rw [samp_restrict (union_subset a b) (by
         intro T _
         rw [inter_assoc, inter_assoc T (A ∪ B) B,
           inter_eq_right.mpr subset_union_left, inter_eq_right.mpr subset_union_right]),
      samp_split h]
  have pick (T U : Finset V) (t : T ⊆ A) (u : U ⊆ B) :
      (T ∪ U) ∩ A = T ∧ (T ∪ U) ∩ B = U := by
    simp [union_inter_distrib_right, inter_eq_left.mpr t, inter_eq_left.mpr u,
      disjoint_iff_inter_eq_empty.mp (h.mono_left t),
      disjoint_iff_inter_eq_empty.mp (h.symm.mono_left u)]
  rw [mul_comm, ← samp_mul]
  refine samp_congr fun T t => ?_
  rw [mul_comm, ← samp_mul]
  exact samp_congr fun U u => by rw [(pick T U t u).1,(pick T U t u).2]

/-- Multiplication on three pairwise disjoint parts. -/
theorem independent_three (a : A ⊆ X) (b : B ⊆ X) (c : C ⊆ X)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (p : ℝ) (f g k : Finset V → ℝ) :
    samp X p (fun S => f (S ∩ A) * g (S ∩ B) * k (S ∩ C)) =
      samp A p f * samp B p g * samp C p k := by
  have e := independent (union_subset a b) c (disjoint_union_left.mpr ⟨ac,bc⟩) p
    (fun S => f (S ∩ A) * g (S ∩ B)) k
  rw [independent subset_union_left subset_union_right ab] at e
  simpa only [inter_assoc, inter_eq_right.mpr (show A ⊆ A ∪ B from subset_union_left),
    inter_eq_right.mpr (show B ⊆ A ∪ B from subset_union_right)] using e

/-- The two events share one success or use two different successes. -/
def joint (a b k : ℕ) (p : ℝ) : ℝ :=
  let q := 1-p
  oneMass k p q * q^a * q^b + q^k * oneMass a p q * oneMass b p q

theorem split_bit (a b k : ℕ) :
    bit (k+a = 1) * bit (k+b = 1) =
      bit (k = 1) * bit (a = 0) * bit (b = 0) +
      bit (k = 0) * bit (a = 1) * bit (b = 1) := by
  unfold bit
  split_ifs <;> first | omega | norm_num

theorem both_hits (a : A ⊆ X) (b : B ⊆ X) (p : ℝ) :
    samp X p (fun S => bit ((S ∩ A).card = 1) * bit ((S ∩ B).card = 1)) =
      joint (A \ B).card (B \ A).card (A ∩ B).card p := by
  have ab : Disjoint (A ∩ B) (A \ B) := by
    exact disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 (mem_inter.mp h).2
  have ba : Disjoint (A ∩ B) (B \ A) := by
    exact disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 (mem_inter.mp h).1
  have h : Disjoint (A \ B) (B \ A) := by
    exact disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 (mem_sdiff.mp h).1
  have decomp (U W : Finset V) : U ∩ W ∪ (U \ W) = U := by
    ext y
    simp
  have e (S : Finset V) :
      (S ∩ A).card = (S ∩ (A ∩ B)).card + (S ∩ (A \ B)).card := by
    rw [← card_union_of_disjoint (ab.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, decomp]
  have f (S : Finset V) :
      (S ∩ B).card = (S ∩ (A ∩ B)).card + (S ∩ (B \ A)).card := by
    rw [← card_union_of_disjoint (ba.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left,inter_comm A, decomp]
  have mul := independent_three (inter_subset_left.trans a) (sdiff_subset.trans a)
    (sdiff_subset.trans b) ab ba h p
  conv_lhs => simp only [e, f, split_bit]
  rw [samp_add, mul (fun S => bit (S.card = 1)) (fun S => bit (S.card = 0))
    (fun S => bit (S.card = 0)), mul (fun S => bit (S.card = 0))
    (fun S => bit (S.card = 1)) (fun S => bit (S.card = 1))]
  simp only [samp_no, samp_one, joint]

theorem adjacent_score (a : A ⊆ X) (b : B ⊆ X) (ha : x ∈ A) (p : ℝ) :
    samp X p (fun S => bit (x ∉ S) *
      (bit ((S ∩ A).card = 1) * bit ((S ∩ B).card = 1))) =
    (1-p)*joint (A.erase x \ B.erase x).card (B.erase x \ A.erase x).card
      (A.erase x ∩ B.erase x).card p := by
  rw [samp_absent (a ha), ← both_hits (erase_subset_erase x a) (erase_subset_erase x b)]
  congr 1
  refine samp_congr fun S m => ?_
  have l (T : Finset V) : S ∩ T.erase x = S ∩ T := by
    ext i
    by_cases e : i ∈ S
    · simp [e,(mem_erase.mp (m e)).1]
    simp [e]
  rw [l, l]

end
end HitCover

/-!
# A uniform price schedule for co-occurring deficits
-/

namespace HitCover
open Finset TwoDemand
open scoped Classical
noncomputable section

variable {V I J : Type*} {A B C S T X : Finset V} {x : V} {p : ℝ}

def rate : ℝ := 47/200

theorem rate_ok : rate ∈ Set.Icc (0:ℝ) 1 := by norm_num [rate, Set.mem_Icc]

/-- Millionths of a choice per incident row. -/
def price (d : ℕ) : ℕ :=
  if d ≤ 7 then 10000 else if d = 8 then 6800 else
  if d = 9 then 4500 else if d = 10 then 3100 else 0

def fee (d : ℕ) : ℝ := price d / 1000000

theorem fee_le (d : ℕ) : fee d ≤ 1/100 := by
  unfold fee price
  split_ifs <;> norm_num

def tally (a b k : ℕ) : Bool :=
  decide (price (b+k+1) * 3 * (b+k) * 200^(a+b+k+1) * 153^2 ≤
    2 * 1000000 * 153^(a+b+k+1) * (k*47*153+a*b*47^2))

set_option maxHeartbeats 800000 in
theorem checked :
    ∀ u v k : Fin 10, 2 ≤ u.val → u.val ≤ v.val → k.val ≤ u.val →
      tally (u.val-k.val) (v.val-k.val) k.val = true := by
  decide +kernel

theorem odds (m : ℕ) :
    oneMass m rate (1-rate) = (1-rate)^m * (m:ℝ) * (47/153) := by
  cases m <;> simp only [oneMass, Nat.add_sub_cancel, pow_succ, rate] <;> push_cast <;> ring

theorem fee_le_joint {a b k : ℕ} (lo : 2 ≤ a+k) (le : a+k ≤ b+k) :
    fee (b+k+1) ≤ 2/3 * (1/((b+k:ℕ):ℝ)) * ((1-rate)*joint a b k rate) := by
  have pos : (0:ℝ) < ((b+k:ℕ):ℝ) := by exact_mod_cast (show 0 < b+k by omega)
  by_cases h : 9 < b+k
  · have z : price (b+k+1) = 0 := by unfold price; split_ifs <;> omega
    rw [fee,z, Nat.cast_zero,zero_div]
    have q : 0 ≤ 1-rate := sub_nonneg.mpr rate_ok.2
    have p := rate_ok.1
    unfold joint oneMass
    dsimp only
    positivity
  have e := checked ⟨a+k,by omega⟩ ⟨b+k,by omega⟩ ⟨k,by omega⟩ lo le
    (show k ≤ a+k by omega)
  simp only [Nat.add_sub_cancel, tally,decide_eq_true_eq] at e
  have r : (price (b+k+1) : ℝ) * 3 * ((b+k:ℕ):ℝ) * 200^(a+b+k+1) * 153^2 ≤
      2 * 1000000 * 153^(a+b+k+1) * ((k:ℝ)*47*153+(a:ℝ)*b*47^2) := by
    exact_mod_cast e
  have t : (1-rate)*joint a b k rate = (153/200:ℝ)^(a+b+k+1) *
      ((k:ℝ)*47*153+(a:ℝ)*b*47^2) / 153^2 := by
    simp only [joint, odds, pow_add]
    rw [show 1-rate = 153/200 by norm_num [rate]]
    ring
  rw [t, fee, div_pow]
  field_simp
  linarith only [r]

/-- Residual costs above one quarter, in millionths. -/
def excess : ℕ → ℕ
  | 3 => 580281
  | 4 => 473324
  | 5 => 364428
  | 6 => 259858
  | 7 => 163043
  | 8 => 101161
  | 9 => 47319
  | _ => 0

theorem net_cost (d : ℕ) (h : 3 ≤ d) :
    1 - win d rate - d * fee d ≤ 1/4 + (excess d : ℝ) / 1000000 := by
  by_cases l : d ≤ 10
  · interval_cases d <;> norm_num [fee, price, excess, win_eq, oneMass, rate]
  have le : 3/4 ≤ win 11 rate := by norm_num [win_eq, oneMass, rate]
  have z : 0 ≤ (d:ℝ) * fee d := by unfold fee; positivity
  have g := win_growth rate_ok (show 11 ≤ d by omega)
  have a : 0 ≤ (excess d : ℝ) := by positivity
  linarith

theorem hard_cost (d : ℕ) (h : 29 ≤ d) :
    1 - win d rate + (1-rate)^d ≤ 1/200 := by
  have a : 1 - win 29 rate + (1-rate)^29 ≤ 1/200 := by
    norm_num [win_eq, oneMass, rate]
  have le := win_growth rate_ok h
  have e := pow_le_pow_of_le_one (sub_nonneg.mpr rate_ok.2)
    (show 1-rate ≤ 1 from sub_le_self _ rate_ok.1) h
  linarith

theorem sum_excess (F : Finset I) (d : I → ℕ) {m : ℕ}
    (lo : ∀ i ∈ F, 3 ≤ d i)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => d i = j).card ≤ m) :
    ∑ i ∈ F, (excess (d i) : ℝ) ≤ 1989414 * (m:ℝ) := by
  let D := Icc (3:ℕ) 9
  have v : ∑ j ∈ D, (excess j : ℝ) = 1989414 := by
    rw [show D = {3,4,5,6,7,8,9} by decide]
    norm_num [excess]
  have e (i : I) (h : i ∈ F) :
      (excess (d i) : ℝ) = ∑ j ∈ D, (excess j : ℝ) * bit (d i = j) := by
    by_cases t : d i ≤ 9
    · have a : d i ∈ D := mem_Icc.mpr ⟨lo i h,t⟩
      simp [bit,a]
    have z : excess (d i) = 0 := by unfold excess; split <;> omega
    rw [z, Nat.cast_zero]
    exact (sum_eq_zero fun j hj => by
      have ne : d i ≠ j := ne_of_gt (lt_of_le_of_lt (mem_Icc.mp hj).2 (by omega))
      simp [bit,ne]).symm
  rw [sum_congr rfl e, sum_comm, ← v, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum, sum_bit]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap j
    (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)) (by positivity)


end
end HitCover

/-!
# Fractional savings from pairs at a common choice
-/

namespace HitCover
open Finset TwoDemand
open scoped Classical
noncomputable section

variable {V I J : Type*} {A B C S T X : Finset V} {x : V} {p : ℝ}

variable {H K F : Finset I} {R : I → Finset V} {i j : I}

def peak (H : Finset I) (f : I → ℝ) : ℝ :=
  if h : H.Nonempty then H.sup' h f else 0

theorem peak_of_mem (h : i ∈ H) (f : I → ℝ) : f i ≤ peak H f := by
  rw [peak, dite_eq_left (show H.Nonempty from ⟨i,h⟩)]
  exact le_sup' f h

theorem peak_nn {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ peak H f := by
  by_cases e : H.Nonempty
  · obtain ⟨i,m⟩ := e
    exact (h i).trans (peak_of_mem m f)
  simp [peak,e]

theorem peak_bound {b : ℝ} {f : I → ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ H, f i ≤ b) : peak H f ≤ b := by
  unfold peak
  split
  · exact sup'_le _ _ h
  exact hb

/-- Each row requiring one more choice spreads one unit of mass. -/
def share (R : I → Finset V) (x : V) (S : Finset V) (i : I) : ℝ :=
  if x ∉ S ∧ (S ∩ R i).card = 1 then 1 / (((R i).card - 1 : ℕ) : ℝ) else 0

theorem share_nn (R : I → Finset V) (x : V) (S : Finset V) (i : I) :
    0 ≤ share R x S i := by unfold share; split <;> positivity

def profit (R : I → Finset V) (x : V) (H : Finset I) (S : Finset V) : ℝ :=
  2/3 * ((∑ i ∈ H, share R x S i) - peak H (share R x S))

theorem profit_nn (R : I → Finset V) (x : V) (H : Finset I) (S : Finset V) :
    0 ≤ profit R x H S := by
  have h := share_nn R x S
  refine mul_nonneg (by norm_num) (sub_nonneg.mpr (peak_bound
    (sum_nonneg fun i _ => h i) fun i m => ?_))
  exact single_le_sum (fun j _ => h j) m

def common (R : I → Finset V) (x : V) (i j : I) (S : Finset V) : ℝ :=
  2/3 * (1 / (((R j).card - 1 : ℕ) : ℝ)) *
    (bit (x ∉ S) * (bit ((S ∩ R i).card = 1) * bit ((S ∩ R j).card = 1)))

theorem profit_step (mi : i ∈ H) (mj : j ∉ H) (lo : 3 ≤ (R i).card)
    (le : (R i).card ≤ (R j).card) (S : Finset V) (x : V) :
    profit R x H S + common R x i j S ≤ profit R x (insert j H) S := by
  have nn := peak_nn (H := H) (share_nn R x S)
  have pos := share_nn R x S j
  have old : ∀ i ∈ H, share R x S i ≤ peak H (share R x S) :=
    fun _ h => peak_of_mem h _
  unfold profit common
  rw [sum_insert mj]
  by_cases h : x ∉ S ∧ (S ∩ R i).card = 1 ∧ (S ∩ R j).card = 1
  · have c : share R x S j ≤ share R x S i := by
      rw [share, ite_eq_left ⟨h.1,h.2.2⟩, share, ite_eq_left ⟨h.1,h.2.1⟩]
      apply one_div_le_one_div_of_le
      · exact_mod_cast (by omega : 0 < (R i).card - 1)
      · exact_mod_cast Nat.sub_le_sub_right le 1
    have e : peak (insert j H) (share R x S) ≤ peak H (share R x S) :=
      peak_bound nn ((forall_mem_insert _ _ _).mpr ⟨c.trans (old i mi),old⟩)
    simp only [bit, ite_eq_left h.1, ite_eq_left h.2.1, ite_eq_left h.2.2, mul_one]
    have s : share R x S j = 1 / (((R j).card - 1 : ℕ) : ℝ) :=
      ite_eq_left ⟨h.1,h.2.2⟩
    linarith
  have e : peak (insert j H) (share R x S) ≤ peak H (share R x S) + share R x S j :=
    peak_bound (add_nonneg nn pos) ((forall_mem_insert _ _ _).mpr ⟨le_add_of_nonneg_left nn,
      fun u m => le_add_of_le_of_nonneg (old u m) pos⟩)
  rw [← bit_and, ← bit_and, bit, ite_eq_right h]
  linarith

theorem common_fee (a : R i ⊆ X) (b : R j ⊆ X)
    (u : x ∈ R i) (v : x ∈ R j) (lo : 3 ≤ (R i).card) (le : (R i).card ≤ (R j).card) :
    fee (R j).card ≤ samp X rate (common R x i j) := by
  unfold common
  rw [samp_mul, adjacent_score a b u]
  have e := card_sdiff_add_card_inter ((R i).erase x) ((R j).erase x)
  have f := card_sdiff_add_card_inter ((R j).erase x) ((R i).erase x)
  rw [card_erase_of_mem u] at e
  rw [card_erase_of_mem v,inter_comm] at f
  have g := fee_le_joint (a := ((R i).erase x \ (R j).erase x).card)
    (b := ((R j).erase x \ (R i).erase x).card)
    (k := ((R i).erase x ∩ (R j).erase x).card) (by omega) (by omega)
  rw [f,Nat.sub_add_cancel (by omega)] at g
  exact g

/-- Remove a largest row, charging it to any one remaining neighbor. -/
theorem column_bound (sub : ∀ i ∈ H, R i ⊆ X)
    (mem : ∀ i ∈ H, x ∈ R i) (lo : ∀ i ∈ H, 3 ≤ (R i).card) :
    (∑ i ∈ H, fee (R i).card) - 1/100 ≤ samp X rate (profit R x H) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    have nn := samp_nonneg (X := X) rate_ok (fun S _ => profit_nn R x H S)
    by_cases n : H.Nonempty
    · obtain ⟨j,mj,le⟩ := H.exists_max_image (fun i => (R i).card) n
      rw [← add_sum_erase _ _ mj]
      by_cases nz : (H.erase j).Nonempty
      · obtain ⟨i,mi⟩ := nz
        have a := (mem_erase.mp mi).2
        have old := ih _ (erase_ssubset mj)
          (fun k m => sub k (mem_erase.mp m).2)
          (fun k m => mem k (mem_erase.mp m).2)
          (fun k m => lo k (mem_erase.mp m).2)
        have c := common_fee (sub i a) (sub j mj) (mem i a) (mem j mj) (lo i a) (le i a)
        have h := samp_mono (X := X) rate_ok (fun S _ =>
          profit_step mi (notMem_erase j H) (lo i a) (le i a) S x)
        rw [samp_add, insert_erase mj] at h
        linarith
      rw [not_nonempty_iff_eq_empty.mp nz, sum_empty, add_zero]
      exact (sub_nonpos.mpr (fee_le _)).trans nn
    rw [show (∑ i ∈ H, fee (R i).card) = 0 by
      rw [not_nonempty_iff_eq_empty.mp n, sum_empty]]
    linarith

/-- All optional clients incident to a given column. -/
def inc (F : Finset I) (R : I → Finset V) (x : V) := F.filter fun i => x ∈ R i

def gain (F : Finset I) (R : I → Finset V) (X S : Finset V) : ℝ :=
  ∑ x ∈ X, profit R x (inc F R x) S

theorem sum_inc (F : Finset I) (R : I → Finset V) (X : Finset V) (f : V → I → ℝ) :
    ∑ x ∈ X, ∑ i ∈ inc F R x, f x i =
    ∑ i ∈ F, ∑ x ∈ X ∩ R i, f x i := by
  simp only [inc, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, filter_mem_eq_inter]

theorem gain_bound (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card) :
    (∑ i ∈ F, (R i).card * fee (R i).card) - X.card/100 ≤ samp X rate (gain F R X) := by
  have h (x : V) (_ : x ∈ X) := column_bound (H := inc F R x)
    (fun i m => sub i (mem_filter.mp m).1)
    (x := x) (fun _ m => (mem_filter.mp m).2) (fun i m => lo i (mem_filter.mp m).1)
  have g := sum_le_sum h
  rw [sum_sub_distrib, sum_inc F R X (fun _ i => fee (R i).card),
    sum_const, nsmul_eq_mul,mul_one_div] at g
  unfold gain
  rw [samp_sum X rate X (fun x => profit R x (inc F R x))]
  refine le_trans (le_of_eq ?_) g
  congr 1
  exact sum_congr rfl fun i m => by
    rw [inter_eq_right.mpr (sub i m),sum_const,nsmul_eq_mul]


end
end HitCover

/-!
# Repair of clients with a single hit
-/

namespace HitCover
open Finset TwoDemand
open scoped Classical
noncomputable section

variable {V I J : Type*} {A B C S T X : Finset V} {x : V} {p : ℝ}

open CoverRound
variable {F : Finset I} {R : I → Finset V} {i : I}

def weight (F : Finset I) (R : I → Finset V) (X S : Finset V) : Weights I V :=
  ⟨X, fun x => if x ∈ S then ∅ else inc F R x,
    fun x => peak (inc F R x) (share R x S), fun x _ => peak_nn (share_nn R x S)⟩

def onceOnly (F : Finset I) (R : I → Finset V) (S : Finset V) : Finset I :=
  F.filter fun i => (S ∩ R i).card = 1

theorem unit_mass (sub : R i ⊆ X) (lo : 3 ≤ (R i).card) (S : Finset V) :
    (∑ x ∈ X ∩ R i, share R x S i) = bit ((S ∩ R i).card = 1) := by
  rw [inter_eq_right.mpr sub]
  by_cases t : (S ∩ R i).card = 1
  · have d := card_sdiff_add_card_inter (R i) S
    rw [inter_comm,t] at d
    have e : (R i \ S).card = (R i).card - 1 := by omega
    simp only [share, t, and_true, bit, ite_true]
    rw [← sum_filter, show (R i).filter (fun x => x ∉ S) = R i \ S by ext; simp,
      sum_const, nsmul_eq_mul, e, mul_one_div, div_self]
    exact_mod_cast (by omega : (R i).card - 1 ≠ 0)
  simp [share,t,bit]

theorem fractional (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (S : Finset V) : (weight F R X S).Enough (onceOnly F R S) := by
  intro i hi
  obtain ⟨m,t⟩ := mem_filter.mp hi
  have e := unit_mass (sub i m) (lo i m) S
  rw [bit, ite_eq_left t] at e
  rw [← e]
  change _ ≤ ∑ x ∈ X, if i ∈ (weight F R X S).row x then (weight F R X S).val x else 0
  rw [show X ∩ R i = X.filter (fun x => x ∈ R i) by rw [filter_mem_eq_inter], sum_filter]
  refine sum_le_sum fun x _ => ?_
  have pos := peak_nn (H := inc F R x) (share_nn R x S)
  by_cases b : x ∈ R i
  · have a : i ∈ inc F R x := mem_filter.mpr ⟨m,b⟩
    by_cases h : x ∈ S
    · simp [weight,share,h]
    simp only [weight, h, a, b, ite_false, ite_true]
    exact peak_of_mem a _
  rw [ite_eq_right b]
  split
  · exact pos
  exact le_rfl

theorem mass_formula (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (S : Finset V) :
    gain F R X S = 2/3 * (((onceOnly F R S).card:ℝ) -
      ∑ x ∈ X, (weight F R X S).val x) := by
  unfold gain profit
  rw [← mul_sum, sum_sub_distrib, sum_inc F R X (fun x i => share R x S i)]
  have h := sum_congr (s₁ := F) rfl (fun i m => unit_mass (sub i m) (lo i m) S)
  rw [h, sum_bit]
  rfl

def miss (F : Finset I) (R : I → Finset V) (S : Finset V) : Finset I :=
  F.filter fun i => (S ∩ R i).card < 2

theorem miss_mono (F : Finset I) (R : I → Finset V) (h : S ⊆ T) :
    miss F R T ⊆ miss F R S := by
  intro i a
  exact mem_filter.mpr ⟨(mem_filter.mp a).1,
    lt_of_le_of_lt (card_le_card (inter_subset_inter_right h)) (mem_filter.mp a).2⟩

theorem restored (U : Finset V)
    (cov : ∀ i ∈ onceOnly F R S, ∃ x ∈ U, i ∈ (weight F R X S).row x) :
    (miss F R (S ∪ U)).card + (onceOnly F R S).card ≤ (miss F R S).card := by
  have ne : Disjoint (miss F R (S ∪ U)) (onceOnly F R S) := by
    refine disjoint_left.mpr fun i b t => ?_
    obtain ⟨x,mx,h⟩ := cov i t
    have co : x ∉ S ∧ x ∈ R i := by
      by_cases c : x ∈ S
      · simp [weight,c] at h
      exact ⟨c,(mem_filter.mp (show i ∈ inc F R x by simpa [weight,c] using h)).2⟩
    have z : insert x (S ∩ R i) ⊆ (S ∪ U) ∩ R i :=
      insert_subset (mem_inter.mpr ⟨mem_union_right _ mx,co.2⟩)
        (inter_subset_inter_right subset_union_left)
    have w := card_le_card z
    rw [card_insert_of_notMem (fun a => co.1 (mem_inter.mp a).1),(mem_filter.mp t).2] at w
    exact (not_lt_of_ge w) (mem_filter.mp b).2
  rw [← card_union_of_disjoint ne]
  refine card_le_card (union_subset (miss_mono F R subset_union_left) ?_)
  exact fun i h => mem_filter.mpr ⟨(mem_filter.mp h).1,by rw [(mem_filter.mp h).2]; decide⟩

/-- Every sample has a deterministic extension with the stated charge. -/
theorem repair (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card) (s : S ⊆ X) :
    ∃ T ⊆ X, S ⊆ T ∧ (T.card:ℝ) + (miss F R T).card ≤
      S.card + (miss F R S).card - gain F R X S := by
  obtain ⟨U,b,h,d⟩ := cover_cost (weight F R X S) (fractional sub lo S)
  refine ⟨S ∪ U,union_subset s b,subset_union_left,?_⟩
  have a : ((miss F R (S ∪ U)).card:ℝ) + (onceOnly F R S).card ≤ (miss F R S).card :=
    by exact_mod_cast restored U h
  have e : ((S ∪ U).card:ℝ) ≤ S.card + U.card := by exact_mod_cast card_union_le S U
  rw [mass_formula sub lo S]
  change 3*(U.card:ℝ) ≤ (onceOnly F R S).card + 2*∑ x ∈ X, (weight F R X S).val x at d
  linarith


end
end HitCover

/-!
# An optional two-hit estimate with an arbitrary sample penalty
-/

namespace HitCover
open Finset TwoDemand
open scoped Classical
noncomputable section

variable {V I J : Type*} {A B C S T X : Finset V} {x : V} {p : ℝ}

variable {F : Finset I} {R : I → Finset V} {m : ℕ}

theorem sample_min (X : Finset V) (hp : p ∈ Set.Icc (0:ℝ) 1) (f : Finset V → ℝ) :
    ∃ S ⊆ X, f S ≤ samp X p f := by
  obtain ⟨S,a,h⟩ := X.powerset.exists_min_image f
    ⟨X, mem_powerset.mpr Subset.rfl⟩
  refine ⟨S, mem_powerset.mp a,?_⟩
  rw [← samp_const X p (f S)]
  exact samp_mono hp fun T t => h T (mem_powerset.mpr t)

theorem sample_size (X : Finset V) (p : ℝ) :
    samp X p (fun S => (S.card:ℝ)) = X.card * p := by
  have e (S : Finset V) (s : S ⊆ X) : (S.card:ℝ) = ∑ x ∈ X, bit (x ∈ S) := by
    rw [sum_bit, filter_mem_eq_inter, inter_eq_right.mpr s]
  rw [samp_congr e, samp_sum X p X (fun x S => bit (x ∈ S))]
  have h (x : V) (m : x ∈ X) : samp X p (fun S => bit (x ∈ S)) = p := by
    simpa using samp_present m p (fun _ => 1)
  rw [sum_congr rfl h, sum_const,nsmul_eq_mul]

theorem sample_miss (a : B ⊆ X) (p : ℝ) :
    samp X p (fun S => bit ((S ∩ B).card < 2)) = 1 - win B.card p := by
  rw [← win_block a, ← samp_const X p 1, ← samp_sub]
  apply samp_congr
  intro S _
  unfold bit
  split_ifs <;> first | omega | norm_num

theorem sample_debt (sub : ∀ i ∈ F, R i ⊆ X) (p : ℝ) :
    samp X p (fun S => ((miss F R S).card:ℝ)) =
      ∑ i ∈ F, (1-win (R i).card p) := by
  unfold miss
  simp_rw [← sum_bit]
  rw [samp_sum X p F (fun i S => bit ((S ∩ R i).card < 2))]
  exact sum_congr rfl fun i m => sample_miss (sub i m) p

/-- The penalty can account for additional requirements to be met after the repair. -/
theorem estimate (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (C : Finset V → ℝ) :
    ∃ S ⊆ X, ∃ T ⊆ X, S ⊆ T ∧ (T.card:ℝ) + (miss F R T).card + C S ≤
      49/200 * X.card + (∑ i ∈ F, (1 - win (R i).card rate -
        (R i).card * fee (R i).card)) + samp X rate C := by
  obtain ⟨S,s,e⟩ := sample_min X rate_ok (fun S =>
    (S.card:ℝ) + (miss F R S).card - gain F R X S + C S)
  obtain ⟨T,t,a,h⟩ := repair sub lo s
  refine ⟨S,s,T,t,a,?_⟩
  rw [samp_add,samp_sub,samp_add,sample_size,sample_debt sub] at e
  have g := gain_bound sub lo
  rw [sum_sub_distrib]
  rw [show (X.card:ℝ)*rate = (X.card:ℝ)*(47/200) by rfl] at e
  linarith

theorem estimate_cap (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => (R i).card = j).card ≤ m)
    (C : Finset V → ℝ) :
    ∃ S ⊆ X, ∃ T ⊆ X, S ⊆ T ∧ (T.card:ℝ) + (miss F R T).card + C S ≤
      (49/200:ℝ) * X.card + F.card/4 + 1989414/1000000 * m + samp X rate C := by
  obtain ⟨S,s,T,t,h,e⟩ := estimate sub lo C
  refine ⟨S,s,T,t,h,?_⟩
  have g := sum_le_sum (fun i hi => net_cost _ (lo i hi))
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,← sum_div] at g
  have b := sum_excess F (fun i => (R i).card) lo cap
  linarith


end
end HitCover

/-!
# Two-hit covering with mandatory and optional rows
-/

namespace HitCover
open Finset TwoDemand
open scoped Classical
noncomputable section

variable {V I J : Type*} {A B C S T X : Finset V} {x : V} {p : ℝ}

variable {F : Finset I} {R : I → Finset V} {m : ℕ} {G : Finset J} {Q : J → Finset V}

def topUp (G : Finset J) (Q : J → Finset V) (S : Finset V) : ℝ :=
  ∑ j ∈ G, (((2 - (S ∩ Q j).card : ℕ)):ℝ)

theorem augment (sub : ∀ j ∈ G, Q j ⊆ X) (lo : ∀ j ∈ G, 2 ≤ (Q j).card)
    (S : Finset V) : ∃ U ⊆ X, (∀ j ∈ G, 2 ≤ ((S ∪ U) ∩ Q j).card) ∧
      (U.card:ℝ) ≤ topUp G Q S := by
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, by simp [topUp]⟩
  | @insert j G hj ih =>
    obtain ⟨U,b,c,v⟩ := ih (fun i a => sub i (mem_insert_of_mem a))
      (fun i a => lo i (mem_insert_of_mem a))
    have a := lo j (mem_insert_self _ _)
    have e := card_sdiff_add_card_inter (Q j) S
    rw [inter_comm] at e
    obtain ⟨W,t,k⟩ := exists_subset_card_eq (s := Q j \ S)
      (n := 2 - (S ∩ Q j).card) (by omega)
    refine ⟨U ∪ W,union_subset b (t.trans (sdiff_subset.trans (sub j (mem_insert_self _ _)))),
      (forall_mem_insert _ _ _).mpr ⟨?_,?_⟩,?_⟩
    · have d : Disjoint (S ∩ Q j) W :=
        disjoint_left.mpr fun _ g h => (mem_sdiff.mp (t h)).2 (mem_inter.mp g).1
      have m : (S ∩ Q j) ∪ W ⊆ (S ∪ (U ∪ W)) ∩ Q j := by
        refine union_subset (inter_subset_inter_right subset_union_left) ?_
        exact fun _ h => mem_inter.mpr ⟨mem_union_right _ (mem_union_right _ h),
          (mem_sdiff.mp (t h)).1⟩
      have r := card_le_card m
      rw [card_union_of_disjoint d,k] at r
      omega
    · exact fun i a => (c i a).trans (card_le_card
        (inter_subset_inter_right (union_subset_union_right subset_union_left)))
    unfold topUp at v ⊢
    rw [sum_insert hj, ← k]
    have u : ((U ∪ W).card:ℝ) ≤ U.card + W.card := by exact_mod_cast card_union_le U W
    linarith

def average (d : ℕ) : ℝ := 1 - win d rate + (1-rate)^d

theorem top_cost (sub : ∀ j ∈ G, Q j ⊆ X) :
    samp X rate (topUp G Q) = ∑ j ∈ G, average (Q j).card := by
  unfold topUp
  rw [samp_sum X rate G (fun j S => (((2 - (S ∩ Q j).card : ℕ)):ℝ))]
  refine sum_congr rfl fun j m => ?_
  rw [average, ← sample_miss (sub j m), ← samp_no, ← samp_small (sub j m), ← samp_add]
  apply samp_congr
  intro S _
  generalize (S ∩ Q j).card = n
  by_cases e : n < 2
  · interval_cases n <;> norm_num [bit]
  simp [bit,e,Nat.sub_eq_zero_of_le (show 2 ≤ n by omega),show n ≠ 0 by omega]

theorem mixed_estimate (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => (R i).card = j).card ≤ m)
    (hard : ∀ j ∈ G, Q j ⊆ X) (size : ∀ j ∈ G, 2 ≤ (Q j).card) :
    ∃ T ⊆ X, (∀ j ∈ G, 2 ≤ (T ∩ Q j).card) ∧ (T.card:ℝ) + (miss F R T).card ≤
      (49/200:ℝ) * X.card + F.card/4 + 1989414/1000000 * m +
      ∑ j ∈ G, average (Q j).card := by
  obtain ⟨S,_,T,t,h,e⟩ := estimate_cap sub lo cap (topUp G Q)
  obtain ⟨U,u,g,k⟩ := augment hard size S
  refine ⟨T ∪ U, union_subset t u, ?_, ?_⟩
  · exact fun j a => (g j a).trans (card_le_card
      (inter_subset_inter_right (union_subset_union h Subset.rfl)))
  rw [top_cost hard] at e
  have a : ((T ∪ U).card:ℝ) ≤ T.card + U.card := by exact_mod_cast card_union_le T U
  have b : ((miss F R (T ∪ U)).card:ℝ) ≤ (miss F R T).card := by
    exact_mod_cast card_le_card (miss_mono F R subset_union_left)
  linarith

theorem two_hit (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => (R i).card = j).card ≤ m)
    (pos : 0 < m) (hard : ∀ j ∈ G, Q j ⊆ X) (size : ∀ j ∈ G, 29 ≤ (Q j).card)
    (count : G.card ≤ X.card) :
    ∃ T ⊆ X, (∀ j ∈ G, 2 ≤ (T ∩ Q j).card) ∧
      4 * (T.card + (F.filter fun i => (T ∩ R i).card < 2).card) <
        X.card + F.card + 8 * m := by
  obtain ⟨T,t,h,e⟩ := mixed_estimate sub lo cap hard
    (fun j a => le_trans (by decide : 2 ≤ 29) (size j a))
  refine ⟨T,t,h,?_⟩
  have b : (∑ j ∈ G, average (Q j).card) ≤ ∑ _j ∈ G, (1/200:ℝ) :=
    sum_le_sum fun j a => hard_cost _ (size j a)
  rw [sum_const,nsmul_eq_mul] at b
  have u : (G.card:ℝ) ≤ X.card := by exact_mod_cast count
  have r : 0 < (m:ℝ) := by exact_mod_cast pos
  have d : 4 * ((T.card:ℝ) + (miss F R T).card) < X.card + F.card + 8 * (m:ℝ) := by
    linarith
  unfold miss at d
  exact_mod_cast d


end
end HitCover

/-!
# Fixed-size samples and the small ground set certificate
-/

namespace HitCover
open Finset TwoDemand
open scoped Classical
noncomputable section

variable {V I J : Type*} {A B C S T X : Finset V} {x : V} {p : ℝ}

variable {F : Finset I} {R : I → Finset V} {m : ℕ}

/-- Hypergeometric layer counts, with no probability normalization. -/
theorem layer (s : A ⊆ X) {r k : ℕ} (h : r ≤ k) :
    ((powersetCard k X).filter fun S => (S ∩ A).card = r).card =
      A.card.choose r * (X.card - A.card).choose (k-r) := by
  rw [← card_sdiff_of_subset s, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij (fun S _ => (S ∩ A,S \ A)) ?_ ?_ ?_
  · intro S m
    obtain ⟨t,e⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_powersetCard.mp t
    have d := card_sdiff_add_card_inter S A
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,e⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff a Subset.rfl,by dsimp; omega⟩⟩
  · intro S _ T _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact (sdiff_union_inter S A).symm.trans
      ((congrArg₂ (· ∪ ·) b a).trans (sdiff_union_inter T A))
  rintro ⟨P,Q⟩ u
  obtain ⟨a,b⟩ := mem_product.mp u
  obtain ⟨p,l⟩ := mem_powersetCard.mp a
  obtain ⟨q,w⟩ := mem_powersetCard.mp b
  have d : Disjoint A Q := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (q j)).2 i
  have e : (P ∪ Q) ∩ A = P := by
    rw [union_inter_distrib_right,inter_eq_left.mpr p,
      disjoint_iff_inter_eq_empty.mp d.symm,union_empty]
  have f : (P ∪ Q) \ A = Q := by
    ext x
    by_cases t : x ∈ A
    · simp [t,disjoint_left.mp d t]
    simp [t,show x ∉ P from fun v => t (p v)]
  refine ⟨P ∪ Q, mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨union_subset (p.trans s) (q.trans sdiff_subset),?_⟩, by rw [e]; exact l⟩,by rw [e,f]⟩
  · rw [card_union_of_disjoint (d.mono_left p),l,w]; omega

def bad (n k d : ℕ) := (n-d).choose k + d * (n-d).choose (k-1)

theorem bad_count (s : A ⊆ X) {k : ℕ} (h : 1 ≤ k) :
    ((powersetCard k X).filter fun S => (S ∩ A).card < 2).card =
      bad X.card k A.card := by
  let P := powersetCard k X
  have eq : (P.filter fun S => (S ∩ A).card < 2) =
      (P.filter fun S => (S ∩ A).card = 0) ∪ (P.filter fun S => (S ∩ A).card = 1) := by
    ext S
    simp only [mem_filter,mem_union, ← and_or_left]
    exact and_congr_right fun _ => by omega
  rw [eq, card_union_of_disjoint,layer s (Nat.zero_le k),layer s h]
  · simp [bad]
  exact disjoint_left.mpr fun _ a b => (by
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega)

theorem bad_total (sub : ∀ i ∈ F, R i ⊆ X) {k : ℕ} (h : 1 ≤ k) :
    ∑ S ∈ powersetCard k X, (miss F R S).card = ∑ i ∈ F, bad X.card k (R i).card := by
  unfold miss
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i m => by rw [← card_filter, bad_count (sub i m) h]

def surplus (n k d : ℕ) := 4 * bad n k d - n.choose k

def spare (n k : ℕ) := ∑ d ∈ Icc 3 9, surplus n k d

def width (n t : ℕ) := if n ≤ 8 then 2 else if n ≤ 12 ∨ n = 13 ∧ t = 1 then 3 else 4

def pass (n t : ℕ) : Prop :=
  let k := width n t
  2 ≤ k ∧ k ≤ n ∧ (∀ d : Fin 17, 10 ≤ d.val → d.val ≤ n → surplus n k d.val = 0) ∧
    (t = 2 → spare n k ≤ 8 * (n.choose k)) ∧
    4*k*n.choose k + spare n k*t < n.choose k*(n+8*t)

local instance (n t : ℕ) : Decidable (pass n t) := by unfold pass; dsimp; infer_instance

set_option maxHeartbeats 700000 in
theorem small_table : ∀ n : Fin 17, ∀ t : Fin 3, 2 ≤ n.val → 1 ≤ t.val → pass n.val t.val := by
  decide +kernel

theorem small_cert {n m : ℕ} (a : 2 ≤ n) (b : n ≤ 16) (c : 0 < m) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (∀ d, 10 ≤ d → d ≤ n → surplus n k d = 0) ∧
      4*k*n.choose k + spare n k*m < n.choose k*(n+8*m) := by
  let t := min m 2
  let k := width n t
  have low : 1 ≤ t := by unfold t; omega
  have ct := small_table ⟨n,by omega⟩ ⟨t,by unfold t; omega⟩ a low
  change pass n t at ct
  obtain ⟨l,u,zero,v,h⟩ := ct
  refine ⟨k,l,u,(fun d g j => zero ⟨d,by omega⟩ g j),?_⟩
  change 4*k*n.choose k + spare n k*t < n.choose k*(n+8*t) at h
  by_cases r : t = m
  · exact r ▸ h
  have e : spare n k ≤ 8 * n.choose k := v (by unfold t at *; omega)
  obtain ⟨z,vz⟩ := Nat.exists_eq_add_of_le (show t ≤ m from min_le_left _ _)
  rw [vz]
  linarith only [h,Nat.mul_le_mul_right z e]

theorem class_charge {n k : ℕ} (F : Finset I) (d : I → ℕ)
    (a : ∀ i ∈ F, 3 ≤ d i) (b : ∀ i ∈ F, d i ≤ n)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => d i = j).card ≤ m)
    (zero : ∀ j, 10 ≤ j → j ≤ n → surplus n k j = 0) :
    4 * (∑ i ∈ F, bad n k (d i)) ≤ n.choose k * F.card + spare n k * m := by
  have e (i : I) (h : i ∈ F) : surplus n k (d i) =
      ∑ j ∈ Icc 3 9, if d i = j then surplus n k j else 0 := by
    by_cases t : d i ≤ 9
    · have s : d i ∈ Icc 3 9 := mem_Icc.mpr ⟨a i h,t⟩
      simp [s]
    simp [zero _ (by omega : 10 ≤ d i) (b i h), t]
  have f : (∑ i ∈ F, surplus n k (d i)) ≤ spare n k * m := by
    rw [sum_congr rfl e, sum_comm, spare, sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (cap j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
  have g := sum_le_sum (s := F) (fun i _ => show 4 * bad n k (d i) ≤
    n.choose k + surplus n k (d i) by unfold surplus; omega)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm F.card] at g
  exact g.trans (Nat.add_le_add_left f _)

theorem small_select (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => (R i).card = j).card ≤ m)
    (pos : 0 < m) (l : 2 ≤ X.card) (u : X.card ≤ 16) :
    ∃ T ⊆ X, 2 ≤ T.card ∧ 4 * (T.card + (miss F R T).card) < X.card + F.card + 8*m := by
  obtain ⟨k,a,b,z,h⟩ := small_cert l u pos
  have bound := class_charge F (fun i => (R i).card) lo
    (fun i w => card_le_card (sub i w)) cap z
  by_contra! c
  have one (S : Finset V) (e : S ∈ powersetCard k X) :
      X.card + F.card + 8*m ≤ 4 * (k + (miss F R S).card) := by
    obtain ⟨s,t⟩ := mem_powersetCard.mp e
    rw [← t]
    exact c S s (t.symm ▸ a)
  have d := sum_le_sum one
  rw [sum_const, ← mul_sum, sum_add_distrib, sum_const,
    card_powersetCard, smul_eq_mul,smul_eq_mul, bad_total sub (show 1 ≤ k by omega)] at d
  linarith

theorem large_select (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => (R i).card = j).card ≤ m)
    (pos : 0 < m) (l : 17 ≤ X.card) :
    ∃ T ⊆ X, 2 ≤ T.card ∧ 4 * (T.card + (miss F R T).card) < X.card + F.card + 8*m := by
  obtain ⟨T,t,h,e⟩ := mixed_estimate (G := {()}) (Q := fun _ => X) sub lo cap
    (fun _ _ => Subset.rfl) (fun _ _ => by omega)
  refine ⟨T,t,by simpa [inter_eq_left.mpr t] using h () (mem_singleton_self _),?_⟩
  have v : average 17 ≤ 17/200 := by norm_num [average, win_eq, oneMass, rate]
  have u := win_growth rate_ok l
  have w := pow_le_pow_of_le_one (sub_nonneg.mpr rate_ok.2)
    (show 1-rate ≤ 1 from sub_le_self _ rate_ok.1) l
  rw [sum_singleton] at e
  unfold average at e v
  have x : (17:ℝ) ≤ X.card := by exact_mod_cast l
  have y : 0 < (m:ℝ) := by exact_mod_cast pos
  have g : 4 * ((T.card:ℝ) + (miss F R T).card) < X.card + F.card + 8 * (m:ℝ) := by
    linarith
  exact_mod_cast g

/-- For any size of the ground set, even if a pair of purchases is required. -/
theorem choose_pair (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => (R i).card = j).card ≤ m)
    (pos : 0 < m) (l : 2 ≤ X.card) :
    ∃ T ⊆ X, 2 ≤ T.card ∧ 4 * (T.card + (miss F R T).card) < X.card + F.card + 8*m := by
  by_cases h : X.card ≤ 16
  · exact small_select sub lo cap pos l h
  exact large_select sub lo cap pos (by omega)

/-- Unrestricted overlap, with small ground sets allowed. -/
theorem mixed {G : Finset J} {Q : J → Finset V}
    (sub : ∀ i ∈ F, R i ⊆ X) (lo : ∀ i ∈ F, 3 ≤ (R i).card)
    (cap : ∀ j, 3 ≤ j → j ≤ 9 → (F.filter fun i => (R i).card = j).card ≤ m)
    (pos : 0 < m) (l : 2 ≤ X.card) (hard : ∀ j ∈ G, Q j ⊆ X)
    (size : ∀ j ∈ G, min 29 X.card ≤ (Q j).card) (count : G.card ≤ X.card) :
    ∃ T ⊆ X, (∀ j ∈ G, 2 ≤ (T ∩ Q j).card) ∧
      4 * (T.card + (F.filter fun i => (T ∩ R i).card < 2).card) <
        X.card + F.card + 8 * m := by
  by_cases b : 29 ≤ X.card
  · exact two_hit sub lo cap pos hard (by simpa [min_eq_left b] using size) count
  obtain ⟨T,t,h,e⟩ := choose_pair sub lo cap pos l
  refine ⟨T,t,fun j m => ?_,e⟩
  have eq := eq_of_subset_of_card_le (hard j m)
    (by simpa [min_eq_right (le_of_not_ge b)] using size j m)
  rw [eq,inter_eq_left.mpr t]
  exact h


end
end HitCover

theorem Conjectures.PaperProblems.MixedTwoHitCover : (by
  classical
  exact
    ∀ (V I J : Type) (X : Finset V) (F : Finset I) (G : Finset J)
      (R : I → Finset V) (Q : J → Finset V) (m : ℕ),
      2 ≤ X.card → 0 < m →
      (∀ i ∈ F, R i ⊆ X ∧ 3 ≤ (R i).card) →
      (∀ d, 3 ≤ d → d ≤ 9 → (F.filter fun i => (R i).card = d).card ≤ m) →
      G.card ≤ X.card → (∀ j ∈ G, Q j ⊆ X ∧ min 29 X.card ≤ (Q j).card) →
      ∃ T ⊆ X, (∀ j ∈ G, 2 ≤ (T ∩ Q j).card) ∧
        4 * (T.card + (F.filter fun i => (T ∩ R i).card < 2).card) <
          X.card + F.card + 8 * m) := by
  classical
  intro V I J X F G R Q m size pos row cap count must
  exact HitCover.mixed (fun i h => (row i h).1) (fun i h => (row i h).2)
    cap pos size (fun j h => (must j h).1) (fun j h => (must j h).2) count
