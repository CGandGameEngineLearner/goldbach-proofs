import Mathlib

/-!
# A uniform exponential saving for sparse Howard iteration

All transitions, rewards and the discount may depend on the number of states.
The argument uses no uniform lower bound on positive transition probabilities.

Read either the updated bit or the switch indicator at each state. Two
complementary readings prescribe the signs of both action forms at that state.
The cost of a missed bit, a tie, or a switch changing its status in the next
step is counted explicitly. An exponential moment estimate converts a long
trace into small mean cost for every choice of readings.

On the other hand, a shattered set of forms must be independent on its
coordinates. In a random subset of rows there are linearly many unused
coordinates in expectation. Concentration gives the opposite bound on the
exponentially weighted distance to feasible signs.
-/

/-! ## Policy evaluation, strict progress and boxes of non-reversing switches -/

open Finset
open scoped Classical
noncomputable section
namespace Howard


abbrev Strategy (n : ℕ) := Fin n → Bool
abbrev Kernel (n : ℕ) := Fin n → Bool → Fin n → ℝ
abbrev Values (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def rewardAt (p : Kernel n) (r : Fin n → Bool → ℝ) (d : ℝ) (w : Values n) (i : Fin n)
    (a : Bool) : ℝ := r i a + d * ∑ j, p i a j * w j

structure Trace (n : ℕ) where
  p : Kernel n
  r : Fin n → Bool → ℝ
  d : ℝ
  P : ℕ → Strategy n
  V : ℕ → Values n
  nonneg : ∀ i a j, 0 ≤ p i a j
  prob : ∀ i a, ∑ j, p i a j = 1
  pos : 0 < d
  disc : d < 1
  eval : ∀ t i, V t i = rewardAt p r d (V t) i (P t i)
  step : ∀ t i, P (t+1) i = if rewardAt p r d (V t) i (!(P t i)) > V t i
    then !(P t i) else P t i

namespace Trace
variable (M : Trace n)

def Q (t : ℕ) := rewardAt M.p M.r M.d (M.V t)
def moving (t : ℕ) (i : Fin n) : Prop := M.V t i < M.Q t i (!(M.P t i))

lemma policy_eval (t : ℕ) (i : Fin n) : M.V t i = M.Q t i (M.P t i) := M.eval t i

lemma policy_step (t : ℕ) (i : Fin n) :
    M.P (t+1) i = if M.moving t i then !(M.P t i) else M.P t i := by
  have h := M.step t i
  rw [h]
  by_cases he : M.moving t i
  · rw [if_pos he]
    exact if_pos he
  rw [if_neg he]
  exact if_neg he

lemma improves (t : ℕ) (i : Fin n) :
    M.V t i ≤ M.Q t i (M.P (t+1) i) := by
  rw [policy_step]
  split_ifs with h
  · exact le_of_lt h
  exact (M.policy_eval t i).le

lemma bounded (t u : ℕ) (i : Fin n) (a : Bool) {z : ℝ}
    (hb : ∀ j, 0 < M.p i a j → M.V t j - M.V u j ≤ z) :
    M.Q t i a - M.Q u i a ≤ M.d * z := by
  have h : ∑ j, M.p i a j * (M.V t j - M.V u j) ≤ ∑ j, M.p i a j * z := by
    apply sum_le_sum
    intro j _
    rcases (M.nonneg i a j).eq_or_lt with e|ht
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (hb j ht) ht.le
  rw [← sum_mul,M.prob,one_mul] at h
  simp only [mul_sub,sum_sub_distrib] at h
  unfold Q rewardAt
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left h M.pos.le

lemma maximum (t u : ℕ) (i : Fin n) (h : M.V u i < M.V t i)
    (hm : ∀ j, 0 < M.p i (M.P t i) j →
      M.V t j - M.V u j ≤ M.V t i - M.V u i) :
    M.V u i < M.Q u i (M.P t i) := by
  have hh := (M.bounded t u _ _ hm).trans_lt
    (mul_lt_of_lt_one_left (sub_pos.mpr h) M.disc)
  linarith [M.policy_eval t i]

lemma inc (t : ℕ) : M.V t ≤ M.V (t+1) := by
  intro j
  by_contra! h
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun i => M.V t i - M.V (t+1) i)
    ⟨j,mem_univ _⟩
  have h₀ := hm j (mem_univ j)
  have hi : M.V (t+1) i < M.V t i := by linarith
  have hb := M.bounded t (t+1) i (M.P (t+1) i)
    (fun j _ => hm j (mem_univ j))
  have hh := hb.trans_lt (mul_lt_of_lt_one_left (sub_pos.mpr hi) M.disc)
  linarith [M.improves t i,M.policy_eval (t+1) i]

lemma mono : Monotone M.V := monotone_nat_of_le_succ M.inc

lemma strict (t : ℕ) (i : Fin n) (h : M.moving t i) : M.V t i < M.V (t+1) i := by
  have hx : M.V t i < M.Q t i (M.P (t+1) i) := by
    rw [policy_step,if_pos h]
    exact h
  have hb := M.bounded t (t+1) i (M.P (t+1) i) (z := 0)
    (fun j _ => sub_nonpos.mpr (M.inc t j))
  linarith [M.policy_eval (t+1) i]

lemma progress {t u : ℕ} (hl : t < u) (hc : M.P (t+1) ≠ M.P t) :
    ∃ i, M.V t i < M.V u i := by
  by_contra! h
  apply hc
  funext i
  have hn : ¬ M.moving t i := fun hi => (h i).not_gt
    ((M.strict t i hi).trans_le (M.mono (show t+1 ≤ u from hl) i))
  rw [policy_step,if_neg hn]

lemma blocks_change {t u : ℕ} (i : Fin n) (h : M.V t i < M.Q t i (M.P u i)) :
    M.moving t i ∧ M.P u i ≠ M.P t i := by
  have hn : M.P u i ≠ M.P t i := by
    intro he
    rw [he,← policy_eval] at h
    exact lt_irrefl _ h
  have e : M.P u i = !(M.P t i) := by
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ hn
  exact ⟨by unfold moving; rwa [e] at h,hn⟩

lemma not_moving {t u : ℕ} (i : Fin n) (hn : M.P u i ≠ M.P t i)
    (hle : M.Q u i (M.P t i) ≤ M.V u i) : ¬ M.moving u i := by
  have e : M.P t i = !(M.P u i) := by
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ hn.symm
  unfold moving
  rw [← e]
  exact hle.not_gt

lemma witness {t u : ℕ} (hl : t < u) (hc : M.P (t+1) ≠ M.P t) :
    ∃ i, M.moving t i ∧ M.P u i ≠ M.P t i ∧ ¬ M.moving u i := by
  obtain ⟨j,hj⟩ := M.progress hl hc
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun i => M.V u i - M.V t i) ⟨j,mem_univ _⟩
  have h₀ := hm j (mem_univ j)
  have hi : M.V t i < M.V u i := by linarith
  have he := M.maximum u t i hi (fun j _ => hm j (mem_univ j))
  obtain ⟨hh,hn⟩ := M.blocks_change i he
  have hb := M.bounded u t i (M.P t i) (fun j _ => hm j (mem_univ j))
  have hs := hb.trans_lt (mul_lt_of_lt_one_left (sub_pos.mpr hi) M.disc)
  exact ⟨i,hh,hn,M.not_moving i hn (by linarith [M.policy_eval t i])⟩

end Trace

end Howard
end

open Finset
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

def moves (t : ℕ) := univ.filter (fun i => M.moving t i)

def settled (t : ℕ) := M.moves t \ M.moves (t+1)

def cube (t : ℕ) (A : Finset (Fin n)) : Strategy n :=
  fun i => if i ∈ A then M.P t i else M.P (t+1) i

def intervalBox (t : ℕ) := (M.settled t).powerset.image (M.cube t)

@[simp] lemma mem_moves (t : ℕ) (i : Fin n) : i ∈ M.moves t ↔ M.moving t i := by
  simp [moves]

lemma moved (t : ℕ) (i : Fin n) : M.P (t+1) i ≠ M.P t i ↔ i ∈ M.moves t := by
  rw [policy_step,mem_moves]
  split_ifs with h
  · simp [h]
  simp [h]

lemma interval_card (t : ℕ) : (M.intervalBox t).card = 2 ^ (M.settled t).card := by
  rw [intervalBox,card_image_iff.mpr,card_powerset]
  intro A hA B hB he
  ext i
  by_cases hi : i ∈ M.settled t
  · have hm := (M.moved t i).mpr (mem_sdiff.mp hi).1
    have h := congrFun he i
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all only [cube,ha,hb,if_true,if_false,
      eq_self_iff_true,true_iff,false_iff,not_false_eq_true,iff_false,iff_true,Ne.symm hm,hm]
  · exact ⟨fun ha => False.elim (hi (mem_powerset.mp hA ha)),
      fun hb => False.elim (hi (mem_powerset.mp hB hb))⟩

lemma left_fix {t : ℕ} {x : Strategy n} (h : x ∈ M.intervalBox t) {i : Fin n}
    (hi : ¬M.moving t i) : x i = M.P t i := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp h
  unfold cube
  split_ifs
  · rfl
  rw [policy_step,if_neg hi]

lemma right_fix {t : ℕ} {x : Strategy n} (h : x ∈ M.intervalBox t) {i : Fin n}
    (hi : M.moving (t+1) i) : x i = M.P (t+1) i := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp h
  have hn : i ∉ A := fun he => (mem_sdiff.mp (mem_powerset.mp hA he)).2 ((M.mem_moves _ _).mpr hi)
  exact if_neg hn

lemma boxes_disjoint {t u : ℕ} (hl : t+1 < u) (hc : M.P (t+1+1) ≠ M.P (t+1)) :
    Disjoint (M.intervalBox t) (M.intervalBox u) := by
  obtain ⟨i,hi,hh,hu⟩ := M.witness hl hc
  exact disjoint_left.mpr fun x hx hy => hh ((M.left_fix hy hu).symm.trans (M.right_fix hx hi))

end Howard.Trace
end

open Finset
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

lemma box_mass (T : Finset ℕ) (h : ∀ t ∈ T, M.P (t+2) ≠ M.P (t+1)) :
    ∑ t ∈ T, 2 ^ (M.settled t).card ≤ 2 * 2 ^ n := by
  let f (t : ℕ) (x : Strategy n) := if x ∈ M.intervalBox t then (1 : ℕ) else 0
  have hf (t : ℕ) : ∑ x, f t x = 2 ^ (M.settled t).card := by
    simp [f,← M.interval_card]
  have hT (x : Strategy n) : ∑ t ∈ T, f t x ≤ 2 := by
    let s := T.filter (fun t => x ∈ M.intervalBox t)
    suffices s.card ≤ 2 by simpa only [s,card_filter] using this
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hmin⟩ := exists_min_image s id hs
      have h1 := mem_filter.mp ha
      have sub : s ⊆ {a,a+1} := by
        intro b hb
        have hab : a ≤ b := hmin b hb
        have hle : b ≤ a+1 := le_of_not_gt fun hl =>
          disjoint_left.mp (M.boxes_disjoint hl (h a h1.1)) h1.2 (mem_filter.mp hb).2
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card sub).trans (by simp)
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    omega
  calc
    _ = ∑ t ∈ T, ∑ x, f t x := sum_congr rfl fun t _ => (hf t).symm
    _ = ∑ x, ∑ t ∈ T, f t x := sum_comm
    _ ≤ ∑ _x : Strategy n, 2 := sum_le_sum fun x _ => hT x
    _ = _ := by simp [Strategy,Fintype.card_fun,mul_comm]

end Howard.Trace
end

/-! ## Prescribing both action signs by two policy readings and a perturbation -/

open Finset
open scoped Classical
noncomputable section
namespace Howard.Trace

variable {n : ℕ}

def tie (M : Trace n) (t : ℕ) (i : Fin n) : Prop :=
  M.Q t i false = M.Q t i true

def mixed (M : Trace n) (m : Strategy n) (t : ℕ) : Strategy n :=
  fun i => if m i then decide (M.moving t i) else M.P (t+1) i

def pairedTarget (m w : Strategy n) (ia : Fin n × Bool) : Bool :=
  if ia.2 then w ia.1 else if m ia.1 then w ia.1 else !(w ia.1)

def form (M : Trace n) (ia : Fin n × Bool) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := z ia.1 - M.d * ∑ j, M.p ia.1 ia.2 j * z j
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (M.p ia.1 ia.2 _) c]
    rw [← mul_sum]
    ring

@[simp] theorem form_apply (M : Trace n) (ia : Fin n × Bool) (z : Values n) :
    M.form ia z = z ia.1 - M.d * ∑ j, M.p ia.1 ia.2 j * z j := rfl


namespace Paired

lemma order (M : Trace n) (policy : Strategy n) {x y : Values n}
    (h : ∀ i, M.form (i,policy i) x ≤ M.form (i,policy i) y) : x ≤ y := by
  intro j
  by_contra! hj
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun i => x i - y i) ⟨j,mem_univ _⟩
  have hi : 0 < x i - y i := by linarith only [hj,hm j (mem_univ j)]
  have hsum : ∑ k, M.p i (policy i) k * (x k - y k) ≤
      ∑ k, M.p i (policy i) k * (x i - y i) := by
    apply sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hm k hk) (M.nonneg i (policy i) k)
  rw [← sum_mul,M.prob,one_mul] at hsum
  simp only [mul_sub,sum_sub_distrib] at hsum
  have hb := (mul_le_mul_of_nonneg_left hsum M.pos.le).trans_lt
    (mul_lt_of_lt_one_left hi M.disc)
  have hh := h i
  simp only [form_apply] at hh
  linarith only [hb,hh]

lemma solve (M : Trace n) (policy : Strategy n) (b : Values n) :
    ∃ z : Values n, ∀ i, M.form (i,policy i) z = b i := by
  let L : Values n →ₗ[ℝ] Values n := LinearMap.pi (fun i => M.form (i,policy i))
  have hinj : Function.Injective L := by
    intro x y he
    have h : ∀ i, M.form (i,policy i) x = M.form (i,policy i) y := fun i => congrFun he i
    exact le_antisymm (order M policy fun i => (h i).le) (order M policy fun i => (h i).ge)
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hinj b
  exact ⟨z,fun i => congrFun hz i⟩

/-- A large multiple of x followed by y breaks ties in favor of y. -/
lemma refineSigns (M : Trace n) (x y : Values n) (hy : ∀ ia, M.form ia y ≠ 0) :
    ∃ z : Values n, (∀ ia, M.form ia z ≠ 0) ∧
      ∀ ia, (0 < M.form ia z ↔
        0 < M.form ia x ∨ (M.form ia x = 0 ∧ 0 < M.form ia y)) := by
  let f : Fin n × Bool → ℝ := fun ia => |M.form ia y| / |M.form ia x|
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  let c := C + 1
  refine ⟨c • x + y,?_⟩
  rw [← forall_and]
  intro ia
  have e : M.form ia (c • x + y) = c * M.form ia x + M.form ia y := by
    rw [map_add,map_smul,smul_eq_mul]
  rw [e]
  by_cases hx : M.form ia x = 0
  · rw [hx,mul_zero,zero_add]
    exact ⟨hy ia,by simp⟩
  have hf : f ia < c := lt_of_le_of_lt (hC (Set.mem_range_self ia))
    (lt_add_one C)
  have hlt : |M.form ia y| < c * |M.form ia x| := (div_lt_iff₀ (abs_pos.mpr hx)).mp hf
  rcases lt_or_gt_of_ne hx with hl|hg
  · rw [abs_of_neg hl,mul_neg] at hlt
    have h : c * M.form ia x + M.form ia y < 0 := by
      linarith only [hlt,le_abs_self (M.form ia y)]
    exact ⟨h.ne,by simp only [not_lt_of_ge h.le,not_lt_of_ge hl.le,hx,false_and,or_self]⟩
  · rw [abs_of_pos hg] at hlt
    have h : 0 < c * M.form ia x + M.form ia y := by
      linarith only [hlt,neg_le_abs (M.form ia y)]
    exact ⟨h.ne',iff_of_true h (Or.inl hg)⟩

lemma chooseSigns (M : Trace n) (policy : Strategy n) (σ : Fin n × Bool → Bool) :
    ∃ y : Values n, (∀ ia, M.form ia y ≠ 0) ∧
      ∀ i, (0 < M.form (i,policy i) y ↔ σ (i,policy i) = true) := by
  obtain ⟨x,hx⟩ := solve M policy (fun i => if σ (i,policy i) then 1 else -1)
  have h1 : ∀ ia, M.form ia (fun _ => 1) ≠ 0 := by
    intro ia
    simp only [form_apply,mul_one,M.prob]
    exact (sub_pos.mpr M.disc).ne'
  obtain ⟨y,hy,hxy⟩ := refineSigns M x _ h1
  refine ⟨y,hy,?_⟩
  intro i
  rw [hxy,hx]
  cases hσ : σ (i,policy i) <;> norm_num

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

lemma signed_ne {x : ℝ} (b : Bool) (h : x ≠ 0) : 0 ≠ signed b x := by
  cases b
  · exact Ne.symm (neg_ne_zero.mpr h)
  · exact h.symm

lemma sign_sub (b : Bool) (x y : ℝ) :
    signed b (x-y) = signed b x + signed (!b) y := by
  cases b <;> simp [signed] <;> ring

lemma sign_pos {b : Bool} {x : ℝ} (h : 0 < signed b x) :
    (0 < x ↔ b = true) := by
  cases b with
  | false =>
    have h' : x < 0 := by simpa [signed] using h
    exact iff_of_false (not_lt_of_ge h'.le) (by decide)
  | true => exact iff_of_true h rfl

lemma target_other (M : Trace n) (m w : Strategy n) (t : ℕ) (i : Fin n)
    (h : M.mixed m t i = w i) :
    pairedTarget m w (i,!(M.P t i)) = decide (M.moving t i) := by
  simp only [pairedTarget,← h,mixed,M.policy_step]
  cases hp : M.P t i <;> cases hm : m i <;>
    by_cases hv : M.moving t i <;> simp [hv]

lemma advantage_nonneg (M : Trace n) (m w : Strategy n) (t : ℕ) (i : Fin n)
    (h : M.mixed m t i = w i) (a : Bool) :
    0 ≤ signed (pairedTarget m w (i,a)) (M.Q t i a - M.V t i) := by
  by_cases ha : a = M.P t i
  · rw [ha,← M.policy_eval,sub_self]
    simp [signed]
  have hb : a = !(M.P t i) :=
    (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ ha
  rw [hb,target_other M m w t i h]
  by_cases hv : M.moving t i
  · have hh : M.V t i < M.Q t i (!(M.P t i)) := hv
    simpa only [signed,decide_eq_true hv,↓reduceIte] using sub_nonneg.mpr hh.le
  · have hh : M.Q t i (!(M.P t i)) ≤ M.V t i := le_of_not_gt hv
    simpa only [signed,decide_eq_false hv,Bool.false_eq_true,↓reduceIte] using
      neg_nonneg.mpr (sub_nonpos.mpr hh)

lemma advantage_pos (M : Trace n) (m w : Strategy n) (t : ℕ) (i : Fin n)
    (h : M.mixed m t i = w i) (ht : ¬M.tie t i) (a : Bool) (ha : a ≠ M.P t i) :
    0 < signed (pairedTarget m w (i,a)) (M.Q t i a - M.V t i) := by
  have hb : a = !(M.P t i) :=
    (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ ha
  have hne : M.Q t i a ≠ M.V t i := by
    rw [M.policy_eval t i,hb]
    cases hp : M.P t i with
    | false => exact Ne.symm ht
    | true => exact ht
  apply lt_of_le_of_ne (advantage_nonneg M m w t i h a)
  exact signed_ne _ (sub_ne_zero.mpr hne)

lemma step_diff (M : Trace n) (t u : ℕ) (i : Fin n) (a : Bool) :
    M.form (i,a) (M.V u - M.V t) =
      (M.Q t i a - M.V t i) - (M.Q u i a - M.V u i) := by
  unfold Q rewardAt
  simp only [form_apply,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

lemma oriented (M : Trace n) (m w : Strategy n) (t u : ℕ) (i : Fin n)
    (ht : ¬M.tie t i) (hx : M.mixed m t i = w i)
    (hy : M.mixed m u i = !(w i)) (a : Bool) :
    0 ≤ signed (pairedTarget m w (i,a)) (M.form (i,a) (M.V u - M.V t)) ∧
    (a ≠ M.P t i → 0 < signed (pairedTarget m w (i,a)) (M.form (i,a) (M.V u - M.V t))) := by
  have hg := advantage_nonneg M m (fun j => !(w j)) u i hy a
  have hn : pairedTarget m (fun j => !(w j)) (i,a) = !(pairedTarget m w (i,a)) := by
    cases a <;> cases hm : m i <;> simp [pairedTarget,hm]
  rw [hn] at hg
  rw [step_diff,sign_sub]
  exact ⟨add_nonneg (advantage_nonneg M m w t i hx a) hg,
    fun ha => add_pos_of_pos_of_nonneg (advantage_pos M m w t i hx ht a ha) hg⟩

end Paired

/-- Any two policy times prescribe sign pairs simultaneously. Mask false reads
the greedy action, mask true the switch indicator. -/
theorem pairedSigns (M : Trace n) (m w : Strategy n) (t u : ℕ) :
    ∃ z : Values n, (∀ ia, M.form ia z ≠ 0) ∧
      ∀ i, ¬M.tie t i → ¬M.tie u i → M.mixed m t i = w i → M.mixed m u i = !(w i) →
        ∀ a, (0 < M.form (i,a) z ↔ pairedTarget m w (i,a) = true) := by
  obtain ⟨y,hy,hy'⟩ := Paired.chooseSigns M (M.P t) (pairedTarget m w)
  obtain ⟨z,hz,hz'⟩ := Paired.refineSigns M (M.V u - M.V t) y hy
  refine ⟨z,hz,?_⟩
  intro i ht _ hx hu a
  obtain ⟨h,h'⟩ := Paired.oriented M m w t u i ht hx hu a
  rw [hz']
  by_cases he : M.form (i,a) (M.V u - M.V t) = 0
  · have ha : a = M.P t i := by
      by_contra hn
      have hc := h' hn
      rw [he] at hc
      simp [Paired.signed] at hc
    rw [he]
    simpa only [ha,lt_self_iff_false,false_or,true_and,eq_self_iff_true] using hy' i
  · have hs : 0 < Paired.signed (pairedTarget m w (i,a))
        (M.form (i,a) (M.V u - M.V t)) := by
      apply lt_of_le_of_ne h
      exact Paired.signed_ne _ he
    simpa only [he,false_and,or_false] using Paired.sign_pos hs


/-- Mask and first observation give the two target signs independently. -/
noncomputable def pairedEquiv {n : ℕ} :
    (Strategy n × Strategy n) ≃ (Fin n × Bool → Bool) where
  toFun p := pairedTarget p.1 p.2
  invFun σ := (fun i => σ (i,false) == σ (i,true), fun i => σ (i,true))
  left_inv := by
    rintro ⟨m,w⟩
    apply Prod.ext
    · funext i
      cases hm : m i <;> cases hw : w i <;> simp [pairedTarget,hm,hw]
    · funext i
      rfl
  right_inv := by
    intro σ
    funext ia
    rcases ia with ⟨i,a⟩
    cases a <;> cases h₀ : σ (i,false) <;> cases h₁ : σ (i,true) <;>
      simp [pairedTarget,h₀,h₁]

lemma paired_sum {n : ℕ} (f : (Fin n × Bool → Bool) → ℝ) :
    (∑ m : Strategy n, ∑ w : Strategy n, f (pairedTarget m w)) = ∑ σ, f σ := by
  have h := Fintype.sum_equiv (pairedEquiv (n := n))
    (fun p => f (pairedTarget p.1 p.2)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  exact h

end Howard.Trace
end

/-! ## A disjoint box for each time, with tied actions free -/

open Finset
open scoped Classical

namespace Howard.Trace

/-- A policy obtained by changing only tied actions retains the evaluation
at that step. The resulting sets of policies are disjoint across improving steps. -/
lemma tie_mass {n : ℕ} (M : Trace n) (T : Finset ℕ)
    (h : ∀ t ∈ T, M.P (t+1) ≠ M.P t) :
    (∑ t ∈ T, 2 ^ (Finset.univ.filter (fun i => M.tie t i)).card) ≤ 2 ^ n := by
  let flip (t : ℕ) (s : Finset (Fin n)) : Strategy n :=
    fun i => if i ∈ s then !(M.P t i) else M.P t i
  let B (t : ℕ) := (univ.filter (fun i => M.tie t i)).powerset.image (flip t)
  have hinj (t : ℕ) : Function.Injective (flip t) := by
    intro s r he
    ext i
    have hi := congrFun he i
    by_cases hs : i ∈ s <;> by_cases hr : i ∈ r <;>
      cases hp : M.P t i <;> simp [flip, hs, hr, hp] at hi ⊢
  have heval (t : ℕ) (x : Strategy n) (hx : x ∈ B t) (i : Fin n) :
      M.V t i = M.Q t i (x i) := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    rw [M.policy_eval t i]
    change M.Q t i (M.P t i) = M.Q t i (if i ∈ s then !(M.P t i) else M.P t i)
    split_ifs with hi
    · have e : M.Q t i false = M.Q t i true := (mem_filter.mp (mem_powerset.mp hs hi)).2
      cases M.P t i
      · exact e
      · exact e.symm
    · rfl
  have apart {t u : ℕ} (ht : t ∈ T) (hl : t < u) : Disjoint (B t) (B u) := by
    refine disjoint_left.mpr ?_
    intro x hxt hxu
    obtain ⟨j, hj⟩ := M.progress hl (h t ht)
    obtain ⟨i, _, hm⟩ := exists_max_image univ (fun i => M.V u i - M.V t i) ⟨j, mem_univ _⟩
    have hi : 0 < M.V u i - M.V t i := (sub_pos.mpr hj).trans_le (hm j (mem_univ _))
    have hlt := (M.bounded u t i (x i) (fun j _ => hm j (mem_univ j))).trans_lt
      (mul_lt_of_lt_one_left hi M.disc)
    rw [← heval u x hxu i, ← heval t x hxt i] at hlt
    exact lt_irrefl _ hlt
  have hd : (T : Set ℕ).PairwiseDisjoint B := by
    intro t ht u hu hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact apart ht hlt
    · exact (apart hu hlt).symm
  calc
    _ = ∑ t ∈ T, (B t).card := by
      refine sum_congr rfl fun t _ => ?_
      dsimp only [B]
      rw [card_image_of_injective _ (hinj t), card_powerset]
    _ = (T.biUnion B).card := (card_biUnion hd).symm
    _ ≤ (univ : Finset (Strategy n)).card := card_le_card (subset_univ _)
    _ = 2 ^ n := by simp [Strategy, Fintype.card_fun]

end Howard.Trace

/-! ## Exponential moments on a binary cube -/

namespace Howard

open Finset
open scoped Classical

private lemma cube_pair_exp (a b m c t : ℝ) (hc : 0 ≤ c) (hab : |a - b| ≤ c) :
    Real.exp (t * (a - m)) + Real.exp (t * (b - m)) ≤
      (2 * Real.exp (t ^ 2 * c ^ 2 / 2)) * Real.exp (t * ((a + b) / 2 - m)) := by
  let u := t * ((a - b) / 2)
  let z := t * ((a + b) / 2 - m)
  have hu : u ^ 2 ≤ t ^ 2 * c ^ 2 := by
    unfold u
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    obtain ⟨hl, hr⟩ := abs_le.mp hab
    exact sq_le_sq' (by linarith) (by linarith)
  have he : Real.cosh u ≤ Real.exp (t ^ 2 * c ^ 2 / 2) :=
    (Real.cosh_le_exp_half_sq u).trans (Real.exp_le_exp.mpr (by linarith))
  calc
    _ = (2 * Real.cosh u) * Real.exp z := by
      rw [show t * (a - m) = u + z by unfold u z; ring,
          show t * (b - m) = -u + z by unfold u z; ring,
          Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) (Real.exp_pos z).le

private def cubeExtend {ι : Type} (b : Bool) (x : ι → Bool) : Option ι → Bool :=
  fun j => Option.casesOn j b x

private lemma cube_sum_extend {ι : Type} [Fintype ι] [Fintype (Option ι → Bool)]
    (f : (Option ι → Bool) → ℝ) :
    (∑ x, f x) = ∑ x : ι → Bool, (f (cubeExtend true x) + f (cubeExtend false x)) := by
  let e : (Option ι → Bool) ≃ Bool × (ι → Bool) :=
    Equiv.piOptionEquivProd (β := fun _ : Option ι => Bool)
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  rfl

private def CubeMGFBound (c t : ℝ) (ι : Type) [Fintype ι] : Prop :=
  ∀ [Fintype (ι → Bool)] (f : (ι → Bool) → ℝ),
    (∀ (i : ι) (x y : ι → Bool), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c) →
    (∑ x : ι → Bool, Real.exp
      (t * (f x - (∑ y : ι → Bool, f y) / (2 : ℝ) ^ Fintype.card ι))) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * t ^ 2 * c ^ 2 / 2)

private lemma cube_mgf_equiv {c t : ℝ} {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (ih : CubeMGFBound c t α) : CubeMGFBound c t β := by
  intro _ f hf
  let E : (α → Bool) ≃ (β → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hb : ∀ (i : α) (x y : α → Bool), (∀ j, j ≠ i → x j = y j) →
      |f (E x) - f (E y)| ≤ c := by
    intro i x y hxy
    apply hf (e i)
    intro j hj
    exact hxy (e.symm j) (fun h => hj (e.symm_apply_eq.mp h))
  have h := ih (fun x => f (E x)) hb
  rw [E.sum_comp f, Fintype.card_congr e] at h
  rw [← E.sum_comp (fun x => Real.exp
    (t * (f x - (∑ y : β → Bool, f y) / (2 : ℝ) ^ Fintype.card β)))]
  exact h

private lemma cube_mgf_option {c t : ℝ} (hc : 0 ≤ c) {ι : Type} [Fintype ι]
    (ih : CubeMGFBound c t ι) : CubeMGFBound c t (Option ι) := by
  intro _ f hf
  let g : (ι → Bool) → ℝ := fun x =>
    (f (cubeExtend true x) + f (cubeExtend false x)) / 2
  have hg : ∀ (i : ι) (x y : ι → Bool), (∀ j, j ≠ i → x j = y j) →
      |g x - g y| ≤ c := by
    intro i x y hxy
    have hs (b : Bool) : |f (cubeExtend b x) - f (cubeExtend b y)| ≤ c := by
      apply hf (some i)
      intro j hj
      cases j with
      | none => rfl
      | some j => exact hxy j fun h => hj (congrArg some h)
    obtain ⟨ht₁, ht₂⟩ := abs_le.mp (hs true)
    obtain ⟨hf₁, hf₂⟩ := abs_le.mp (hs false)
    unfold g
    apply abs_le.mpr
    constructor <;> linarith
  let n := Fintype.card ι
  let m := (∑ x, g x) / (2 : ℝ) ^ n
  have hm : (∑ y, f y) / (2 : ℝ) ^ Fintype.card (Option ι) = m := by
    unfold m n g
    rw [cube_sum_extend, Fintype.card_option, pow_succ, ← Finset.sum_div]
    rw [div_div, mul_comm (2 : ℝ)]
  rw [hm, cube_sum_extend, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  let K := 2 * Real.exp (t ^ 2 * c ^ 2 / 2)
  calc
    _ ≤ ∑ x, K * Real.exp (t * (g x - m)) := by
      refine Finset.sum_le_sum fun x _ => cube_pair_exp _ _ m c t hc ?_
      apply hf none
      intro j hj
      cases j with
      | none => exact (hj rfl).elim
      | some _ => rfl
    _ = K * ∑ x, Real.exp (t * (g x - m)) := (Finset.mul_sum _ _ _).symm
    _ ≤ K * ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 * c ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (ih g hg) (by unfold K; positivity)
    _ = _ := by
      change K * _ = (2 : ℝ) ^ (n + 1) *
        Real.exp (((n : ℝ) + 1) * t ^ 2 * c ^ 2 / 2)
      rw [show ((n : ℝ) + 1) * t ^ 2 * c ^ 2 / 2 =
        t ^ 2 * c ^ 2 / 2 + (n : ℝ) * t ^ 2 * c ^ 2 / 2 by ring,
        Real.exp_add, pow_succ]
      unfold K
      ring

/-- Exponential moment bound for a function with bounded changes along cube edges. -/
lemma cubeMGF {ι : Type} [Fintype ι] (f : (ι → Bool) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (i : ι) (x y : ι → Bool), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c)
    (t : ℝ) :
    (∑ x : ι → Bool, Real.exp
      (t * (f x - (∑ y : ι → Bool, f y) / (2 : ℝ) ^ Fintype.card ι))) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * t ^ 2 * c ^ 2 / 2) := by
  have hb : CubeMGFBound c t ι := by
    refine Fintype.induction_empty_option (P := CubeMGFBound c t) ?_ ?_ ?_ ι
    · intro α β _ e ih _ g hg
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      exact cube_mgf_equiv e ih g hg
    · intro _ g _
      simp
    · intro α _ ih _ g hg
      exact cube_mgf_option hc ih g hg
  exact hb f h

end Howard

/-! ## Shattered sets of linear forms -/

namespace Howard

open Finset

/-- Extend a vector by zero outside its designated coordinates. -/
private noncomputable def signEmbed {ι : Type*} [DecidableEq ι] (u : Finset ι) :
    (u → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if h : i ∈ u then x ⟨i, h⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ u <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ u <;> simp [hi]

private lemma signEmbed_apply {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (x : u → ℝ) (i : ι) (hi : i ∈ u) : signEmbed u x i = x ⟨i, hi⟩ := by
  change (if h : i ∈ u then x ⟨i, h⟩ else 0) = _
  rw [dif_pos hi]

/-- A nonzero linear relation cannot hold on a point whose image agrees
with the strict signs of all of its nonzero coefficients. -/
private lemma strictSignIndependent {ι κ : Type*} [Fintype ι]
    (G : ι → (κ → ℝ) →ₗ[ℝ] ℝ)
    (hs : ∀ c : ι → ℝ, ∃ x : κ → ℝ, ∀ i,
      (0 < c i → 0 < G i x) ∧ (c i < 0 → G i x < 0)) :
    LinearIndependent ℝ G := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  obtain ⟨x, hx⟩ := hs c
  have hz : (∑ j, c j * G j x) = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] using DFunLike.congr_fun hc x
  have hpos (j : ι) (hj : c j ≠ 0) : 0 < c j * G j x := by
    rcases lt_or_gt_of_ne hj with h | h
    · exact mul_pos_of_neg_of_neg h ((hx j).2 h)
    · exact mul_pos h ((hx j).1 h)
  by_contra hi
  have hlt : 0 < ∑ j, c j * G j x := by
    refine sum_pos' ?_ ⟨i, mem_univ i, hpos i hi⟩
    intro j _
    by_cases hj : c j = 0
    · simp [hj]
    · exact (hpos j hj).le
  exact hlt.ne' hz

private def positiveSet {ι : Type*} [Fintype ι] (σ : ι → Bool) : Finset ι :=
  univ.filter fun i => σ i = true

private lemma positiveSet_injective {ι : Type*} [Fintype ι] :
    Function.Injective (positiveSet (ι := ι)) := by
  intro σ τ h
  funext i
  apply Bool.eq_iff_iff.mpr
  have he : i ∈ positiveSet σ ↔ i ∈ positiveSet τ := by rw [h]
  simpa only [positiveSet, mem_filter, mem_univ, true_and] using he

/-- On a shattered collection, restrict the forms to the union of their supports.
All strict sign choices remain attainable, forcing independence in this dual space. -/
private lemma shatteredRank {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (F : ι → (κ → ℝ) →ₗ[ℝ] ℝ) (S : ι → Finset κ)
    (hS : ∀ i x, (∀ j ∈ S i, x j = 0) → F i x = 0) (A : Finset (ι → Bool))
    (hA : ∀ σ ∈ A, ∃ x : κ → ℝ, ∀ i,
      (σ i = true → 0 < F i x) ∧ (σ i = false → F i x < 0))
    (u : Finset ι) (hu : (A.image positiveSet).Shatters u) :
    u.card ≤ (u.biUnion S).card := by
  let J := u.biUnion S
  let G : u → (J → ℝ) →ₗ[ℝ] ℝ := fun i => (F i.val).comp (signEmbed J)
  have hG (i : u) (x : κ → ℝ) : G i (fun j : J => x j.val) = F i.val x := by
    apply sub_eq_zero.mp
    change F i.val (signEmbed J (fun j : J => x j.val)) - F i.val x = 0
    rw [← map_sub]
    apply hS
    intro j hj
    have hj' : j ∈ J := mem_biUnion.mpr ⟨i.val, i.property, hj⟩
    rw [Pi.sub_apply, signEmbed_apply J _ j hj', sub_self]
  have hind : LinearIndependent ℝ G := by
    apply strictSignIndependent
    intro c
    obtain ⟨P, hP, hT⟩ := hu (filter_subset (fun i => 0 < signEmbed u c i) u)
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hP
    obtain ⟨x, hx⟩ := hA σ hσ
    refine ⟨fun j : J => x j.val, ?_⟩
    intro i
    have hsg : σ i.val = true ↔ 0 < c i := by
      have ht : i.val ∈ u ∩ positiveSet σ ↔ i.val ∈ u.filter (fun t => 0 < signEmbed u c t) := by
        rw [hT]
      simpa only [mem_inter, positiveSet, mem_filter, mem_univ, i.property,
        true_and, signEmbed_apply u c i.val i.property] using ht
    rw [hG]
    exact ⟨fun h => (hx i.val).1 (hsg.mpr h),
      fun h => (hx i.val).2 (Bool.eq_false_iff.mpr (fun he => h.not_gt (hsg.mp he)))⟩
  have hd := hind.fintype_card_le_finrank
  rw [Module.finrank_linearMap_self, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hd
  exact hd

theorem signRank {n : ℕ} (F : Fin n × Bool → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (S : Fin n × Bool → Finset (Fin n))
    (hS : ∀ i x, (∀ j ∈ S i, x j = 0) → F i x = 0)
    (A : Finset (Fin n × Bool → Bool))
    (hA : ∀ σ ∈ A, ∃ x : Fin n → ℝ, ∀ i,
      (σ i = true → 0 < F i x) ∧ (σ i = false → F i x < 0)) :
    A.card ≤ (Finset.univ.filter
      (fun u : Finset (Fin n × Bool) => u.card ≤ (u.biUnion S).card)).card := by
  calc
    A.card = (A.image positiveSet).card := (card_image_of_injective A positiveSet_injective).symm
    _ ≤ (A.image positiveSet).shatterer.card := card_le_card_shatterer _
    _ ≤ _ := by
      apply card_le_card
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _, shatteredRank F S hS A hA u (mem_shatterer.mp hu)⟩

end Howard

/-! ## Logarithmic averaging and the Hamming weight identity -/

open Finset Real
open scoped Classical
noncomputable section
namespace Howard

lemma sum_log_bound {ι : Type} {T : Finset ι} (hT : T.Nonempty) (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) {U : ℝ} (hu : ∑ i ∈ T, f i ≤ U) :
    (T.card : ℝ) * log T.card + (∑ i ∈ T, log (f i)) ≤ T.card * log U := by
  have hN : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hT
  have hU : 0 < U := lt_of_lt_of_le (sum_pos (fun i _ => hf i) hT) hu
  let a := U / T.card
  have ha : 0 < a := div_pos hU hN
  have h (i) : log (f i) - log a ≤ f i / a - 1 := by
    rw [← log_div (hf i).ne' ha.ne']
    exact log_le_sub_one_of_pos (div_pos (hf i) ha)
  have H := sum_le_sum (s := T) (fun i _ => h i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib,show (∑ i ∈ T, f i / a) = (∑ i ∈ T, f i) / a by simp [div_eq_mul_inv,sum_mul],sum_const,
    nsmul_eq_mul,mul_one] at H
  have hh : (∑ i ∈ T, f i) / a ≤ T.card := by
    rw [div_le_iff₀ ha,show (T.card : ℝ)*a = U by exact mul_div_cancel₀ U hN.ne']
    exact hu
  rw [show log a = log U - log T.card from log_div hU.ne' hN.ne'] at H
  linarith


variable {ι : Type} [Fintype ι]

def BoundMGF (α : Type) [Fintype α] : Prop :=
  ∀ (f : (α → Bool) → ℝ) (c : ℝ), 0 ≤ c →
    (∀ (i : α) (x y : α → Bool), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c) →
    ∀ t : ℝ, (∑ x : α → Bool, exp (t * (f x -
      (∑ y : α → Bool, f y) / (2:ℝ)^(Fintype.card α)))) ≤
      (2:ℝ)^(Fintype.card α) * exp ((Fintype.card α:ℝ) * t^2 * c^2 / 2)

def miss (b a : Bool) : ℝ := if b = a then 0 else 1

def mismatch (u v : ι → Bool) : ℝ := ∑ i, miss (u i) (v i)

lemma miss_le (x y : Bool) : miss x y ≤ 1 := by unfold miss; split <;> norm_num

lemma miss_nn (x y : Bool) : 0 ≤ miss x y := by unfold miss; split <;> norm_num

lemma mismatch_change (i : ι) (x y z : ι → Bool) (h : ∀ j, j ≠ i → x j = y j) :
    mismatch x z ≤ mismatch y z + 1 := by
  have e : ∑ j, (if j = i then (1:ℝ) else 0) = 1 := by simp
  unfold mismatch
  rw [← e, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hji : j = i
  · rw [if_pos hji]; exact (miss_le _ _).trans (le_add_of_nonneg_left (miss_nn _ _))
  · rw [if_neg hji,h j hji,add_zero]

lemma cube_partition {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Bool) (r : ℝ) :
    (∑ u, exp (r * mismatch u v)) = (1 + exp r) ^ (Fintype.card ι) := by
  let f := fun (i : ι) (b : Bool) => exp (r * miss b (v i))
  have eq (i : ι) : (∑ b, f i b) = 1 + exp r := by
    cases hv : v i <;> simp [f,miss,hv,Fintype.sum_bool,add_comm]
  have hh := Fintype.prod_sum (κ := fun _ : ι => Bool) f
  simp only [eq, prod_const,card_univ] at hh
  rw [hh]
  refine sum_congr rfl fun u _ => ?_
  rw [mismatch, mul_sum, exp_sum]

end Howard
end

/-! ## Rank deficiency from unused coordinates -/

open Finset Real
open scoped Classical
noncomputable section
namespace Howard

variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n × Bool

variable {ι : Type} [Fintype ι]

def onBits (ι : Type) [Fintype ι] : (ι → Bool) ≃ Finset ι where
  toFun x := univ.filter (fun i => x i)
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

lemma onBits_mem (x : ι → Bool) (i : ι) : i ∈ onBits ι x ↔ x i = true := by
  simp [onBits]

lemma rank_lip {S : Row n → Finset (Fin n)} (hs : ∀ i, (S i).card ≤ 3)
    (i : Row n) (x y : Row n → Bool) (h : ∀ j, j ≠ i → x j = y j) :
    |(((onBits _ x).card : ℝ) - ((onBits _ x).biUnion S).card) -
      (((onBits _ y).card : ℝ) - ((onBits _ y).biUnion S).card)| ≤ 4 := by
  have cmp (u v : Row n → Bool) (hv : ∀ j, j ≠ i → u j = v j) :
      ((onBits _ u).card : ℝ) ≤ (onBits _ v).card + (1:ℝ) ∧
      (((onBits _ u).biUnion S).card : ℝ) ≤ ((onBits _ v).biUnion S).card + (3:ℝ) := by
    have hh : onBits _ u ⊆ insert i (onBits _ v) := by
      intro j hj
      rcases eq_or_ne j i with he|he
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr ((onBits_mem _ _).mpr ((hv j he).symm.trans
          ((onBits_mem _ _).mp hj))))
    constructor
    · exact_mod_cast (card_le_card hh).trans (card_insert_le _ _)
    · have hh' := card_le_card (biUnion_subset_biUnion_of_subset_left S hh)
      rw [biUnion_insert] at hh'
      have hh'' := hh'.trans (card_union_le _ _)
      exact_mod_cast (show ((onBits _ u).biUnion S).card ≤
        ((onBits _ v).biUnion S).card + 3 by have := hs i; omega)
  obtain ⟨h1,h2⟩ := cmp x y h
  obtain ⟨h3,h4⟩ := cmp y x (fun j hj => (h j hj).symm)
  rw [abs_le]
  constructor <;> linarith

lemma rows_card (n : ℕ) : Fintype.card (Row n) = 2*n := by
  simp [Row,mul_comm]

lemma subsets_half (n : ℕ) : (∑ u : Finset (Row n), (u.card:ℝ)) =
    (2:ℝ)^(2*n) * n := by
  let e : Finset (Row n) ≃ Finset (Row n) :=
    ⟨fun u => uᶜ,fun u => uᶜ, compl_compl,compl_compl⟩
  have h := Fintype.sum_equiv e (fun u => ((uᶜ).card:ℝ)) (fun u => (u.card:ℝ))
    (fun u => rfl)
  have hh (u : Finset (Row n)) : ((uᶜ).card:ℝ) = (2:ℝ)*n - u.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ u),rows_card]
    push_cast
    rfl
  simp only [hh, sum_sub_distrib, sum_const, card_univ, Fintype.card_finset, rows_card,
    nsmul_eq_mul, Nat.cast_pow,Nat.cast_ofNat] at h
  linarith

end Howard
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard

variable {n : ℕ}

def touches (S : Row n → Finset (Fin n)) (j : Fin n) : Finset (Row n) :=
  univ.filter (fun i => j ∈ S i)

lemma degree_sum (S : Row n → Finset (Fin n)) (hs : ∀ i, (S i).card ≤ 3) :
    (∑ j : Fin n, ((touches S j).card:ℝ)) ≤ 6 * (n:ℝ) := by
  calc
    _ = ∑ j : Fin n, ∑ i : Row n, if j ∈ S i then (1:ℝ) else 0 := by
      simp [sum_boole,touches]
    _ = ∑ i : Row n, ((S i).card:ℝ) := by
      rw [sum_comm]
      simp [sum_boole]
    _ ≤ ∑ _i : Row n, (3:ℝ) := sum_le_sum fun i _ => by exact_mod_cast hs i
    _ = _ := by simp only [sum_const, card_univ,rows_card,nsmul_eq_mul]; push_cast; ring

lemma missing_vertex (S : Row n → Finset (Fin n)) (j : Fin n) :
    (∑ u : Finset (Row n), if j ∉ u.biUnion S then (1:ℝ) else 0) =
    (2:ℝ)^(2*n) * (1/2:ℝ)^(touches S j).card := by
  have h : (univ.filter fun u : Finset (Row n) => j ∉ u.biUnion S) =
      (touches S j)ᶜ.powerset := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, not_exists, not_and,
      mem_powerset, subset_iff,mem_compl,touches]
  rw [sum_boole,h,card_powerset,card_compl]
  have hm := card_le_univ (touches S j)
  rw [← rows_card, Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,← div_eq_mul_inv,
    eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hm]

lemma degree_saving (k : ℕ) : (7-(k:ℝ))/128 ≤ (1/2:ℝ)^k := by
  by_cases h : k ≤ 6
  · interval_cases k <;> norm_num
  have hk : (7:ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
  exact le_trans (by linarith : (7-(k:ℝ))/128 ≤ 0) (by positivity)

end Howard
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard

variable {n : ℕ}

lemma rank_mean (S : Row n → Finset (Fin n)) (hs : ∀ i, (S i).card ≤ 3) :
    (n:ℝ) / 128 ≤
      (∑ u : Finset (Row n), ((u.card:ℝ) - (u.biUnion S).card)) / (2:ℝ)^(2*n) := by
  have he (u : Finset (Row n)) : (∑ j, if j ∉ u.biUnion S then (1:ℝ) else 0) =
      (n:ℝ) - (u.biUnion S).card := by
    have h : (univ.filter (fun j => j ∉ u.biUnion S)) = (u.biUnion S)ᶜ := by ext; simp
    rw [sum_boole,h,card_compl,Nat.cast_sub (card_le_univ _),Fintype.card_fin]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (∑ j : Fin n, ((7 - ((touches S j).card:ℝ))/128)) * (2:ℝ)^(2*n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← sum_div, sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith [degree_sum S hs]
    _ ≤ ∑ j : Fin n, (2:ℝ)^(2*n) * (1/2:ℝ)^(touches S j).card := by
      rw [mul_comm, mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (degree_saving _) (by positivity)
    _ = _ := by
      simp_rw [← missing_vertex S]
      rw [sum_comm]
      simp only [he, sum_sub_distrib, subsets_half, sum_const, card_univ,
        Fintype.card_finset, rows_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end Howard
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard

variable {n : ℕ}

lemma mgf_via {ι β : Type} [Fintype ι] [Fintype β] (mgf : BoundMGF ι)
    (e : (ι → Bool) ≃ β) (f : β → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (i : ι) (x y : ι → Bool), (∀ j, j ≠ i → x j = y j) →
      |f (e x) - f (e y)| ≤ c) (t : ℝ) :
    (∑ x : β, exp (t * (f x - (∑ y : β, f y) / (2:ℝ)^(Fintype.card ι)))) ≤
    (2:ℝ)^(Fintype.card ι) * exp ((Fintype.card ι:ℝ) * t^2 * c^2 / 2) := by
  have hu := mgf (fun x => f (e x)) c hc h t
  have he := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  simp_rw [he] at hu
  exact le_trans (le_of_eq (Fintype.sum_equiv e.symm _ _ (fun i => by simp))) hu
end Howard
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard

variable {n : ℕ}

lemma rank_tail (mgf : BoundMGF (Row n))
    (S : Row n → Finset (Fin n)) (hs : ∀ i, (S i).card ≤ 3) :
    ((univ.filter (fun u : Finset (Row n) => u.card ≤ (u.biUnion S).card)).card:ℝ)
      ≤ (2:ℝ)^(2*n) * exp (-(n:ℝ)/1048576) := by
  let f := fun u : Finset (Row n) => (u.card:ℝ) - (u.biUnion S).card
  let μ := (∑ u, f u) / (2:ℝ)^(2*n)
  let t : ℝ := -1/4096
  have hμ : (n:ℝ)/128 ≤ μ := rank_mean S hs
  have h : (∑ u, exp (t * (f u - μ))) ≤ (2:ℝ)^(2*n) * exp ((n:ℝ)/1048576) := by
    have gm := mgf_via mgf (onBits (Row n)) f 4 (by norm_num) (rank_lip hs) t
    rw [rows_card] at gm
    have hb : (((2*n:ℕ):ℝ)) * t^2 * 4^2 / 2 = (n:ℝ)/1048576 := by
      unfold t; push_cast; ring
    rw [hb] at gm
    exact gm
  apply le_of_mul_le_mul_right _ (exp_pos ((n:ℝ)/524288))
  rw [mul_assoc ((2:ℝ)^(2*n)), ← exp_add,
    show -(n:ℝ)/1048576 + n/524288 = n/1048576 by ring]
  apply le_trans _ h
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro u hu
    have hf : f u ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr (mem_filter.mp hu).2)
    apply exp_le_exp.mpr
    unfold t
    linarith
  · intros; exact (exp_pos _).le

end Howard
end

/-! ## The upper bound for the weighted sum of feasible signs -/

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

def feasible : Finset (Row n → Bool) :=
  univ.filter (fun σ => ∃ x : Values n, ∀ i : Row n,
    (σ i = true → 0 < M.form i x) ∧ (σ i = false → M.form i x < 0))

def rangeCols (i : Row n) :=
  insert i.1 (univ.filter fun j => 0 < M.p i.1 i.2 j)

lemma rangeCols_support (i : Row n) (x : Values n)
    (h : ∀ j ∈ M.rangeCols i, x j = 0) : M.form i x = 0 := by
  have hm (j : Fin n) : M.p i.1 i.2 j * x j = 0 := by
    rcases (M.nonneg i.1 i.2 j).eq_or_lt with e|e
    · exact mul_eq_zero.mpr (Or.inl e.symm)
    exact mul_eq_zero.mpr (Or.inr (h j (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,e⟩)))))
  rw [form_apply, h i.1 (mem_insert_self _ _),sum_eq_zero (fun j _ => hm j),mul_zero,sub_zero]

lemma feasible_size (mgf : BoundMGF (Row n))
    (hs : ∀ i a, (univ.filter fun j => 0 < M.p i a j).card ≤ 2) :
    (M.feasible.card:ℝ) ≤ (2:ℝ)^(2*n) * exp (-(n:ℝ)/1048576) := by
  have small (i : Row n) : (M.rangeCols i).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (hs i.1 i.2) 1)
  apply le_trans _ (rank_tail mgf M.rangeCols small)
  exact Nat.cast_le.mpr (signRank M.form M.rangeCols M.rangeCols_support M.feasible
    (fun σ h => (mem_filter.mp h).2))

end Howard.Trace
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

def weighted (σ : Row n → Bool) : ℝ :=
  ∑ η ∈ M.feasible, exp ((-32) * mismatch σ η)

lemma weighted_mass (mgf : BoundMGF (Row n))
    (hs : ∀ i a, (univ.filter fun j => 0 < M.p i a j).card ≤ 2) :
    (∑ σ : Row n → Bool, M.weighted σ) ≤ (2:ℝ)^(2*n) * exp (-(n:ℝ)/2097152) := by
  have he : exp (-32:ℝ) ≤ 1 / 4294967296 := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have h32 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 32
    rw [← exp_nat_mul] at h32
    norm_num at h32
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h32
  have h : (1 + exp (-32 : ℝ)) ^ (2*n) ≤ exp (n/2147483648:ℝ) := by
    calc
      _ ≤ exp (1/4294967296:ℝ) ^ (2*n) :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1/4294967296:ℝ)]) _
      _ = _ := by rw [← exp_nat_mul]; push_cast; congr 1; ring
  unfold weighted
  rw [sum_comm]
  simp_rw [cube_partition,rows_card]
  rw [sum_const, nsmul_eq_mul]
  apply le_trans (mul_le_mul (M.feasible_size mgf hs) h (by positivity) (by positivity))
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])

end Howard.Trace
end

/-! ## Changing from a mixed reading to the injective shifted reading -/

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

def shiftedRead (m : Strategy n) (t : ℕ) : Strategy n :=
  fun i => if m i then decide (M.moving (t+1) i) else M.P (t+1) i

lemma shifted_inj (m : Strategy n) (T : Finset ℕ)
    (h : ∀ t ∈ T, M.P (t+2) ≠ M.P (t+1)) :
    Set.InjOn (M.shiftedRead m) (↑T) := by
  have ne (t u : ℕ) (ht : t ∈ T) (hl : t < u) : M.shiftedRead m t ≠ M.shiftedRead m u := by
    obtain ⟨i,hm,hp,hu⟩ := M.witness (Nat.succ_lt_succ hl) (h t ht)
    intro he
    have hi := congrFun he i
    cases hi' : m i <;> simp [shiftedRead,hi',hm,hu,hp.symm] at hi
  intro t ht u hu he
  rcases lt_trichotomy t u with h1|h1|h1
  · exact (ne _ _ ht h1 he).elim
  · exact h1
  · exact (ne _ _ hu h1 he.symm).elim

def tax (t : ℕ) (i : Fin n) : ℝ :=
  (if M.tie t i then 1 else 0) + miss (decide (M.moving t i)) (decide (M.moving (t+1) i))

def toll (t : ℕ) : ℝ := ∑ i, M.tax t i

lemma tax_nonneg (t : ℕ) (i : Fin n) : 0 ≤ M.tax t i := by
  exact add_nonneg (by split <;> norm_num) (miss_nn _ _)

lemma toll_formula (t : ℕ) :
    M.toll t = ((univ.filter (M.tie t)).card : ℝ) + 2 * (M.settled t).card +
      (((M.moves (t+1)).card:ℝ) - (M.moves t).card) := by
  have he (i : Fin n) : M.tax t i =
      (if M.tie t i then (1:ℝ) else 0) + 2 * (if i ∈ M.settled t then 1 else 0) +
        ((if i ∈ M.moves (t+1) then 1 else 0) - (if i ∈ M.moves t then 1 else 0)) := by
    unfold tax
    by_cases ht : M.moving t i <;> by_cases hu : M.moving (t+1) i <;>
      simp [miss,settled,ht,hu] <;> ring
  unfold toll
  simp_rw [he]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    univ_inter]

end Howard.Trace
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

def penalty (m w : Strategy n) (t : ℕ) (i : Fin n) : ℝ :=
  miss (w i) (M.shiftedRead m t i) + M.tax t i

lemma penalty_nonneg (m w : Strategy n) (t : ℕ) (i : Fin n) :
    0 ≤ M.penalty m w t i := add_nonneg (miss_nn _ _) (M.tax_nonneg t i)

lemma low_penalty (m w : Strategy n) (t : ℕ) (i : Fin n)
    (h : M.penalty m w t i < 1) : ¬ M.tie t i ∧ M.mixed m t i = w i := by
  have nn := miss_nn (w i) (M.shiftedRead m t i)
  have nm := miss_nn (decide (M.moving t i)) (decide (M.moving (t+1) i))
  have nt : ¬ M.tie t i := by
    intro ht
    unfold penalty tax at h
    rw [if_pos ht] at h
    linarith
  have hw : w i = M.shiftedRead m t i := by
    by_contra hw
    have h0 := M.tax_nonneg t i
    unfold penalty at h
    rw [show miss (w i) (M.shiftedRead m t i) = 1 from if_neg hw] at h
    linarith
  have hm : decide (M.moving t i) = decide (M.moving (t+1) i) := by
    by_contra hm
    unfold penalty tax at h
    rw [if_neg nt, show miss (decide (M.moving t i)) (decide (M.moving (t+1) i)) = 1
      from if_neg hm] at h
    linarith
  exact ⟨nt,by rw [hw]; simp only [mixed, shiftedRead,hm]⟩

def nearCost (m w : Strategy n) (t : ℕ) : ℝ :=
  mismatch w (M.shiftedRead m t) + M.toll t

lemma penalty_sum (m w : Strategy n) (t : ℕ) :
    ∑ i, M.penalty m w t i = M.nearCost m w t := by
  simp only [penalty, sum_add_distrib,nearCost,mismatch,toll]

def flipWord (w : Strategy n) : Strategy n := fun i => !(w i)

lemma flip_sum (f : Strategy n → ℝ) : (∑ w, f (flipWord w)) = ∑ w, f w := by
  have h : Function.Involutive (flipWord (n := n)) := by
    intro x
    funext i
    exact Bool.not_not _
  exact Fintype.sum_equiv h.toPerm _ _ (fun _ => rfl)

end Howard.Trace
end

/-! ## A lower bound from complementary readings -/

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

lemma pair_weight (m w : Strategy n) (t u : ℕ) :
    exp (-64 * (M.nearCost m w t + M.nearCost m (flipWord w) u)) ≤
      M.weighted (pairedTarget m w) := by
  obtain ⟨z,hz,he⟩ := M.pairedSigns m w t u
  let σ : Row n → Bool := fun e => decide (0 < M.form e z)
  have hσ : σ ∈ M.feasible := by
    refine mem_filter.mpr ⟨mem_univ _, z, ?_⟩
    intro e
    constructor
    · exact of_decide_eq_true
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false h)) (hz e)
  have hm (i : Fin n) (a : Bool) :
      miss (pairedTarget m w (i,a)) (σ (i,a)) ≤
        M.penalty m w t i + M.penalty m (flipWord w) u i := by
    have ht := M.penalty_nonneg m w t i
    have hu := M.penalty_nonneg m (flipWord w) u i
    by_cases hl : 1 ≤ M.penalty m w t i + M.penalty m (flipWord w) u i
    · exact (miss_le _ _).trans hl
    obtain ⟨nt,et⟩ := M.low_penalty m w t i (by linarith)
    obtain ⟨nu,eu⟩ := M.low_penalty m (flipWord w) u i (by linarith)
    have hh : pairedTarget m w (i,a) = σ (i,a) := by
      apply Bool.eq_iff_iff.mpr
      simp only [σ,decide_eq_true_eq]
      exact (he i nt nu et eu a).symm
    rw [miss,if_pos hh]
    exact add_nonneg ht hu
  have hd : mismatch (pairedTarget m w) σ ≤
      2 * (M.nearCost m w t + M.nearCost m (flipWord w) u) := by
    rw [mismatch, Fintype.sum_prod_type, ← penalty_sum, ← penalty_sum, ← sum_add_distrib,
      mul_sum]
    apply sum_le_sum
    intro i _
    rw [Fintype.sum_bool]
    linarith [hm i true,hm i false]
  apply le_trans _ (single_le_sum
    (f := fun η => exp (-32 * mismatch (pairedTarget m w) η))
    (fun _ _ => (exp_pos _).le) hσ)
  apply exp_le_exp.mpr
  linarith

end Howard.Trace
end

/-! ## Least cost and its mean over the cube -/

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

variable {T : Finset ℕ}

def nearest (hT : T.Nonempty) (m w : Strategy n) : ℝ :=
  T.inf' hT (M.nearCost m w)

lemma near_sample (hT : T.Nonempty) (m : Strategy n) (t : ℕ) (ht : t ∈ T) :
    M.nearest hT m (M.shiftedRead m t) ≤ M.toll t := by
  apply le_trans (inf'_le (M.nearCost m (M.shiftedRead m t)) ht)
  simp [nearCost,mismatch,miss]

lemma near_edge (hT : T.Nonempty) (m : Strategy n) (i : Fin n) (x y : Strategy n)
    (h : ∀ j, j ≠ i → x j = y j) :
    |M.nearest hT m x - M.nearest hT m y| ≤ 1 := by
  have le (v w : Strategy n) (hw : ∀ j, j ≠ i → v j = w j) :
      M.nearest hT m v ≤ M.nearest hT m w + 1 := by
    obtain ⟨u,hu,he⟩ := exists_mem_eq_inf' hT (M.nearCost m w)
    unfold nearest
    rw [he]
    apply le_trans (inf'_le _ hu)
    unfold nearCost
    linarith [mismatch_change i v w (M.shiftedRead m u) hw]
  rw [abs_le]
  constructor <;> linarith [le x y h, le y x (fun j hj => (h j hj).symm)]

lemma near_weight (hT : T.Nonempty) (m w : Strategy n) :
    exp (-64 * (M.nearest hT m w + M.nearest hT m (flipWord w))) ≤
      M.weighted (pairedTarget m w) := by
  obtain ⟨t,_,he⟩ := exists_mem_eq_inf' hT (M.nearCost m w)
  obtain ⟨u,_,he'⟩ := exists_mem_eq_inf' hT (M.nearCost m (flipWord w))
  unfold nearest
  rw [he,he']
  exact M.pair_weight m w t u

def avgNear (hT : T.Nonempty) (m : Strategy n) :=
  (∑ w : Strategy n, M.nearest hT m w) / (2:ℝ)^n

lemma near_exp (hT : T.Nonempty) (m : Strategy n) (s : ℝ) :
    (∑ w : Strategy n, exp (-s * (M.nearest hT m w - M.avgNear hT m))) ≤
      (2:ℝ)^n * exp ((n:ℝ) * s^2 / 2) := by
  have hmg : BoundMGF (Fin n) := cubeMGF
  have h := mgf_via hmg (Equiv.refl (Strategy n)) (M.nearest hT m) 1
    (by norm_num) (M.near_edge hT m) (-s)
  simp only [Fintype.card_fin, Equiv.refl_apply, neg_sq, one_pow, mul_one] at h
  exact h

end Howard.Trace
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

lemma transport_bound (T : Finset ℕ) (hT : T.Nonempty) (m : Strategy n)
    (hh : ∀ t ∈ T, M.P (t+2) ≠ M.P (t+1)) (s : ℝ) (hs : 0 ≤ s) :
    (T.card:ℝ) * s * M.avgNear hT m ≤
      T.card * ((n:ℝ)*log 2 - log T.card + n*s^2/2) + s * ∑ t ∈ T, M.toll t := by
  let g := fun w => exp (-s * (M.nearest hT m w - M.avgNear hT m))
  let f := fun t => exp (-s * (M.toll t - M.avgNear hT m))
  have h : ∑ t ∈ T, f t ≤ (2:ℝ)^n * exp ((n:ℝ)*s^2/2) := by
    calc
      _ ≤ ∑ t ∈ T, g (M.shiftedRead m t) := by
        refine sum_le_sum fun t ht => exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonpos_left (sub_le_sub (M.near_sample hT m t ht) le_rfl)
          (neg_nonpos.mpr hs)
      _ = ∑ w ∈ T.image (M.shiftedRead m), g w := (sum_image (M.shifted_inj m T hh)).symm
      _ ≤ ∑ w, g w := sum_le_univ_sum_of_nonneg (fun w => (exp_pos _).le)
      _ ≤ _ := M.near_exp hT m s
  have hl := sum_log_bound hT f (fun _ => exp_pos _) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp] at hl
  simp only [f,log_exp,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at hl
  linarith

end Howard.Trace
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

lemma prices_total (L : ℕ) (hp : 0 < L)
    (h : ∀ t ∈ range L, M.P (t+1) ≠ M.P t)
    (hh : ∀ t ∈ range L, M.P (t+2) ≠ M.P (t+1)) :
    (∑ t ∈ range L, M.toll t) ≤
      6 * L * ((n:ℝ)*log 2 - log L) + 2 * L + n := by
  have hT : (range L).Nonempty := ⟨0,mem_range.mpr hp⟩
  let a := fun t => (univ.filter (M.tie t)).card
  let b := fun t => (M.settled t).card
  have ht : (∑ t ∈ range L, (2:ℝ)^a t) ≤ 2^n := by
    exact_mod_cast M.tie_mass (range L) h
  have hu : (∑ t ∈ range L, (2:ℝ)^b t) ≤ 2*2^n := by
    exact_mod_cast M.box_mass (range L) hh
  have ha := sum_log_bound hT _ (fun _ => by positivity) ht
  have hb := sum_log_bound hT _ (fun _ => by positivity) hu
  rw [log_mul (by norm_num) (by positivity)] at hb
  simp only [card_range,log_pow,← sum_mul] at ha hb
  have hlog : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have xa : (∑ t ∈ range L, (a t : ℝ)) ≤
      2 * (L:ℝ) * ((n:ℝ)*log 2 - log L) := by
    have hnn : 0 ≤ ∑ t ∈ range L, (a t : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hlog hnn]
  have xb : (∑ t ∈ range L, (b t : ℝ)) ≤
      2 * (L:ℝ) * ((n:ℝ)*log 2 - log L) + L := by
    by_cases hnn : 0 ≤ (∑ t ∈ range L, (b t : ℝ)) - L
    · linarith [mul_le_mul_of_nonneg_left hlog hnn]
    have hna : 0 ≤ ∑ t ∈ range L, (a t : ℝ) := by positivity
    linarith
  have hend : ((M.moves L).card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ (M.moves L))
  simp_rw [toll_formula]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_range_sub (fun t => ((M.moves t).card:ℝ))]
  unfold a at xa
  unfold b at xb
  linarith [Nat.cast_nonneg (α := ℝ) (M.moves 0).card]

end Howard.Trace
end

/-! ## Explicit constants and a contradiction -/

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

lemma near_average (L : ℕ) (hp : 0 < L) (hT : (range L).Nonempty)
    (h : ∀ t ∈ range L, M.P (t+1) ≠ M.P t)
    (hh : ∀ t ∈ range L, M.P (t+2) ≠ M.P (t+1))
    (hn : 18446744073709551616 ≤ (n:ℝ))
    (hl : (n:ℝ) ≤ 2 * (L:ℝ))
    (hd : (n:ℝ) * log 2 - log L ≤ n / 9223372036854775808)
    (m : Strategy n) : M.avgNear hT m ≤ (n:ℝ) / 1073741824 := by
  have hs := M.transport_bound (range L) hT m hh (1/4294967296) (by norm_num)
  rw [card_range] at hs
  have hu := M.prices_total L hp h hh
  have hL : 0 < (L:ℝ) := by exact_mod_cast hp
  have hD := mul_le_mul_of_nonneg_left hd hL.le
  have hN := mul_le_mul_of_nonneg_left hn hL.le
  apply le_of_mul_le_mul_left _ hL
  linarith only [hs,hu,hD,hN,hl,hL]

def sparseRate : ℝ := 2 * exp (-1/18446744073709551616)

lemma sparseRate_bounds :
    3/2 ≤ sparseRate ∧ sparseRate < 2 := by
  unfold sparseRate
  constructor
  · linarith [add_one_le_exp (-1/18446744073709551616:ℝ)]
  · have h : exp (-1/18446744073709551616:ℝ) < 1 :=
      exp_lt_one_iff.mpr (by norm_num)
    linarith

lemma index_range (hn : 18446744073709551616 ≤ (n:ℝ)) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < sparseRate^n ∧ (n:ℝ) ≤ 2 * L ∧
      (n:ℝ) * log 2 - log L ≤ n / 9223372036854775808 := by
  have hb := sparseRate_bounds.1
  have hb' : 0 < sparseRate := by linarith
  have hg : 1 + n * (1/2:ℝ) ≤ sparseRate^n :=
    (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/2) n).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) n)
  have hceil := Nat.le_ceil (sparseRate^n)
  have hceil' := Nat.ceil_lt_add_one (by positivity : 0 ≤ sparseRate^n)
  have hn' : (2:ℕ) ≤ ⌈sparseRate^n⌉₊ := by
    exact_mod_cast (show (2:ℝ) ≤ (⌈sparseRate^n⌉₊:ℝ) by linarith)
  let L := ⌈sparseRate^n⌉₊ - 1
  have hl : 0 < L := by unfold L; omega
  have he : (L:ℝ) + 1 = (⌈sparseRate^n⌉₊:ℝ) := by
    exact_mod_cast (show L + 1 = ⌈sparseRate^n⌉₊ by unfold L; omega)
  refine ⟨L,hl,by linarith,by linarith,?_⟩
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hlog := log_le_log (pow_pos hb' n) (show sparseRate^n ≤ 2 * (L:ℝ) by linarith)
  rw [log_pow, sparseRate, log_mul (by positivity) (exp_pos _).ne', log_exp,
    log_mul (by norm_num) (by positivity)] at hlog
  linarith [log_two_lt_d9]

end Howard.Trace
end

open Finset Real
open scoped Classical
noncomputable section
namespace Howard.Trace
variable {n : ℕ} (M : Trace n)

lemma near_mass (T : Finset ℕ) (hT : T.Nonempty) (m : Strategy n)
    (hμ : M.avgNear hT m ≤ (n:ℝ) / 1073741824) :
    (2:ℝ)^n * exp (-(n:ℝ)/8388608) ≤
      ∑ w : Strategy n, M.weighted (pairedTarget m w) := by
  let Z : ℝ := ∑ w : Strategy n, M.weighted (pairedTarget m w)
  let f := fun w => exp (-64 * (M.nearest hT m w + M.nearest hT m (flipWord w)))
  have hsum : ∑ w, f w ≤ Z := sum_le_sum fun w _ => M.near_weight hT m w
  have hZ : 0 < Z := lt_of_lt_of_le (sum_pos (fun i _ => exp_pos _) univ_nonempty) hsum
  have hl := sum_log_bound univ_nonempty f (fun _ => exp_pos _) hsum
  have card : ((univ : Finset (Strategy n)).card:ℝ) = 2^n := by
    simp [Strategy,Fintype.card_fun]
  simp only [card, f, log_exp, ← mul_sum, sum_add_distrib, flip_sum] at hl
  unfold avgNear at hμ
  rw [div_le_iff₀ (by positivity)] at hμ
  change _ ≤ Z
  apply (Real.log_le_log_iff (by positivity) hZ).mp
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  linarith

lemma impossible (T : Finset ℕ) (hT : T.Nonempty) (hn : 0 < n)
    (hs : ∀ i a, (univ.filter fun j => 0 < M.p i a j).card ≤ 2)
    (hμ : ∀ m, M.avgNear hT m ≤ (n:ℝ) / 1073741824) : False := by
  have h1 : (2:ℝ)^(2*n) * exp (-(n:ℝ)/8388608) ≤
      ∑ σ : Row n → Bool, M.weighted σ := by
    rw [← paired_sum]
    have hab := sum_le_sum (s := univ) fun m _ => M.near_mass T hT m (hμ m)
    rw [sum_const,card_univ,nsmul_eq_mul] at hab
    have card : (Fintype.card (Strategy n):ℝ) = 2^n := by simp [Strategy,Fintype.card_fun]
    rw [card,← mul_assoc,← pow_add,← two_mul] at hab
    exact hab
  have h2 : BoundMGF (Row n) := cubeMGF
  have h3 := le_of_mul_le_mul_left (h1.trans (M.weighted_mass h2 hs))
    (by positivity : 0 < (2:ℝ)^(2*n))
  have h4 := exp_le_exp.mp h3
  linarith [Nat.cast_pos (α := ℝ) |>.mpr hn]

end Howard.Trace
end

theorem Conjectures.AiFoundations.HowardSparseTransitionBase : (
by
  classical
  exact
    ∃ b : ℝ, 1 < b ∧ b < 2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : Fin n → Bool → Fin n → ℝ, (∀ i a j, 0 ≤ p i a j) →
    (∀ i a, (∑ j, p i a j) = 1) →
    (∀ i a, ((Finset.univ : Finset (Fin n)).filter (fun j => 0 < p i a j)).card ≤ 2) →
    ∀ r : Fin n → Bool → ℝ, ∀ d : ℝ, 0 < d → d < 1 →
    ∀ P : ℕ → Fin n → Bool, ∀ V : ℕ → Fin n → ℝ,
    let B := fun (t : ℕ) i a => r i a + d * ∑ j, p i a j * V t j
    (∀ t i, V t i = B t i (P t i)) →
    (∀ t i, P (t+1) i = if B t i (!(P t i)) > V t i then !(P t i) else P t i) →
    ∃ t : ℕ, (t : ℝ) < b^n ∧ P (t+1) = P t
) := by
  classical
  have hr := Howard.Trace.sparseRate_bounds
  refine ⟨Howard.Trace.sparseRate, by linarith [hr.1], hr.2, 18446744073709551616, ?_⟩
  intro n hn p hp hp' hs r d hd hd' P V B hv hstep
  let M : Howard.Trace n := ⟨p, r, d, P, V, hp, hp', hd, hd', hv, hstep⟩
  have hn' : 18446744073709551616 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨L,hl,hlb,hln,hld⟩ := Howard.Trace.index_range hn'
  by_contra h
  have change_at (t : ℕ) (ht : t ≤ L) : M.P (t+1) ≠ M.P t :=
    fun he => h ⟨t,(Nat.cast_le.mpr ht).trans_lt hlb,he⟩
  have hc : ∀ t ∈ Finset.range L, M.P (t+1) ≠ M.P t :=
    fun t ht => change_at t (Finset.mem_range.mp ht).le
  have hc' : ∀ t ∈ Finset.range L, M.P (t+2) ≠ M.P (t+1) :=
    fun t ht => change_at (t+1) (Finset.mem_range.mp ht)
  have hT : (Finset.range L).Nonempty := ⟨0,Finset.mem_range.mpr hl⟩
  exact M.impossible (Finset.range L) hT (by omega) hs
    (M.near_average L hl hT hc hc' hn' hln hld)
