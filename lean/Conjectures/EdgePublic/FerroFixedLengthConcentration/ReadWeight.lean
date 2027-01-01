import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadGap

noncomputable section
namespace FTOD.FLC.Read
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t δ : ℝ}


def cap (t : ℝ) (P : FixedClock.Path l D → ℝ) (p : FixedClock.Path l D) :=
  P p * weight t (net p)

lemma cap_nn {P : FixedClock.Path l D → ℝ} (hp : SafeTilt δ P) (p : FixedClock.Path l D) (t : ℝ) :
    0 ≤ cap t P p := mul_nonneg (hp.1 p) (weight_pos _ _).le

lemma cap_toll {P : FixedClock.Path l D → ℝ} (hp : SafeTilt δ P)
    (hd : δ ≤ 1) (p : FixedClock.Path l D) (i : T D) (t : ℝ) :
    Gap.toll (fun w => cap t P (update p i w)) := by
  intro A B S e
  obtain ⟨u,v,hu⟩ := net_split p i
  have hw : weight t (u * (A * tau l e * B) * v) ≤ 2 * weight t (u * (A*B) * v) := by
    let z := B * v
    have hh : u * (A * tau l e * B) * v =
        u * (A*B) * v * swap (z⁻¹ e.1) (z⁻¹ (FSM.tip e)) := by
      have hx : z * swap (z⁻¹ e.1) (z⁻¹ (FSM.tip e)) = tau l e * z := by
        rw [mul_swap_eq_swap_mul]
        simp [tau,FSM.tau]
      rw [show u * (A*B) * v = (u*A)*z by unfold z;group, mul_assoc (u*A),hx]
      unfold z
      group
    rw [hh]
    exact weight_swap_le _ _ _ _
  have h0 := hp.1 (update p i (A*B,S))
  have h1 := (abs_le.mp (hp.2 p i A B S e)).2
  have ht : P (update p i (A*tau l e*B,insert e S)) ≤ 3 * P (update p i (A*B,S)) := by
    linarith only [h0,h1,mul_le_of_le_one_left h0 hd]
  dsimp only
  rw [cap,cap,hu,hu]
  exact (mul_le_mul ht hw (weight_pos _ _).le (by positivity)).trans_eq (by ring)

lemma expand (i : T D) (F : FixedClock.Path l D → ℝ) (β : ℝ) :
    (∑ p, FLC.law β p * F p) =
    ∑ f : {j : T D // j ≠ i} → W l,
      let p := (funSplitAt i (W l)).symm (zeroW l,f)
      (∏ j ∈ univ.erase i, ker l (dt β D) (p j)) *
      ∑ w, ker l (dt β D) w * F (update p i w) := by
  rw [← (funSplitAt i (W l)).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun f _ => ?_
  let p := (funSplitAt i (W l)).symm (zeroW l,f)
  dsimp only
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have he : (funSplitAt i (W l)).symm (w,f) = update p i w := by
    funext j
    by_cases h : j = i
    · simp [h]
    simp [p,funSplitAt,piSplitAt,h]
  rw [he,FLC.law,← prod_erase_mul _ _ (mem_univ i),update_self,mul_assoc]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

lemma total_cap (P : FixedClock.Path l D → ℝ) (β t : ℝ) :
    (∑ p, ∑ u, FLC.joint β t p u * P p) = ∑ p, FLC.law β p * cap t P p := by
  refine sum_congr rfl fun p _ => ?_
  simp only [FLC.joint,← sum_mul,← Finset.mul_sum,sum_dye,cap]
  ring

lemma cap_bound (hb : 0 < β) (t : ℝ) (hd : δ ≤ 1) (P : FixedClock.Path l D → ℝ)
    (hp : SafeTilt δ P) (z : Slot l D) (F : FixedClock.Path l D → ℝ)
    {η C : ℝ} (hη : 0 ≤ η) (hC : 2664 * (dt β D)^2 + η ≤ C)
    (hf : ∀ p, |F p| ≤ cap t P p)
    (h0 : ∀ p w, Clear z.2 w →
      |F (update p z.1 w) + dt β D * F (update p z.1 (tick z.2 w))| ≤
      η * cap t P (update p z.1 w))
    (h1 : ∀ p, Half z.2 (p z.1) → |F p| ≤ dt β D * cap t P p) :
    |∑ p, FLC.law β p * F p| ≤ C * ∑ p, ∑ u, FLC.joint β t p u * P p := by
  have hs : 0 < dt β D := by unfold dt; positivity
  rw [total_cap,expand z.1,expand z.1 (cap t P),Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun f _ => ?_
  dsimp only
  rw [abs_mul,abs_of_nonneg (prod_nonneg fun j _ => ker_nonneg hs.le _),
    mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => ker_nonneg hs.le _)
  let p := (funSplitAt z.1 (W l)).symm (zeroW l,f)
  have hh : ∀ w, Half z.2 w → |F (update p z.1 w)| ≤
      dt β D * cap t P (update p z.1 w) := fun w hw =>
    h1 _ (by rwa [update_self])
  have h := slice_bound z.2 hs hη (fun w => F (update p z.1 w))
    (fun w => cap t P (update p z.1 w)) (fun _ => cap_nn hp _ t) (fun _ => hf _)
    (cap_toll hp hd p z.1 t) (h0 p) hh
  exact h.trans (mul_le_mul_of_nonneg_right hC (sum_nonneg fun _ _ =>
    mul_nonneg (ker_nonneg hs.le _) (cap_nn hp _ _)))

end FTOD.FLC.Read
