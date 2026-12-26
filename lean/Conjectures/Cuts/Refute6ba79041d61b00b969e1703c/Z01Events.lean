import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Moment
import Mathlib

section PartEvents
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical

variable {E : Type} [Fintype E] {q : E → ℝ} {p r : (E → Bool) → Prop} {a b : ℝ}

structure High (q : E → ℝ) (a : ℝ) (p : (E → Bool) → Prop) : Prop where
  hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1
  prob : probE q (fun ω => if ¬ p ω then 1 else 0) ≤ a

lemma High.map (h : High q a p) (f : ∀ ω, p ω → r ω) : High q a r := by
  refine ⟨h.hq,(probE_mono h.hq ?_).trans h.prob⟩
  intro ω
  by_cases hp : p ω
  · simp [hp,f ω hp]
  · simp only [hp,not_false_eq_true,↓reduceIte]; split <;> norm_num

lemma High.weaken (h : High q a p) (hab : a ≤ b) : High q b p :=
  ⟨h.hq,h.prob.trans hab⟩

lemma High.both (h : High q a p) (k : High q b r) : High q (a+b) (fun ω => p ω ∧ r ω) := by
  refine ⟨h.hq,le_trans ?_ (add_le_add h.prob k.prob)⟩
  rw [←probE_add]
  exact probE_mono h.hq (fun ω => by by_cases hp : p ω <;> by_cases hr : r ω <;> simp [hp,hr])

lemma High.exists (h : High q a p) (ha : a < 1) : ∃ ω, p ω := by
  by_contra hn
  push Not at hn
  have hh := h.prob.trans_lt ha
  simp only [hn, not_false_eq_true, ↓reduceIte,probE_one] at hh
  exact lt_irrefl _ hh

lemma high_true (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ha : 0 ≤ a)
    (hp : ∀ ω, p ω) : High q a p := by
  exact ⟨hq,by simpa [hp,probE] using ha⟩

lemma high_tail (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {f : (E → Bool) → ℝ} {t : ℝ}
    (ht : probE q (fun ω => if t ≤ |f ω| then 1 else 0) ≤ a) :
    High q a (fun ω => |f ω| ≤ t) := by
  refine ⟨hq,(probE_mono hq ?_).trans ht⟩
  intro ω
  by_cases h : |f ω| ≤ t
  · rw [ite_eq_right (not_not.mpr h)];split <;> norm_num
  · simp [h,(le_of_not_ge h)]

lemma high_sum {ι : Type} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {s : Finset ι} {g : ι → ℝ} {P : ι → (E → Bool) → Prop}
    (h : ∀ i ∈ s, High q (g i) (P i)) :
    High q (∑ i ∈ s, g i) (fun ω => ∀ i ∈ s, P i ω) := by
  induction s using Finset.induction_on with
  | empty => exact high_true hq (by simp) (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine ((h i (mem_insert_self ..)).both (ih fun j hj => h j (mem_insert_of_mem hj))).map ?_
    intro ω hω j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hω.1
    · exact hω.2 j hj

lemma high_fin {ι : Type} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (s : Finset ι) {P : ι → (E → Bool) → Prop}
    (h : ∀ i ∈ s, High q a (P i)) :
    High q (s.card * a) (fun ω => ∀ i ∈ s, P i ω) := by
  simpa only [sum_const,nsmul_eq_mul] using high_sum hq (g:=fun _ => a) h

lemma high_all {ι : Type} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {g : ι → ℝ} {P : ι → (E → Bool) → Prop}
    (hs : HasSum g a) (h : ∀ i, High q (g i) (P i)) :
    High q a (fun ω => ∀ i, P i ω) := by
  have hg : ∀ i, 0 ≤ g i := fun i =>
    (probE_nonneg hq (fun _ => by split <;> simp)).trans (h i).prob
  let S := univ.filter (fun ω : E → Bool => ¬∀ i, P i ω)
  have bad (w : ↥S) : ∃ i, ¬P i w.val := not_forall.mp (mem_filter.mp w.prop).2
  let U := univ.image (fun w : ↥S => (bad w).choose)
  have hu : ∑ i ∈ U, g i ≤ a := hs.tsum_eq ▸ hs.summable.sum_le_tsum U (fun i _ => hg i)
  refine ((high_sum hq (s:=U) (P:=P) (g:=g) (fun i _ => h i)).weaken hu).map ?_
  intro ω hω
  by_contra hn
  let w : ↥S := ⟨ω,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  exact (bad w).choose_spec (hω _ (mem_image.mpr ⟨w,mem_univ _,rfl⟩))

lemma high_geom (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {P : ℕ → (E → Bool) → Prop}
    (h : ∀ i, High q (b*(1/100:ℝ)^i) (P i)) :
    High q (b*(100/99)) (fun ω => ∀ i, P i ω) := by
  apply high_all hq _ h
  rw [show (100:ℝ)/99 = (1-1/100)⁻¹ by norm_num]
  exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)).mul_left b

end Shape
end
end PartEvents

section PartWords
/- Aggregate normalized powers of a finite signed Dirichlet polynomial by denominator.
Every word in a fibre uses only letters of any one representative. -/
noncomputable section
namespace Shape
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {r : ℕ}

def num (m : ι → ℕ) {r : ℕ} (a : Fin r → ι) := ∏ i, m (a i)
def row (w : ι → ℝ) {r : ℕ} (a : Fin r → ι) := (∏ i, w (a i)) / r.factorial
def power (m : ι → ℕ) (w : ι → ℝ) (r n : ℕ) :=
  ∑ a : Fin r → ι with num m a = n, row w a
def support (m : ι → ℕ) (r : ℕ) := (univ : Finset (Fin r → ι)).image (num m)

lemma power_zero (w : ι → ℝ) {n : ℕ} (hn : n ∉ support m r) :
    power m w r n = 0 := by
  refine sum_eq_zero fun a ha => ?_
  exact False.elim (hn (mem_image.mpr ⟨a,mem_univ _,(mem_filter.mp ha).2⟩))

lemma power_sum (m : ι → ℕ) (w : ι → ℝ) (r : ℕ) {R : Type} [CommRing R] [Algebra ℝ R]
    (g : ℕ → R) :
    ∑ n ∈ support m r, algebraMap ℝ R (power m w r n) * g n =
      ∑ a : Fin r → ι, algebraMap ℝ R (row w a) * g (num m a) := by
  rw [←sum_fiberwise_of_maps_to (t:=support m r) (g:=num m)
    (fun a ha => mem_image.mpr ⟨a,ha,rfl⟩)]
  refine sum_congr rfl fun n hn => ?_
  rw [power,map_sum,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

lemma power_real (m : ι → ℕ) (w : ι → ℝ) (r : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ support m r, power m w r n * g n =
      ∑ a : Fin r → ι, row w a * g (num m a) := power_sum m w r g

lemma power_complex (m : ι → ℕ) (w : ι → ℝ) (r : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ support m r, (power m w r n:ℂ) * g n =
      ∑ a : Fin r → ι, (row w a:ℂ) * g (num m a) := power_sum m w r g

lemma power_mass (m : ι → ℕ) (w : ι → ℝ) (r : ℕ) :
    (∑ n ∈ support m r, |power m w r n|) ≤ (∑ e, |w e|)^r := by
  calc
    _ ≤ ∑ n ∈ support m r, ∑ a : Fin r → ι with num m a = n, |row w a| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs ..
    _ = ∑ a : Fin r → ι, |row w a| :=
      sum_fiberwise_of_maps_to (g:=num m) (fun a ha => mem_image.mpr ⟨a,ha,rfl⟩) _
    _ ≤ ∑ a : Fin r → ι, ∏ i, |w (a i)| := by
      refine sum_le_sum fun a _ => ?_
      rw [row,abs_div,Finset.abs_prod,abs_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r)
    _ = _ := by
      rw [←Fintype.prod_sum (fun (_ : Fin r) e => |w e|)]
      simp

lemma power_count (m : ι → ℕ) (r n : ℕ)
    (hm : ∀ i, 0 < m i)
    (ha : ∀ (r : ℕ) (a : Fin r → ι) e, m e ∣ num m a → ∃ i, a i = e) :
    ((univ : Finset (Fin r → ι)).filter fun a => num m a = n).card ≤ r.factorial := by
  induction r generalizing n with
  | zero =>
    exact (card_filter_le ..).trans (by simp)
  | succ r ih =>
    let S := (univ : Finset (Fin (r+1) → ι)).filter fun a => num m a = n
    rcases S.eq_empty_or_nonempty with h|⟨b,hb⟩
    · change S.card ≤ _; simp [h]
    have hb' := (mem_filter.mp hb).2
    let T := univ.image b
    have ht (a) (h : a ∈ S) : a 0 ∈ T := by
      have hd : m (a 0) ∣ num m b := by
        rw [hb',←(mem_filter.mp h).2]
        exact dvd_prod_of_mem _ (mem_univ _)
      obtain ⟨i,hi⟩ := ha _ _ _ hd
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
    have hsub (e : ι) : (S.filter (fun a => a 0 = e)).card ≤ r.factorial := by
      refine le_trans ?_ (ih (n / m e))
      apply card_le_card_of_injOn (fun a i => a (Fin.succ i))
      · intro a ha
        obtain ⟨hs,he⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have h : (∏ i, m (a i)) = n := (mem_filter.mp hs).2
        rw [Fin.prod_univ_succ,he] at h
        rw [←h,Nat.mul_div_cancel_left _ (hm e)];rfl
      · intro a ha b hb eq
        funext i
        refine Fin.cases ?_ (fun j => congrFun eq j) i
        exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have hs : S.card = ∑ e ∈ T, (S.filter (fun a => a 0 = e)).card := by
      simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
        (sum_fiberwise_of_maps_to (s:=S) (g:=fun a => a 0) ht (fun _ => (1:ℕ))).symm
    have ht' : T.card ≤ r+1 := card_image_le.trans (by simp)
    rw [Nat.factorial_succ]
    exact hs.le.trans ((sum_le_sum (fun e _ => hsub e)).trans (by
      rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ht'))

lemma power_bound {w : ι → ℝ} {Q : ℝ} (hq : 0 ≤ Q) (hw : ∀ e, |w e| ≤ Q)
    (hm : ∀ i, 0 < m i)
    (ha : ∀ (r : ℕ) (a : Fin r → ι) e, m e ∣ num m a → ∃ i, a i = e) (r n : ℕ) :
    |power m w r n| ≤ Q^r := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _a ∈ (univ : Finset (Fin r → ι)).filter (fun a => num m a = n),
        Q^r / (r.factorial:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      rw [row,abs_div,Finset.abs_prod,abs_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right ((prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun i _ => hw (a i))).trans_eq (by simp)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hp : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (power_count m r n hm ha))
        (by positivity)).trans_eq (mul_div_cancel₀ _ hp.ne')

end Shape
end
end PartWords

section PartVaughan
/-! Finite Dirichlet convolution identity with both long variables separated
from the origin. -/

noncomputable section
namespace Endpoint
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def low (W : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ≤ W then (μ n:ℂ) else 0, by simp⟩

def high (W : ℕ) : ArithmeticFunction ℂ := (μ:ArithmeticFunction ℂ) - low W

def zetaA := (ζ:ArithmeticFunction ℂ)

lemma vaughan (W : ℕ) :
    (μ:ArithmeticFunction ℂ) =
    low W + low W - (low W * low W) * zetaA + high W * (high W * zetaA) := by
  have he : (μ:ArithmeticFunction ℂ) * zetaA = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  unfold high
  linear_combination ((2:ArithmeticFunction ℂ) * low W - (μ:ArithmeticFunction ℂ)) * he

lemma mu_norm (n : ℕ) : ‖(μ n:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

lemma zetaA_of_pos {n : ℕ} (hn : 1 ≤ n) : zetaA n = 1 := by
  simp [zetaA, ArithmeticFunction.zeta_apply, Nat.ne_of_gt hn]

lemma low_eq {n W : ℕ} (hn : W < n) : low W n = 0 := by simp [low, hn.not_ge]

lemma high_eq {n W : ℕ} (hn : n ≤ W) : high W n = 0 := by
  change (μ n:ℂ) - (if n ≤ W then (μ n:ℂ) else 0) = 0
  rw [if_pos hn, sub_self]

lemma low_norm (W n : ℕ) : ‖low W n‖ ≤ 1 := by
  simp only [low, ArithmeticFunction.coe_mk]
  split
  · exact mu_norm _
  · simp

lemma high_norm (W n : ℕ) : ‖high W n‖ ≤ 1 := by
  by_cases hn : n ≤ W
  · rw [high_eq hn,norm_zero]; exact zero_le_one
  · unfold high
    rw [sub_apply, low_eq (lt_of_not_ge hn), sub_zero,
      ArithmeticFunction.intCoe_apply]
    exact mu_norm _

lemma zetaA_norm (n : ℕ) : ‖zetaA n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  · simp [zetaA_of_pos h]

lemma conv_norm {a b : ArithmeticFunction ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (n : ℕ) :
    ‖(a*b) n‖ ≤ (n.divisors.card:ℝ) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => a i * b j)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul]; exact (mul_le_mul (ha _) (hb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

lemma low_support {n W : ℕ} (h : (low W * low W) n ≠ 0) : n ≤ W^2 := by
  by_contra hl
  apply h
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1 : W < p.1
  · rw [low_eq h1,zero_mul]
  have h2 : W < p.2 := by
    by_contra! hle
    exact hl (by rw [← he, sq]; gcongr; exact le_of_not_gt h1)
  rw [low_eq h2, mul_zero]

lemma high_support {n W : ℕ} (h : (high W * zetaA) n ≠ 0) : W < n := by
  by_contra! hl
  apply h
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have hd := Nat.fst_mem_divisors_of_mem_antidiagonal hp
  rw [high_eq ((Nat.divisor_le hd).trans hl), zero_mul]

def bil (N : ℕ) (s : Finset ℕ) (a b : ℕ → ℂ) (z : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, if u*v ∈ s then a u * b v * z (u*v) else 0

lemma conv_bil {N : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 N)
    (a b : ArithmeticFunction ℂ) (z : ℕ → ℂ) :
    (∑ n ∈ s, (a*b) n * z n) = bil N s a b z := by
  let t := Icc 1 N
  have hprod (n : ℕ) (hn : n ∈ s) :
      n.divisorsAntidiagonal = (t ×ˢ t).filter (fun p => p.1*p.2 = n) := by
    have hnn := mem_Icc.mp (hs hn)
    ext p
    rw [mem_filter, mem_product, Nat.mem_divisorsAntidiagonal]
    constructor
    · intro h
      have h1 := Nat.fst_mem_divisors_of_mem_antidiagonal
        (Nat.mem_divisorsAntidiagonal.mpr h)
      have h2 := Nat.snd_mem_divisors_of_mem_antidiagonal
        (Nat.mem_divisorsAntidiagonal.mpr h)
      exact ⟨⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1, (Nat.divisor_le h1).trans hnn.2⟩,
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h2, (Nat.divisor_le h2).trans hnn.2⟩⟩, h.1⟩
    · exact fun h => ⟨h.2, by omega⟩
  calc
    _ = ∑ n ∈ s, ∑ p ∈ t ×ˢ t, if p.1*p.2 = n then a p.1 * b p.2 * z n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.mul_apply, hprod n hn, sum_mul,sum_filter]
    _ = _ := by
      rw [sum_comm, sum_product]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp

lemma split_mobius {N W : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 N)
    (hW : ∀ n ∈ s, W < n) (z : ℕ → ℂ) :
    (∑ n ∈ s, (μ n:ℂ) * z n) =
      bil N s (high W) (high W * zetaA : ArithmeticFunction ℂ) z - bil N s (low W * low W : ArithmeticFunction ℂ) zetaA z := by
  rw [← conv_bil hs, ← conv_bil hs, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h := congrArg (fun a : ArithmeticFunction ℂ => a n) (vaughan W)
  simp only [ArithmeticFunction.intCoe_apply, add_apply,
    sub_apply, low_eq (hW n hn)] at h
  rw [h]; ring

end Endpoint
end
end PartVaughan

section PartSplit
noncomputable section
namespace Shape
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {a b r : ℕ}

lemma power_extend {s : Finset ℕ} (h : support m r ⊆ s) (w : ι → ℝ) (g : ℕ → ℂ) :
    ∑ n ∈ s, (power m w r n:ℂ) * g n =
      ∑ u : Fin r → ι, (row w u:ℂ) * g (num m u) := by
  rw [←power_complex]
  exact (sum_subset h (fun n _ hn => by rw [power_zero w hn]; simp)).symm

lemma num_cat {u : Fin a → ι} {v : Fin b → ι} :
    num m (Fin.append u v) = num m u * num m v := by
  simp only [num,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

lemma row_cat (w : ι → ℝ) (u : Fin a → ι) (v : Fin b → ι) :
    ((a+b).choose a : ℝ) * row w (Fin.append u v) = row w u * row w v := by
  have hc : (0:ℝ) < (a+b).choose a := by exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  simp only [row, Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    ←Nat.add_choose_mul_factorial_mul_factorial a b,Nat.cast_mul]
  have h1 : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have h2 : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  rw [←Nat.choose_symm_add (a:=a) (b:=b)]
  field_simp

lemma power_split {s t : Finset ℕ} (hs : support m a ⊆ s) (ht : support m b ⊆ t)
    (w : ι → ℝ) (g : ℕ → ℂ) :
    ((a+b).choose a:ℂ) * (∑ n ∈ support m (a+b), (power m w (a+b) n:ℂ) * g n) =
      ∑ i ∈ s, ∑ j ∈ t, (power m w a i:ℂ) * (power m w b j:ℂ) * g (i*j) := by
  rw [power_complex,←Equiv.sum_comp (Fin.appendEquiv (α:=ι) a b),Fintype.sum_prod_type,mul_sum]
  have hh : (∑ i ∈ s, ∑ j ∈ t, (power m w a i:ℂ) * (power m w b j:ℂ) * g (i*j)) =
      ∑ i ∈ s, (power m w a i:ℂ) * (∑ j ∈ t, (power m w b j:ℂ) * g (i*j)) := by
    simp only [mul_sum,mul_assoc]
  rw [hh, power_extend hs w (fun i => ∑ j ∈ t, (power m w b j:ℂ) * g (i*j))]
  refine sum_congr rfl fun u _ => ?_
  rw [power_extend ht w (fun j => g (num m u * j)),mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change (↑((a+b).choose a):ℂ) * ((row w (Fin.append u v):ℂ) * g (num m (Fin.append u v))) =
    (row w u:ℂ) * ((row w v:ℂ) * g (num m u * num m v))
  rw [num_cat,←mul_assoc,←mul_assoc]
  congr 1
  exact_mod_cast row_cat w u v

lemma power_mode {s : Finset ℕ} {N : ℕ} (hs : support m a ⊆ Icc 1 N)
    (ht : support m b ⊆ Icc 1 N) (h : support m (a+b) ⊆ s)
    (w : ι → ℝ) (g : ℕ → ℂ) :
    ‖∑ n ∈ s, (power m w (a+b) n:ℂ) * g n‖ ≤
      ‖Endpoint.bil N s (fun i => (power m w a i:ℂ)) (fun i => (power m w b i:ℂ)) g‖ := by
  have eq := power_split hs ht w (fun n => if n ∈ s then g n else 0)
  have hh : (∑ n ∈ support m (a+b),
      (power m w (a+b) n:ℂ) * (if n ∈ s then g n else 0)) =
        (∑ n ∈ s, (power m w (a+b) n:ℂ) * g n) := by
    refine Eq.trans ?_ ((power_complex m w (a+b) g).trans (power_extend h w g).symm)
    exact sum_congr rfl (fun n hn => by rw [ite_eq_left (h hn)])
  rw [hh] at eq
  simp only [mul_ite,mul_zero] at eq
  rw [Endpoint.bil,←eq,norm_mul,Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.choose_pos (Nat.le_add_right a b))

end Shape
end
end PartSplit
