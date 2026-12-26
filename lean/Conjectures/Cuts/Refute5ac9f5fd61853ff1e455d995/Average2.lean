import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Average
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Coefficients2
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Counting

noncomputable section
open scoped Classical
open Finset
namespace BH01

def meanPart (B : Blocks) (N : ℕ) : ℕ → Finset ℕ
  | 0 => meanBelow B 0 N
  | j+1 => meanLayer B j N

theorem meanPart_pos {B : Blocks} {N i n : ℕ} (hn : n ∈ meanPart B N i) : 1 ≤ n := by
  cases i with
  | zero => exact (mem_meanBelow.mp hn).1
  | succ i => exact (mem_meanLayer.mp hn).1.le

theorem mean_log_nn (B : Blocks) {a : ℕ} (ha : 1 ≤ a) :
    0 ≤ nu B a * Real.log a :=
  mul_nonneg (nu_nonneg _ _) (Real.log_nonneg (by exact_mod_cast ha))

private theorem mean_log_power (B : Blocks) (n : ℕ) :
    nu B n * Real.log n ≤ 400 * (nu B n * (n:ℝ)^(θ/4)) := by
  have h := Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num [θ] : 0 < θ/4)
  have hm := mul_le_mul_of_nonneg_left h (nu_nonneg B n)
  exact hm.trans_eq (by unfold θ; ring)

private theorem mean_head_log (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t : Finset ℕ), t ⊆ meanBelow B 0 N →
      ∑ n ∈ t, nu B n * Real.log n ≤ C := by
  obtain ⟨C,hC,h⟩ := nu_head_moment B
  refine ⟨400*C,by positivity,?_⟩
  intro N t ht
  have hh (n) (hn : n ∈ t) := mem_meanBelow.mp (ht hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h t (fun n hn => ⟨(hh n hn).1, (hh n hn).2.2⟩)) (by norm_num : (0:ℝ) ≤ 400))
  rw [mul_sum]
  exact sum_le_sum (fun n _ => mean_log_power B n)

private theorem mean_pair_scale {B : Blocks} {j n : ℕ} {x : ℝ}
    (hn : pairIn B j n) (h : x ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*x) :
    (B.y j:ℝ)^2 ≤ 2*x ∧ x ≤ (2*(B.y j:ℝ))^2 := by
  obtain ⟨p,hp,r,hr,_,rfl⟩ := hn
  have hp1 : (B.y j:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).1.1
  have hr1 : (B.y j:ℝ) ≤ r := by exact_mod_cast (mem_cell.mp hr).1.1
  have hp2 : (p:ℝ) ≤ 2*(B.y j:ℝ) :=
    le_trans (by exact_mod_cast (mem_cell.mp hp).1.2.le) (B.ratio j)
  have hr2 : (r:ℝ) ≤ 2*(B.y j:ℝ) :=
    le_trans (by exact_mod_cast (mem_cell.mp hr).1.2.le) (B.ratio j)
  rw [Nat.cast_mul] at h
  rw [sq, sq]
  exact ⟨(mul_le_mul hp1 hr1 (by positivity) (by positivity)).trans h.2,
    h.1.trans (mul_le_mul hp2 hr2 (by positivity) (by positivity))⟩

private theorem mean_pair_log (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 < x → ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
      (∀ j ∈ s, ∀ n ∈ t j, 1 ≤ n ∧ pairIn B j n ∧ x ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*x) →
      ∑ j ∈ s, ∑ n ∈ t j, nu B n * Real.log n ≤ C := by
  obtain ⟨C,hC,h⟩ := cell_pair_log B
  refine ⟨C,hC,?_⟩
  intro x hx s t ht
  let r := s.filter (fun j => (t j).Nonempty)
  have hs : ∀ j ∈ r, (B.y j:ℝ)^2 ≤ 2*x ∧ x ≤ (2*(B.y j:ℝ))^2 := by
    intro j hj
    obtain ⟨hj, n, hn⟩ := mem_filter.mp hj
    have hh := ht j hj n hn
    exact mean_pair_scale hh.2.1 hh.2.2
  have he : (∑ j ∈ s, ∑ n ∈ t j, nu B n * Real.log n) =
      ∑ j ∈ r, ∑ n ∈ t j, nu B n * Real.log n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj he
    have hzero : t j = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hne => he (mem_filter.mpr ⟨hj,hne⟩))
    simp [hzero]
  rw [he]
  refine le_trans ?_ (h x hx r hs)
  apply sum_le_sum
  intro j hj
  obtain ⟨hj', n, hn⟩ := mem_filter.mp hj
  have hn' := ht j hj' n hn
  have h2 : 1 ≤ 2*x := le_trans (by exact_mod_cast hn'.1) hn'.2.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (nu_pair_bound B j (t j) (fun n hn => (ht j hj' n hn).2.1)) (Real.log_nonneg h2))
  rw [sum_mul]
  apply sum_le_sum
  intro a ha
  have h0 := ht j hj' a ha
  have h1 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a from h0.1)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log h1 h0.2.2.2) (nu_nonneg _ _)

private theorem mean_layer_log (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 < x → ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
      (∀ j ∈ s, ∀ n ∈ t j, 1 < n ∧ n.primeFactors ⊆ cell B j ∧ x ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*x) →
      ∑ j ∈ s, ∑ n ∈ t j, nu B n * Real.log n ≤ C := by
  obtain ⟨C,hC,hp⟩ := mean_pair_log B
  obtain ⟨D,hD,hq⟩ := nu_nonpair_moment B
  refine ⟨C+400*D,by positivity,?_⟩
  intro x hx s t ht
  let f := fun j => (t j).filter (pairIn B j)
  let g := fun j => (t j).filter (fun n => ¬ pairIn B j n)
  have h1 : (∑ j ∈ s, ∑ n ∈ f j, nu B n * Real.log n) ≤ C := by
    apply hp x hx s f
    intro j hj n hn
    obtain ⟨hn,hpair⟩ := mem_filter.mp hn
    exact ⟨(ht j hj n hn).1.le,hpair,(ht j hj n hn).2.2⟩
  have h2 : (∑ j ∈ s, ∑ n ∈ g j, nu B n * (n:ℝ)^(θ/4)) ≤ D := by
    apply hq s g
    intro j hj n hn
    obtain ⟨hn,hpair⟩ := mem_filter.mp hn
    exact ⟨(ht j hj n hn).1,(ht j hj n hn).2.1,hpair⟩
  refine le_trans ?_ (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 400)))
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  conv_lhs => rw [← sum_filter_add_sum_filter_not (t j) (pairIn B j)]
  apply add_le_add le_rfl
  rw [mul_sum]
  exact sum_le_sum fun n _ => mean_log_power B n

theorem mean_part_log (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 < x → ∀ (k N : ℕ) (t : ℕ → Finset ℕ),
      (∀ i, t i ⊆ meanPart B N i) →
      (∀ i, ∀ n ∈ t i, x ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*x) →
      ∑ i ∈ range (k+1), ∑ n ∈ t i, nu B n * Real.log n ≤ C := by
  obtain ⟨C,hC,hL⟩ := mean_layer_log B
  obtain ⟨D,hD,hH⟩ := mean_head_log B
  refine ⟨C+D,by positivity,?_⟩
  intro x hx k N t ht hw
  rw [sum_range_succ']
  refine add_le_add (hL x hx (range k) (fun j => t (j+1)) ?_) (hH N _ (ht 0))
  intro j _ n hn
  have h := mem_meanLayer.mp (ht (j+1) hn)
  exact ⟨h.1,h.2.2,hw (j+1) n hn⟩

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private def share (B : Blocks) (n a b : ℕ) : ℝ :=
  if a*b = n then nu B b * (nu B a * Real.log a) else 0

private theorem share_nn (B : Blocks) (n b : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    0 ≤ share B n a b := by
  unfold share
  split
  · exact mul_nonneg (nu_nonneg _ _) (mean_log_nn B ha)
  exact le_rfl

private def partPay (B : Blocks) (N n i : ℕ) : ℝ :=
  ∑ b ∈ Icc 1 N, ∑ a ∈ meanPart B N i, share B n a b

private theorem partPay_nn (B : Blocks) (N n i : ℕ) : 0 ≤ partPay B N n i :=
  sum_nonneg (fun b _ => sum_nonneg (fun _ ha => share_nn B n b (meanPart_pos ha)))

private theorem partPay_lower {B : Blocks} {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N)
    {d : ℕ → ℕ} (hd : ∀ i, d i ≠ 0)
    (hh : ∀ p ∈ (d 0).primeFactors, p < B.y 0)
    (hs : ∀ j, (d (j+1)).primeFactors ⊆ cell B j)
    (he : n = ∏ j ∈ range (n+2), d j)
    (hν : ∀ I : Finset ℕ, nu B (∏ j ∈ I, d j) = ∏ j ∈ I, nu B (d j))
    {i : ℕ} (hi : i ∈ range (n+2)) :
    nu B n * Real.log (d i) ≤ partPay B N n i := by
  by_cases h : d i = 1
  · simpa [h] using partPay_nn B N n i
  let I := range (n+2)
  let b := ∏ j ∈ I.erase i, d j
  have heq : d i * b = n := (mul_prod_erase I d hi).trans he.symm
  have hb0 : b ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hd j)
  have hda : d i ≤ N := (Nat.le_of_dvd hn (show d i ∣ n from ⟨b,heq.symm⟩)).trans hN
  have hdb : b ≤ N := (Nat.le_of_dvd hn
    (show b ∣ n from ⟨d i,heq.symm.trans (Nat.mul_comm ..)⟩)).trans hN
  have hb : b ∈ Icc 1 N := mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb0,hdb⟩
  have ha : d i ∈ meanPart B N i := by
    have hpos := Nat.pos_of_ne_zero (hd i)
    cases i with
    | zero => exact mem_meanBelow.mpr ⟨hpos,hda,hh⟩
    | succ j => exact mem_meanLayer.mpr ⟨by omega, hda, hs j⟩
  have hp : nu B n = nu B (d i) * nu B b := by
    refine (congrArg (nu B) he).trans ((hν I).trans ?_)
    rw [← mul_prod_erase I (fun j => nu B (d j)) hi, ← hν]
  calc
    _ = share B n (d i) b := by rw [share, ite_eq_left heq, hp]; ring
    _ ≤ ∑ a ∈ meanPart B N i, share B n a b :=
      single_le_sum (fun _ ha' => share_nn B n b (meanPart_pos ha')) ha
    _ ≤ partPay B N n i := single_le_sum
      (fun b' _ => sum_nonneg (fun _ ha' => share_nn B n b' (meanPart_pos ha'))) hb

private theorem mean_mark_point (B : Blocks) {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    nu B n * Real.log n ≤ ∑ i ∈ range (N+2), partPay B N n i := by
  obtain ⟨d,hd,hh,hs,he,hν⟩ := nu_global B n (Nat.ne_of_gt hn)
  have hcast : (n:ℝ) = ∏ j ∈ range (n+2), (d j:ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) he
  have hlog : Real.log n = ∑ i ∈ range (n+2), Real.log (d i) := by
    exact (congrArg Real.log hcast).trans (Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hd i)))
  rw [hlog, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hN 2))
    (fun i _ _ => partPay_nn B N n i))
  exact sum_le_sum fun _ h => partPay_lower hn hN hd hh hs he hν h

private theorem partPay_sum (B : Blocks) (N i : ℕ) (t : Finset ℕ) :
    (∑ n ∈ t, partPay B N n i) =
      ∑ b ∈ Icc 1 N, nu B b * (∑ a ∈ meanPart B N i with a*b ∈ t,
        nu B a * Real.log a) := by
  unfold partPay
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro a _
  unfold share
  rw [sum_ite_eq, mul_ite, mul_zero]

private theorem mean_mark_upper (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 0 < x → ∀ (t : Finset ℕ) (N : ℕ),
      (∀ n ∈ t, 1 ≤ n ∧ n ≤ N) →
      (∀ n ∈ t, x ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*x) →
      ∑ n ∈ t, nu B n * Real.log n ≤ (∑ b ∈ Icc 1 N, nu B b) * C := by
  obtain ⟨C,hC,h⟩ := mean_part_log B
  refine ⟨C,hC,?_⟩
  intro x hx t N ht hw
  have hh := sum_le_sum (s := t)
    (fun n hn => mean_mark_point B (ht n hn).1 (ht n hn).2)
  refine hh.trans ?_
  rw [sum_comm]
  simp_rw [partPay_sum]
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro b hb
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b from (mem_Icc.mp hb).1)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (nu_nonneg _ _)
  let v := fun i => (meanPart B N i).filter (fun a => a*b ∈ t)
  apply h (x/b) (div_pos hx hb0) (N+1) N v (fun i => filter_subset _ _)
  intro i n hn
  have hh' := hw (n*b) (mem_filter.mp hn).2
  rw [Nat.cast_mul] at hh'
  rw [← mul_div_assoc, div_le_iff₀ hb0, le_div_iff₀ hb0]
  exact hh'

theorem corr_abs_summable (B : Blocks) :
    Summable (fun n => |corr B n| / (n:ℝ)) := arith_corr_abs B

private theorem mean_sqrt_log_double {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (Real.log (2+2*x)) ≤ 2 * Real.sqrt (Real.log (2+x)) := by
  have hl : 0 ≤ Real.log (2+x) := Real.log_nonneg (by linarith)
  have h : Real.log (2+2*x) ≤ Real.log ((2+x)^2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_pow] at h
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hl]
  norm_num at h
  linarith

theorem nu_dyadic (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x → ∀ t : Finset ℕ,
      (∀ n ∈ t, x ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*x) →
      ∑ n ∈ t, nu B n ≤ C / Real.sqrt (Real.log (2+x)) := by
  obtain ⟨A,hA,hV⟩ := nu_initial B
  obtain ⟨C,hC,hM⟩ := mean_mark_upper B
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨2*A*(Real.log 3+C),by positivity,?_⟩
  intro x hx t ht
  let N := ⌊2*x⌋₊
  let L := Real.log (2+x)
  have hL : 0 < L := Real.log_pos (by linarith)
  have ht' : ∀ n ∈ t, 1 ≤ n ∧ n ≤ N := by
    intro n hn
    exact ⟨by exact_mod_cast hx.trans (ht n hn).1,Nat.le_floor (ht n hn).2⟩
  have hsum : ∑ b ∈ Icc 1 N, nu B b ≤ A * (2 * Real.sqrt L) := by
    refine le_trans (hV (2*x) (by linarith) _ ?_)
      (mul_le_mul_of_nonneg_left (mean_sqrt_log_double hx) hA.le)
    intro n hn
    exact ⟨(mem_Icc.mp hn).1,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
      (Nat.floor_le (by linarith))⟩
  have hsmall : ∑ n ∈ t, nu B n ≤ A * (2 * Real.sqrt L) :=
    (sum_le_sum_of_subset_of_nonneg (show t ⊆ Icc 1 N from fun n hn => mem_Icc.mpr (ht' n hn))
      (fun n _ _ => nu_nonneg B n)).trans hsum
  have hlog := (hM x (zero_lt_one.trans_le hx) t N ht' ht).trans
    (mul_le_mul_of_nonneg_right hsum hC.le)
  have bound : (∑ n ∈ t, nu B n) * L ≤ (2*A*(Real.log 3 + C)) * Real.sqrt L := by
    calc
      _ ≤ (∑ n ∈ t, nu B n) * Real.log 3 + ∑ n ∈ t, nu B n * Real.log n := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        apply sum_le_sum
        intro n hn
        have hn1 : 1 ≤ (n:ℝ) := hx.trans (ht n hn).1
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (nu_nonneg B n)
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith [(ht n hn).1])
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right hsmall h3.le) hlog).trans_eq (by ring)
  have hls := Real.sqrt_pos.mpr hL
  apply (le_div_iff₀ hls).mpr
  apply le_of_mul_le_mul_right _ hls
  rw [mul_assoc, Real.mul_self_sqrt hL.le]
  exact bound

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private theorem mean_base_window (hm : MotherBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      |mother y| ≤ C * y^θ * Real.exp (-(1/5000:ℝ) * |Real.log y|) := by
  obtain ⟨C,hC,h⟩ := hm
  refine ⟨C + |baseSlope|, by positivity, ?_⟩
  intro y hy
  rcases le_or_gt 1 y with h1|h1
  · have heq : Real.exp (-(1/5000:ℝ) * |Real.log y|) = y^(-(1/5000:ℝ)) := by
      rw [abs_of_nonneg (Real.log_nonneg h1), Real.rpow_def_of_pos hy, mul_comm]
    rw [heq, mul_assoc, ← Real.rpow_add hy, show θ + -(1/5000:ℝ) = gam by norm_num [θ,gam]]
    exact (h y h1).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
  · have heq : Real.exp (-(1/5000:ℝ) * |Real.log y|) = y^((1/5000:ℝ)) := by
      rw [abs_of_nonpos (Real.log_nonpos hy.le h1.le), neg_mul_neg,
        Real.rpow_def_of_pos hy, mul_comm]
    have hm0 : mother y = -(baseSlope * y) := by simp [mother, Nat.floor_eq_zero.mpr h1]
    rw [heq, mul_assoc, ← Real.rpow_add hy, hm0, abs_neg, abs_mul, abs_of_pos hy]
    have hle : y ≤ y^(θ + (1/5000:ℝ)) :=
      (Real.rpow_one y).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hy h1.le
        (by norm_num [θ]))
    exact mul_le_mul (le_add_of_nonneg_left hC.le) hle hy.le (by positivity)

private def meanIdx (x : ℝ) (n : ℕ) : ℤ :=
  ⌊(Real.log (n:ℝ) - Real.log x) / Real.log 2⌋

private def scale (x : ℝ) (z : ℤ) : ℝ :=
  max 1 (x * Real.exp ((z:ℝ) * Real.log 2))

private def radius (z : ℤ) : ℝ := |(z:ℝ)| * Real.log 2

private def meanKernel (z : ℤ) : ℝ := Real.exp (-radius z/10000)

private theorem mean_positive (z : ℤ) : 0 ≤ radius z :=
  mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))

private theorem mean_kernel_sum : Summable meanKernel := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.exp (-Real.log 2/10000) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 := summable_geometric_of_lt_one (Real.exp_pos _).le h
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine h1.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]
    simp only [meanKernel, radius, Int.cast_natCast, Nat.abs_cast]
    congr 1
    ring
  · refine h1.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]
    simp only [meanKernel, radius, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    congr 1
    ring

private theorem mean_idx_le {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n)
    {z : ℤ} (hz : meanIdx x n = z) :
    scale x z ≤ n ∧ (n:ℝ) ≤ 2 * scale x z ∧
    radius z ≤ |Real.log (x/n)| + Real.log 2 := by
  have hp : 0 < x := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (z:ℝ) * Real.log 2 ≤ Real.log n - Real.log x := by
    rw [← le_div_iff₀ hl, ← hz, meanIdx]
    exact Int.floor_le _
  have h2 : Real.log n - Real.log x < ((z:ℝ)+1) * Real.log 2 := by
    rw [← div_lt_iff₀ hl, ← hz, meanIdx]
    exact Int.lt_floor_add_one _
  refine ⟨max_le hn1 ?_, ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) hn0).mp
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 2))
    apply (Real.log_le_log_iff hn0 (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hp.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    linarith
  · unfold radius
    rw [← abs_of_pos hl, ← abs_mul, Real.log_div hp.ne' hn0.ne']
    rw [abs_of_pos hl]
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log x - Real.log n),
      neg_le_abs (Real.log x - Real.log n)]

private theorem mean_log_space {x : ℝ} (hx : 1 ≤ x) (z : ℤ) :
    Real.sqrt (Real.log (2+x)) ≤
      10000 * Real.exp (radius z/10000) * Real.sqrt (Real.log (2+scale x z)) := by
  have hr := mean_positive z
  have hs : 1 ≤ scale x z := le_max_left _ _
  have hs' : 1 ≤ Real.log (2+scale x z) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have h1 : x ≤ scale x z * Real.exp (radius z) := by
    have hpos : 0 ≤ (z:ℝ)*Real.log 2 + radius z := by
      unfold radius
      rw [← add_mul]
      exact mul_nonneg (by linarith [neg_le_abs (z:ℝ)]) (Real.log_nonneg (by norm_num))
    have h := Real.one_le_exp_iff.mpr hpos
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (by linarith) h
  have h2 : Real.log (2+x) ≤ Real.log (2+scale x z) + radius z := by
    have hh : 2+x ≤ (2+scale x z)*Real.exp (radius z) := by
      linarith only [h1,Real.one_le_exp_iff.mpr hr]
    have ht := Real.log_le_log (by linarith : 0 < 2+x) hh
    rwa [Real.log_mul (by linarith) (by positivity), Real.log_exp] at ht
  have he : 1 + radius z ≤ 10000 * Real.exp (radius z/10000) := by
    linarith only [Real.add_one_le_exp (radius z/10000)]
  have he2 : 1 + radius z ≤ (10000 * Real.exp (radius z/10000))^2 := by
    nlinarith only [hr,he]
  have hp : 0 ≤ Real.log (2+scale x z) := zero_le_one.trans hs'
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hp]
  exact h2.trans (le_trans (by nlinarith only [hr,hs']) (mul_le_mul_of_nonneg_right he2 hp))

private def shellC : ℝ := 10000 * Real.exp ((1/5000:ℝ)*Real.log 2)

private theorem shellC_pos : 0 < shellC := by unfold shellC; positivity

private theorem mean_log_move {x : ℝ} (hx : 1 ≤ x) {z : ℤ} {v : ℝ}
    (h : radius z ≤ |v| + Real.log 2) :
    Real.exp (-(1/5000:ℝ)*|v|) * Real.sqrt (Real.log (2+x)) ≤
      shellC * meanKernel z * Real.sqrt (Real.log (2+scale x z)) := by
  have hb := mean_log_space hx z
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  have hf : -(1/5000:ℝ)*|v| + radius z/10000 ≤
      (1/5000:ℝ)*Real.log 2 + -radius z/10000 := by linarith only [h]
  have he := Real.exp_le_exp.mpr hf
  rw [Real.exp_add, Real.exp_add] at he
  unfold shellC meanKernel
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [mul_left_comm, mul_assoc 10000]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

private theorem mean_cost_point (B : Blocks) {x A : ℝ} (hx : 1 ≤ x) (hA : 0 < A)
    (ha : ∀ y : ℝ, 0 < y →
      |mother y| ≤ A * y^θ * Real.exp (-(1/5000:ℝ)*|Real.log y|))
    {z : ℤ} {n : ℕ} (hn : 1 ≤ n) (hz : meanIdx x n = z) :
    |corr B n * mother (x/n)| * Real.sqrt (Real.log (2+x)) ≤
      (A*x^θ * shellC * meanKernel z * Real.sqrt (Real.log (2+scale x z))) * nu B n := by
  have hx0 := zero_lt_one.trans_le hx
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hm := ha (x/n) (div_pos hx0 hn0)
  have hi := (mean_idx_le hx hn hz).2.2
  have hlog := mean_log_move hx hi
  have he : (x/n)^θ = x^θ * (n:ℝ)^(-θ) := by
    rw [Real.div_rpow hx0.le hn0.le, div_eq_mul_inv, Real.rpow_neg hn0.le]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (abs_nonneg (corr B n))) (Real.sqrt_nonneg _)).trans ?_
  rw [he]
  calc
    _ = (A * x^θ * nu B n) *
        (Real.exp (-(1/5000:ℝ)*|Real.log (x/n)|) * Real.sqrt (Real.log (2+x))) :=
      by unfold nu; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlog (mul_nonneg
      (mul_nonneg hA.le (Real.rpow_nonneg hx0.le _)) (nu_nonneg B n))).trans_eq (by ring)

private theorem mean_cost_shell (B : Blocks) {x A D : ℝ} (hx : 1 ≤ x) (hA : 0 < A)
    (ha : ∀ y : ℝ, 0 < y →
      |mother y| ≤ A * y^θ * Real.exp (-(1/5000:ℝ)*|Real.log y|))
    (hd : ∀ (r : ℝ), 1 ≤ r → ∀ s : Finset ℕ,
      (∀ n ∈ s, r ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*r) →
      ∑ n ∈ s, nu B n ≤ D / Real.sqrt (Real.log (2+r)))
    (z : ℤ) (t : Finset ℕ) (ht : ∀ n ∈ t, 1 ≤ n ∧ meanIdx x n = z) :
    (∑ n ∈ t, |corr B n * mother (x/n)|) * Real.sqrt (Real.log (2+x)) ≤
      A*x^θ*shellC*D * meanKernel z := by
  have h1 : 1 ≤ scale x z := le_max_left _ _
  have hS := hd (scale x z) h1 t (fun n hn =>
    let h := mean_idx_le hx (ht n hn).1 (ht n hn).2
    ⟨h.1,h.2.1⟩)
  have hl : 0 < Real.sqrt (Real.log (2+scale x z)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have h2 := (le_div_iff₀ hl).mp hS
  have hc : 0 ≤ A*x^θ * shellC * meanKernel z := by
    have := shellC_pos
    unfold meanKernel
    positivity
  rw [sum_mul]
  refine le_trans (sum_le_sum (fun n hn => mean_cost_point B hx hA ha
    (ht n hn).1 (ht n hn).2)) ?_
  rw [← mul_sum]
  exact le_trans (by ring_nf; exact le_rfl)
    ((mul_le_mul_of_nonneg_left h2 hc).trans_eq (by ring))

private theorem mean_cost_total (B : Blocks) {x A D : ℝ} (hx : 1 ≤ x)
    (hA : 0 < A) (hD : 0 < D)
    (ha : ∀ y : ℝ, 0 < y →
      |mother y| ≤ A * y^θ * Real.exp (-(1/5000:ℝ)*|Real.log y|))
    (hd : ∀ (r : ℝ), 1 ≤ r → ∀ s : Finset ℕ,
      (∀ n ∈ s, r ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*r) →
      ∑ n ∈ s, nu B n ≤ D / Real.sqrt (Real.log (2+r)))
    (t : Finset ℕ) (ht : ∀ n ∈ t, 1 ≤ n) :
    (∑ n ∈ t, |corr B n * mother (x/n)|) * Real.sqrt (Real.log (2+x)) ≤
      (A * shellC * D * ∑' z, meanKernel z) * x^θ := by
  let U := t.image (meanIdx x)
  have hsub : ∀ n ∈ t, meanIdx x n ∈ U := fun n hn => mem_image_of_mem _ hn
  have hc : 0 ≤ A*x^θ*shellC*D := by
    have := shellC_pos
    positivity
  rw [← sum_fiberwise_of_maps_to hsub, sum_mul]
  refine le_trans (b := ∑ z ∈ U, A*x^θ*shellC*D * meanKernel z) ?_ ?_
  · apply sum_le_sum
    intro z _
    exact mean_cost_shell B hx hA ha hd z _ (fun n hn =>
      ⟨ht n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mean_kernel_sum.sum_le_tsum U
    (fun _ _ => (Real.exp_pos _).le)) hc).trans_eq (by unfold meanKernel; ring)

theorem decay (B : Blocks) (hm : MotherBound) : Decay B := by
  obtain ⟨A,hA,ha⟩ := mean_base_window hm
  obtain ⟨D,hD,hd⟩ := nu_dyadic B
  let C := A * shellC * D * ∑' z, meanKernel z
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro x hx
  have hx0 := zero_lt_one.trans_le hx
  have hl : 0 < Real.sqrt (Real.log (2+x)) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have h := E_corr_summable B (corr_abs_summable B) x hx0
  rw [E_corr B (corr_abs_summable B) x hx0, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm h.norm).trans ?_
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro t
  simp only [Real.norm_eq_abs]
  have eq : (∑ n ∈ t.erase 0, |corr B n * mother (x/n)|) =
      ∑ n ∈ t, |corr B n * mother (x/n)| := by
    apply sum_subset (erase_subset ..)
    intro n hn hn'
    have hn0 : n = 0 := by_contra fun h0 => hn' (mem_erase.mpr ⟨h0,hn⟩)
    simp [hn0,mother]
  rw [← eq]
  apply (le_div_iff₀ hl).mpr
  refine le_trans (mean_cost_total B hx hA hD ha hd _ ?_)
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
  exact fun n hn => Nat.pos_of_ne_zero (mem_erase.mp hn).1

end BH01

end
