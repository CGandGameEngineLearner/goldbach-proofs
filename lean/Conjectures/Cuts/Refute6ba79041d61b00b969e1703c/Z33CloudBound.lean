import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z32Fusion

section PartCloudBound
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical
variable {S y a : ℝ} {m : ℕ} {ψ f : Wave} {b : Bool} {P : PS}

lemma disc_lt (ha : 0 < a) : disc a < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)
def reservoir (a : ℝ) := (1-disc a)⁻¹
lemma reservoir_pos (ha : 0 < a) : 0 < reservoir a := inv_pos.mpr (sub_pos.mpr (disc_lt ha))
lemma drain_sum (ha : 0 < a) (s : Finset ℕ) :
    ∑ n ∈ s, disc a ^ n ≤ reservoir a := by
  have hd := (disc_pos a).le
  have hl := disc_lt ha
  exact ((summable_geometric_of_lt_one hd hl).sum_le_tsum s (fun n _ => pow_nonneg hd _)).trans_eq
    (tsum_geometric_of_lt_one hd hl)

lemma double_sum (ha : 0 < a) (M : ℕ) :
    (∑ n ∈ range (M+1), ((n:ℝ)+1) * disc a ^ n) ≤ reservoir a ^ 2 := by
  have hd := disc_pos a
  have h (n : ℕ) (_ : n ≤ M) :
      ((n:ℝ)+1)*disc a^n ≤ ∑ p ∈ antidiagonal n, disc a^p.1 * disc a^p.2 := by
    have he : ∀ p ∈ antidiagonal n, disc a^p.1 * disc a^p.2 = disc a^n := by
      intro p hp; rw [←pow_add,HasAntidiagonal.mem_antidiagonal.mp hp]
    rw [sum_congr rfl he,sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (sum_conv (a:=fun n => disc a^n) (b:=fun n => disc a^n)
    (c:=fun n => ((n:ℝ)+1)*disc a^n) (fun _ => by positivity) (fun _ => by positivity) M h).trans ?_
  rw [←sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (drain_sum ha _) 2

def cloudCost := costT * reservoir drain
lemma cloudCost_pos : 0 < cloudCost := mul_pos costT_pos (reservoir_pos drain_pos)

lemma Head.fusion_sum (h : Head m f) (q : Cloud P)
    (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) (M : ℕ) :
    ‖act (f*clip M P) ψ‖ ≤ cloudCost * disc drain ^ m * unitCost y S := by
  rw [act_clip M h.supp q.covered hr.int]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun i _ => h.fusion q i hr hs).trans
  have hu := unitCost_pos y S
  have hc := costT_pos
  have hd := disc_pos drain
  simp only [pow_add,←mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (drain_sum drain_pos _)
    (by positivity)) (by positivity)).trans_eq ?_
  unfold cloudCost;ring

lemma Cloud.accurate (h : Cloud P) : Accurate cloudCost P where
  nn := cloudCost_pos.le
  covered := h.covered
  bound := fun hr hs M => by simpa [probePS] using head_one.fusion_sum h hr hs M

def callRate := drain/2
lemma call_pos : 0 < callRate := div_pos drain_pos (by norm_num)
def callCost (d : ℕ) := cloudCost * reservoir callRate ^ 2 * disc callRate ^ d
lemma callCost_pos (d : ℕ) : 0 < callCost d :=
  mul_pos (mul_pos cloudCost_pos (pow_pos (reservoir_pos call_pos) _)) (pow_pos (disc_pos _) _)

lemma stage_summation (d M : ℕ) (y S : ℝ) :
    (∑ i ∈ range (M+1), if d ≤ i then ((i:ℝ)+1)*(cloudCost * disc drain ^ i * unitCost y S)
      else 0) ≤ callCost d * unitCost y S := by
  have hc := cloudCost_pos
  have hu := unitCost_pos y S
  have hd := disc_pos callRate
  let A := cloudCost * disc callRate ^ d * unitCost y S
  have ha : 0 < A := by unfold A; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_right (double_sum call_pos M) ha.le).trans_eq
    (by unfold A callCost;ring))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    have hh : disc drain = disc callRate * disc callRate := by
      unfold disc callRate;rw [←Real.exp_add];congr 1;ring
    rw [hh,mul_pow,show ((i:ℝ)+1)*(cloudCost * (disc callRate ^ i * disc callRate ^ i)*unitCost y S)
      = ((i:ℝ)+1) * disc callRate ^ i *
        (cloudCost * disc callRate ^ i * unitCost y S) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le (disc_lt call_pos).le hi) hc.le)
      hu.le) (by positivity)
  · positivity
end Shape
end
end PartCloudBound

section PartRebase
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical
variable {K k j i : ℕ} {P Q : PS} {ω : Pick K}

namespace Stage
def liftP (h : Stage k ω) : PS →ₐ[Wave] PS := expand (tick K) h.toScale.pos.ne'
def primary (h : Stage k ω) : PS := h.liftP (front k ω)
lemma lift_const (h : Stage k ω) (P : PS) : constantCoeff (h.liftP P) = constantCoeff P :=
  constantCoeff_expand .. 
lemma lift_read (h : Stage k ω) (P : PS) (j : ℕ) :
    PowerSeries.coeff (age K j) (h.liftP P) = PowerSeries.coeff j P := by
  rw [age,mul_comm];exact coeff_expand_mul ..
lemma lift_other (h : Stage k ω) (P : PS) (hn : ¬tick K ∣ i) :
    PowerSeries.coeff i (h.liftP P) = 0 := coeff_expand_of_not_dvd _ _ _ hn
lemma lift_mon (h : Stage k ω) (j : ℕ) (f : Wave) : h.liftP (mon j f) = mon (age K j) f := by
  rw [mon,map_mul,map_pow,liftP,expand_C,expand_X,←pow_mul,mon,age,mul_comm j]
lemma lift_mono (h : Stage k ω) (f : Wave) : h.liftP (mon 1 f) = mon (tick K) f := by
  rw [h.lift_mon,age,one_mul]
lemma lift_ex (h : Stage k ω) (hz : constantCoeff P = 0) : h.liftP (ex P) = ex (h.liftP P) :=
  expand_subst _ h.toScale.pos.ne' (HasSubst.of_constantCoeff_zero' hz) _
lemma lift_lg (h : Stage k ω) (hz : constantCoeff P = 0) : h.liftP (lg P) = lg (h.liftP P) :=
  expand_subst _ h.toScale.pos.ne' (HasSubst.of_constantCoeff_zero' hz) _

lemma lift_cover (h : Stage k ω) (hp : Strip (blockL K) (blockL K+4) P) :
    Covered (h.liftP P) := by
  intro n
  by_cases hn : tick K ∣ n
  · obtain ⟨j,hj⟩ := hn
    rw [hj,mul_comm,←show age K j = j*tick K from rfl,h.lift_read]
    have hh := h.toScale.room j
    apply (hp j).mono
    · change _ ≤ ledge K j
      linarith [hh.1,Nat.cast_nonneg (α:=ℝ) j]
    · change wall K j ≤ _
      linarith [hh.2,Nat.cast_nonneg (α:=ℝ) j]
  rw [h.lift_other _ hn];exact (encl_zero ..).supp

lemma primary_cover (h : Stage k ω) : Covered h.primary := h.lift_cover h.front_strip
lemma primary_const (h : Stage k ω) : constantCoeff h.primary = 1 := by
  rw [primary,h.lift_const,front,map_mul,banded,map_sub,flat_const,sub_zero,coreP_const,
    meanP,ex_const (mon_const (by decide) _),one_mul]
lemma age_pos (h : Stage k ω) (hj : 0 < j) : 0 < age K j := Nat.mul_pos hj h.toScale.pos
lemma age_le (h : Stage k ω) (j : ℕ) : j ≤ age K j := Nat.le_mul_of_pos_right _ h.toScale.pos

lemma front_row (h : Stage k ω) (j : ℕ) :
    PowerSeries.coeff (age K j) h.primary = ∑ p ∈ antidiagonal j, pairW k ω p.1 p.2 := by
  rw [primary,h.lift_read,front,coeff_mul];rfl
lemma principal (h : Stage k ω) (i : ℕ) (hi : PowerSeries.coeff i (h.primary-1) ≠ 0) :
    ∃ j, 1 ≤ j ∧ i = age K j ∧ PowerSeries.coeff i (h.primary-1) =
      ∑ p ∈ antidiagonal j, pairW k ω p.1 p.2 := by
  have hn : i ≠ 0 := fun he => hi (by rw [he,coeff_zero_eq_constantCoeff,map_sub,h.primary_const,
    map_one,sub_self])
  have hh : PowerSeries.coeff i (h.primary-1) = PowerSeries.coeff i h.primary := by
    rw [map_sub,coeff_one,ite_eq_right hn,sub_zero]
  have hd : tick K ∣ i := Classical.byContradiction fun hd => hi (hh.trans (h.lift_other _ hd))
  obtain ⟨j,hj⟩ := hd
  have he : i = age K j := hj.trans (mul_comm ..)
  exact ⟨j,by by_contra h0;have : j = 0 := by omega
              rw [this,mul_zero] at hj;contradiction,he,by rw [hh,he,h.front_row]⟩

end Stage
end Shape
end
end PartRebase

section PartIncrement
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical
variable {K k : ℕ} {P : PS} {ω : Pick K}
namespace Stage

lemma incremental_row (h : Stage k ω) (hRH : RiemannHypothesis) (q : Cloud P)
    {S y : ℝ} {ψ : Wave} {b : Bool}
    (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) (i M : ℕ) :
    ‖act (PowerSeries.coeff i (h.primary-1)*clip M P) ψ‖ ≤
    if tick K ≤ i then ((i:ℝ)+1)*(cloudCost * disc drain ^ i * unitCost y S) else 0 := by
  have hc := cloudCost_pos
  have hd := disc_pos drain
  have hu := unitCost_pos y S
  by_cases hi : PowerSeries.coeff i (h.primary-1) = 0
  · rw [hi,zero_mul,show act 0 ψ = 0 by simp [act],norm_zero]
    split <;> positivity
  obtain ⟨j,hj,rfl,he⟩ := h.principal _ hi
  have ht : tick K ≤ age K j := Nat.le_mul_of_pos_left _ hj
  rw [ite_eq_left ht,he,sum_mul,act_sum _ _ (fun p _ =>
    ⟨_,_,(h.pair_cover p.1 p.2).mul (q.covered.clip M)⟩) hr.int]
  apply (norm_sum_le ..).trans
  have hb (p : ℕ × ℕ) (hp : p ∈ antidiagonal j) :
      ‖act (pairW k ω p.1 p.2 * clip M P) ψ‖ ≤ cloudCost * disc drain ^ age K j * unitCost y S := by
    have hh := h.head hRH p.1 p.2
    rw [HasAntidiagonal.mem_antidiagonal.mp hp] at hh
    exact hh.fusion_sum q hr hs M
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by gcongr;exact h.age_le j) (by positivity)

theorem increment (h : Stage k ω) (hRH : RiemannHypothesis) (q : Cloud P) :
    Accurate (callCost (tick K)) ((h.primary-1)*P) where
  nn := (callCost_pos _).le
  covered := (h.primary_cover.sub Covered.one).mul q.covered
  bound := by
    intro S y b ψ hr hs M
    rw [probePS_mul M (h.primary_cover.sub Covered.one) q.covered hr.int]
    exact (norm_sum_le ..).trans ((sum_le_sum fun i _ =>
      h.incremental_row hRH q hr hs i (M-i)).trans (stage_summation ..))
end Stage
end Shape
end
end PartIncrement

section PartOld
noncomputable section
namespace Shape
open Finset Quarter PowerSeries
open scoped Classical
variable {K k i : ℕ} {P : PS} {ω : Pick K}

lemma Limited.short (a : ℝ) (hc : Covered P) (N : ℕ)
    (hv : ∀ n, N < n → PowerSeries.coeff n P = 0) :
    Limited a (gn N a P) P := by
  refine ⟨hc,fun M => ?_⟩
  rw [gn,gn]
  rcases le_total M N with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
      fun i _ _ => mul_nonneg (pow_nonneg (disc_pos _).le _) (gauge_nn ..)
  exact le_of_eq (sum_subset (range_mono (Nat.succ_le_succ h)) (fun i _ hi => by
    rw [hv i (by rw [mem_range] at hi;omega),gauge_zero,mul_zero])).symm

namespace Stage
lemma mark_place (h : Stage k ω) (e : BlkIdx K) :
    (tick K:ℝ) ≤ Real.log (mBlk K e) ∧ Real.log (mBlk K e) ≤ top (tick K) := by
  have hh := horizon h.hK e
  change blockL K ≤ _ ∧ _ ≤ blockL K+3 at hh
  have hb := h.toScale.range (le_refl 1)
  simp only [wall,age,one_mul,Nat.cast_one] at hb
  exact ⟨by linarith [hh.1,h.toScale.bounds.1],by linarith [hh.2,hb.2.2]⟩

lemma low_poly (h : Stage k ω) (hi : age K (Fintype.card (BlkIdx K)) < i) :
    PowerSeries.coeff i (h.liftP (banded k (gate K) ω)) = 0 := by
  by_cases hd : tick K ∣ i
  · obtain ⟨j,hj⟩ := hd
    rw [hj,mul_comm] at hi ⊢
    have hn : Fintype.card (BlkIdx K) < j := Nat.lt_of_mul_lt_mul_right hi
    have he : layers K j = ∅ := eq_empty_iff_forall_notMem.mpr fun I hI => by
      have hh := card_le_card (mem_powersetCard.mp hI).1
      rw [card_univ,(mem_powersetCard.mp hI).2] at hh;omega
    have hx : PowerSeries.coeff j (coreP k ω) = 0 := by
      unfold layers at he;rw [coreP,mult_coeff,he,sum_empty]
    rw [←show age K j = j*tick K from rfl,h.lift_read,banded,map_sub,flat_coeff _ _ (by omega),
      hx,zero_mul,sub_zero]
  exact h.lift_other _ hd

lemma finite_old (h : Stage k ω) : ∃ c : ℝ, 1 ≤ c ∧ Limited thetaA c h.primary := by
  have hl := Limited.short thetaA (h.lift_cover (strip_banded h.hK k ω h.hr))
    _ (fun i hi => h.low_poly hi)
  have he : Encl (tick K) (top (tick K)) (∑ e, |mean K k e|) (expected K k) :=
    Encl.sum univ _ _ fun e _ => letter_encl (h.mark_place e).1 (h.mark_place e).2 _
  have hh := hl.mul ((Limited.mon thetaA he).ex (mon_const h.toScale.pos.ne' _))
  rw [primary,front,map_mul,meanP,h.lift_ex (mon_const (by decide) _),h.lift_mono]
  exact ⟨_,le_max_left 1 _,hh.mono (le_max_right 1 _)⟩

def oldFee (h : Stage k ω) := Classical.choose h.finite_old
lemma fee_one (h : Stage k ω) : 1 ≤ h.oldFee := (Classical.choose_spec h.finite_old).1
lemma old (h : Stage k ω) : Limited thetaA h.oldFee h.primary :=
  (Classical.choose_spec h.finite_old).2
end Stage
end Shape
end
end PartOld
