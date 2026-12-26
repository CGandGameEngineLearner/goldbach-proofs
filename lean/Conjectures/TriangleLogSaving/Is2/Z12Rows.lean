import Conjectures.TriangleLogSaving.Is2.Z11Mixed
import Conjectures.TriangleLogSaving.Is2.Z03Zone

section PartRows
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K j : ℕ}

def sigmaA (K j : ℕ) := Real.exp ((1/4+4*chip)*ledge K j)
def sigmaB (K j : ℕ) := Real.exp ((1/4+8*chip)*ledge K j)
def ceilingQ (K j : ℕ) := Real.exp ((1/2+5*chip)*ledge K j)
lemma sigmaA_pos (K j : ℕ) : 0 < sigmaA K j := Real.exp_pos _
lemma sigmaB_pos (K j : ℕ) : 0 < sigmaB K j := Real.exp_pos _
lemma ceilingQ_pos (K j : ℕ) : 0 < ceilingQ K j := Real.exp_pos _
lemma Strong.sigmaA_one (h : Strong K) (j : ℕ) : 1 ≤ sigmaA K j :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num [chip]) (h.large j))
lemma Strong.ceilingQ_le (h : Strong K) (j : ℕ) : ceilingQ K j ≤ sigmaA K j ^ 2 := by
  rw [sigmaA,ceilingQ,sq,←Real.exp_add,Real.exp_le_exp,chip];linarith [h.large j]

namespace ArrayP
variable (a : ArrayP K)
def row (j : ℕ) := univ.filter fun i => a.d i = j
def note (ω : a.Toss) (j : ℕ) : Wave := ∑ i ∈ a.row j, a.ink ω i
def avg (j : ℕ) := ∑ i ∈ a.row j, a.q i
def taken (ω : a.Toss) (j : ℕ) : ℝ := ∑ i ∈ a.row j, if ω i then 1 else 0
lemma in_row {i} : i ∈ a.row j ↔ a.d i = j := by simp [row]
lemma row_empty : a.row 0 = ∅ := by
  ext i
  simp [a.in_row,Nat.ne_of_gt (a.pos i)]
lemma row_prime {i} (hi : i ∈ a.row j) : a.p i ∈ yard K j := by
  rw [←a.in_row.mp hi]
  exact in_yard.mpr ⟨zone_of_log (a.prime i).pos (a.window i),a.prime i⟩
lemma row_size (j : ℕ) : ((a.row j).card:ℝ) ≤ Real.exp (ceilL K j) := by
  apply le_trans _ (yard_bound K j)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn a.p (fun _ hi => a.row_prime hi)
  intro i hi k hk he
  exact a.unique _ _ he ((a.in_row.mp hi).trans (a.in_row.mp hk).symm)
lemma avg_nn (j : ℕ) : 0 ≤ a.avg j := sum_nonneg fun i _ => (a.rate i).1
lemma avg_le (j : ℕ) : a.avg j ≤ ceilingQ K j := by
  have hr (i) (hi : i ∈ a.row j) : a.q i ≤ Real.exp (limitQ*ledge K j) :=
    by rw [←a.in_row.mp hi];exact (a.rate i).2
  apply (sum_le_sum hr).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (a.row_size _) (Real.exp_pos _).le).trans
  rw [ceilingQ,←Real.exp_add,Real.exp_le_exp,limitQ]
  have hh := a.scale.ceil_small j
  unfold dust at hh;unfold chip;linarith [a.scale.large j]

lemma note_zero (ω : a.Toss) (j : ℕ) :
    a.note ω j 0 = ↑(a.avg j - a.taken ω j) := by
  rw [avg,taken,←sum_sub_distrib,Complex.ofReal_sum,note,wave_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [ink,etaE,Pi.mul_apply,Shape.val,show ∀ u, atom u 0 = 1 by simp [atom,osc],mul_one]
  rw [neg_sub]
lemma note_cc (ω : a.Toss) (j : ℕ) (t : ℝ) :
    ‖a.note ω j t‖ = ‖a.note ω j |t|‖ := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  rw [abs_of_nonpos ht]
  have hc : a.note ω j (-t) = star (a.note ω j t) := by
    simp [note,wave_sum,ink,Shape.val,atom_cc,mul_comm]
  rw [hc,norm_star]
end ArrayP
end Extend
end
end PartRows

section PartTables
noncomputable section
namespace Extend.ArrayP
open Shape Quarter Finset
open scoped Classical
variable {K j M : ℕ} {a : ArrayP K}

lemma Exact.sum {A : Type} [AddCommMonoid A] (he : a.Exact M) (f : a.key → A) :
    (∑ i, f i) = ∑ j : Fin M, ∑ i ∈ a.row (j.val+1), f i := by
  have hh (i : a.key) (_ : i ∈ univ) : a.d i ∈ Ico 1 (M+1) :=
    mem_Ico.mpr ⟨a.pos i,Nat.lt_succ_of_le (he.1 i)⟩
  rw [←sum_fiberwise_of_maps_to hh f,sum_Ico_eq_sum_range,Nat.add_sub_cancel,
    Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ a.row (j+1), f i)]
  exact sum_congr rfl fun i _ => by rw [add_comm];rfl

lemma Exact.deposit (he : a.Exact M) (hq : a.Priced) (hj : 1 ≤ j) (hm : j ≤ M) :
    (∑ i ∈ a.row j, Shape.val (a.q i)*atom (Real.log (a.p i))) = Extend.deposit K j := by
  refine sum_bij (fun i _ => a.p i) (fun i hi => a.row_prime hi)
    (fun i hi k hk e => a.unique _ _ e ((a.in_row.mp hi).trans (a.in_row.mp hk).symm)) ?_ ?_
  · intro p hp
    obtain ⟨i,hi,hp⟩ := he.2 j hj hm p hp
    exact ⟨i,a.in_row.mpr hi,hp⟩
  intro i hi;rw [hq i,a.in_row.mp hi]

lemma Exact.avg_eq (he : a.Exact M) (hq : a.Priced) (hj : 1 ≤ j) (hm : j ≤ M) :
    Extend.deposit K j 0 = (a.avg j:ℂ) := by
  rw [←he.deposit hq hj hm]
  simp [note,avg,wave_sum,Shape.val,atom,osc]
end Extend.ArrayP
end
end PartTables

section PartRowBern
noncomputable section
namespace Extend
open Shape Quarter Finset BH04 Complex
open scoped Classical
variable {K j : ℕ} {s t : ℝ}

def rowRisk (K j n : ℕ) := ledge K j + Real.log ((n:ℝ)+1)
def rowBill (K j : ℕ) (L : ℝ) := sigmaA K j * (2*L+1)
def rowMesh (K j : ℕ) := Real.exp (3*ledge K j)
def rowTime (K j n : ℕ) := (n:ℝ)/rowMesh K j

namespace ArrayP
variable (a : ArrayP K)
lemma row_bern (j : ℕ) (L : ℝ) (w : a.toRecord.key → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    High a.q (2*Real.exp (-(2*L))) (fun ω =>
      |∑ i ∈ a.row j, w i * etaE a.q i ω| ≤ rowBill K j L) := by
  let z := (sigmaA K j)⁻¹
  let v := fun i => if a.d i = j then w i else 0
  have hs := sigmaA_pos K j
  have hz : 0 < z := inv_pos.mpr hs
  have he : z ≤ 1 := inv_le_one_of_one_le₀ (a.scale.sigmaA_one _)
  have hd (i) : |z*v i| ≤ 1 := by
    rw [abs_mul,abs_of_pos hz]
    apply (mul_le_of_le_one_left (abs_nonneg _) he).trans
    unfold v;split
    · exact hw i
    · simp
  have hv : ∑ i, a.q i * v i ^ 2 ≤ (sigmaA K j)^2 := by
    apply le_trans _ ((a.avg_le j).trans (a.scale.ceilingQ_le j))
    rw [avg,row,sum_filter]
    refine sum_le_sum fun i _ => ?_
    unfold v;split
    · apply mul_le_of_le_one_right (a.q01 i).1
      nlinarith [abs_le.mp (hw i)]
    simp
  have hh : z^2*(sigmaA K j)^2 = 1 := by rw [←mul_pow];unfold z;field_simp
  have hu : z*rowBill K j L = 2*L+1 := by unfold z rowBill;field_simp
  have hi : High a.q (2*Real.exp (-(2*L))) (fun ω =>
      |∑ i, v i * etaE a.q i ω| ≤ rowBill K j L) := by
    refine high_tail a.q01 ((probE_bernstein_abs a.q01 v hz hd).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp,hu]
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg z)]
  simpa only [row,sum_filter,v,ite_mul,zero_mul] using hi

lemma row_complex (j : ℕ) (L t : ℝ) :
    High a.q (4*Real.exp (-(2*L))) (fun ω => ‖a.note ω j t‖ ≤ 2*rowBill K j L) := by
  let v := fun i => atom (Real.log (a.p i)) t
  have hn (i) : ‖v i‖ ≤ 1 := (atom_norm ..).le
  have hr := a.row_bern j L (fun i => -(v i).re) (fun i =>
    (abs_neg _).le.trans ((abs_re_le_norm _).trans (hn i)))
  have hi := a.row_bern j L (fun i => -(v i).im) (fun i =>
    (abs_neg _).le.trans ((abs_im_le_norm _).trans (hn i)))
  refine ((hr.both hi).weaken (le_of_eq (by ring : _ = 4*Real.exp (-(2*L))))).map ?_
  intro ω hω
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [note,wave_sum,re_sum,im_sum,two_mul]
  have he (i) : a.ink ω i t = -v i * ↑(etaE a.q i ω) := by
    unfold ink v Shape.val;rw [Pi.mul_apply,ofReal_neg];ring
  simp only [he,mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_add,add_zero,neg_re,neg_im]
  exact add_le_add hω.1 hω.2

def onNet (ω : a.Toss) (j : ℕ) :=
  ∀ n, ‖a.note ω j (rowTime K j n)‖ ≤ 2*rowBill K j (rowRisk K j n)
lemma net_high (hj : 1 ≤ j) (hc : 4*(∑' i, summand i) ≤ blockL K) :
    High a.q ((1/100:ℝ)^j) (fun ω => a.onNet ω j) := by
  have hs := summand_sum.hasSum.mul_left (4*Real.exp (-(2*ledge K j)))
  refine (high_all a.q01 (P:=fun n ω =>
    ‖a.note ω j (rowTime K j n)‖ ≤ 2*rowBill K j (rowRisk K j n)) hs ?_).weaken ?_
  · intro n
    have he : 4*Real.exp (-(2*ledge K j))*summand n = 4*Real.exp (-(2*rowRisk K j n)) := by
      rw [rowRisk,mul_add,neg_add,Real.exp_add,Real.exp_neg (2*Real.log _),
        two_mul (Real.log _),Real.exp_add,Real.exp_log (by positivity),summand];ring
    rw [he];exact a.row_complex .. 
  have ht := a.scale
  have h1 : 4*(∑' i, summand i) ≤ Real.exp (ledge K j) :=
    hc.trans ((age_comp ht hj).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
  rw [←Real.exp_add,show ledge K j + -(2*ledge K j) = j * (-blockL K) by unfold ledge;ring,
    Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [ht.vast,Real.add_one_le_exp (blockL K)])

lemma all_net (hc : 4*(∑' i, summand i) ≤ blockL K) :
    High a.q (1/99) (fun ω => ∀ j, 1 ≤ j → a.onNet ω j) := by
  have hh := high_geom a.q01 (b:=1/100) (P:=fun i ω => a.onNet ω (i+1))
    (fun i => by rw [←pow_succ'];exact a.net_high (by omega) hc)
  refine (hh.weaken (by norm_num : (1/100:ℝ)*(100/99) ≤ 1/99)).map ?_
  rintro ω hw (_|j) hj
  · omega
  · exact hw j
end ArrayP
end Extend
end
end PartRowBern

section PartRowTime
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K j : ℕ} {t : ℝ}

lemma Strong.mesh_large (h : Strong K) (j : ℕ) : 1 ≤ rowMesh K j :=
  Real.one_le_exp_iff.mpr (by linarith [h.large j])
lemma Strong.mesh_volume (h : Strong K) (hj : 1 ≤ j) :
    Real.exp (ceilL K j) * ceilL K j ≤ rowMesh K j := by
  have hh := h.ceil_small j
  have h0 := h.large j
  unfold dust at hh
  apply (mul_le_mul_of_nonneg_left (h.small hj (by linarith : ceilL K j ≤ 200*ledge K j))
    (Real.exp_pos _).le).trans
  rw [rowMesh,←Real.exp_add,Real.exp_le_exp,chip];linarith

lemma Strong.mesh_round (h : Strong K) (j : ℕ) (t : ℝ) :
    let n := ⌊|t| * rowMesh K j⌋₊
    |(|t|) - rowTime K j n| * rowMesh K j ≤ 1 ∧
    rowRisk K j n ≤ 4*ledge K j + Real.log (1+|t|) := by
  intro n
  have hp := h.mesh_large j
  have hr : 0 < rowMesh K j := by linarith
  have hl : (n:ℝ) ≤ |t| * rowMesh K j := Nat.floor_le (by positivity)
  have hu : |t| * rowMesh K j < (n:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · rw [rowTime,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hr).mpr hl)),
      sub_mul,div_mul_cancel₀ _ hr.ne'];linarith
  have hh : (n:ℝ)+1 ≤ rowMesh K j * (1+|t|) := by linarith
  have h1 := Real.log_le_log (by positivity) hh
  rw [Real.log_mul hr.ne' (by positivity),rowMesh,Real.log_exp] at h1
  unfold rowRisk;linarith

lemma Strong.mesh_total (h : Strong K) (hj : 1 ≤ j) (t : ℝ) {r : ℝ}
    (hr : r ≤ 4*ledge K j + Real.log (1+|t|)) :
    1+2*rowBill K j r ≤ sigmaB K j * growth t := by
  have ht := h.long hj
  have hp := h.sigmaA_one j
  have hv := growth_one t
  have hu : 2*r*2+3 ≤ 30*ledge K j * growth t := by
    unfold growth at *
    nlinarith only [hr,ht,hv,mul_nonneg
      (show 0 ≤ ledge K j-1 by linarith) (sub_nonneg.mpr hv)]
  apply le_trans _ (show sigmaA K j * (30*ledge K j * growth t) ≤ _ from by
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (growth_pos _).le
    apply (mul_le_mul_of_nonneg_left (h.small hj (by linarith : 30*ledge K j ≤ 200*ledge K j))
      (sigmaA_pos ..).le).trans
    rw [sigmaA,sigmaB,←Real.exp_add,Real.exp_le_exp,chip];linarith)
  unfold rowBill
  linarith only [hp,mul_le_mul_of_nonneg_left hu (sigmaA_pos K j).le]

namespace ArrayP
variable (a : ArrayP K)
lemma ink_diff (ω : a.Toss) (i : a.key) (s t : ℝ) :
    ‖a.ink ω i t - a.ink ω i s‖ ≤ |t-s| * |Real.log (a.p i)| := by
  simp only [ink,Pi.mul_apply,Shape.val]
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  exact (mul_le_of_le_one_left (norm_nonneg _) (a.eta_bound ω i)).trans (osc_diff ..)

lemma note_diff (ω : a.Toss) (hj : 1 ≤ j) (s t : ℝ) :
    ‖a.note ω j t - a.note ω j s‖ ≤ |t-s| * rowMesh K j := by
  rw [note,wave_sum,wave_sum,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  have hh (i) (hi : i ∈ a.row j) : ‖a.ink ω i t - a.ink ω i s‖ ≤ |t-s| * ceilL K j := by
    apply (a.ink_diff ..).trans
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (zone_log (in_yard.mp (a.row_prime hi)).1).2 (abs_nonneg _)
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (a.row_size j) ((a.scale.large j).trans (ceil_gt ..))).trans
      (a.scale.mesh_volume hj)) (abs_nonneg _)

def Calm (ω : a.Toss) := ∀ j, 1 ≤ j → ∀ t, ‖a.note ω j t‖ ≤ sigmaB K j * growth t
lemma calm_high (hc : 4*(∑' i, summand i) ≤ blockL K) : High a.q (1/99) a.Calm := by
  refine (a.all_net hc).map ?_
  intro ω hw j hj t
  obtain ⟨hh,hv⟩ := a.scale.mesh_round j t
  rw [a.note_cc]
  apply (norm_le_norm_sub_add _ (a.note ω j (rowTime K j ⌊|t| * rowMesh K j⌋₊))).trans
  exact (add_le_add ((a.note_diff ω hj _ _).trans hh) (hw j hj _)).trans (a.scale.mesh_total hj t hv)
end ArrayP
end Extend
end
end PartRowTime

section PartWeights
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K j l : ℕ}

lemma Strong.sigmaB_le (h : Strong K) (j : ℕ) : sigmaB K j ≤ ceilingQ K j :=
  Real.exp_le_exp.mpr (by unfold chip;linarith [h.large j])
lemma Strong.scale_sigma (h : Strong K) (hj : 1 ≤ j) :
    3*ceilingQ K j ≤ Real.exp ((1/2+6*chip)*ledge K j) := by
  apply (mul_le_mul_of_nonneg_right (h.small hj (by linarith [h.long hj] :
    3 ≤ 200*ledge K j)) (ceilingQ_pos ..).le).trans
  rw [ceilingQ,←Real.exp_add,Real.exp_le_exp,chip];linarith [h.large j]

namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}
lemma Calm.hit_count (hc : a.Calm ω) (hj : 1 ≤ j) :
    |a.avg j - a.taken ω j| ≤ sigmaB K j := by
  have hh := hc j hj 0
  rw [a.note_zero,Complex.norm_real,Real.norm_eq_abs] at hh
  simpa [growth] using hh
lemma Calm.taken (hc : a.Calm ω) (j : ℕ) :
    a.taken ω j ≤ 2*ceilingQ K j := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j
    rw [ArrayP.taken,a.row_empty,sum_empty];exact mul_nonneg (by norm_num) (ceilingQ_pos ..).le
  linarith [(abs_le.mp (hc.hit_count h)).1,a.avg_le j,a.scale.sigmaB_le j]
lemma Calm.eta (hc : a.Calm ω) (j : ℕ) : ∑ i ∈ a.row j, |etaE a.q i ω| ≤ 3*ceilingQ K j := by
  calc
    _ ≤ a.taken ω j + a.avg j := by
      rw [ArrayP.taken,avg,←sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [etaE,abs_le]
      split <;> constructor <;> linarith [(a.q01 i).1]
    _ ≤ _ := by linarith [hc.taken j,a.avg_le j]

def multiple (a : ArrayP K) (l k : ℕ) := univ.filter fun i => l = a.d i * k
lemma Calm.high (hc : a.Calm ω) {k : ℕ} (hk : 2 ≤ k) (l : ℕ) (t : ℝ) :
    ‖∑ i ∈ a.multiple l k, a.ink ω i t ^ k‖ ≤ 3*sigmaB K l := by
  have hp : 0 < k := by omega
  have hs : a.multiple l k ⊆ a.row (l/k) := by
    intro i hi
    rw [a.in_row,(mem_filter.mp hi).2,Nat.mul_div_cancel _ hp]
  have hu : 2*ledge K (l/k) ≤ ledge K l := by
    have hh : 2*(l/k) ≤ l := (Nat.mul_le_mul_right (l/k) hk).trans (Nat.mul_div_le ..)
    rw [ledge,ledge,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) a.scale.toScale.Lpos.le
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun i _ => show ‖a.ink ω i t ^ k‖ ≤ |etaE a.q i ω| by
    rw [norm_pow,a.ink_norm]
    exact pow_le_of_le_one (abs_nonneg _) (a.eta_bound ..) hp.ne')).trans
  apply ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans (hc.eta _)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [ceilingQ,sigmaB,Real.exp_le_exp,chip]
  linarith [a.scale.large l]
end ArrayP
end Extend
end
end PartWeights
