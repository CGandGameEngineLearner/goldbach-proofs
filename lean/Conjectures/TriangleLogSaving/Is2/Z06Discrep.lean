import Conjectures.TriangleLogSaving.Is2.Z03Zone
import Conjectures.TriangleLogSaving.Is2.Z05Slide
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z34Schedule

section PartDiscrep
noncomputable section
namespace Extend
open Shape Quarter Finset
open scoped Classical
variable {K j p : ℕ} {l u B : ℝ} {f : Wave} {n : ℕ}

def deposit (K j : ℕ) : Wave :=
  ∑ p ∈ yard K j, val (baseQ K j p) * atom (Real.log p)
lemma zone_pitch (hf : Smooth l u B f) (hx : u ≤ l+n/4) (x : ℝ) :
    pitch l n B 1 f x - pitch l n B (-1) f x = density f x := by
  by_cases h : x ∈ Set.Icc l u
  · unfold pitch shapePart;rw [deck_one h.1 (h.2.trans hx)];ring
  unfold pitch shapePart;rw [hf.supp.density_out hf.int h];ring
lemma pitch_same (hf : Smooth l u B f) (hRH : RiemannHypothesis)
    (hl : 2 ≤ l) (hu : u = l+n/4) (t : ℝ) :
    ‖atPr u 0 (density f) t - f t‖ ≤ 2*toll l n B * growth t := by
  have hp := pitch_bound hf (by simp : |(1:ℝ)| = 1) hRH (le_refl 0) zero_le_one hl hu.ge t
  have hm := pitch_bound hf (by simp : |(-1:ℝ)| = 1) hRH (le_refl 0) zero_le_one hl hu.ge t
  rw [pitch_inverse hf hu.le,Pi.add_apply] at hp
  have he : atPr u 0 (density f) t =
      atPr u 0 (pitch l n B 1 f) t - atPr u 0 (pitch l n B (-1) f) t := by
    rw [atPr,atPr,atPr,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [←sub_mul,←Complex.ofReal_sub,←mul_sub,zone_pitch hf hu.le]
  rw [he]
  refine le_trans (le_of_eq ?_) ((norm_sub_le ..).trans ((add_le_add hp hm).trans_eq (by ring)))
  congr 1;ring

namespace Strong
variable (h : Strong K)
include h
lemma deposit_eq (hj : 1 ≤ j) : deposit K j = atPr (ceilL K j) 0 (density (layer K j)) := by
  have hs : yard K j ⊆ primes (ceilL K j) := by
    intro p hp
    obtain ⟨hz,hn⟩ := in_yard.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn.pos,Nat.le_floor
      ((in_zone.mp hz).2.trans (by linarith [Real.exp_pos (ceilL K j)]))⟩,hn⟩
  ext t : 1
  rw [deposit,wave_sum,atPr]
  simp only [Pi.mul_apply,Shape.val,baseQ,zero_add]
  exact sum_subset hs fun p hp h0 => by
    have hh := (mem_filter.mp hp).2
    have hu : p ∉ zone K j := fun h1 => h0 (in_yard.mpr ⟨h1,hh⟩)
    rw [show pwgt p*density (layer K j) (Real.log p) = 0 from h.outside hj hh.pos hu]
    simp
lemma deposit_cost (hj : 1 ≤ j) :
    2*toll (ledge K j) (4*j) (amp K j) ≤ Real.exp (3*chip*ledge K j) := by
  have hf := h.toScale
  have hn := normal_pos
  have hp := fare_pos
  have ht := tax_pos
  have h0 := amp_pos K j
  have hx : ↑(4*j:ℕ)+1 ≤ Real.exp (dust * ledge K j) := by
    apply le_trans _ (hf.count_slots hj);gcongr;omega
  have hz := mul_le_mul (mul_le_mul (mul_le_mul (hf.qabsorbs hj hf.shape) hx (by positivity)
      (by positivity)) (mul_le_mul_of_nonneg_right (hf.qabsorbs hj hf.fee)
      (Real.exp_pos (1-ledge K j/2)).le) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (hf.qabsorbs hj hf.pay) h0.le) (by positivity) (by positivity)
  rw [toll]
  apply (mul_le_mul (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1) hz
    (by positivity) (by positivity)).trans
  simp only [amp,←Real.exp_add,Real.exp_le_exp]
  unfold chip dust;linarith [h.long hj]
theorem deposit_diff (hRH : RiemannHypothesis) (hj : 1 ≤ j) (t : ℝ) :
    ‖deposit K j t - layer K j t‖ ≤ Real.exp (3*chip*ledge K j)*growth t := by
  rw [h.deposit_eq hj]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.deposit_cost hj) (growth_pos _).le)
  exact pitch_same (h.layer_smooth hj) hRH (h.toScale.range hj).1
    (by rw [ceil_decomp];push_cast;ring) t
end Strong
end Extend
end
end PartDiscrep

section PartZoneProduct
noncomputable section
namespace Extend
open Shape Finset Complex
open scoped Classical
variable {K n j k m : ℕ} {a b : SeqR} {w : List ℕ}

lemma zone_sub (h : Strong K) (hs : j ≤ k) :
    zone K j ⊆ Icc 1 ⌊Real.exp (ceilL K k)⌋₊ := by
  intro n hn
  have hl := h.toScale.Lpos
  exact mem_Icc.mpr ⟨zone_pos hn,Nat.le_floor ((in_zone.mp hn).2.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))))⟩

lemma zone_eval (h : Strong K) (ha : located K j a) (hb : located K k b) (z : ℕ → ℂ) :
    (∑ n ∈ zone K (j+k), ((a*b) n:ℂ) * z n) =
    ∑ i ∈ zone K j, ∑ p ∈ zone K k, (a i:ℂ) * (b p:ℂ) * z (i*p) := by
  change (∑ n ∈ zone K (j+k), liftSeq (a*b) n * z n) = _
  let N := ⌊Real.exp (ceilL K (j+k))⌋₊
  rw [liftSeq_mul,Endpoint.conv_bil (zone_sub h le_rfl),Endpoint.bil]
  have hh (i p : ℕ) (hi : i ∈ zone K j) (hp : p ∈ zone K k) :
      (a i:ℂ) * (b p:ℂ) * z (i*p) =
      if i*p ∈ zone K (j+k) then (a i:ℂ) * (b p:ℂ) * z (i*p) else 0 :=
    (ite_eq_left (zone_product hi hp)).symm
  symm
  refine Eq.trans ?_ (sum_subset (zone_sub h (Nat.le_add_right j k)) ?_)
  · refine sum_congr rfl fun i hi => Eq.trans ?_ (sum_subset (zone_sub h (Nat.le_add_left k j)) ?_)
    · exact sum_congr rfl fun p hp => hh i p hi hp
    · intro p _ hp
      have hb0 : b p = 0 := by by_contra hn;exact hp (hb _ hn)
      simp [liftSeq,hb0]
  intro i _ hi
  have ha0 : a i = 0 := by by_contra hn;exact hi (ha _ hn)
  simp [liftSeq,ha0]

lemma line_summed (h : Strong K) (j : ℕ) (w : List ℕ) (z : ℕ → ℂ) :
    (∑ n ∈ zone K (j::w).sum, (line K (j::w) n:ℂ) * z n) =
      ∑ i ∈ zone K j, ∑ p ∈ zone K w.sum, (tern K j i:ℂ) * (line K w p:ℂ) * z (i*p) := by
  rw [List.sum_cons,line_cons,zone_eval h (ink_located K j) (line_located K w)]
  exact sum_congr rfl fun i hi => by rw [ink_eq hi]
lemma line_real (h : Strong K) (j : ℕ) (w : List ℕ) (z : ℕ → ℝ) :
    (∑ n ∈ zone K (j::w).sum, line K (j::w) n * z n) =
      ∑ p ∈ zone K w.sum, line K w p * ∑ i ∈ zone K j, tern K j i * z (i*p) := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_mul]
  rw [line_summed h j w (fun n => (z n:ℂ)),sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum];exact sum_congr rfl fun i _ => by ring

def curve (K : ℕ) (w : List ℕ) : Wave :=
  ∑ n ∈ zone K w.sum, Shape.val (line K w n) * atom (Real.log n)
lemma curve_nil (K : ℕ) : curve K [] = 1 := by
  have hi : 1 ∈ zone K [].sum := by simp [in_zone,ledge,ceilL]
  rw [curve,line_nil,sum_eq_single_of_mem 1 hi]
  · ext; simp [Shape.val,atom_zero]
  intro i _ hi
  ext; simp [hi,Shape.val]

lemma deposit_tern (K j : ℕ) (t : ℝ) :
    deposit K j t = ∑ i ∈ zone K j, (tern K j i:ℂ) * atom (Real.log i) t := by
  simp only [deposit,wave_sum,Pi.mul_apply,Shape.val,yard,sum_filter,tern]
  exact sum_congr rfl fun i _ => by split <;> simp

lemma curve_cons (h : Strong K) (j : ℕ) (w : List ℕ) :
    curve K (j::w) = deposit K j * curve K w := by
  ext t : 1
  simp only [curve,wave_sum,Pi.mul_apply,Shape.val,deposit_tern]
  rw [line_summed h j w (fun n => atom (Real.log n) t),sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast (zone_pos hi).ne')
    (by exact_mod_cast (zone_pos hp).ne'),atom_add,Pi.mul_apply]
  ring
end Extend
end
end PartZoneProduct

section PartPaper
noncomputable section
namespace Extend
open Shape PowerSeries Finset
open scoped Classical
variable {K n k : ℕ}

def reserve (K : ℕ) : PS := PowerSeries.mk (fun j => if j=0 then 0 else deposit K j)
def paper (K : ℕ) := ex (-reserve K)
def rsign (k : ℕ) := (-1:ℝ)^k / k.factorial
def dry (K n m : ℕ) := ∑ k ∈ range (n+1), rsign k * ∑ w ∈ book k n, line K w m

lemma reserve_zero (K : ℕ) : constantCoeff (reserve K) = 0 := by
  rw [←coeff_zero_eq_constantCoeff,reserve,coeff_mk,ite_eq_left rfl]
lemma reserve_pos (K : ℕ) (hj : 1 ≤ n) :
    PowerSeries.coeff n (reserve K) = deposit K n := by
  rw [reserve,coeff_mk,ite_eq_right (by omega)]
lemma paper_const (K : ℕ) : constantCoeff (paper K) = 1 :=
  ex_const (by rw [map_neg,reserve_zero,neg_zero])
lemma reserve_pow (h : Strong K) (k n : ℕ) :
    PowerSeries.coeff n (reserve K ^ k) = ∑ w ∈ book k n, curve K w := by
  induction k generalizing n with
  | zero =>
    rw [book,pow_zero]
    by_cases hn : n = 0
    · subst n;simp [curve_nil]
    simp [hn,coeff_one]
  | succ k ih =>
    rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ',book_sum]
    simp only [coeff_zero_eq_constantCoeff,reserve_zero,zero_mul,add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [reserve_pos K (by omega),ih,show n-(i+1) = n-1-i by omega,mul_sum]
    exact sum_congr rfl fun w _ => (curve_cons h _ _).symm

lemma coeff_signed (K k n : ℕ) :
    PowerSeries.coeff k (PowerSeries.exp Wave) * PowerSeries.coeff n ((-reserve K)^k) =
      Shape.val (rsign k) * PowerSeries.coeff n (reserve K^k) := by
  rw [neg_pow,coeff_exp]
  rw [show (-1:PS)^k = C ((-1:Wave)^k) by simp,coeff_C_mul,←mul_assoc]
  congr 1
  ext t : 1
  simp [Shape.val,rsign,Pi.algebraMap_apply,div_eq_inv_mul]

lemma paper_repr (h : Strong K) (n : ℕ) :
    PowerSeries.coeff n (paper K) =
      ∑ m ∈ zone K n, Shape.val (dry K n m) * atom (Real.log m) := by
  have hz : constantCoeff (-reserve K) = 0 := by rw [map_neg,reserve_zero,neg_zero]
  rw [paper,ex,subst_short hz _ (le_refl n)]
  simp_rw [coeff_signed,reserve_pow h]
  ext t : 1
  simp only [wave_sum,Pi.mul_apply,Shape.val,dry,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm (s:=zone K n)]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=zone K n)]
  refine sum_congr rfl fun w hw => ?_
  rw [curve,(entry hw).2.1,wave_sum,mul_sum]
  exact sum_congr rfl fun m _ => by rw [Pi.mul_apply,Shape.val,mul_assoc]
end Extend
end
end PartPaper

section PartPrescribe
noncomputable section
namespace Extend
open PowerSeries Shape Finset
open scoped Classical
variable {K j : ℕ}
def hollow (K : ℕ) := mon 1 (-seed K)
def normalizer (K : ℕ) := lg (hollow K)
def residue (K : ℕ) := -reserve K - normalizer K
def formula (K : ℕ) := ex (residue K)
def frame (K j : ℕ) := PowerSeries.coeff j (formula K)
def shade (K : ℕ) := 1 + hollow K

lemma hollow_zero (K : ℕ) : constantCoeff (hollow K) = 0 := mon_const (by decide) _
lemma normalizer_zero (K : ℕ) : constantCoeff (normalizer K) = 0 := lg_const (hollow_zero K)
lemma residue_zero (K : ℕ) : constantCoeff (residue K) = 0 := by
  rw [residue,map_sub,map_neg,reserve_zero,normalizer_zero];ring
lemma formula_const (K : ℕ) : constantCoeff (formula K) = 1 := ex_const (residue_zero _)
lemma frame_zero (K : ℕ) : frame K 0 = 1 := by rw [frame,coeff_zero_eq_constantCoeff,formula_const]
lemma paper_eq (K : ℕ) : paper K = shade K * formula K := by
  rw [shade,←ex_log (hollow_zero K),←normalizer,formula,←ex_add (normalizer_zero K) (residue_zero K)]
  rw [residue,show normalizer K + (-reserve K - normalizer K) = -reserve K by ring];rfl
lemma seed_coeff (K j : ℕ) :
    PowerSeries.coeff (j+1) (hollow K * formula K) = -seed K * frame K j := by
  rw [hollow,mon,mul_assoc,coeff_C_mul,pow_one,coeff_succ_X_mul,frame]

lemma frame_repr (K j : ℕ) :
    frame K (j+1) = PowerSeries.coeff (j+1) (paper K) + seed K * frame K j := by
  rw [paper_eq,shade,add_mul,one_mul,map_add,seed_coeff,neg_mul,neg_add_cancel_right,frame]
lemma normalizer_coeff (K : ℕ) (hj : 1 ≤ j) :
    PowerSeries.coeff j (normalizer K) = -layer K j := by
  rw [normalizer,hollow,lg,read_sub_mon,coeff_log,ite_eq_right (by omega)]
  ext t : 1
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.algebraMap_apply,layer,Shape.val]
  push_cast
  rw [pow_succ,show (-seed K t)^j = (-1:ℂ)^j * seed K t ^ j by rw [←mul_pow,neg_one_mul],show (-1:ℂ)^j * -1 / j * ((-1:ℂ)^j * seed K t ^ j) =
      -(1/(j:ℂ)) * (seed K t ^ j) * ((-1:ℂ)^j * (-1)^j) by ring,
    ←mul_pow,neg_mul_neg,one_mul,one_pow];ring

lemma residue_coeff (K : ℕ) (hj : 1 ≤ j) :
    PowerSeries.coeff j (residue K) = -(deposit K j - layer K j) := by
  rw [residue,map_sub,map_neg,reserve_pos _ hj,normalizer_coeff _ hj];ring
lemma deposit_loc (K j : ℕ) : Supp (ledge K j) (ceilL K j) (deposit K j) := by
  apply Supp.sum
  intro i hi
  have hh := zone_log (in_yard.mp hi).1
  exact ((encl_atom _).supp.mono hh.1 hh.2).smul _
lemma frame_loc (h : Strong K) (j : ℕ) : Supp (ledge K j) (ceilL K j) (frame K j) := by
  have hs : Strip (blockL K) (blockL K+1) (residue K) := by
    intro i
    rcases Nat.eq_zero_or_pos i with hi|hi
    · rw [hi,coeff_zero_eq_constantCoeff,residue_zero];exact (encl_zero ..).supp
    rw [residue_coeff K hi]
    exact ((deposit_loc K i).sub (h.layer_smooth hi).supp).neg
  exact (hs.ex (residue_zero _)) j
end Extend
end
end PartPrescribe
