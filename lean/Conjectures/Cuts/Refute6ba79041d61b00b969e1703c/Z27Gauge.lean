import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z26Issue

section PartGauge
/- Weighted sums of compact multiplier norms, with no completeness assumption. -/
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

def gauge (m : ℕ) (f : Wave) := sInf {x | Encl m (top m) x f}

variable {m n : ℕ} {f g : Wave} {B : ℝ}

lemma gauge_nn (m : ℕ) (f : Wave) : 0 ≤ gauge m f := by
  unfold gauge
  by_cases he : Set.Nonempty {x | Encl m (top m) x f}
  · exact le_csInf he fun _ h => Encl.nn h
  · simp [Set.not_nonempty_iff_eq_empty.mp he]

lemma Encl.ge_gauge (h : Encl m (top m) B f) : gauge m f ≤ B :=
  csInf_le (show BddBelow {x | Encl m (top m) x f} from ⟨0,fun _ h => Encl.nn h⟩) h

lemma Supp.encl_gauge (h : Supp m (top m) f) : Encl m (top m) (gauge m f) f := by
  obtain ⟨B,hb⟩ := h
  have he : Set.Nonempty {x | Encl m (top m) x f} := ⟨B,hb⟩
  refine ⟨gauge_nn ..,hb.cont,hb.herm,fun t => le_csInf he (fun _ h => Encl.bound h t),?_⟩
  intro ψ hp D hd ht
  rcases hd.eq_or_lt with hd|hd
  · subst D;simpa using hb.test ψ hp _ le_rfl ht
  rw [←div_le_iff₀ hd]
  exact le_csInf he fun _ h => (div_le_iff₀ hd).mpr (Encl.test h ψ hp D hd.le ht)

@[simp] lemma gauge_zero (m : ℕ) : gauge m 0 = 0 :=
  le_antisymm (encl_zero (m:ℝ) (top m)).ge_gauge (gauge_nn ..)

lemma gauge_mul (hf : Supp m (top m) f) (hg : Supp n (top n) g) :
    gauge (m+n) (f*g) ≤ gauge m f * gauge n g := by
  apply Encl.ge_gauge
  rw [Nat.cast_add,top_add]
  exact hf.encl_gauge.mul hg.encl_gauge

lemma gauge_sum {ι : Type} (s : Finset ι) (w : ι → Wave)
    (h : ∀ i ∈ s, Supp m (top m) (w i)) :
    gauge m (∑ i ∈ s, w i) ≤ ∑ i ∈ s, gauge m (w i) :=
  (Encl.sum s _ _ fun i hi => (h i hi).encl_gauge).ge_gauge

def Covered (P : PS) := ∀ m : ℕ, Supp m (top m) (PowerSeries.coeff m P)

namespace Covered
variable {P Q : PS}

lemma strip (h : Covered P) : Strip 1 (1+dust) P := by
  intro n;rw [mul_one,mul_comm (n:ℝ)];exact h n
lemma of_strip (h : Strip 1 (1+dust) P) : Covered P := by
  intro n;simpa only [one_mul,mul_one,top,mul_comm (n:ℝ)] using h n
lemma encl (h : Covered P) (n : ℕ) :
    Encl n (top n) (gauge n (PowerSeries.coeff n P)) (PowerSeries.coeff n P) :=
  (h _).encl_gauge

lemma zero : Covered 0 := by intro n;rw [map_zero];exact (encl_zero ..).supp
lemma one : Covered 1 := of_strip (strip_one _ _)
lemma neg (h : Covered P) : Covered (-P) := of_strip h.strip.neg
lemma add (h : Covered P) (g : Covered Q) : Covered (P+Q) := of_strip (h.strip.add g.strip)
lemma sub (h : Covered P) (g : Covered Q) : Covered (P-Q) := of_strip (h.strip.sub g.strip)
lemma mul (h : Covered P) (g : Covered Q) : Covered (P*Q) := of_strip (h.strip.mul g.strip)
lemma pow (h : Covered P) (n : ℕ) : Covered (P^n) := of_strip (h.strip.pow n)
lemma mon (h : Supp m (top m) f) : Covered (Shape.mon m f) :=
  of_strip (strip_mon _ (by rw [mul_one,mul_comm (m:ℝ)];exact h))
lemma ex (h : Covered P) (hz : constantCoeff P = 0) : Covered (ex P) := of_strip (h.strip.ex hz)
lemma lg (h : Covered P) (hz : constantCoeff P = 0) : Covered (lg P) := of_strip (h.strip.lg hz)
lemma sum {ι : Type} (s : Finset ι) (p : ι → PS) (h : ∀ i ∈ s, Covered (p i)) :
    Covered (∑ i ∈ s, p i) := of_strip (Strip.sum _ _ fun i hi => (h i hi).strip)
lemma prod {ι : Type} (s : Finset ι) (p : ι → PS) (h : ∀ i ∈ s, Covered (p i)) :
    Covered (∏ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma convolution (h : Covered P) (g : Covered Q) (n : ℕ) :
    gauge n (PowerSeries.coeff n (P*Q)) ≤ ∑ p ∈ antidiagonal n,
      gauge p.1 (PowerSeries.coeff p.1 P) * gauge p.2 (PowerSeries.coeff p.2 Q) := by
  rw [coeff_mul]
  apply Encl.ge_gauge
  apply Encl.sum
  intro p hp
  rw [←HasAntidiagonal.mem_antidiagonal.mp hp,Nat.cast_add,top_add]
  exact (h.encl _).mul (g.encl _)
end Covered
end Shape
end
end PartGauge

section PartNormSum
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

def gn (M : ℕ) (a : ℝ) (P : PS) :=
  ∑ n ∈ range (M+1), disc a^n * gauge n (PowerSeries.coeff n P)

variable {M m : ℕ} {P Q : PS} {f : Wave} {B : ℝ}
lemma gn_nn (M : ℕ) (a : ℝ) (P : PS) : 0 ≤ gn M a P :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (disc_pos _).le _) (gauge_nn ..)
lemma gn_term (a : ℝ) (P : PS) (hm : m ≤ M) :
    disc a^m * gauge m (PowerSeries.coeff m P) ≤ gn M a P :=
  single_le_sum (f:=fun n => disc a ^ n * gauge n (PowerSeries.coeff n P))
    (fun _ _ => mul_nonneg (pow_nonneg (disc_pos _).le _) (gauge_nn ..))
    (mem_range.mpr (Nat.lt_succ_of_le hm))
lemma gn_mon (M : ℕ) (a : ℝ) (h : Encl m (top m) B f) :
    gn M a (mon m f) ≤ disc a^m * B := by
  have hh := disc_pos a
  unfold gn
  by_cases hm : m ∈ range (M+1)
  · rw [sum_eq_single_of_mem m hm]
    · rw [read_mon,ite_eq_left rfl]
      exact mul_le_mul_of_nonneg_left h.ge_gauge (by positivity)
    · intro i _ hi;rw [read_mon,ite_eq_right hi,gauge_zero,mul_zero]
  rw [sum_eq_zero fun i hi => by rw [read_mon,ite_eq_right (by rintro rfl;contradiction),gauge_zero,mul_zero]]
  exact mul_nonneg (by positivity) h.nn
lemma pn_mon (M : ℕ) (a t : ℝ) (m : ℕ) (f : Wave) :
    pn M (disc a) t (mon m f) ≤ disc a^m * ‖f t‖ := by
  have hh := disc_pos a
  unfold pn
  by_cases hm : m ∈ range (M+1)
  · rw [sum_eq_single_of_mem m hm]
    · rw [read_mon,ite_eq_left rfl]
    · intro i _ hi;rw [read_mon,ite_eq_right hi,Pi.zero_apply,norm_zero,mul_zero]
  rw [sum_eq_zero fun i hi => by rw [read_mon,ite_eq_right (by rintro rfl;contradiction),Pi.zero_apply,norm_zero,mul_zero]]
  positivity

lemma gn_one (M : ℕ) (a : ℝ) : gn M a 1 ≤ 1 := by
  have hh : Encl ((0:ℕ):ℝ) (top 0) 1 1 := by simpa [top] using encl_one
  simpa [mon] using gn_mon M a hh
@[simp] lemma gn_zero (M : ℕ) (a : ℝ) : gn M a 0 = 0 := by simp [gn]

lemma gn_add (M : ℕ) (a : ℝ) (h : Covered P) (g : Covered Q) :
    gn M a (P+Q) ≤ gn M a P + gn M a Q := by
  rw [gn,gn,gn,←sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [map_add,←mul_add]
  exact mul_le_mul_of_nonneg_left ((h.encl n).add (g.encl n)).ge_gauge
    (pow_nonneg (disc_pos _).le _)
lemma gn_neg (M : ℕ) (a : ℝ) (h : Covered P) : gn M a (-P) ≤ gn M a P := by
  refine sum_le_sum fun n _ => ?_
  rw [map_neg]
  exact mul_le_mul_of_nonneg_left (h.encl n).neg.ge_gauge (pow_nonneg (disc_pos _).le _)
lemma gn_sub (M : ℕ) (a : ℝ) (h : Covered P) (g : Covered Q) :
    gn M a (P-Q) ≤ gn M a P + gn M a Q := by
  rw [sub_eq_add_neg];exact (gn_add M a h g.neg).trans (add_le_add le_rfl (gn_neg M a g))
lemma gn_sum {ι : Type} (M : ℕ) (a : ℝ) (s : Finset ι) (p : ι → PS)
    (h : ∀ i ∈ s, Covered (p i)) : gn M a (∑ i ∈ s, p i) ≤ ∑ i ∈ s, gn M a (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (gn_add M a (h i (mem_insert_self ..)) (Covered.sum s p hs)).trans
      (add_le_add le_rfl (ih hs))

lemma gn_mul (M : ℕ) (a : ℝ) (h : Covered P) (g : Covered Q) :
    gn M a (P*Q) ≤ gn M a P * gn M a Q := by
  have hd := disc_pos a
  unfold gn
  apply sum_conv (fun _ => mul_nonneg (by positivity) (gauge_nn ..))
    (fun _ => mul_nonneg (by positivity) (gauge_nn ..))
  intro n _
  apply (mul_le_mul_of_nonneg_left (h.convolution g n) (by positivity)).trans
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun p hp => by
    rw [←HasAntidiagonal.mem_antidiagonal.mp hp,pow_add];ring)
lemma gn_pow (M : ℕ) (a : ℝ) (h : Covered P) (n : ℕ) :
    gn M a (P^n) ≤ gn M a P ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact gn_one ..
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (gn_mul M a (h.pow n) h).trans (mul_le_mul_of_nonneg_right ih (gn_nn ..))
lemma gn_prod {ι : Type} (M : ℕ) (a : ℝ) (s : Finset ι) (p : ι → PS)
    (h : ∀ i ∈ s, Covered (p i)) : gn M a (∏ i ∈ s, p i) ≤ ∏ i ∈ s, gn M a (p i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact gn_one ..
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi]
    exact (gn_mul M a (h i (mem_insert_self ..)) (Covered.prod s p hs)).trans
      (mul_le_mul_of_nonneg_left (ih hs) (gn_nn ..))
end Shape
end
end PartNormSum

section PartNormExp
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical
variable {P : PS} {m M : ℕ} {f : Wave} {a : ℝ}

lemma gauge_rat (h : Supp m (top m) f) (q : ℚ) :
    gauge m (algebraMap ℚ Wave q * f) ≤ |(q:ℝ)| * gauge m f := by
  have he : algebraMap ℚ Wave q = val q := by ext t : 1;simp [val,Pi.algebraMap_apply]
  rw [he]
  exact (h.encl_gauge.smul q).ge_gauge

lemma gn_subst_le (M : ℕ) (a : ℝ) (h : Covered P) {s : Finset ℕ} (q : ℕ → ℚ)
    {Q : PS} (he : ∀ n ≤ M, PowerSeries.coeff n Q = ∑ d ∈ s,
        algebraMap ℚ Wave (q d) * PowerSeries.coeff n (P^d)) :
    gn M a Q ≤ ∑ d ∈ s, |(q d:ℝ)| * (gn M a P)^d := by
  have hd := disc_pos a
  calc
    _ ≤ ∑ n ∈ range (M+1), ∑ d ∈ s, |(q d:ℝ)| *
        (disc a ^ n * gauge n (PowerSeries.coeff n (P^d))) := by
      refine sum_le_sum fun n hn => ?_
      rw [he n (Nat.le_of_lt_succ (mem_range.mp hn))]
      refine (mul_le_mul_of_nonneg_left (gauge_sum _ _ ?_) (by positivity)).trans ?_
      · exact fun d _ => (h.pow d n).rat _
      rw [mul_sum]
      exact sum_le_sum fun d _ =>
        (mul_le_mul_of_nonneg_left (gauge_rat (h.pow d n) _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_comm];refine sum_le_sum fun d _ => ?_
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (gn_pow M a h d) (abs_nonneg _)

lemma gn_ex (M : ℕ) (a : ℝ) (h : Covered P) (hz : constantCoeff P = 0) :
    gn M a (ex P) ≤ Real.exp (gn M a P) := by
  apply (gn_subst_le M a h (s:=range (M+1)) (Q:=ex P)
    (fun d => (1:ℚ) / d.factorial) ?_).trans
  · simpa [div_eq_inv_mul] using Real.sum_le_exp_of_nonneg (gn_nn M a P) (M+1)
  intro n hn
  rw [ex,subst_short hz _ hn]
  simp only [coeff_exp]

lemma gn_lg_sub (h : Covered P) (hz : constantCoeff P = 0) (hu : gn M a P ≤ 1/2) :
    gn M a (lg P-P) ≤ 2 * (gn M a P)^2 := by
  let q := fun d : ℕ => (-1:ℚ)^(d+1) / d
  have he (n) (hn : n ≤ M) : PowerSeries.coeff n (lg P-P) =
      ∑ d ∈ range (M+2) \ {0,1}, algebraMap ℚ Wave (q d) * PowerSeries.coeff n (P^d) := by
    rw [map_sub,lg,subst_short hz _ (show n ≤ M+1 by omega)]
    have hs : ({0,1}:Finset ℕ) ⊆ range (M+2) := by
      intro d hd;simp only [mem_insert,mem_singleton] at hd;rw [mem_range];omega
    rw [←sum_sdiff hs]
    simp only [sum_pair (by decide : (0:ℕ) ≠ 1),coeff_one_log,coeff_zero_eq_constantCoeff,
      constantCoeff_log,one_mul,pow_one,zero_mul,zero_add,add_sub_cancel_right]
    refine sum_congr rfl fun d hd => ?_
    have hh : d ≠ 0 := fun h0 => (mem_sdiff.mp hd).2 (by simp [h0])
    rw [coeff_log,ite_eq_right hh]
  have hp := gn_nn M a P
  apply (gn_subst_le M a h q he).trans
  calc
    _ ≤ ∑ d ∈ range (M+2) \ {0,1}, gn M a P ^ d := by
      refine sum_le_sum fun d hd => mul_le_of_le_one_left (by positivity) ?_
      have hh : d ≠ 0 := fun h0 => (mem_sdiff.mp hd).2 (by simp [h0])
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      simp [q,abs_div,one_div,inv_le_one_of_one_le₀ hd1]
    _ = ∑ d ∈ range M, gn M a P ^ d * gn M a P ^ 2 := by
      have heq : range (M+2) \ {0,1} = (range M).image (·+2) := by
        ext d
        simp only [mem_sdiff,mem_range,mem_insert,mem_singleton,mem_image]
        constructor
        · intro hd;exact ⟨d-2,by omega,by omega⟩
        · rintro ⟨i,hi,rfl⟩;omega
      rw [heq,sum_image (by intro i _ j _ he;dsimp at he;omega)]
      simp only [pow_add]
    _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (geom2 hp hu M) (sq_nonneg _)

lemma gn_lg (h : Covered P) (hz : constantCoeff P = 0) (hu : gn M a P ≤ 1/2) :
    gn M a (lg P) ≤ 2 * gn M a P := by
  have he := (gn_add M a ((h.lg hz).sub h) h).trans (add_le_add (gn_lg_sub h hz hu) le_rfl)
  rw [sub_add_cancel] at he
  nlinarith [gn_nn M a P]
end Shape
end
end PartNormExp
