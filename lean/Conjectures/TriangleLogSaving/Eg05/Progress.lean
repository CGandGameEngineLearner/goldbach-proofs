import Conjectures.TriangleLogSaving.Eg05.Box
import Conjectures.TriangleLogSaving.Eg05.UnitWave

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

structure Segment where
  lo : ℕ
  hi : ℕ

def Segment.base (I : Segment) := Ioc I.lo I.hi
def Segment.primes (I : Segment) := I.base.filter Nat.Prime
def Segment.classSet (I : Segment) (q a : ℕ) := I.primes.filter fun p => p % q = a % q
def Segment.cut (I : Segment) (j : ℕ) : Segment := ⟨min (max I.lo j) I.hi,I.hi⟩

structure Proper (I : Segment) (M : ℕ) : Prop where
  lower : 2 ≤ I.lo
  order : I.lo ≤ I.hi
  upper : I.hi ≤ M

def Progress (M P : ℕ) :=
  ∀ (I : Segment), Proper I M → ∀ q a : ℕ, 0 < q → q ≤ M → a.Coprime q →
    |(∑ p ∈ I.classSet q a, mass p) - (I.base.card : ℝ)/q.totient| ≤ (P:ℝ)^60

structure Smooth (M P : ℕ) (v : ℕ → ℂ) : Prop where
  bounded : ∀ n, ‖v n‖ ≤ 1
  diff : ∀ n, M * ‖v (n+1)-v n‖ ≤ (P:ℝ)

variable {M P q a : ℕ} {I : Segment} {v : ℕ → ℂ}

lemma Segment.base_card (I : Segment) : I.base.card = I.hi - I.lo := Nat.card_Ioc _ _
lemma Proper.cut (h : Proper I M) (j : ℕ) : Proper (I.cut j) M :=
  ⟨le_min (le_max_of_le_left h.lower) (h.lower.trans h.order),min_le_right _ _,h.upper⟩

lemma Segment.cut_base (I : Segment) (j : ℕ) :
    (I.cut j).base = I.base.filter (fun p => j < p) := by
  ext p
  simp only [base,cut,mem_filter,mem_Ioc]
  omega

lemma Segment.cut_class (I : Segment) (j q a : ℕ) :
    (I.cut j).classSet q a = (I.classSet q a).filter (fun p => j < p) := by
  ext p
  simp only [classSet,primes,cut_base,mem_filter]
  tauto

lemma Proper.base_size (h : Proper I M) : I.base.card ≤ M :=
  (I.base_card.le.trans (Nat.sub_le _ _)).trans h.upper
lemma Proper.prime_size (h : Proper I M) : I.primes.card ≤ M :=
  (card_filter_le _ _).trans h.base_size
lemma Proper.hi {n} (h : Proper I M) (hn : n ∈ I.base) : n ≤ M :=
  (mem_Ioc.mp hn).2.trans h.upper
lemma Proper.lo {n} (h : Proper I M) (hn : n ∈ I.base) : 2 < n :=
  h.lower.trans_lt (mem_Ioc.mp hn).1

lemma weighted_sum (T : Finset ℕ) (c v : ℕ → ℂ) (h : ∀ n ∈ T, n ≤ M) :
    ∑ n ∈ T, c n * v n =
      (∑ n ∈ T, c n) * v 0 +
      ∑ j ∈ range M, (∑ n ∈ T.filter (fun n => j < n), c n) * (v (j+1) - v j) := by
  simp_rw [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=range M),← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter]
  have e : (range M).filter (fun j => j < n) = range n := by
    ext j
    simp only [mem_filter,mem_range]
    have := h _ hn
    omega
  rw [e,← mul_sum,sum_range_sub v]
  ring

def discrepancy (I : Segment) (q a : ℕ) (v : ℕ → ℂ) :=
  (∑ p ∈ I.classSet q a, wt p * v p) - (∑ n ∈ I.base, v n)/q.totient

lemma discrepancy_eq (h : Proper I M) (q a : ℕ) (v : ℕ → ℂ) :
    discrepancy I q a v =
      discrepancy I q a (fun _ => 1) * v 0 +
      ∑ j ∈ range M, discrepancy (I.cut j) q a (fun _ => 1) * (v (j+1) - v j) := by
  have hx (n) (hn : n ∈ I.classSet q a) := h.hi (mem_filter.mp (mem_filter.mp hn).1).1
  have hy := weighted_sum I.base (fun _ => (1:ℂ)) v (fun _ => h.hi)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hy
  rw [discrepancy,weighted_sum _ _ _ hx,hy,add_div,Finset.sum_div]
  simp only [discrepancy,Segment.cut_base,Segment.cut_class,sum_const,nsmul_eq_mul,mul_one,
    sub_mul,div_mul_eq_mul_div, sum_sub_distrib]
  ring

lemma Progress.unit (g : Progress M P) (h : Proper I M)
    (hq : 0 < q) (hl : q ≤ M) (ha : a.Coprime q) :
    ‖discrepancy I q a (fun _ => 1)‖ ≤ (P:ℝ)^60 := by
  have e : discrepancy I q a (fun _ => 1) =
      (((∑ p ∈ I.classSet q a, mass p) - (I.base.card : ℝ)/q.totient:ℝ):ℂ) := by
    simp [discrepancy,wt,mass]
  rw [e,Complex.norm_real,Real.norm_eq_abs]
  exact g I h q a hq hl ha

lemma Progress.smooth (g : Progress M P) (hp : 2 ≤ P) (h : Proper I M)
    (hq : 0 < q) (hl : q ≤ M) (ha : a.Coprime q) (hv : Smooth M P v) :
    ‖discrepancy I q a v‖ ≤ (P:ℝ)^62 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hq.trans_le hl
  have ht (j) : ‖discrepancy (I.cut j) q a (fun _ => 1) * (v (j+1) - v j)‖ ≤
      (P:ℝ)^60 * (P/M) := by
    rw [norm_mul]
    exact mul_le_mul (g.unit (h.cut j) hq hl ha) ((le_div_iff₀ hm).mpr
      (by rw [mul_comm]; exact hv.diff j)) (norm_nonneg _) (by positivity)
  rw [discrepancy_eq h]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply le_trans (add_le_add (mul_le_mul (g.unit h hq hl ha) (hv.bounded _)
    (norm_nonneg _) (by positivity)) ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ht j)))
  rw [sum_const,nsmul_eq_mul,card_range,mul_left_comm (M:ℝ),mul_div_cancel₀ _ hm.ne']
  have h1 : 2 ≤ (P:ℝ) := by exact_mod_cast hp
  have h2 : 1+(P:ℝ) ≤ (P:ℝ)^2 := by nlinarith
  convert mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (P:ℝ)^60) using 1 <;> ring

end EG05
end
