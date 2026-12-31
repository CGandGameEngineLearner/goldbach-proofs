import Conjectures.TriangleLogSaving.Eg05.Progress

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {L M P q d a b : ℕ} [NeZero L] {I : Segment} {v : ℕ → ℂ} {t : ZMod L}

lemma coprime_rem (a q : ℕ) : (a % q).Coprime q ↔ a.Coprime q := by
  rw [@Nat.coprime_comm a q,Nat.Coprime,Nat.Coprime,← Nat.gcd_rec]

lemma coprime_mod {a b q : ℕ} (h : a % q = b % q) : a.Coprime q ↔ b.Coprime q := by
  rw [← coprime_rem a,← coprime_rem b,h]

lemma crt_classes (hc : q.Coprime d) (ha : a.Coprime q) (hb : b.Coprime d) :
    ∃ c : ℕ, c.Coprime (q*d) ∧ ∀ p : ℕ, (p % q = a % q ∧ p % d = b % d) ↔
      p % (q*d) = c % (q*d) := by
  obtain ⟨c,hq,hd⟩ := Nat.chineseRemainder hc a b
  refine ⟨c,((coprime_mod hq).mpr ha).mul_right ((coprime_mod hd).mpr hb),?_⟩
  intro p
  change (p ≡ a [MOD q] ∧ p ≡ b [MOD d]) ↔ p ≡ c [MOD q*d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun h => ⟨h.1.trans hq.symm,h.2.trans hd.symm⟩,
    fun h => ⟨h.1.trans hq,h.2.trans hd⟩⟩

lemma residue_partition (I : Segment) (hq : 0 < q) (hI : q ≤ I.lo)
    (f : ℕ → ℂ) :
    (∑ p ∈ I.primes, f p) = ∑ r ∈ units q, ∑ p ∈ I.classSet q r, f p := by
  have h (p) (hp : p ∈ I.primes) : p % q ∈ units q := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), (coprime_rem _ _).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (hI.trans_lt (mem_Ioc.mp hi).1)))⟩
  rw [← sum_fiberwise_of_maps_to h f]
  exact sum_congr rfl fun r hr => by rw [Segment.classSet,Nat.mod_eq_of_lt
    (mem_range.mp (mem_filter.mp hr).1)]

def primeWave (I : Segment) (t : ZMod L) (v : ℕ → ℂ) :=
  ∑ p ∈ I.primes, wt p * wave t p * v p

lemma unit_partition (I : Segment) (t : ZMod L) (hI : addOrderOf t ≤ I.lo)
    (v : ℕ → ℂ) :
    primeWave I t v = ∑ a ∈ units (addOrderOf t),
      wave t a * ∑ p ∈ I.classSet (addOrderOf t) a, wt p * v p := by
  rw [primeWave,residue_partition _ (addOrderOf_pos _) hI]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have he := (mem_filter.mp hp).2
  rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)] at he
  have hw := wave_shift t (dvd_refl _) p 1
  rw [mul_one,mul_one,he] at hw
  rw [hw,mul_left_comm,mul_assoc]

lemma Progress.prime_wave (g : Progress M P) (hp : 2 ≤ P) (h : Proper I M)
    (ht : addOrderOf t ≤ P) (hI : P ≤ I.lo) (hv : Smooth M P v) :
    ‖primeWave I t v - meanWave t * ∑ n ∈ I.base, v n‖ ≤ (P:ℝ)^63 := by
  have hf := ht.trans hI
  have hm := hf.trans (h.order.trans h.upper)
  rw [unit_partition I t hf,← mean_eq,Finset.sum_div,sum_mul,← sum_sub_distrib]
  apply le_trans (b:=∑ _ ∈ units (addOrderOf t), (P:ℝ)^62)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
    rw [div_mul_eq_mul_div,mul_div_assoc,← mul_sub,norm_mul,norm_wave,one_mul]
    exact g.smooth hp h (addOrderOf_pos _) hm (mem_filter.mp ha).2 hv
  rw [sum_const,nsmul_eq_mul,units_card,pow_succ' (P:ℝ) 62]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.totient_le _).trans ht) (by positivity)

lemma Progress.class_diff (g : Progress M P) (hp : 2 ≤ P) (h : Proper I M)
    (hq : 0 < q) (hd : 0 < d) (hm : q*d ≤ M) (hc : q.Coprime d)
    (ha : a.Coprime q) (hb : b.Coprime d) (hv : Smooth M P v) :
    ‖(∑ p ∈ (I.classSet q a).filter (fun p => p % d = b % d), wt p * v p) -
      (∑ p ∈ I.classSet q a, wt p * v p)/d.totient‖ ≤ 2*(P:ℝ)^62 := by
  obtain ⟨c,hc',he⟩ := crt_classes hc ha hb
  have he' : (I.classSet q a).filter (fun p => p % d = b % d) = I.classSet (q*d) c := by
    ext p
    simp only [Segment.classSet,mem_filter,and_assoc,he]
  have hh := (Nat.le_mul_of_pos_right q hd).trans hm
  have hu := g.smooth hp h hq hh ha hv
  have hx := g.smooth hp h (Nat.mul_pos hq hd) hm hc' hv
  have h1 : 1 ≤ (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [he',two_mul]
  have e : (∑ p ∈ I.classSet (q*d) c, wt p * v p) - (∑ p ∈ I.classSet q a, wt p * v p)/d.totient =
      discrepancy I (q*d) c v - discrepancy I q a v/d.totient := by
    rw [discrepancy,discrepancy,Nat.totient_mul hc,Nat.cast_mul,sub_div,
      div_div,sub_sub_sub_cancel_right]
  rw [e]
  apply (norm_sub_le _ _).trans (add_le_add hx ?_)
  rw [norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) h1).trans hu

lemma Progress.prime_class (g : Progress M P) (hp : 2 ≤ P) (h : Proper I M)
    (ht : addOrderOf t ≤ P) (hI : P ≤ I.lo) (hv : Smooth M P v)
    (hd : 0 < d) (hm : P*d ≤ M) (hc : (addOrderOf t).Coprime d)
    (hb : b.Coprime d) :
    ‖primeWave I t (fun p => if p % d = b % d then v p else 0) -
      primeWave I t v / d.totient‖ ≤ (P:ℝ)^64 := by
  have hf := ht.trans hI
  rw [unit_partition I t hf,unit_partition I t hf,Finset.sum_div,← sum_sub_distrib]
  apply le_trans (b:=∑ _ ∈ units (addOrderOf t), 2*(P:ℝ)^62)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
    simp only [mul_ite,mul_zero,← sum_filter]
    rw [mul_div_assoc,← mul_sub,norm_mul,norm_wave,one_mul]
    exact g.class_diff hp h (addOrderOf_pos _) hd ((Nat.mul_le_mul_right _ ht).trans hm)
      hc (mem_filter.mp ha).2 hb hv
  rw [sum_const,nsmul_eq_mul,units_card]
  have hq := (Nat.totient_le _).trans ht
  convert mul_le_mul (by exact_mod_cast hq : (↑(addOrderOf t).totient:ℝ) ≤ P)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp : (2:ℝ) ≤ P)
      (by positivity : 0 ≤ (P:ℝ)^62)) (by positivity) (by positivity) using 1; ring

end EG05
end
