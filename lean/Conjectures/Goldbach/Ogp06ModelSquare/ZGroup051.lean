import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup050

-- SparseTags
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma most_tau (x : ℝ) : ∃ d : ℝ, 0 < d ∧ scarce x (fun H n => Scale.pw d H < tau n) := by
  obtain ⟨C,hc,he⟩ := tau_harmonic 1
  simp only [pow_one] at he
  let d := C+|x|+1
  refine ⟨d,by unfold d;positivity,fun z hz => ?_⟩
  have hd : C < z+d := by unfold d;linarith [neg_le_abs x]
  filter_upwards [he.le hd] with H hh S hs ht
  apply le_of_mul_le_mul_right _ (pw_pos d H)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum fun n hn => (ht n hn).le).trans ((harmonic_full hs tau_nn).trans
    ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H)).trans_eq ?_))
  rw [pw_add,mul_assoc]

lemma omega_bound (hd : 0 < δ) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, 0 < n → tau n ≤ Scale.pw x H →
      (n.primeFactors.card:ℝ) ≤ Scale.pw δ H := by
  have hu : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [(grow_ll.left (show 0 ≤ |x| / Real.log 2 by positivity)).le hd,grow_ll.nn]
    with H hh he n hn ht
  have hm := Real.log_le_log (by positivity : 0 < (2:ℝ)^n.primeFactors.card)
    ((count_bound n hn).trans ht)
  rw [Real.log_pow,log_pw] at hm
  refine le_trans ?_ hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hu]
  exact hm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) he)

lemma scarce_omega (hd : 0 < δ) (x : ℝ) :
    scarce x (fun H n => Scale.pw δ H < (n.primeFactors.card:ℝ)) := by
  obtain ⟨d,_,he⟩ := most_tau x
  intro z hz
  filter_upwards [he z hz,omega_bound hd d] with H hh hu S hs ht
  exact hh S hs fun n hn => lt_of_not_ge fun hd =>
    (ht n hn).not_ge (hu n (mem_Ioc.mp (hs hn)).1 hd)


lemma scarce_start (x : ℝ) : scarce x (fun H n => (n:ℝ) < H*Scale.pw x H) := by
  intro z hz
  filter_upwards [grow_ll.nn] with H hh S hs ht
  have he : S ⊆ Ioc 0 ⌊H*Scale.pw x H⌋₊ :=
    fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp (hs hn)).1,Nat.le_floor (ht _ hn).le⟩
  have hu := card_le_card he
  rw [Nat.card_Ioc,Nat.sub_zero] at hu
  exact (Nat.cast_le.mpr hu).trans ((Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le)).trans
    (mul_le_mul_of_nonneg_left (pw_mono hh hz.le) (Nat.cast_nonneg _)))

lemma hits_omega (hp : primes P) (hn : 0 < n) :
    ((Mark.hits P n).card:ℝ) ≤ n.primeFactors.card := by
  refine Nat.cast_le.mpr (card_le_card fun p h => ?_)
  obtain ⟨hh,hd⟩ := mem_filter.mp h
  exact Nat.mem_primeFactors.mpr ⟨hp _ hh,hd,hn.ne'⟩
end Twin

end DM
end

-- PartAlgebra
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma part_one (hp : primes P) : part P 1 = 1 := Nat.eq_one_of_dvd_one (part_dvd hp _)

lemma part_product (P : Finset ℕ) (hn : 0 < n) (hm : 0 < m) :
    part P (n*m) = part P n * part P m := by
  simp only [part,powers,Nat.factorization_mul hn.ne' hm.ne',Finsupp.add_apply,pow_add,prod_mul_distrib]

lemma part_id (hp : primes P) (hn : 0 < n) (hs : smoothOn P n) : part P n = n := by
  simpa using part_mul hp hn Nat.one_pos hs (fun p h => (hp p h).not_dvd_one)

lemma part_nest (hp : primes P) (hq : primes Q) (hs : P ⊆ Q) (n : ℕ) :
    part P (part Q n) = part P n := by
  apply Nat.eq_of_factorization_eq (part_pos hp _).ne' (part_pos hp _).ne'
  intro p
  rw [part,part,pow_fac hp,pow_fac hq,part,pow_fac hp]
  split
  next he => rw [ite_eq_left (hs he)]
  rfl

lemma part_pp (hp : primes P) (ht : p.Prime) (k : ℕ) :
    part P (p^k) = if p ∈ P then p^k else 1 := by
  split
  next he =>
    apply part_id hp (pow_pos ht.pos _)
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h,smoothOn]
    rw [smoothOn,Nat.primeFactors_prime_pow h.ne' ht]
    exact singleton_subset_iff.mpr he
  next he =>
    simpa using part_mul hp Nat.one_pos (pow_pos ht.pos k)
      (by simp [smoothOn]) (clear_pow hp ht he k)

def front (W : ℕ → ℝ) (r : ℕ) (n : ℕ) := W (part (small r) n)

lemma project_mul (hw : PosMul W) (hp : primes P) : PosMul (fun n => W (part P n)) := by
  refine ⟨fun _ => hw.nn _,by rw [part_one hp,hw.one],?_⟩
  intro n m hn hm hc
  rw [part_product P hn hm,hw.mul _ _ (part_pos hp _) (part_pos hp _)
    (Nat.Coprime.of_dvd (part_dvd hp n) (part_dvd hp m) hc)]

lemma front_mul (hw : PosMul W) (r : ℕ) : PosMul (front W r) :=
  project_mul hw (small_primes r)

lemma front_pp (hw : PosMul W) (ht : p.Prime) (r k : ℕ) :
    front W r (p^k) = if p ≤ r then W (p^k) else 1 := by
  simp [front,part_pp (small_primes _) ht,mem_small,ht,apply_ite W,hw.one]

lemma front_p (hw : PosMul W) (hp : p.Prime) (r : ℕ) :
    front W r p = if p ≤ r then W p else 1 := by simpa using front_pp hw hp r 1

lemma small_sub (he : r ≤ t) : small r ⊆ small t :=
  fun _ h => mem_small.mpr ⟨(mem_small.mp h).1,(mem_small.mp h).2.trans he⟩

lemma front_id (W : ℕ → ℝ) (hr : r ≤ t) (n : ℕ) :
    front W r (part (small t) n) = front W r n := by
  rw [front,front,part_nest (small_primes _) (small_primes _) (small_sub hr)]
end Twin

end DM
end
