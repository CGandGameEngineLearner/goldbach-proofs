import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp06SquareLiouville.Local

-- Sift
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

structure PosMul (W : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ W n
  one : W 1 = 1
  mul : ∀ m n, 0 < m → 0 < n → m.Coprime n → W (m*n) = W m*W n

lemma weight (h : Weight W) : PosMul W :=
  ⟨h.pos,h.one,fun m n _ _ => h.mul m n⟩

lemma unit : PosMul (fun _ => 1) := ⟨by simp,rfl,by simp⟩

def clearOf (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬p ∣ n
def smoothOn (P : Finset ℕ) (n : ℕ) : Prop := n.primeFactors ⊆ P
def primes (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime

def strip (P : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) := if clearOf P n then W n else 0

lemma clear_mul (hr : primes P) : clearOf P (m*n) ↔ clearOf P m ∧ clearOf P n := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _)⟩
  · rintro ⟨hm,hn⟩ p hp hh
    exact ((hr p hp).dvd_mul.mp hh).elim (hm p hp) (hn p hp)

lemma clear_pow (hr : primes P) (hp : p.Prime) (he : p ∉ P) (j : ℕ) :
    clearOf P (p^j) := by
  intro q hq hd
  have h := (hr q hq).dvd_of_dvd_pow hd
  exact he (((Nat.prime_dvd_prime_iff_eq (hr q hq) hp).mp h) ▸ hq)

lemma clear_cop (hm : 0 < m) (h : clearOf P n) (hs : smoothOn P m) :
    n.Coprime m := by
  by_contra he
  obtain ⟨p,hp,hd,he'⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  exact h p (hs (hp.mem_primeFactors he' hm.ne')) hd

lemma strip_insert (p : ℕ) (P : Finset ℕ) (W : ℕ → ℝ) :
    strip (insert p P) W = OGP.cut p (strip P W) := by
  funext n
  have he : clearOf (insert p P) n ↔ ¬p ∣ n ∧ clearOf P n := by
    simp only [clearOf,forall_mem_insert]
  unfold OGP.cut strip
  by_cases h : p ∣ n
  · rw [ite_eq_right (mt (fun hh => (he.mp hh).1) (not_not.mpr h)),ite_eq_left h]
  rw [ite_eq_right h]
  by_cases hu : clearOf P n
  · rw [ite_eq_left (he.mpr ⟨h,hu⟩),ite_eq_left hu]
  · rw [ite_eq_right (mt (fun hh => (he.mp hh).2) hu),ite_eq_right hu]

lemma strip_le (hW : PosMul W) (P : Finset ℕ) (n : ℕ) : strip P W n ≤ W n := by
  unfold strip;split
  · exact le_rfl
  · exact hW.nn _

lemma PosMul.strip (h : PosMul W) (hp : primes P) : PosMul (Sift.strip P W) := by
  constructor
  · intro n
    unfold Sift.strip
    split
    · exact h.nn _
    · exact le_rfl
  · rw [Sift.strip,ite_eq_left (show clearOf P 1 from fun p hh => (hp p hh).not_dvd_one),h.one]
  · intro m n hm hn hc
    simp only [Sift.strip,clear_mul hp,h.mul m n hm hn hc]
    by_cases ha : clearOf P m <;> by_cases hb : clearOf P n <;> simp [ha,hb]
end Sift

end DM
end

-- Pre
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

structure Character (c : ℝ) (f : ℕ → ℂ) : Prop where
  one : f 1 = 1
  mul : ∀ m n, 0 < m → 0 < n → f (m*n) = f m*f n
  small : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
  main : c ≠ 0 → ∀ n, 0 < n → f n = 1

lemma Character.div (h : Character c f) (z : ℝ) : Character (c/z) f :=
  { h with main := fun h1 => h.main (fun h0 => h1 (by rw [h0,zero_div])) }

def pre (W : ℕ → ℝ) (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (W n:ℂ)*f n

def discrepancy (W : ℕ → ℝ) (f : ℕ → ℂ) (c x : ℝ) := pre W f x - c*x

def rate (W : ℕ → ℝ) (f : ℕ → ℂ) (c σ E : ℝ) (N : ℕ) :=
  ∀ x : ℝ, 0 ≤ x → x ≤ N → ‖discrepancy W f c x‖ ≤ E*x^σ

lemma pre_one (h : PosMul W) (hf : Character c f) (hp : p.Prime) (n j : ℕ) :
    ∑ m ∈ pieces n p j (Icc 1 n), (W (p^j*m):ℂ)*f (p^j*m) =
      (W (p^j):ℂ)*f (p^j) * ∑ m ∈ Icc 1 (n/p^j), (OGP.cut p W m:ℂ)*f m := by
  rw [pieces,sum_filter,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have h3 := pow_pos hp.pos j
  have h4 : p^j*m ∈ Icc 1 n := mem_Icc.mpr
    ⟨Nat.mul_pos h3 h1, (mul_comm _ _).le.trans ((Nat.le_div_iff_mul_le h3).mp h2)⟩
  by_cases hd : p ∣ m
  · simp [OGP.cut,hd]
  rw [ite_eq_left ⟨hd,h4⟩,OGP.cut,ite_eq_right hd,h.mul _ _ h3 h1
    ((hp.coprime_iff_not_dvd.mpr hd).pow_left j),hf.mul _ _ h3 h1,Complex.ofReal_mul]
  ring

lemma pre_split (h : PosMul W) (hf : Character c f) (hp : p.Prime) (hx : x ≤ N) :
    pre W f x = ∑ j ∈ range (N+1), (W (p^j):ℂ)*f (p^j) *
      pre (OGP.cut p W) f (x/((p^j:ℕ):ℝ)) := by
  rw [pre,piece_sum hp (Subset.refl _)]
  have hu : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hx
  refine Eq.trans (sum_congr rfl (fun j _ => ?_))
    (sum_subset (range_mono (Nat.succ_le_succ hu)) ?_)
  · rw [pre_one h hf hp,pre,Nat.floor_div_natCast]
  intro j _ hj
  have hn : ⌊x⌋₊ < p^j := lt_of_le_of_lt
    ((Nat.le_succ _).trans (le_of_not_gt (mt mem_range.mpr hj)))
    ((Nat.lt_two_pow_self (n := j)).trans_le (Nat.pow_le_pow_left hp.two_le j))
  rw [pre,Nat.floor_div_natCast,Nat.div_eq_of_lt hn,Icc_eq_empty_of_lt (by decide),
    sum_empty,mul_zero]
end Sift

end DM
end

-- SplitPrime
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def total (N : ℕ) (W : ℕ → ℝ) (p : ℕ) := ∑ j ∈ range (N+1), localW p W j

def tilt (σ : ℝ) (W : ℕ → ℝ) (n : ℕ) := W n / (n:ℝ)^σ

def tail (N : ℕ) (σ : ℝ) (W : ℕ → ℝ) (p : ℕ) :=
  ∑ j ∈ range N, tilt σ W (p^(j+1))

lemma tilt_nn (h : PosMul W) (n : ℕ) (σ : ℝ) : 0 ≤ tilt σ W n :=
  div_nonneg (h.nn _) (by positivity)

lemma tail_nn (h : PosMul W) (N : ℕ) (σ : ℝ) (p : ℕ) : 0 ≤ tail N σ W p :=
  sum_nonneg fun _ _ => tilt_nn h _ _

lemma total_lb (h : PosMul W) (N p : ℕ) : 1 ≤ total N W p := by
  have he : total N W p = tail N 1 W p + 1 := by
    simp only [total,tail,tilt,localW,sum_range_succ',pow_zero,h.one,div_one,
      Nat.cast_pow,Real.rpow_one]
  rw [he]
  exact le_add_of_nonneg_left (tail_nn h _ _ _)

lemma prime_const (h : PosMul W) (hf : Character c f) (hp : p.Prime) (N : ℕ) (x : ℝ) :
    ((c*x:ℝ):ℂ) = ∑ j ∈ range (N+1), (W (p^j):ℂ)*f (p^j) *
      ((c / total N W p * (x/((p^j:ℕ):ℝ)):ℝ):ℂ) := by
  by_cases hc : c = 0
  · simp [hc]
  have hd := zero_lt_one.trans_le (total_lb h N p)
  have ht : c*x = total N W p * (c / total N W p * x) := by field_simp
  rw [ht,Complex.ofReal_mul (total N W p),total,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [hf.main hc _ (pow_pos hp.pos _),localW,Nat.cast_pow,mul_one]
  push_cast;ring

lemma disc_split (h : PosMul W) (hf : Character c f) (hp : p.Prime) (hx : x ≤ N) :
    discrepancy W f c x =
    (∑ j ∈ range N, (W (p^(j+1)):ℂ)*f (p^(j+1)) *
      discrepancy (OGP.cut p W) f (c / total N W p) (x/((p^(j+1):ℕ):ℝ))) +
      discrepancy (OGP.cut p W) f (c / total N W p) x := by
  rw [discrepancy,pre_split h hf hp hx,← Complex.ofReal_mul,prime_const h hf hp N x,← sum_sub_distrib,
    sum_range_succ']
  simp only [pow_zero,h.one,hf.one,Complex.ofReal_mul,Nat.cast_one,div_one,Complex.ofReal_one,one_mul]
  congr 1
  exact sum_congr rfl fun j _ => (mul_sub _ _ _).symm
end Sift

end DM
end

-- Contract
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

lemma pre_small (W : ℕ → ℝ) (f : ℕ → ℂ) (hx : x < 1) : pre W f x = 0 := by
  rw [pre,Nat.floor_eq_zero.mpr hx,Icc_eq_empty_of_lt (by decide),sum_empty]

lemma short_cut (hw : PosMul W) (hf : rate W f c σ E N)
    (hx : 0 ≤ x) (hx' : x ≤ N) (hs : x < 1) (p : ℕ) :
    ‖discrepancy (OGP.cut p W) f (c/total N W p) x‖ ≤ E*x^σ := by
  apply le_trans _ (hf _ hx hx')
  rw [discrepancy,discrepancy,pre_small _ _ hs,pre_small _ _ hs,zero_sub,zero_sub,
    norm_neg,norm_neg,norm_mul,norm_mul,Complex.ofReal_div,norm_div,Complex.norm_real,
    Complex.norm_real,Complex.norm_real]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact div_le_self (norm_nonneg _) ((total_lb hw _ _).trans (Real.le_norm_self _))

lemma term_bound (hw : PosMul W) (h : Character c f) (hd : 0 < n)
    (hx : 0 ≤ x) (W' : ℕ → ℝ) (d : ℝ)
    (hr : ‖discrepancy W' f d (x/n)‖ ≤ B*(x/n)^σ) :
    ‖(W n : ℂ)*f n*discrepancy W' f d (x/n)‖ ≤ tilt σ W n * (B*x^σ) := by
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.nn _)]
  refine (mul_le_mul (mul_le_of_le_one_right (hw.nn _) (h.small n hd))
    hr (norm_nonneg _) (hw.nn _)).trans_eq ?_
  rw [tilt,Real.div_rpow hx (Nat.cast_nonneg _)];ring

lemma rate.cut (hw : PosMul W) (h : Character c f) (hr : rate W f c σ E N)
    (hp : p.Prime) (hb : 0 ≤ B) (hs : E+tail N σ W p*B ≤ B) :
    rate (OGP.cut p W) f (c/total N W p) σ B N := by
  intro x hx hx'
  induction hk : ⌊x⌋₊ using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hl : x < 1
    · have hh : E ≤ B :=
        (le_add_of_nonneg_right (mul_nonneg (tail_nn hw _ _ _) hb)).trans hs
      exact (short_cut hw hr hx hx' hl p).trans (mul_le_mul_of_nonneg_right hh (by positivity))
    let F := fun x => discrepancy (OGP.cut p W) f (c/total N W p) x
    have h1 (j : ℕ) (_hj : j ∈ range N) :
        ‖(W (p^(j+1)):ℂ)*f (p^(j+1))*F (x/((p^(j+1):ℕ):ℝ))‖ ≤
          tilt σ W (p^(j+1)) * (B*x^σ) := by
      have h2 : 1 < p^(j+1) := one_lt_pow₀ hp.one_lt (by omega)
      have h3 := Nat.div_lt_self (show 0 < ⌊x⌋₊ from Nat.floor_pos.mpr (not_lt.mp hl)) h2
      refine term_bound hw h (Nat.zero_lt_of_lt h2) hx _ _ ?_
      exact ih _ (h3.trans_eq hk) _ (by positivity)
        ((div_le_self hx (by exact_mod_cast h2.le)).trans hx') (Nat.floor_div_natCast _ _)
    have he := disc_split hw h hp hx'
    let A := ∑ j ∈ range N, (W (p^(j+1)):ℂ)*f (p^(j+1))*F (x/((p^(j+1):ℕ):ℝ))
    have ha : ‖A‖ ≤ tail N σ W p * (B*x^σ) := by
      rw [tail,sum_mul]
      exact (norm_sum_le ..).trans (sum_le_sum h1)
    change ‖F x‖ ≤ _
    rw [show F x = discrepancy W f c x - A by rw [he];exact (add_sub_cancel_left _ _).symm]
    refine (norm_sub_le _ _).trans ((add_le_add (hr x hx hx') ha).trans ?_)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x^σ))
end Sift

end DM
end

-- Iterate
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def unitCost (N : ℕ) (σ : ℝ) (W : ℕ → ℝ) (P : Finset ℕ) :=
  ∑ p ∈ P, tail N σ W p

def localProd (N : ℕ) (W : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, total N W p

lemma local_lb (h : PosMul W) (N : ℕ) (P : Finset ℕ) :
    1 ≤ localProd N W P := one_le_prod₀ (fun _ _ => total_lb h _ _)

lemma total_strip (hP : primes P) (hp : p.Prime) (hn : p ∉ P) :
    total N (strip P W) p = total N W p := by
  exact sum_congr rfl fun j _ => by
    rw [localW,localW,strip,ite_eq_left (clear_pow hP hp hn j)]

lemma tail_strip (hP : primes P) (hp : p.Prime) (hn : p ∉ P) :
    tail N σ (strip P W) p = tail N σ W p := by
  exact sum_congr rfl fun j _ => by
    rw [tilt,tilt,strip,ite_eq_left (clear_pow hP hp hn _)]

lemma balance (he : 0 ≤ E) (h : 0 ≤ x) (h' : x ≤ 1/2) :
    E + x*(E*Real.exp (2*x)) ≤ E*Real.exp (2*x) := by
  have hh : 1 ≤ (1-x)*Real.exp (2*x) := by
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x))
      (by linarith : 0 ≤ 1-x)
    nlinarith
  linarith only [mul_le_mul_of_nonneg_left hh he]

lemma iterate (hw : PosMul W) (h : Character c f) (hr : rate W f c σ E N)
    (he : 0 ≤ E) (hP : primes P) (hs : ∀ p ∈ P, tail N σ W p ≤ 1/2) :
    rate (strip P W) f (c/localProd N W P) σ
      (E*Real.exp (2*unitCost N σ W P)) N := by
  induction P using Finset.induction_on with
  | empty =>
    have ht : strip ∅ W = W := by ext; simp [strip,clearOf]
    simpa only [ht,localProd,prod_empty,div_one,unitCost,sum_empty,mul_zero,
      Real.exp_zero,mul_one] using hr
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : primes P := fun _ hh => hP _ (mem_insert_of_mem hh)
    have ht := ih hP' (fun _ hh => hs _ (mem_insert_of_mem hh))
    have hn' := tail_nn hw N σ p
    have ha : 0 ≤ E*Real.exp (2*unitCost N σ W P) := by positivity
    have hb := balance ha hn' (hs p (mem_insert_self _ _))
    rw [← tail_strip (W:=W) hP' hp hn] at hb
    have hh := ht.cut (hw.strip hP') (h.div _) hp
      (mul_nonneg ha (Real.exp_pos _).le) hb
    rw [total_strip hP' hp hn,tail_strip hP' hp hn] at hh
    rw [strip_insert,localProd,prod_insert hn,unitCost,sum_insert hn,mul_add,Real.exp_add,
      mul_comm (total N W p),← div_div, mul_comm (Real.exp _),← mul_assoc]
    exact hh
end Sift

end DM
end

-- LocalPower
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def geom (W : ℕ → ℝ) (B : ℝ) (p : ℕ) : Prop := ∀ j : ℕ, W (p^j) ≤ B^j

lemma square_geom (h : ∀ j : ℕ, W (p^j) ≤ ((j:ℝ)+1)^2) : geom W 4 p := by
  intro j
  have he : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  refine (h j).trans ((pow_le_pow_left₀ (by positivity) he 2).trans_eq ?_)
  rw [← pow_mul,mul_comm j,pow_mul];norm_num

lemma rough_power (hp : p.Prime) (he : Real.log p * (1-σ) ≤ 1) :
    (p:ℝ) ≤ 3*(p:ℝ)^σ := by
  have h := (Real.exp_le_exp.mpr he).trans (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rwa [← Real.rpow_def_of_pos hp',Real.rpow_sub hp',Real.rpow_one,
    div_le_iff₀ (by positivity)] at h

lemma tilt_pow (W : ℕ → ℝ) (p j : ℕ) (σ : ℝ) :
    tilt σ W (p^j) = W (p^j) / ((p:ℝ)^σ)^j := by
  rw [tilt,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (j:ℝ),
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

lemma geom.bound (h : geom W B p) (hb : 0 ≤ B) (hp : p.Prime)
    (he : Real.log p * (1-σ) ≤ 1) (j : ℕ) :
    tilt σ W (p^j) ≤ (3*B/(p:ℝ))^j := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [tilt_pow]
  refine (div_le_div_of_nonneg_right (h j) (by positivity : 0 ≤ ((p:ℝ)^σ)^j)).trans ?_
  rw [← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) hp']
  linarith only [mul_le_mul_of_nonneg_left (rough_power hp he) hb]

lemma geom.sum (h : geom W B p) (hb : 0 ≤ B) (hp : p.Prime) (hs : 6*B ≤ p)
    (he : Real.log p * (1-σ) ≤ 1) (m N : ℕ) :
    ∑ j ∈ range N, tilt σ W (p^(j+m)) ≤ 2*(3*B/(p:ℝ))^m := by
  let c := 3*B/(p:ℝ)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h0 : 0 ≤ c := by unfold c;positivity
  have h1 : c ≤ 1/2 := (div_le_iff₀ hp').mpr (by linarith)
  have h2 : c < 1 := by linarith
  have hh : ∑ j ∈ range N, c^j ≤ 2 := by
    apply le_trans ((summable_geometric_of_lt_one h0 h2).sum_le_tsum
      (range N) (fun _ _ => by positivity))
    rw [tsum_geometric_of_lt_one h0 h2,inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (pow_nonneg h0 m))
  rw [sum_mul]
  exact sum_le_sum fun j _ => by rw [← pow_add];exact h.bound hb hp he _

lemma geom.tail (h : geom W B p) (hb : 0 ≤ B) (hp : p.Prime) (hs : 6*B ≤ p)
    (he : Real.log p * (1-σ) ≤ 1) (N : ℕ) :
    Sift.tail N σ W p ≤ 6*B/p :=
  (h.sum hb hp hs he 1 N).trans_eq (by ring)
end Sift

end DM
end

-- Law
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def bare (a : Sound) (n : ℕ) : ℂ := if a.ch = 1 then 1 else a.ch (n:ZMod a.q)
def center (a : Sound) (c : ℝ) : ℝ := if a.ch = 1 then c else 0

lemma bare_rough {a : Sound} {r : ℕ} (ha : a.q ≤ r) (hn : 0 < n) (hr : Rough r n) :
    bare a n = a.ch (n:ZMod a.q) := by
  rw [bare]
  split
  next h =>
    rw [h,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hr.cop hn a.pos ha))]
  next => rfl

lemma bare_char (a : Sound) (c : ℝ) : Character (center a c) (bare a) := by
  unfold bare
  by_cases he : a.ch = 1
  · simp only [center,he,ite_true]
    exact ⟨rfl,by simp,by simp,by simp⟩
  simp only [center,ite_eq_right he]
  exact ⟨by rw [Nat.cast_one,map_one],fun _ _ _ _ => by rw [Nat.cast_mul,map_mul],
    fun _ _ => a.ch.norm_le_one _,fun h => (h rfl).elim⟩

lemma center_div (a : Sound) (c d : ℝ) : center a (c/d) = center a c/d := by
  unfold center;split <;> simp

lemma center_mul (a : Sound) (c d : ℝ) : center a (c*d) = center a c*d := by
  unfold center;split <;> simp

lemma center_small (a : Sound) (hc : 0 ≤ c) : |center a c| ≤ c := by
  unfold center;split <;> simp [abs_of_nonneg hc,hc]

def law (N Q : ℕ) (W : ℕ → ℝ) (c σ E : ℝ) :=
  ∀ a : Sound, a.q ≤ Q → rate W (bare a) (center a c) σ E N

def uniform (W : ℕ → ℝ) (c : ℝ) :=
  ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ η : ℝ, 0 ≤ η → η ≤ d →
    ∀ N Q : ℕ, law N Q W c (1-η) (A*(Q+1))

lemma rate.mono (h : rate W f c σ E N) (he : E ≤ B) : rate W f c σ B N :=
  fun x hx hu => (h x hx hu).trans (mul_le_mul_of_nonneg_right he (by positivity))

lemma law.mono (h : law N q W c σ E) (he : E ≤ B) : law N q W c σ B :=
  fun a ha => (h a ha).mono he

lemma law.strip (h : law N q W c σ E) (hw : PosMul W) (he : 0 ≤ E)
    (hp : primes P) (hs : ∀ p ∈ P, geom W 4 p ∧ 48 ≤ (p:ℝ) ∧ Real.log p * (1-σ) ≤ 1) :
    law N q (Sift.strip P W) (c/localProd N W P) σ
      (E*Real.exp (48*Sound.invs P)) := by
  have h0 (p : ℕ) (hh : p ∈ P) : tail N σ W p ≤ 24/p := by
    obtain ⟨hg,h1,h2⟩ := hs p hh
    exact (hg.tail (by norm_num) (hp p hh) (by linarith) h2 N).trans_eq (by norm_num)
  have h1 (p : ℕ) (hh : p ∈ P) : tail N σ W p ≤ 1/2 := by
    have ht := (hs p hh).2.1
    exact (h0 p hh).trans ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))
  have h2 : unitCost N σ W P ≤ 24*Sound.invs P := by
    rw [Sound.invs,mul_sum]
    exact sum_le_sum fun p hh => (h0 _ hh).trans_eq (by ring)
  intro a ha
  rw [center_div]
  exact (iterate hw (bare_char a c) (h a ha) he hp h1).mono
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) he)
end Sift

end DM
end
