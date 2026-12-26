import Conjectures.Goldbach.Ogp06Pair.ZGroup001

-- ProductLimit
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def remainder (U : ℕ → ℝ) (n : ℕ) := 4608 * normBound U / n

lemma remainder_nn (U : ℕ → ℝ) (n : ℕ) : 0 ≤ remainder U n := by
  unfold remainder normBound
  positivity

lemma single_step (hn : 0 < n) (U : ℕ → ℝ) :
    normBound U * (2304/(n:ℝ)^2) ≤ remainder U n - remainder U (n+1) := by
  have ht : 0 < normBound U := Real.exp_pos _
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold remainder
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

lemma controlled.tail (h : controlled U) :
    ∃ N, ∀ n, N ≤ n → ∀ m, n ≤ m →
      |run U m - run U n| ≤ remainder U n - remainder U m := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  refine ⟨a+1,?_⟩
  intro n hn m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : |run U (m+1) - run U m| ≤ remainder U m - remainder U (m+1) := by
      rw [run,prod_range_succ,run,← mul_sub_one,abs_mul]
      exact (mul_le_mul (h.run_le m) (ha m (by omega)) (abs_nonneg _) (Real.exp_pos _).le).trans
        (single_step (by omega) _)
    exact (abs_sub_le _ _ _).trans ((add_le_add he ih).trans_eq (by ring))

lemma remainder_lim (U : ℕ → ℝ) : Tendsto (remainder U) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma controlled.converges (h : controlled U) :
    Tendsto (run U) atTop (𝓝 (infinite U)) := by
  obtain ⟨a,ha⟩ := h.tail
  have he : CauchySeq (run U) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop a).and
      ((remainder_lim U).eventually (gt_mem_nhds hε))).exists
    refine ⟨n,fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact (ha n hn m hm).trans_lt ((sub_le_self _ (remainder_nn _ _)).trans_lt ht)
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete he
  rwa [infinite,hc.limUnder_eq]

lemma controlled.discount (h : controlled U) :
    ∀ᶠ n : ℕ in atTop, |run U n - infinite U| ≤ remainder U n := by
  obtain ⟨a,ha⟩ := h.tail
  filter_upwards [eventually_ge_atTop a] with n hn
  rw [abs_sub_comm]
  refine le_of_tendsto (h.converges.sub (tendsto_const_nhds (x:=run U n))).abs ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (ha n hn m hm).trans (sub_le_self _ (remainder_nn _ _))
end Duo

end DM
end

-- ProductIdentity
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def volume (W V : ℕ → ℝ) (l : ℤ) (P : Finset ℕ) :=
  ∏ p ∈ P, localJoint W V l p

lemma joint_actual (W V : ℕ → ℝ) (l : ℤ) (p : ℕ) :
    localJoint W V l p = ∑' u : ℕ × ℕ,
      let q := p^(max u.1 u.2 + 1)
      let exactVal := fun (n : ℤ) (i : ℕ) => (p : ℤ)^i ∣ n ∧ ¬ (p : ℤ)^(i+1) ∣ n
      W (p^u.1)*V (p^u.2)*(((range q).filter (fun n : ℕ =>
        exactVal n u.1 ∧ exactVal ((n : ℤ)+l) u.2)).card : ℝ)/q := by
  refine tsum_congr fun u => ?_
  dsimp only
  rw [localMass,mul_div_assoc]
  have he := freq_count (p^(max u.1 u.2 + 1)) (fun n : ℕ =>
    ((p:ℤ)^u.1 ∣ (n:ℤ) ∧ ¬(p:ℤ)^(u.1+1) ∣ (n:ℤ)) ∧
    ((p:ℤ)^u.2 ∣ ((n:ℤ)+l) ∧ ¬(p:ℤ)^(u.2+1) ∣ ((n:ℤ)+l)))
  exact congrArg (fun a : ℝ => W (p^u.1)*V (p^u.2)*a) he

lemma ratio_run (W V : ℕ → ℝ) (l : ℤ) (w : ℕ) :
    run (ratio W V l) (w+1) = volume W V l (small w) /
      (euler (small w) W * euler (small w) V) := by
  have he : (range (w+1)).filter Nat.Prime = small w := by
    ext n
    rw [mem_filter,mem_range,mem_small,Nat.lt_succ_iff,and_comm]
  have h (W : ℕ → ℝ) : (∏ p ∈ small w, normLocal W p) = euler (small w) W := by
    rw [euler,uni,Cal.raw,← prod_mul_distrib]
    rfl
  unfold run ratio
  rw [← prod_filter,he,prod_div_distrib,prod_mul_distrib,h W,h V]
  rfl

lemma normalized (W V : ℕ → ℝ) (l : ℤ) (w : ℕ) (x : ℝ) :
    mean W / euler (small w) W *
      (mean V / euler (small w) V * (x * volume W V l (small w))) =
    x * mean W * mean V * run (ratio W V l) (w+1) := by
  rw [ratio_run]
  simp only [div_eq_mul_inv,mul_inv]
  ring
end Duo

end DM
end

-- Separated
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma lcm_pair (h : (a*b).Coprime (d*e)) :
    (a*d).lcm (b*e) = a.lcm b * d.lcm e := by
  have hc := Nat.Coprime.of_dvd (Nat.lcm_dvd_mul a b) (Nat.lcm_dvd_mul d e) h
  refine Nat.dvd_antisymm (Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
    (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))) ?_
  have h1 := Nat.dvd_lcm_left (a*d) (b*e)
  have h2 := Nat.dvd_lcm_right (a*d) (b*e)
  exact hc.mul_dvd_of_dvd_of_dvd
    (Nat.lcm_dvd (dvd_trans (dvd_mul_right a d) h1) (dvd_trans (dvd_mul_right b e) h2))
    (Nat.lcm_dvd (dvd_trans (dvd_mul_left d a) h1) (dvd_trans (dvd_mul_left e b) h2))

lemma gcd_pair (h : (a*b).Coprime (d*e)) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    (a*d).gcd (b*e) = a.gcd b * d.gcd e := by
  apply Nat.mul_right_cancel (Nat.lcm_pos (Nat.mul_pos ha hd) (Nat.mul_pos hb he))
  rw [Nat.gcd_mul_lcm,lcm_pair h,mul_mul_mul_comm (a.gcd b),Nat.gcd_mul_lcm,Nat.gcd_mul_lcm]
  exact mul_mul_mul_comm a d b e

lemma density_mul (h : (a*b).Coprime (d*e)) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < e) (l : ℤ) :
    density l (a*d) (b*e) = density l a b * density l d e := by
  have hc := Nat.Coprime.of_dvd
    (dvd_trans (Nat.gcd_dvd_left a b) (dvd_mul_right a b))
    (dvd_trans (Nat.gcd_dvd_left d e) (dvd_mul_right d e)) h
  have hs : a.gcd b * d.gcd e ∣ l.natAbs ↔ a.gcd b ∣ l.natAbs ∧ d.gcd e ∣ l.natAbs :=
    ⟨fun hm => ⟨dvd_trans (dvd_mul_right _ _) hm,dvd_trans (dvd_mul_left _ _) hm⟩,
      fun hm => hc.mul_dvd_of_dvd_of_dvd hm.1 hm.2⟩
  unfold density
  rw [lcm_pair h,gcd_pair h ha hb hd he,Nat.cast_mul]
  by_cases h1 : a.gcd b ∣ l.natAbs <;> by_cases h2 : d.gcd e ∣ l.natAbs <;>
    simp [hs,h1,h2]
  exact mul_comm _ _

def entry (W V : ℕ → ℝ) (l : ℤ) (a b : ℕ) :=
  coeff W a * coeff V b * density l a b

lemma entry_mul (hw : PosMul W) (hv : PosMul V) (h : (a*b).Coprime (d*e))
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) (l : ℤ) :
    entry W V l (a*d) (b*e) = entry W V l a b * entry W V l d e := by
  unfold entry
  rw [density_mul h ha hb hd he,coeff_mul hw ha hd
    (Nat.Coprime.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _) h),
    coeff_mul hv hb he (Nat.Coprime.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _) h)]
  ring
end Duo

end DM
end

-- BoxPair
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma sum_coprime (hc : m.Coprime n) (hm : 0 < m) (hn : 0 < n) (W : ℕ → ℝ) :
    ∑ a ∈ (m*n).divisors, W a = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, W (a*b) := by
  have h1 {a b : ℕ} (ha : a ∈ m.divisors) (hb : b ∈ n.divisors) : (a*b).gcd m = a := by
    have hh := Nat.Coprime.of_dvd (Nat.mem_divisors.mp hb).1 (dvd_refl _) hc.symm
    rw [hh.gcd_mul_right_cancel,Nat.gcd_eq_left (Nat.mem_divisors.mp ha).1]
  rw [← sum_product']
  symm
  refine sum_bij (fun s _ => s.1*s.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1,
      (Nat.mul_pos hm hn).ne'⟩
  · rintro ⟨a,b⟩ h ⟨d,e⟩ h' he
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hd,he'⟩ := mem_product.mp h'
    have had : a = d := (h1 ha hb).symm.trans
      ((congrArg (fun x => Nat.gcd x m) he).trans (h1 hd he'))
    change a*b = d*e at he
    subst d
    have hbe := Nat.mul_left_cancel (Nat.pos_of_mem_divisors ha) he
    rw [hbe]
  · intro k hk
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hk).1
    exact ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hb,hn.ne'⟩⟩,rfl⟩

lemma insert_box (hp : p.Prime) (he : p ∉ P) (hP : primes P) (N : ℕ) (W : ℕ → ℝ) :
    ∑ a ∈ Sift.box N (insert p P), W a =
      ∑ i ∈ range (N+1), ∑ b ∈ Sift.box N P, W (p^i*b) := by
  let d := powers P (fun _ => N)
  have hc : p.Coprime d := by
    refine hp.coprime_iff_not_dvd.mpr fun hd => he ?_
    exact box_smooth (N:=N) (n:=d) hP (Nat.mem_divisors.mpr ⟨dvd_refl _,(pow_pos' hP (fun _ => N)).ne'⟩)
      (hp.mem_primeFactors hd (pow_pos' hP _).ne')
  have hh : powers (insert p P) (fun _ => N) = p^N*d := prod_insert he
  unfold Sift.box
  rw [hh,sum_coprime (hc.pow_left N) (pow_pos hp.pos N) (pow_pos' hP _),
    Nat.sum_divisors_prime_pow hp]
end Duo

end DM
end

-- Tensor
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def double (W V : ℕ → ℝ) (l : ℤ) (S T : Finset ℕ) :=
    ∑ a ∈ S, ∑ b ∈ T, entry W V l a b

def piece (W V : ℕ → ℝ) (l : ℤ) (p N : ℕ) :=
    ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), entry W V l (p^i) (p^j)

lemma box_product (hw : PosMul W) (hv : PosMul V) (hP : primes P) (l : ℤ) (N : ℕ) :
    double W V l (Sift.box N P) (Sift.box N P) = ∏ p ∈ P, piece W V l p N := by
  induction P using Finset.induction_on with
  | empty => simp [double,Sift.box,powers,entry,coeff_one,hw.one,hv.one,density]
  | @insert p P hne ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : primes P := fun q h => hP q (mem_insert_of_mem h)
    have hcop {d : ℕ} (hd : d ∈ Sift.box N P) : p.Coprime d :=
      hp.coprime_iff_not_dvd.mpr fun hdv =>
        hne (box_smooth hP' hd (hp.mem_primeFactors hdv (box_pos hd).ne'))
    rw [prod_insert hne,← ih hP']
    unfold double piece
    rw [insert_box hp hne hP',sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [insert_box hp hne hP']
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    apply entry_mul hw hv _ (pow_pos hp.pos i) (pow_pos hp.pos j) (box_pos hd) (box_pos he)
    rw [← pow_add]
    exact ((hcop hd).mul_right (hcop he)).pow_left _
end Duo

end DM
end

-- TensorLimit
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma tend_piece (hl : l ≠ 0) (hp : p.Prime)
    (hs : Summable (localW p W)) (ht : Summable (localW p V)) :
    Tendsto (piece W V l p) atTop (𝓝 (localJoint W V l p)) := by
  rw [joint_expansion hl hp hs ht]
  have h : Tendsto (fun i : ℕ => range (i+1)) atTop atTop :=
    tendsto_finset_range.comp (tendsto_add_atTop_nat 1)
  have h' := h.prodMk h
  rw [prod_atTop_atTop_eq] at h'
  have hlm := tendsto_finsetProd_atTop.comp h'
  have ht' := (block_sum hl hp.pos (sum_coeff hp hs) (sum_coeff hp ht) 0 0).hasSum
  apply (Tendsto.comp ht' hlm).congr'
  filter_upwards with n
  simp [Function.comp_def,sum_product,piece,entry,blockTerm]

lemma tend_double (hl : l ≠ 0) (hw : PosMul W) (hv : PosMul V)
    (hs : moments W) (ht : moments V) (hP : primes P) :
    Tendsto (fun N => double W V l (Sift.box N P) (Sift.box N P)) atTop
      (𝓝 (volume W V l P)) := by
  simp_rw [box_product hw hv hP,volume]
  exact tendsto_finsetProd _ fun p hp =>
    tend_piece hl (hP _ hp) (hs _ (hP _ hp)) (ht _ (hP _ hp))
end Duo

end DM
end

-- MajorCoeff
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def amplitude (W : ℕ → ℝ) (n : ℕ) := |coeff W n|

lemma amp_pos (hw : PosMul W) : PosMul (amplitude W) := by
  refine ⟨fun _ => abs_nonneg _, by rw [amplitude,coeff_one,hw.one,abs_one],?_⟩
  intro a b ha hb hc
  rw [amplitude,coeff_mul hw ha hb hc,abs_mul]; rfl

lemma amp_pow (hp : p.Prime) (hw : PosMul W) (σ : ℝ) (i : ℕ) :
    tilt σ (amplitude W) (p^(i+1)) ≤ tilt σ W (p^(i+1)) +
      tilt σ W (p^i) * tilt σ (fun _ => 1) p := by
  have he : |coeff W (p^(i+1))| ≤ W (p^(i+1)) + W (p^i) := by
    rw [coeff_succ hp]
    simpa only [abs_of_nonneg (hw.nn _)] using abs_sub (W (p^(i+1))) (W (p^i))
  refine (div_le_div_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ ((p^(i+1):ℕ):ℝ)^σ)).trans_eq ?_
  unfold tilt
  rw [add_div,pow_succ,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_comm,mul_one]

lemma amp_tail (hp : p.Prime) (hw : PosMul W) (hN : 0 < N) (σ : ℝ) :
    1 + tail N σ (amplitude W) p ≤
      (1 + tail N σ W p) * (1 + tail N σ (fun _ => 1) p) := by
  have ha : ∑ j ∈ range N, tilt σ W (p^j) ≤ 1 + tail N σ W p := by
    have he := sum_le_sum_of_subset_of_nonneg (f:=fun j => tilt σ W (p^j))
      (range_mono (Nat.le_succ N)) (fun _ _ _ => tilt_nn hw _ _)
    rw [sum_range_succ', pow_zero, (hw.tilt σ).one,add_comm] at he
    exact he
  have hb : tilt σ (fun _ => 1) p ≤ tail N σ (fun _ => 1) p := by
    have hit := single_le_sum
      (f:=fun j => tilt σ (fun _ => 1) (p^(j+1))) (fun _ _ => tilt_nn Sift.unit _ _)
      (mem_range.mpr hN)
    rw [Nat.zero_add,pow_one] at hit
    exact hit
  have hu := sum_le_sum (s:=range N) (fun i _ => amp_pow hp hw σ i)
  rw [sum_add_distrib,← sum_mul] at hu
  rw [mul_add,mul_one,add_assoc (1:ℝ)]
  unfold tail
  exact add_le_add_right (hu.trans (add_le_add_right
    (mul_le_mul ha hb (tilt_nn Sift.unit _ _) (by linarith [tail_nn hw N σ p])) _)) _

lemma amp_bound (hp : primes P) (hw : PosMul W) (hN : 0 < N) (σ : ℝ) :
    cash N σ (amplitude W) P ≤ cash N σ W P * cash N σ (fun _ => 1) P := by
  unfold cash
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (tail_nn (amp_pos hw) _ _ _)) (fun p he => amp_tail (hp _ he) hw hN σ)
end Duo

end DM
end

-- DoubleErr
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def load (W : ℕ → ℝ) (S : Finset ℕ) := Sound.pop S (amplitude W)

lemma load_nn (W : ℕ → ℝ) (S : Finset ℕ) : 0 ≤ load W S :=
  sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

lemma double_cost (hl : l ≠ 0) (hS : ∀ a ∈ S, 0 < a)
    (hT : ∀ b ∈ T, 0 < b) (W V : ℕ → ℝ) : |double W V l S T| ≤
      l.natAbs * (load W S * load V T) := by
  unfold double load Sound.pop
  rw [sum_mul,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  rw [mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b hb => ?_)
  rw [entry,abs_mul,abs_of_nonneg (density_nn _ _ _),abs_mul]
  refine (mul_le_mul_of_nonneg_left (density_le hl (hS a ha) (hT b hb))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
  rw [amplitude,amplitude,div_mul_div_comm]
  simp only [div_eq_mul_inv]
  ring

lemma double_split (hs : P ⊆ S) (ht : Q ⊆ T) (W V : ℕ → ℝ) (l : ℤ) :
    double W V l S T - double W V l P Q =
      double W V l (S \ P) T + double W V l P (T \ Q) := by
  unfold double
  simp_rw [sum_sdiff_eq_sub hs,sum_sdiff_eq_sub ht]
  rw [sum_sub_distrib]
  ring

lemma double_cut (hl : l ≠ 0) (hP : primes P) (hk : M ≤ N)
    (W V : ℕ → ℝ) : |double W V l (Sift.box N P) (Sift.box N P) -
      double W V l (sm M P) (sm M P)| ≤
    l.natAbs * (load W (Sift.box N P \ sm M P) * load V (Sift.box N P)) +
    l.natAbs * (load W (sm M P) * load V (Sift.box N P \ sm M P)) := by
  have hsub : sm M P ⊆ sm N P :=
    filter_subset_filter _ (Ioc_subset_Ioc le_rfl hk)
  have hs := hsub.trans (sm_sub_box hP N)
  rw [double_split hs hs]
  exact (abs_add_le ..).trans (add_le_add
    (double_cost hl (fun _ h => box_pos (mem_sdiff.mp h).1) (fun _ h => box_pos h) _ _)
    (double_cost hl (fun _ h => sm_pos h) (fun _ h => box_pos (mem_sdiff.mp h).1) _ _))
end Duo

end DM
end

-- MassLimits
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma cut_pos (u : ℝ) (H : ℕ) : 0 < Scale.bottom u H :=
  Nat.floor_pos.mpr (top_one _ _).le

lemma envelope (hw : Tame J κ Z W) (hv : 0 < v) (he : v ≤ grain) :
    ∀ᶠ H : ℕ in atTop, ∀ P, P ⊆ zone v H → ∀ N,
      cash N (Scale.sigma v H) W P ≤ Scale.pw 1 H := by
  have hz := ((invs_at hv).mul 24).exp.left (zero_le_one.trans hw.base)
  filter_upwards [hw.tilted hv,hz.le (by unfold grain at he; linarith : 24*v < 1)]
    with H hh hu P hp N
  exact (cash_sub hw.toPosMul hp _ _).trans ((hh N).trans hu)

def level (u v : ℝ) (H : ℕ) := Scale.pw 2 H / Scale.top (u + -v) H
lemma level_nn (u v : ℝ) (H : ℕ) : 0 ≤ level u v H :=
  div_nonneg (pw_pos _ _).le (top_pos _ _).le

lemma level_negl (he : v < u) : vanish (level u v) := by
  have hs := (pw_grow 2).vanish_mul (inv_top (show 0 < u + -v by linarith))
  unfold level
  simpa only [← div_eq_mul_one_div] using hs

def budgets (W : ℕ → ℝ) (u v : ℝ) (H : ℕ) (P : Finset ℕ) :=
    load W (sm (Scale.bottom u H) P) ≤ Scale.pw 2 H ∧
    ∀ N ≥ Scale.bottom u H, load W (Sift.box N P) ≤ Scale.pw 2 H ∧
      load W (Sift.box N P \ sm (Scale.bottom u H) P) ≤ level u v H

lemma budgets_ok (hw : Tame J κ Z W) (h1 : Tame J κ Z (fun _ => 1))
    (hv : 0 < v) (he : v ≤ grain) (u : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ P, P ⊆ zone v H → budgets W u v H P := by
  filter_upwards [envelope hw hv he,envelope h1 hv he] with H hf hg P hp
  have hP : primes P := fun p h => zone_p _ _ _ (hp h)
  have hr {S : Finset ℕ} {N : ℕ} (hn : 0 < N) (hs : S ⊆ Sift.box N P)
      {y : ℝ} (hy : 0 < y) (hd : ∀ n ∈ S, y ≤ n) :
      load W S ≤ Scale.pw 2 H / y^(Scale.pw (-v) H) := by
    have h := rankin (amp_pos hw.toPosMul) hP hs hy hd (sig_le v H)
    rw [Scale.sigma,sub_sub_cancel] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hy.le _))
    rw [show (2:ℝ) = 1+1 by norm_num,pw_add]
    exact (amp_bound hP hw.toPosMul hn _).trans (mul_le_mul (hf P hp N) (hg P hp N)
      (zero_le_one.trans (cash_lb Sift.unit _ _ _)) (pw_pos _ _).le)
  have hu {S : Finset ℕ} {N : ℕ} (hn : 0 < N) (hs : S ⊆ Sift.box N P) :
      load W S ≤ Scale.pw 2 H := by
    simpa only [Real.one_rpow,div_one] using hr hn hs zero_lt_one
      (fun n h => Nat.one_le_cast.mpr (box_pos (hs h)))
  refine ⟨hu (cut_pos _ _) (sm_sub_box hP _),fun N hn =>
    ⟨hu ((cut_pos _ _).trans_le hn) (Subset.refl _),?_⟩⟩
  rw [level,← top_raise]
  refine hr ((cut_pos _ _).trans_le hn) sdiff_subset (top_pos _ _) ?_
  intro n hn
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
  have ho : Scale.bottom u H < n := lt_of_not_ge fun hh => hb
    (mem_filter.mpr ⟨mem_Ioc.mpr ⟨box_pos ha,hh⟩,box_smooth hP ha⟩)
  exact (Nat.floor_lt (top_pos _ _).le |>.mp ho).le
end Duo

end DM
end

-- VolumeEstimate
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma volume_est (hl : l ≠ 0) (hw : PosMul W) (hv : PosMul V)
    (hs : moments W) (ht : moments V) (hP : primes P)
    (hW : budgets W u v H P) (hV : budgets V u v H P) :
    |double W V l (sm (Scale.bottom u H) P) (sm (Scale.bottom u H) P) - volume W V l P| ≤
      l.natAbs * (level u v H * Scale.pw 2 H) + l.natAbs * (Scale.pw 2 H * level u v H) := by
  rw [abs_sub_comm]
  have hm := tend_double hl hw hv hs ht hP
  refine le_of_tendsto (hm.sub_const _).abs ?_
  filter_upwards [eventually_ge_atTop (Scale.bottom u H)] with N hn
  refine (double_cut hl hP hn W V).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul (hW.2 N hn).2 (hV.2 N hn).1 (load_nn ..) (level_nn ..)) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul hW.1 (hV.2 N hn).2 (load_nn ..) (pw_pos _ _).le) (Nat.cast_nonneg _))

lemma volume_main (hl : l ≠ 0) (hw : Tame J κ Z W) (hg : Tame J κ Z V)
    (h1 : Tame J κ Z (fun _ => 1)) (hs : moments W) (ht : moments V)
    (hv : 0 < v) (he : v ≤ grain) (hu : v < u) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ P, P ⊆ zone v H →
      |double W V l (sm (Scale.bottom u H) P) (sm (Scale.bottom u H) P) - volume W V l P| ≤
        Scale.pw x H := by
  have h := level_negl hu
  have hc := grow_const (Nat.cast_nonneg (α:=ℝ) l.natAbs)
  have ha := (hc.vanish_mul (h.mul (pw_grow 2))).add
    (hc.vanish_mul ((pw_grow 2).vanish_mul h))
  filter_upwards [budgets_ok hw h1 hv he u,budgets_ok hg h1 hv he u,
    (ha (x-1)).le (by linarith : x-1 < x)] with H hf hu' hk P hp
  exact (volume_est hl hw.toPosMul hg.toPosMul hs ht
    (fun p h' => zone_p _ _ _ (hp h')) (hf P hp) (hu' P hp)).trans hk

lemma short_cost (hb : budgets W u v H P) :
    ∑ n ∈ sm (Scale.bottom u H) P, |coeff W n| ≤ Scale.top u H * Scale.pw 2 H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.1 (top_pos _ _).le)
  rw [load,Sound.pop,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [amplitude,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (sm_pos hn)),mul_comm]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (sm_le hn)).trans
    (Nat.floor_le (top_pos _ _).le)) (abs_nonneg _)
end Duo

end DM
end
