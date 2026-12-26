import Conjectures.Goldbach.Ogp06ModelDivisor.Approx.Factors

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

def cloud (S : Finset ℕ) := numbers S (fun _ => range 2)

def unionMass (W : ℕ → ℝ) (S : Finset ℕ) := ∑ p ∈ S, W p/p

def cloudMass (W : ℕ → ℝ) (S : Finset ℕ) := ∏ p ∈ S, (1+W p/p)

def eulerMass (W : ℕ → ℝ) (S : Finset ℕ) := ∏ p ∈ S, seriesAt p W

lemma mem_cloud (hs : PrimeSet S) :
    n ∈ cloud S ↔ smooth S n ∧ ∀ p ∈ S, n.factorization p ≤ 1 := by
  simp only [cloud,mem_numbers hs,mem_range,show ∀ i : ℕ, i < 2 ↔ i ≤ 1 by omega]

lemma one_term (hw : Weight W) (p : ℕ) :
    ∑ j ∈ range 2, localW p W j = 1 + W p/p := by
  simp [sum_range_succ,localW,hw.one]

lemma cloud_total (hw : Weight W) (hs : PrimeSet S) :
    (∑ n ∈ cloud S, W n/n) = cloudMass W S := by
  refine Eq.trans (sum_congr rfl fun n hn => (profile_local hw hs
    ((mem_cloud hs).mp hn).1).symm) ?_
  rw [cloud,euler hs]
  exact prod_congr rfl fun p _ => one_term hw p

lemma cloud_pos (hw : Weight W) (S : Finset ℕ) : 1 ≤ cloudMass W S :=
  one_le_prod₀ fun p _ => le_add_of_nonneg_right (div_nonneg (hw.pos _) (Nat.cast_nonneg _))

lemma cloud_strict (hw : Weight W) (S : Finset ℕ) : 0 < cloudMass W S :=
  one_pos.trans_le (cloud_pos hw _)

lemma cloud_mark (hw : Weight W) (hs : PrimeSet S) (hp : p ∈ S) :
    (∑ n ∈ cloud S, W n/n * (n.factorization p:ℝ)) =
      W p/p * cloudMass W (S.erase p) := by
  let A (q j : ℕ) := localW q W j * (if q = p then (j:ℝ) else 1)
  have he (n : ℕ) (hn : n ∈ cloud S) : W n/n * (n.factorization p:ℝ) = profile S A n := by
    rw [← profile_local hw hs ((mem_cloud hs).mp hn).1]
    unfold A
    rw [profile_mul]
    congr 1
    rw [profile,prod_eq_single_of_mem p hp]
    · simp
    exact fun q _ he => ite_eq_right he
  rw [sum_congr rfl he,cloud,euler hs,← mul_prod_erase _ _ hp]
  congr 1
  · simp [A,sum_range_succ,localW]
  exact prod_congr rfl fun q hq => by
    simp only [A,ite_eq_right (mem_erase.mp hq).1,mul_one,one_term hw]

lemma factor_log (hs : PrimeSet S) (hn : smooth S n) :
    log n = ∑ p ∈ S, (n.factorization p:ℝ)*log p := by
  have he : (n:ℝ) = ∏ p ∈ S, (p:ℝ)^n.factorization p := by exact_mod_cast (small_eq hn).symm
  rw [he,Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p hp).ne_zero))]
  simp only [Real.log_pow]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

lemma cloud_mono (hw : Weight W) (h : T ⊆ S) : cloudMass W T ≤ cloudMass W S := by
  have h₁ (p : ℕ) : 1 ≤ 1+W p/p := le_add_of_nonneg_right (Sieve.wpos hw p)
  exact prod_le_prod_of_subset_of_one_le₀ h (fun p _ => zero_le_one.trans (h₁ p)) (fun p _ _ => h₁ p)

lemma cloud_log (hw : Weight W) (hs : PrimeSet S) :
    (∑ n ∈ cloud S, W n/n * log n) ≤ cloudMass W S * (∑ p ∈ S, W p * (log p/p)) := by
  have he (n : ℕ) (hn : n ∈ cloud S) :
      W n/n * log n = ∑ p ∈ S, W n/n * (n.factorization p:ℝ) * log p := by
    rw [factor_log hs ((mem_cloud hs).mp hn).1,mul_sum]
    simp_rw [mul_assoc]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_mul,cloud_mark hw hs hp]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hs _ hp).one_le)
  have h := cloud_mono hw (erase_subset p S)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Sieve.wpos hw p)) hl).trans_eq
    (by unfold Sieve.w;ring)

lemma prime_max (f : Form N k χ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → wt k a p ≤ C := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (good_eventual f)
  refine ⟨4+∑ p ∈ range P, wt k a p,add_pos_of_pos_of_nonneg (by norm_num)
    (sum_nonneg fun _ _ => wt_nonneg _),?_⟩
  intro p hp
  rcases lt_or_ge p P with h|h
  · exact (single_le_sum (f:=wt k a) (fun _ _ => wt_nonneg _) (mem_range.mpr h)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hh : wt k a p ≤ 4 := by simpa using ((hP p h hp).2.2 1).trans (by norm_num : (((1:ℕ):ℝ)+1)^2 ≤ 4)
  exact hh.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => wt_nonneg _))

open ErdosStraus.PrimeEstimates.Mertens

lemma primes_eq (X : ℝ) : primes X = primesUpTo ⌊X⌋₊ := by
  ext p
  rw [primes,mem_filter,mem_Icc,mem_primesUpTo]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩

lemma log_budget (f : Form N k χ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∑ p ∈ primes X, wt k a p * (log p/p)) ≤ C*log X := by
  obtain ⟨A,hA,ha⟩ := mertensFirst
  obtain ⟨B,hB,hb⟩ := prime_max f
  refine ⟨1+2*B,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 2,Real.tendsto_log_atTop.eventually_ge_atTop A] with X hx hX
  have hz : 0 ≤ log X := hA.le.trans hX
  calc
    _ ≤ B * ∑ p ∈ primes X, log p/p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hh := primeSet_primes _ _ hp
      exact mul_le_mul_of_nonneg_right (hb _ hh) (div_nonneg
        (Real.log_nonneg (by exact_mod_cast hh.one_le)) (Nat.cast_nonneg _))
    _ ≤ B * (2*log X) := by
      rw [primes_eq]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (ha X hx)).2,hX]) hB.le
    _ ≤ _ := by linarith

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

lemma summable_errors (V : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → |V p| ≤ K * (1/(p:ℝ)^2)) :
    Summable (fun p : ℕ => if p.Prime then |V p| else 0) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp h
  apply (summable_nat_add_iff P).mp
  refine Summable.of_nonneg_of_le (fun p => by split <;> simp) ?_
    ((summable_nat_add_iff P).mpr ((Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2)).mul_left K))
  intro p
  split
  · exact hP _ (by omega) ‹_›
  positivity

lemma uniform_error (V : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → |V p| ≤ K * (1/(p:ℝ)^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, PrimeSet S → |∑ p ∈ S, V p| ≤ C := by
  have hs := summable_errors V hk h
  have hn (p : ℕ) : 0 ≤ if p.Prime then |V p| else 0 := by split <;> simp
  refine ⟨∑' p : ℕ, if p.Prime then |V p| else 0,tsum_nonneg hn,fun S hS => (abs_sum_le_sum_abs _ _).trans ?_⟩
  exact (le_of_eq (sum_congr rfl fun p hp => (ite_eq_left (hS p hp)).symm)).trans
    (hs.sum_le_tsum S (fun p _ => hn p))

lemma log_small {x : ℝ} (hx : 0 ≤ x) : |log (1+x)-x| ≤ x^2 := by
  have hp : 0 < 1+x := by linarith
  have h₁ := Real.one_sub_inv_le_log_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos hp
  have h₃ : x-x^2 ≤ 1-(1+x)⁻¹ := by
    rw [← sub_nonneg]
    field_simp
    nlinarith only [pow_nonneg hx 3]
  exact abs_le.mpr ⟨by linarith,by linarith [sq_nonneg x]⟩

lemma Good.prime (h : Good W p) : W p ≤ 4 := by
  simpa using (h.2.2 1).trans (by norm_num : (((1:ℕ):ℝ)+1)^2 ≤ 4)

lemma Good.cloud_error (h : Good W p) (hw : Weight W) :
    |log (1+W p/p)-W p/p| ≤ 16 * (1/(p:ℝ)^2) := by
  refine (log_small (Sieve.wpos hw p)).trans ?_
  rw [Sieve.w,div_pow,← mul_div_assoc,mul_one]
  have hh : W p^2 ≤ 4^2 := by have := hw.pos p;have := h.prime;gcongr
  exact div_le_div_of_nonneg_right (hh.trans_eq (by norm_num)) (by positivity)

lemma cloud_diff (f : Form N k χ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, PrimeSet S →
      |log (cloudMass (wt k a) S) - unionMass (wt k a) S| ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_error (fun p => log (1+wt k a p/p)-wt k a p/p)
    (by norm_num : (0:ℝ) ≤ 16) (by
      filter_upwards [good_eventual f] with p hp hp'
      exact (hp hp').cloud_error f.weights)
  refine ⟨C,hC,fun S hs => ?_⟩
  rw [cloudMass,Real.log_prod (fun p _ =>
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg (f.weights.pos p) (Nat.cast_nonneg p))).ne'),unionMass,← sum_sub_distrib]
  exact h S hs

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

lemma geom_remainder {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (h : Summable W) (hn : ∀ j, W j ≤ x^j) :
    (∑' j : ℕ, W (j+2)) ≤ 2*x^2 := by
  have hs := hasSum_geometric_of_lt_one hx (show x < 1 by linarith)
  have hi : (1-x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)];linarith
  have ht := hs.mul_right (x^2)
  exact (((summable_nat_add_iff 2).mpr h).tsum_le_tsum
    (fun j => (hn _).trans_eq (pow_add x j 2)) ht.summable).trans
    (ht.tsum_eq.le.trans (mul_le_mul_of_nonneg_right hi (sq_nonneg _)))

lemma Good.extra (h : Good W p) (hw : Weight W) (ha : PrimeData W p) :
    0 ≤ seriesAt p W - (1+W p/p) ∧ seriesAt p W - (1+W p/p) ≤ 32 * (1/(p:ℝ)^2) := by
  have hp := h.1.pos
  have hu : 4/(p:ℝ) ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    (by rw [one_mul];exact_mod_cast h.2.1)
  rw [seriesAt,← ha.2.sum_add_tsum_nat_add 2,one_term hw,add_sub_cancel_left]
  exact ⟨tsum_nonneg fun j => ha.1 _,(geom_remainder (by positivity) hu ha.2 h.local_bd).trans_eq
    (by ring)⟩

lemma Good.series_error (h : Good W p) (hw : Weight W) (ha : PrimeData W p) :
    |log (seriesAt p W)-W p/p| ≤ 32 * (1/(p:ℝ)^2) := by
  obtain ⟨hl,hu⟩ := h.extra hw ha
  have hp : 0 < 1+W p/p := add_pos_of_pos_of_nonneg one_pos (Sieve.wpos hw p)
  have h₁ := Real.log_le_log hp (sub_nonneg.mp hl)
  have h₂ := Real.log_le_sub_one_of_pos (hp.trans_le (sub_nonneg.mp hl))
  have h₃ := (abs_le.mp (h.cloud_error hw)).1
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,show 0 ≤ 1/(p:ℝ)^2 by positivity],by linarith only [h₂,hu]⟩

lemma series_pos (f : Form N k χ a) (hp : p.Prime) : 0 < seriesAt p (wt k a) :=
  zero_lt_one.trans_le (seriesAt_pos f.weights.one (form_data f hp))

lemma euler_one (f : Form N k χ a) (hs : PrimeSet S) : 1 ≤ eulerMass (wt k a) S :=
  one_le_prod₀ fun p hp => seriesAt_pos f.weights.one (form_data f (hs p hp))

lemma euler_pos (f : Form N k χ a) (hs : PrimeSet S) : 0 < eulerMass (wt k a) S :=
  zero_lt_one.trans_le (euler_one f hs)

lemma series_diff (f : Form N k χ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, PrimeSet S →
      |log (eulerMass (wt k a) S) - unionMass (wt k a) S| ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_error (fun p => log (seriesAt p (wt k a))-wt k a p/p)
    (by norm_num : (0:ℝ) ≤ 32) (by
      filter_upwards [good_eventual f] with p hp hp'
      exact (hp hp').series_error f.weights (form_data f hp'))
  refine ⟨C,hC,fun S hs => ?_⟩
  rw [eulerMass,Real.log_prod (fun p hp => (series_pos f (hs p hp)).ne'),unionMass,← sum_sub_distrib]
  exact h S hs

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

def harmonicAt (W : ℕ → ℝ) (X : ℝ) := ∑ n ∈ Icc 1 ⌊X⌋₊, W n/n

lemma floor_log : ∀ᶠ X : ℝ in atTop, log X/2 ≤ log (⌊X⌋₊:ℝ) ∧ log (⌊X⌋₊:ℝ) ≤ log X := by
  have ht : Tendsto (fun X : ℝ => log (⌊X⌋₊:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  filter_upwards [ht.eventually_ge_atTop (log 2),eventually_ge_atTop 2] with X hl h
  have hf : 1 ≤ (⌊X⌋₊:ℝ) := by linarith only [h,Nat.lt_floor_add_one X]
  have hp := zero_lt_one.trans_le hf
  have h' := Real.log_le_log (show 0 < X by linarith)
    (show X ≤ 2*(⌊X⌋₊:ℝ) by linarith only [hf,Nat.lt_floor_add_one X])
  rw [Real.log_mul (by norm_num) hp.ne'] at h'
  exact ⟨by linarith,Real.log_le_log hp (Nat.floor_le (by linarith))⟩

lemma harmonic_compare (hw : Weight W) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*log X ≤ harmonicAt W X ∧ harmonicAt W X ≤ C*log X := by
  obtain ⟨c,hc,h⟩ := hw.lower
  obtain ⟨B,hB,g⟩ := Sieve.upper_square hw
  refine ⟨c/2,B,by positivity,hB,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h,floor_log,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with X h₁ hf hX
  refine ⟨le_trans (by rw [div_mul_eq_mul_div, mul_div_assoc]
                       exact mul_le_mul_of_nonneg_left hf.1 hc.le) h₁,?_⟩
  have hu := g ⌊X⌋₊ (by linarith only [hX,hf.1])
  have ht : Icc 1 ⌊X⌋₊ ⊆ Icc 1 (⌊X⌋₊*⌊X⌋₊) :=
    Icc_subset_Icc_right (by rw [← sq]; exact Nat.le_self_pow (by decide) _)
  exact (sum_le_sum_of_subset_of_nonneg (f:=Sieve.w W) ht (fun _ _ _ => Sieve.wpos hw _)).trans
    (hu.trans (mul_le_mul_of_nonneg_left hf.2 hB.le))

lemma harmonic_prod (hw : Weight W) (hs : PrimeSet S)
    (hb : ∀ p ∈ S, PrimeData W p) (hc : ∀ n ∈ Icc 1 ⌊X⌋₊, n.primeFactors ⊆ S) :
    harmonicAt W X ≤ eulerMass W S := by
  have h (n) (hn : n ∈ Icc 1 ⌊X⌋₊) : smooth S n := ⟨(mem_Icc.mp hn).1,hc n hn⟩
  rw [harmonicAt,← sum_congr rfl (fun n hn => profile_local hw hs (h n hn))]
  exact euler_bound hs h (fun p _ j => hw.local_pos p j)
    (fun p hp J => (hb p hp).2.sum_le_tsum _ fun _ _ => hw.local_pos p _)

lemma euler_low (f : Form N k χ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c*log X ≤ eulerMass (wt k a) (primes X) := by
  obtain ⟨c,_,hc,_,h⟩ := harmonic_compare f.weights
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 0] with X hX hx
  exact hX.1.trans (harmonic_prod f.weights (primeSet_primes X)
    (fun p hp => form_data f (primeSet_primes _ p hp))
    (fun n hn => cover ((Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2)))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

lemma cloud_markov (hw : Weight W) (hs : PrimeSet S) (hy : 0 < Y)
    (h : (∑ p ∈ S, W p * (log p/p)) ≤ Y) :
    cloudMass W S ≤ 2*harmonicAt W (exp (2*Y)) := by
  let U := Icc 1 ⌊exp (2*Y)⌋₊
  have he (n : ℕ) (hn : n ∈ cloud S) : W n/n * (2*Y) ≤
      W n/n * log n + (if n ∈ U then W n/n else 0) * (2*Y) := by
    have hm := ((mem_cloud hs).mp hn).1.1
    have hz : 1 ≤ (n:ℝ) := by exact_mod_cast hm
    split
    · exact le_add_of_nonneg_left (mul_nonneg (Sieve.wpos hw n) (Real.log_nonneg hz))
    next h' =>
      have hx : exp (2*Y) ≤ n := le_of_not_ge
        (fun e => h' (mem_Icc.mpr ⟨hm,(Nat.le_floor_iff (by positivity)).mpr e⟩))
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le (by linarith)).mpr hx)
        (Sieve.wpos hw n)
  have hh := sum_le_sum he
  rw [← sum_mul,cloud_total hw hs,sum_add_distrib,← sum_mul,← sum_filter] at hh
  have h₁ := (cloud_log hw hs).trans (mul_le_mul_of_nonneg_left h (cloud_strict hw S).le)
  have h₂ : (∑ n ∈ (cloud S).filter (· ∈ U), W n/n) ≤ harmonicAt W (exp (2*Y)) :=
    sum_le_sum_of_subset_of_nonneg (show (cloud S).filter (· ∈ U) ⊆ U from
      fun n hn => (mem_filter.mp hn).2) (fun n _ _ => Sieve.wpos hw n)
  apply le_of_mul_le_mul_right _ hy
  linarith only [hh,h₁,mul_le_mul_of_nonneg_right h₂ hy.le]

theorem cloud_high (f : Form N k χ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, cloudMass (wt k a) (primes X) ≤ C*log X := by
  obtain ⟨D,hD,h⟩ := log_budget f
  obtain ⟨_,B,_,hB,g⟩ := harmonic_compare f.weights
  have hd := zero_lt_one.trans_le hD
  have ht : Tendsto (fun X : ℝ => exp (2*(D*log X))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.const_mul_atTop hd).const_mul_atTop
      (by norm_num : (0:ℝ)<2))
  refine ⟨4*B*D,by positivity,?_⟩
  filter_upwards [ht.eventually g,h,Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with X hg hh hx
  refine (cloud_markov f.weights (primeSet_primes X) (by positivity) hh).trans
    ((mul_le_mul_of_nonneg_left hg.2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [Real.log_exp]
  ring

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

def MertensLaw (W : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, |unionMass W (primes X) - center X| ≤ C

theorem weighted_mertens (f : Form N k χ a) : MertensLaw (wt k a) := by
  obtain ⟨c,hc,hl⟩ := euler_low f
  obtain ⟨C,hC,hu⟩ := cloud_high f
  obtain ⟨A,hA,h₁⟩ := series_diff f
  obtain ⟨B,hB,h₂⟩ := cloud_diff f
  refine ⟨A+B+|log c|+|log C|,by positivity,?_⟩
  filter_upwards [hl,hu,Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hL hU hX
  have h₃ := Real.log_le_log (mul_pos hc hX) hL
  have h₄ := Real.log_le_log (cloud_strict f.weights _) hU
  rw [Real.log_mul hc.ne' hX.ne'] at h₃
  rw [Real.log_mul hC.ne' hX.ne'] at h₄
  have hs := primeSet_primes X
  rw [center,abs_le]
  constructor
  · linarith only [h₃,(abs_le.mp (h₁ _ hs)).2,hB,neg_le_abs (log c),abs_nonneg (log C)]
  linarith only [h₄,(abs_le.mp (h₂ _ hs)).1,hA,abs_nonneg (log c),le_abs_self (log C)]

lemma plain_mass (S : Finset ℕ) : unionMass plain S = Gain.Pairs.mass S := rfl

lemma plain_mertens : MertensLaw plain := by
  open ErdosStraus.PrimeEstimates.Mertens in
    obtain ⟨C,hC,h⟩ := mertensSecond
    refine ⟨C+|mertensSecondConstant|,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop 2,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hx hl
    rw [primes_eq]
    refine (abs_sub_le _ (center X+mertensSecondConstant) _).trans ?_
    rw [add_sub_cancel_left]
    exact add_le_add ((h X hx).trans (div_le_self hC.le hl)) le_rfl

lemma primes_mono (h : X ≤ Y) : primes X ⊆ primes Y :=
  fun _ hp => mem_filter.mpr ⟨Icc_subset_Icc_right (Nat.floor_mono h) (mem_filter.mp hp).1,
    (mem_filter.mp hp).2⟩

lemma prime_band (X Y : ℝ) : PrimeSet (band X Y) := fun _ hp => band_prime hp

lemma band_sub (X Y : ℝ) : band X Y = primes Y \ primes X := by
  ext p
  rw [primes_eq,primes_eq,band,window,mem_filter,mem_Ioc,Finset.mem_sdiff,
    ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
    ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,← not_le]
  tauto

lemma unionMass_band (W : ℕ → ℝ) (h : X ≤ Y) :
    unionMass W (band X Y) = unionMass W (primes Y) - unionMass W (primes X) := by
  rw [band_sub,unionMass,unionMass,unionMass,sum_sdiff_eq_sub (primes_mono h)]

lemma size_grow {s : ℝ} (hs : 0 < s) : Tendsto (sizeAt s) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hs).comp Gain.logs)

lemma sizeAt_mono {s t : ℝ} (hl : 1 ≤ log H) (hst : s ≤ t) : sizeAt s H ≤ sizeAt t H :=
  Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl hst)

theorem MertensLaw.band_bound (h : MertensLaw W) {s u : ℝ} (hs : 0 < s) (hu : s < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      |unionMass W (band (sizeAt s H) (sizeAt u H)) - (u-s)*center H| ≤ C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [(size_grow hs).eventually h,(size_grow (hs.trans hu)).eventually h,
    Gain.logs.eventually_ge_atTop 1] with H h₁ h₂ hL
  have hl := zero_lt_one.trans_le hL
  rw [center_size hl] at h₁ h₂
  rw [unionMass_band _ (sizeAt_mono hL hu.le),abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

lemma geom_error {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    |log (1-x)⁻¹-x| ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  have h₃ : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg x)]
  rw [Real.log_inv] at h₂ ⊢
  exact abs_le.mpr ⟨by linarith [sq_nonneg x],by linarith⟩

lemma plain_factor (hp : p.Prime) : seriesAt p plain = (1-1/(p:ℝ))⁻¹ := (plain_sum hp).tsum_eq

lemma plain_pos_factor (hp : p.Prime) : 0 < seriesAt p plain :=
  (plain_factor hp).symm ▸ inv_pos.mpr (sub_pos.mpr (inv_small hp))

lemma plain_series :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, PrimeSet S →
      |log (eulerMass plain S) - unionMass plain S| ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_error (fun p => log (seriesAt p plain)-1/p)
    (by norm_num : (0:ℝ) ≤ 2) (by
      apply Eventually.of_forall
      intro p hp
      have hp' := hp.pos
      have hu : 1/(p:ℝ) ≤ 1/2 := by gcongr;exact_mod_cast hp.two_le
      rw [plain_factor hp]
      simpa only [div_pow,one_pow] using geom_error (by positivity) hu)
  refine ⟨C,hC,fun S hs => ?_⟩
  rw [eulerMass,Real.log_prod (fun p hp => (plain_pos_factor (hs p hp)).ne'),
    unionMass,← sum_sub_distrib]
  exact h S hs

lemma plain_euler_high :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, eulerMass plain (primes X) ≤ C*log X := by
  obtain ⟨A,hA,g⟩ := plain_series
  obtain ⟨B,hB,h⟩ := plain_mertens
  refine ⟨exp (A+B),Real.exp_pos _,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hh hx
  have hs := primeSet_primes X
  have hp : 0 < eulerMass plain (primes X) := prod_pos fun p hp => plain_pos_factor (hs _ hp)
  rw [← Real.log_le_log_iff hp (by positivity),Real.log_mul (Real.exp_pos _).ne' hx.ne',
    Real.log_exp]
  unfold center at hh
  linarith only [(abs_le.mp hh).2,(abs_le.mp (g _ hs)).2]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

lemma adjust_eq (W : ℕ → ℝ) (hs : PrimeSet S) :
    adjust W S = mean W * (eulerMass plain S / eulerMass W S) := by
  rw [adjust,eulerMass,eulerMass,← prod_div_distrib]
  congr 1
  exact prod_congr rfl fun p hp => by
    rw [localF,plain_factor (hs p hp),mul_inv_rev,mul_comm];simp only [div_eq_mul_inv]

lemma ratio_eq (W : ℕ → ℝ) (S T : Finset ℕ) :
    ratioAt W S T = adjust W S / eulerMass W T := by
  rw [ratioAt,prod_inv_distrib,eulerMass,div_eq_mul_inv]

lemma ratio_abs_le (f : Form N k χ a) (S : Finset ℕ) (ht : PrimeSet T) :
    |ratioAt (wt k a) S T| ≤ |adjust (wt k a) S| := by
  rw [ratio_eq,abs_div,abs_of_pos (euler_pos f ht)]
  exact div_le_self (abs_nonneg _) (euler_one f ht)

theorem adjustment (f : Form N k χ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, |adjust (wt k a) (primes X)| ≤ C := by
  obtain ⟨B,hB,h⟩ := plain_euler_high
  obtain ⟨c,hc,g⟩ := euler_low f
  refine ⟨1+|mean (wt k a)| * (B/c),by positivity,?_⟩
  filter_upwards [h,g,Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hX gX hx
  have hs := primeSet_primes X
  have hp : 0 < eulerMass plain (primes X) := prod_pos fun p hp => plain_pos_factor (hs _ hp)
  rw [adjust_eq _ hs,abs_mul,abs_div,abs_of_pos hp,abs_of_pos (euler_pos f hs)]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ B*log X/(c*log X) := by gcongr
    _ = _ := mul_div_mul_right _ _ hx.ne'

lemma MertensLaw.upper (h : MertensLaw W) :
    ∀ᶠ X : ℝ in atTop, unionMass W (primes X) ≤ 2*center X := by
  obtain ⟨C,_,h⟩ := h
  have ht : Tendsto center atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [h,ht.eventually_ge_atTop C] with X hX hx
  linarith only [(abs_le.mp hX).2,hx]

lemma mass_sub (h : S ⊆ T) : Gain.Pairs.mass S ≤ Gain.Pairs.mass T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma mass_bound :
    ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ primes H →
      Gain.Pairs.mass S ≤ 2*center H := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually plain_mertens.upper] with H hH S hs
  exact (mass_sub hs).trans hH

end OGP.Model
end
end
