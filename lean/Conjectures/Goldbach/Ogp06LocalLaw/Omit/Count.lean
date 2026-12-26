import Conjectures.Goldbach.Ogp06LocalLaw.Center.Expand

section
/-! Count with multiplicity away from the fixed primes of the level and shift. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical Real
namespace OGP.Gain.Pairs

def regular (N : ℕ) (h : ℤ) (r : ℕ) := r.primeFactors.filter (Admissible N h)
def trim (N : ℕ) (h : ℤ) (r : ℕ) := ∑ p ∈ regular N h r, r.factorization p
def eligible (N : ℕ) (h : ℤ) (Y : ℝ) := (band 0 Y).filter (Admissible N h)
def missing (N : ℕ) (h : ℤ) (X : ℝ) := eligible N h (levelAt X) \ pool X

variable {N p r : ℕ} {h : ℤ} {X Y : ℝ}

lemma omega_sum (r : ℕ) : omega r = ∑ p ∈ r.primeFactors, r.factorization p := by
  simpa only [Finsupp.sum,Nat.support_factorization,ArithmeticFunction.cardFactors_apply,omega] using
    (ArithmeticFunction.cardFactors_eq_sum_factorization (n := r))

lemma reg_mem : p ∈ regular N h r ↔ Admissible N h p ∧ p ∣ r ∧ r ≠ 0 := by
  simp only [regular,mem_filter,Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨_,hp,h₀⟩,ha⟩ => ⟨ha,hp,h₀⟩,fun ⟨ha,hp,h₀⟩ => ⟨⟨ha.1,hp,h₀⟩,ha⟩⟩

lemma elig_mem (hy : 0 ≤ Y) : p ∈ eligible N h Y ↔ Admissible N h p ∧ (p:ℝ) ≤ Y := by
  rw [eligible,mem_filter,mem_band le_rfl hy]
  exact ⟨fun ⟨⟨_,_,hu⟩,ha⟩ => ⟨ha,hu⟩,
    fun ⟨ha,hu⟩ => ⟨⟨ha.1,Nat.cast_pos.mpr ha.1.pos,hu⟩,ha⟩⟩

lemma Setup.inc (s : Setup N h X) : pool X ⊆ eligible N h (levelAt X) := by
  intro p hp
  exact (elig_mem (zero_le_one.trans s.level_one)).mpr
    ⟨s.admissible hp,(pool_mem hp).2.2.trans s.z_le⟩

lemma Setup.lost_mass (s : Setup N h X) : mass (missing N h X) ≤ 6*Real.log (center X) := by
  have hs : eligible N h (levelAt X) ⊆ band 0 X := by
    intro p hp
    obtain ⟨ha,hu⟩ := (elig_mem (zero_le_one.trans s.level_one)).mp hp
    exact (mem_band le_rfl (zero_le_one.trans s.one.le)).mpr
      ⟨ha.1,Nat.cast_pos.mpr ha.1.pos,hu.trans s.level_le⟩
  have hh : mass (missing N h X) = mass (eligible N h (levelAt X)) - mass (pool X) :=
    sum_sdiff_eq_sub s.inc
  linarith only [hh,mass_le hs,s.all,(abs_le.mp s.primes).1]

lemma reg_le (N : ℕ) (h : ℤ) (r : ℕ) : trim N h r ≤ omega r := by
  rw [omega_sum,trim]
  exact sum_le_sum_of_subset (filter_subset _ _)

lemma log_factor (N : ℕ) (h : ℤ) (r : ℕ) :
    ∑ p ∈ regular N h r, (r.factorization p:ℝ)*Real.log p ≤ Real.log r := by
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)

lemma val_pos (hp : p ∈ regular N h r) : 1 ≤ r.factorization p := by
  obtain ⟨hp,hd,hr⟩ := reg_mem.mp hp
  exact (hp.1.pow_dvd_iff_le_factorization hr).mp (by rwa [pow_one])

lemma Setup.short_le (s : Setup N h X) (hr : r ≠ 0) :
    (hits (pool X) r).card ≤ trim N h r := by
  have hs : hits (pool X) r ⊆ regular N h r := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_hits.mp hp
    exact reg_mem.mpr ⟨s.admissible hp,hd,hr⟩
  have hh := sum_le_sum (s := hits (pool X) r) (f := fun _ => (1:ℕ))
    (g := fun p => r.factorization p) fun p hp => val_pos (hs hp)
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (sum_le_sum_of_subset hs)

end OGP.Gain.Pairs
end
end

section
/-! A deterministic bound for repeated factors. When an entire prime
power exceeds the distribution level, either a long initial segment of
its powers is visible, or it can be charged against the logarithm. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical Real
namespace OGP.Gain.Pairs

def extra (Y : ℝ) (h : ℤ) (n p : ℕ) :=
  ∑ j ∈ Icc 2 ⌊Y⌋₊, if (p:ℝ)^j ≤ Y then hit h n (p^j) else 0

def repeats (N : ℕ) (h : ℤ) (Y : ℝ) (n : ℕ) :=
  ∑ p ∈ eligible N h Y, extra Y h n p

variable {N n p v j : ℕ} {h : ℤ} {X Y : ℝ}

lemma extra_nn (Y : ℝ) (h : ℤ) (n p : ℕ) : 0 ≤ extra Y h n p :=
  sum_nonneg fun j _ => ite_nonneg (hit_range h n (p^j)).1 le_rfl

lemma repeats_nn (N : ℕ) (h : ℤ) (Y : ℝ) (n : ℕ) : 0 ≤ repeats N h Y n :=
  sum_nonneg fun _ _ => extra_nn _ _ _ _

lemma visible (hp : p.Prime) (hdiv : p^j ∣ index h n) (hy : (p:ℝ)^j ≤ Y) :
    ((j-1:ℕ):ℝ) ≤ extra Y h n p := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hj : j ≤ ⌊Y⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast
    ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.two_le j)) : (j:ℝ) ≤ p^j) hy)
  let g := fun k : ℕ => if (p:ℝ)^k ≤ Y then hit h n (p^k) else 0
  have hs : (∑ _ ∈ Icc 2 j, (1:ℝ)) ≤ ∑ k ∈ Icc 2 j, g k := by
    refine sum_le_sum fun k hk => ?_
    have hkj := (mem_Icc.mp hk).2
    unfold g
    rw [ite_eq_left ((pow_le_pow_right₀ hp1 hkj).trans hy),
        hit_index,ite_eq_left ((pow_dvd_pow p hkj).trans hdiv)]
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,show j+1-2=j-1 by omega] at hs
  exact hs.trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hj)
    fun k _ _ => ite_nonneg (hit_range h n _).1 le_rfl)

lemma scale_power (hx : 0 < X) : levelAt X ^ 3000 = X^3 := by
  rw [levelAt,← Real.rpow_mul_natCast hx.le,Nat.cast_ofNat,
    show (1:ℝ)/1000*3000=3 by norm_num,Real.rpow_ofNat]

lemma shorter (hx : 0 < X) (hp : p.Prime) (hu : (p:ℝ)^v ≤ X^3) :
    (p:ℝ)^(v/3000) ≤ levelAt X := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  apply le_of_pow_le_pow_left₀ (by decide : (3000:ℕ) ≠ 0) (by unfold levelAt; positivity)
  rw [scale_power hx,← pow_mul]
  exact (pow_le_pow_right₀ hp1 (Nat.div_mul_le_self _ _)).trans hu

lemma many_repeats (hx : 0 < X) (hp : p.Prime) (hv : 6000 ≤ v)
    (hdiv : p^v ∣ index h n) (hu : (p:ℝ)^v ≤ X^3) :
    (p:ℝ) ≤ levelAt X ∧ (v:ℝ) ≤ 10000 * extra (levelAt X) h n p := by
  have hj : 2 ≤ v/3000 := by omega
  have he := shorter hx hp hu
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hw := visible hp ((pow_dvd_pow p (Nat.div_le_self v 3000)).trans hdiv) he
  exact ⟨(le_self_pow₀ hp1 (by omega)).trans he,
    le_trans (by exact_mod_cast (show v ≤ 10000*(v/3000-1) by omega))
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 10000))⟩

end OGP.Gain.Pairs
end
end

section
/-! Separate a single prime's first occurrence from visible repetitions
and the total logarithmic size of the integer. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical Real
namespace OGP.Gain.Pairs

variable {N n p v : ℕ} {h : ℤ} {X Y : ℝ} {A : Sample}

lemma small_value (hp : p.Prime) (hv : 0 < v) (hd : p^v ∣ index h n)
    (hu : (p:ℝ)^v ≤ Y) : (p:ℝ) ≤ Y ∧ (v:ℝ) ≤ 1+10000*extra Y h n p := by
  have hh := visible hp hd hu
  rw [Nat.cast_sub hv,Nat.cast_one] at hh
  exact ⟨(le_self_pow₀ (by exact_mod_cast hp.one_le) hv.ne').trans hu,
    by linarith only [hh,extra_nn Y h n p]⟩

lemma log_charge (hy : 1 < Y) (hv : v ≤ 6000) (hu : Y < (p:ℝ)^v) :
    (v:ℝ) ≤ 10000*((v:ℝ)*Real.log p)/Real.log Y := by
  have hv' : (v:ℝ) ≤ 6000 := by exact_mod_cast hv
  have hh := Real.log_le_log (zero_lt_one.trans hy) hu.le
  rw [Real.log_pow] at hh
  have h := Real.log_pos hy
  rw [le_div_iff₀ h]
  linarith only [hh,h,mul_le_mul_of_nonneg_right hv' h.le]

namespace Setup

lemma level_gt (s : Setup N h X) : 1 < levelAt X :=
  Real.one_lt_rpow s.one (by norm_num : (0:ℝ) < 1/1000)

lemma index_upper (s : Setup N h X) (hn : (n:ℝ) ≤ X^2) : (index h n:ℝ) ≤ X^3 := by
  have hu : index h n ≤ n+h.natAbs := by unfold index; omega
  have hh : (h.natAbs:ℝ) ≤ X^2 :=
    s.shift_small.trans ((Real.log_le_self (zero_le_one.trans s.one.le)).trans
      (le_self_pow₀ s.one.le (by decide)))
  have hh' : (index h n:ℝ) ≤ n+(h.natAbs:ℝ) := by exact_mod_cast hu
  have hx := mul_le_mul_of_nonneg_right s.big (sq_nonneg X)
  linarith only [hx,hh',hn,hh]

lemma factor_charge (s : Setup N h X) (hn : (n:ℝ) ≤ X^2)
    (hr : p ∈ regular N h (index h n)) :
    ((index h n).factorization p:ℝ) ≤
      (if p ∈ eligible N h (levelAt X) then 1+10000*extra (levelAt X) h n p else 0) +
      10000*(((index h n).factorization p:ℝ)*Real.log p)/Real.log (levelAt X) := by
  let v := (index h n).factorization p
  have hv : 1 ≤ v := val_pos hr
  obtain ⟨hp,_,hr⟩ := reg_mem.mp hr
  have hd : p^v ∣ index h n := (hp.1.pow_dvd_iff_le_factorization hr).mpr le_rfl
  have hu : (p:ℝ)^v ≤ X^3 :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd) (s.index_upper hn)
  have hy := zero_lt_one.trans s.level_gt
  have h₁ := extra_nn (levelAt X) h n p
  have h₂ := Real.log_pos s.level_gt
  have h₃ := Real.log_nonneg (by exact_mod_cast hp.1.one_le : (1:ℝ) ≤ p)
  suffices (p:ℝ) ≤ levelAt X ∧ (v:ℝ) ≤ 1+10000*extra (levelAt X) h n p ∨
      (v:ℝ) ≤ 10000*((v:ℝ)*Real.log p)/Real.log (levelAt X) by
    rcases this with ⟨hl,hh⟩|hh
    · rw [ite_eq_left ((elig_mem hy.le).mpr ⟨hp,hl⟩)]
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    exact hh.trans (le_add_of_nonneg_left (ite_nonneg (by positivity) le_rfl))
  rcases le_or_gt ((p:ℝ)^v) (levelAt X) with hl|hl
  · exact Or.inl (small_value hp.1 hv hd hl)
  rcases le_total v 6000 with h|h
  · exact Or.inr (log_charge s.level_gt h hl)
  obtain ⟨h₄,h₅⟩ := many_repeats (zero_lt_one.trans s.one) hp.1 h hd hu
  exact Or.inl ⟨h₄,h₅.trans (le_add_of_nonneg_left zero_le_one)⟩

lemma log_allowance (s : Setup N h X) (hn : (n:ℝ) ≤ X^2) (hr : index h n ≠ 0) :
    ∑ p ∈ regular N h (index h n),
      10000 * (((index h n).factorization p:ℝ)*Real.log p) / Real.log (levelAt X) ≤ 30000000 := by
  rw [← sum_div,← mul_sum,div_le_iff₀ (Real.log_pos s.level_gt)]
  have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)) (s.index_upper hn)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  rw [levelAt,Real.log_rpow (zero_lt_one.trans s.one)]
  linarith only [hl,log_factor N h (index h n)]

end Setup
end OGP.Gain.Pairs
end
end

section
/-! The omitted count consists of first occurrences outside the
prime window, repetitions, and a bounded remainder. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical Real
namespace OGP.Gain.Pairs

def omission (N : ℕ) (h : ℤ) (X : ℝ) (n : ℕ) :=
  count (missing N h X) (index h n) + 10000*repeats N h (levelAt X) n + 30000000

variable {N n p r : ℕ} {h : ℤ} {X : ℝ}

lemma omission_pos (N : ℕ) (h : ℤ) (X : ℝ) (n : ℕ) : 0 ≤ omission N h X n :=
  by exact add_nonneg (add_nonneg (count_nonneg _ _) (mul_nonneg (by norm_num)
    (repeats_nn _ _ _ _))) (by norm_num)

namespace Setup

lemma hit_eligible (s : Setup N h X) (hr : r ≠ 0) :
    (regular N h r).filter (· ∈ eligible N h (levelAt X)) =
    hits (eligible N h (levelAt X)) r := by
  ext p
  rw [mem_filter,reg_mem,mem_hits,elig_mem (zero_le_one.trans s.level_one)]
  tauto

lemma count_split (s : Setup N h X) (r : ℕ) :
    count (eligible N h (levelAt X)) r = count (pool X) r + count (missing N h X) r := by
  have he : hits (missing N h X) r =
      hits (eligible N h (levelAt X)) r \ hits (pool X) r := by
    ext
    simp only [missing,mem_hits,Finset.mem_sdiff]
    tauto
  unfold count
  rw [he,← Nat.cast_add,add_comm,card_sdiff_add_card_eq_card (hits_mono s.inc r)]

lemma trim_bound (s : Setup N h X) (hn : (n:ℝ) ≤ X^2) (hr : index h n ≠ 0) :
    (trim N h (index h n):ℝ) ≤ shortCount X h n + omission N h X n := by
  rw [trim,Nat.cast_sum]
  have hs := sum_le_sum (fun p hp => s.factor_charge hn hp)
  rw [sum_add_distrib,← sum_filter,s.hit_eligible hr,sum_add_distrib,sum_const,
    nsmul_eq_mul,mul_one,← mul_sum] at hs
  have he : ∑ p ∈ hits (eligible N h (levelAt X)) (index h n), extra (levelAt X) h n p ≤
      repeats N h (levelAt X) n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => extra_nn _ _ _ _
  have hh := s.count_split (index h n)
  unfold count at hh
  unfold shortCount omission count
  linarith only [hs,hh,he,s.log_allowance hn hr]

lemma visible_square (s : Setup N h X) (hp : p ∈ pool X) : (p:ℝ)^2 ≤ levelAt X := by
  have hh : (2:ℝ) ≤ ((2*sieveOrder X:ℕ):ℝ) := by linarith only [s.y,m_lower X]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (pool_mem hp).2.2 2).trans
    ((pow_le_pow_right₀ s.z_one (by exact_mod_cast hh : 2 ≤ 2*sieveOrder X)).trans s.mod_bound.1)

lemma zero_count (s : Setup N h X) (hr : index h n = 0) :
    (shortCount X h n:ℝ) ≤ repeats N h (levelAt X) n := by
  have hi : hits (pool X) (index h n) ⊆ eligible N h (levelAt X) :=
    (filter_subset _ _).trans s.inc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := extra (levelAt X) h n)
    hi fun _ _ _ => extra_nn _ _ _ _)
  rw [shortCount,← mul_one ((_:ℕ):ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hm := (mem_hits.mp hp).1
  simpa using visible (pool_mem hm).1 (h := h) (n := n) (by rw [hr]; exact dvd_zero _) (s.visible_square hm)

theorem gap (s : Setup N h X) (hn : (n:ℝ) ≤ X^2) :
    |(trim N h (index h n):ℝ) - shortCount X h n| ≤ omission N h X n := by
  by_cases hr : index h n = 0
  · have hz : trim N h (index h n) = 0 := by simp [hr,trim,regular]
    rw [hz,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    unfold omission
    linarith only [s.zero_count hr,repeats_nn N h (levelAt X) n,
      count_nonneg (missing N h X) (index h n)]
  have hh : (shortCount X h n:ℝ) ≤ trim N h (index h n) := Nat.cast_le.mpr (s.short_le hr)
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith only [s.trim_bound hn hr]

end Setup
end OGP.Gain.Pairs
end
end

section
/-! The repeated factors cost a bounded first moment by summability
of the square reciprocals. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical Real
namespace OGP.Gain.Pairs

variable {N n p : ℕ} {h : ℤ} {X Y : ℝ} {A : Sample}

def reciprocalSum := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^2

lemma reciprocal_nn : 0 ≤ reciprocalSum := tsum_nonneg fun _ => by positivity

lemma powers_total (hp : p.Prime) (I : Finset ℕ) (hi : ∀ j ∈ I, 2 ≤ j) :
    ∑ j ∈ I, 1/(p:ℝ)^j ≤ 8*(1/(p:ℝ)^2) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hall := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hh : ∑ j ∈ I, (1/2:ℝ)^j ≤ 2 :=
    (hall.summable.sum_le_tsum I (fun _ _ => by positivity)).trans_eq
      (hall.tsum_eq.trans (by norm_num))
  calc
    _ ≤ ∑ j ∈ I, 4*(1/(p:ℝ)^2) * (1/2:ℝ)^j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (hi j hj)
      rw [pow_add,pow_add,div_pow (1:ℝ) 2 k,one_pow]
      have h := pow_le_pow_left₀ (by norm_num) hp2 k
      field_simp
      linarith only [h]
    _ = 4*(1/(p:ℝ)^2) * ∑ j ∈ I, (1/2:ℝ)^j := (mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(1/(p:ℝ)^2))).trans_eq (by ring)

lemma AP.extra_bound (ha : AP N Y A) (hy : 1 ≤ Y) (hp : Admissible N h p) :
    A.eval (fun n => extra Y h n p) ≤ 32*A.total*(1/(p:ℝ)^2) + Y*(1/Y^4) := by
  have h0 := zero_lt_one.trans_le hy
  have hA := A.pos
  let I := Icc 2 ⌊Y⌋₊
  let g (j n : ℕ) := if (p:ℝ)^j ≤ Y then hit h n (p^j) else 0
  have hg (j) (hj : j ∈ I) :
      A.eval (g j) ≤ 4*A.total*(1/(p:ℝ)^j) + 1/Y^4 := by
    have hj' : 2 ≤ j := (mem_Icc.mp hj).1
    unfold g
    by_cases hu : (p:ℝ)^j ≤ Y
    · simp only [ite_eq_left hu]
      exact ha.prime_power hp (by omega) hu
    simp only [ite_eq_right hu,A.const,mul_zero]
    positivity
  have hc : (I.card:ℝ) ≤ Y := by
    rw [show I = Icc 2 ⌊Y⌋₊ from rfl,Nat.card_Icc]
    exact (Nat.cast_le.mpr (by omega : ⌊Y⌋₊+1-2 ≤ ⌊Y⌋₊)).trans (Nat.floor_le h0.le)
  refine (A.sum I g).le.trans ((sum_le_sum hg).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact add_le_add ((mul_le_mul_of_nonneg_left
    (powers_total hp.1 I (fun _ hj => (mem_Icc.mp hj).1)) (by positivity : 0 ≤ 4*A.total)).trans_eq
      (by ring)) (mul_le_mul_of_nonneg_right hc (by positivity))

lemma AP.repeats (ha : AP N Y A) (hy : 1 ≤ Y) (h : ℤ) :
    A.eval (repeats N h Y) ≤ 32*A.total*reciprocalSum + 1 := by
  have hp := zero_lt_one.trans_le hy
  have hA := A.pos
  let P := eligible N h Y
  have hm (p) (h : p ∈ P) := (elig_mem hp.le).mp h
  have hc := card_limit hp.le (P := P) (fun p h => (hm _ h).1.1) (fun p h => (hm _ h).2)
  have hr : ∑ p ∈ P, 1/(p:ℝ)^2 ≤ reciprocalSum :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum P fun _ _ => by positivity
  refine (A.sum P (fun p n => extra Y h n p)).le.trans
    ((sum_le_sum (fun p h => ha.extra_bound hy (hm p h).1)).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Y*(1/Y^4))).trans ?_
  field_simp
  exact one_le_pow₀ hy

end OGP.Gain.Pairs
end
end

section
/-! Restoring the omitted ordinary primes and their multiplicities. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical Real
namespace OGP.Gain.Pairs

variable {N n p : ℕ} {h : ℤ} {X Y D : ℝ} {A : Sample} {z : ℂ}

def lossConstant (D : ℝ) :=
  24*D+1 + 10000*(32*D*reciprocalSum+1) + 30000000*D

lemma count_bound (ha : AP N Y A) (hy : 1 ≤ Y) {P : Finset ℕ} (hp : P ⊆ eligible N h Y) :
    A.eval (fun n => count P (index h n)) ≤ 4*A.total * mass P + 1 := by
  have hp0 := zero_lt_one.trans_le hy
  have hm (p) (h : p ∈ P) := (elig_mem hp0.le).mp (hp h)
  have hc := card_limit hp0.le (P := P) (fun _ h => (hm _ h).1.1) (fun _ h => (hm _ h).2)
  have hh (p) (hh : p ∈ P) : A.eval (fun n => hit h n p) ≤
      4*A.total * (1/(p:ℝ)) + 1/Y^4 := by
    simpa only [pow_one] using ha.prime_power (hm p hh).1 one_pos (by rw [pow_one]; exact (hm p hh).2)
  simp_rw [count_hit]
  rw [A.sum P (fun p n => hit h n p)]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mass]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/Y^4)).trans ?_)
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact le_self_pow₀ hy (by decide)

lemma Setup.first_moment (s : Setup N h X) (ha : AP N (levelAt X) A) (hd : A.total ≤ D) :
    A.eval (omission N h X) ≤ lossConstant D * Real.log (center X) := by
  have hD := A.pos.trans hd
  have hc := reciprocal_nn
  have hb := (count_bound ha s.level_one
    (P := missing N h X) (h := h) sdiff_subset).trans
      (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4))
        s.lost_mass (mass_nonneg _) (by positivity)) le_rfl)
  have hr := (ha.repeats s.level_one h).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 32)) hc) le_rfl)
  have h1 := s.positive
  have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ 32*D*reciprocalSum + 1) h1
  have h₂ := le_mul_of_one_le_right hD h1
  unfold omission
  rw [A.add,A.add,A.const,A.mul]
  unfold lossConstant
  linarith only [h1,h₁,h₂,hd,hb,hr]

lemma unit_steps (hz : ‖z‖ = 1) (m d : ℕ) :
    ‖z^(m+d)-z^m‖ ≤ ‖z-1‖ * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z^(m+d)) _).trans ?_
    rw [← Nat.add_assoc,pow_succ,← mul_sub_one,norm_mul,norm_pow,hz,one_pow,one_mul,
      Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm _ ‖z-1‖]
    exact add_le_add le_rfl ih

lemma unit_gap (hz : ‖z‖ = 1) (m n : ℕ) :
    ‖z^m-z^n‖ ≤ ‖z-1‖ * |(m:ℝ)-n| := by
  rcases le_total n m with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
    exact unit_steps hz _ _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [norm_sub_rev,abs_sub_comm,Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
  exact unit_steps hz _ _

lemma Setup.restore (s : Setup N h X) (ha : AP N (levelAt X) A)
    (hf : Fits X A) (hd : A.total ≤ D) (hz : ‖z‖ = 1) :
    ‖A.valC (fun n => z^trim N h (index h n)) - A.valC (fun n => z^shortCount X h n)‖ ≤
      ‖z-1‖ * (lossConstant D * Real.log (center X)) := by
  refine (A.valC_le (b := fun n => ‖z-1‖ * omission N h X n) ?_).trans ?_
  · intro n hn
    exact (unit_gap hz _ _).trans
      (mul_le_mul_of_nonneg_left (s.gap (hf n hn).2) (norm_nonneg _))
  rw [A.mul]
  exact mul_le_mul_of_nonneg_left (s.first_moment ha hd) (norm_nonneg _)

end OGP.Gain.Pairs
end
end
