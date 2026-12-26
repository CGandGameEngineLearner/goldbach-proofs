import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U00
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger001 for the common LinnikFiveUnconditional environment.

/- APGain -/
section
/-! Retain the common singular-series gain. This is needed when the terms
of the progression have a large common divisor. -/
namespace Linnik2.Progression
open Finset
open scoped Classical
noncomputable section

def bonus (p : ℕ) : ℝ := ((p:ℝ)-1)/(p-2)
def more (N p : ℕ) : ℝ := if 3 ≤ p ∧ p ∣ N then bonus p else 1
def gain (d N : ℕ) : ℝ := ∏ p ∈ d.primeFactors, more N p

lemma local_ge {p : ℕ} (hp : 3 ≤ p) : 1 ≤ bonus p := by
  have a : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact (le_div_iff₀ (by linarith : (0:ℝ) < p-2)).mpr (by linarith)

lemma more_ge (N p : ℕ) : 1 ≤ more N p := by
  unfold more
  split
  · next h => exact local_ge h.1
  · exact le_rfl

lemma gain_ge (d N : ℕ) : 1 ≤ gain d N := one_le_prod₀
  (fun p _ => more_ge N p)

lemma enriched {n p N : ℕ} [NeZero n] (hp : p ∈ n.primeFactors) (ev : Even N) :
    (↑(p^(n.factorization p-1) * (p-1) : ℕ) : ℝ)^2 * lane p * more N p ≤
      (↑(p^(n.factorization p-1) *
        (if (p : ZMod n) ∣ (N:ZMod n) then p-1 else p-2) : ℕ) : ℝ) *
        ↑(p^n.factorization p : ℕ) := by
  by_cases v : 3 ≤ p ∧ p ∣ N
  · have d : (p:ZMod n) ∣ (N:ZMod n) := Nat.cast_dvd_cast v.2
    obtain ⟨pr,pd,pn⟩ := Nat.mem_primeFactors.mp hp
    have pe : p^n.factorization p = p^(n.factorization p-1)*p := by
      rw [←pow_succ,Nat.sub_add_cancel (pr.factorization_pos_of_dvd pn pd)]
    have b : (3:ℝ) ≤ p := by exact_mod_cast v.1
    have a : (p:ℝ)-1 ≠ 0 := by linarith
    have c : (p:ℝ)-2 ≠ 0 := by linarith
    rw [more,ite_eq_left v,bonus,lane,ite_eq_right (not_lt.mpr v.1),ite_eq_left d,pe,
      Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,Nat.cast_mul]
    exact le_of_eq (by field_simp)
  rw [more,ite_eq_right v,mul_one]
  exact term_bound hp ev

theorem overlap_gain (n N : ℕ) [NeZero n] (ev : Even N) :
    (n:ℝ)/2 * gain n N ≤ (eligible n N).card * ((n:ℝ)/n.totient)^2 := by
  have t : (n.totient:ℝ) =
      ∏ p ∈ n.primeFactors, (↑(p^(n.factorization p-1) * (p-1) : ℕ) : ℝ) := by
    rw [Nat.totient_eq_prod_factorization (NeZero.ne n),Finsupp.prod,Nat.cast_prod]
    rfl
  have e : (n:ℝ) = ∏ p ∈ n.primeFactors, (↑(p^n.factorization p : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg Nat.cast (Nat.prod_factorization_pow_eq_self (NeZero.ne n)).symm
  have a : (n.totient:ℝ)^2 * (∏ p ∈ n.primeFactors, lane p) * gain n N ≤
      ((eligible n N).card:ℝ)*n := by
    rw [t,←prod_pow,←prod_mul_distrib,gain,←prod_mul_distrib,eligible_eq,Nat.cast_prod]
    conv_rhs => rhs; rw [e]
    rw [←prod_mul_distrib]
    exact prod_le_prod₀ (fun p _ => mul_nonneg (mul_nonneg (sq_nonneg _) (lane_range p).1) (zero_le_one.trans (more_ge N p)))
      (fun _ h => enriched h ev)
  have b := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lane_lower n)
    (sq_nonneg (n.totient:ℝ))) (zero_le_one.trans (gain_ge n N))).trans a
  have p : 0 < (n.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))
  rw [div_pow,← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<(n.totient:ℝ)^2)]
  linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end
end Linnik2.Progression

end

/- APEuler -/
section
/-! Two elementary Euler-product bounds. For the endpoint error we telescope
over all integers, using the cutoff at log N of the registered sieve. -/
namespace Linnik2.Progression
open Finset
noncomputable section

def toll (p : ℕ) : ℝ := bonus p ^ 2 - 1

lemma toll_nn {p : ℕ} (h : 3 ≤ p) : 0 ≤ toll p :=
  sub_nonneg.mpr (one_le_pow₀ (local_ge h) : 1 ≤ (bonus p)^2)

lemma lane_pos {p : ℕ} (h : 3 ≤ p) : 0 < lane p := by
  have a : (3:ℝ) ≤ p := by exact_mod_cast h
  have b : (0:ℝ) < p-2 := by linarith
  have c : (0:ℝ) < p-1 := by linarith
  have e : (0:ℝ) < p := by linarith
  rw [lane, ite_eq_right (not_lt.mpr h)]
  positivity

lemma upper_toll {p : ℕ} (h : 3 ≤ p) : 1 + toll p/p ≤ (lane p)⁻¹ ^ 3 := by
  have a : (3:ℝ) ≤ p := by exact_mod_cast h
  have b : (0:ℝ) < p-2 := by linarith
  have c : (0:ℝ) < p-1 := by linarith
  have e : (0:ℝ) < p := by linarith
  let z := 1/((p:ℝ)*(p-2))
  have v : 0 ≤ z := by unfold z; positivity
  have l : (lane p)⁻¹ = 1+z := by
    rw [lane,ite_eq_right (not_lt.mpr h)]
    unfold z
    field_simp
    ring
  have m : toll p/p ≤ 3*z := by
    unfold toll bonus z
    field_simp
    nlinarith only [a]
  rw [l]
  nlinarith only [m,sq_nonneg z,mul_nonneg v (sq_nonneg z)]

lemma complete_cost (P : ℕ) : (∏ p ∈ Ico 3 (P+3), (1+toll p)) = ((P:ℝ)+1)^2 := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,prod_Ico_succ_top (by omega),ih,toll,bonus]
    push_cast
    rw [show (n:ℝ)+3-2=n+1 by ring]
    field_simp
    ring

lemma endpoint {P : ℕ} {S : Finset ℕ} (h : 2 ≤ P) (sub : S ⊆ Icc 3 P) :
    ∏ p ∈ S, (1+toll p) ≤ (P:ℝ)^2 := by
  have ss : S ⊆ Ico 3 (P-2+3) := by
    intro p hp
    have := mem_Icc.mp (sub hp)
    rw [mem_Ico]
    omega
  refine (prod_le_prod_of_subset_of_one_le₀ ss
    (fun _ h => add_nonneg zero_le_one (toll_nn (mem_Ico.mp (ss h)).1))
    (fun _ h _ => le_add_of_nonneg_right (toll_nn (mem_Ico.mp h).1))).trans ?_
  rw [complete_cost]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show P-2+1 ≤ P by omega)) _

lemma main_cost {P : ℕ} {S : Finset ℕ} (sub : S ⊆ Icc 3 P) :
    ∏ p ∈ S, (1+toll p/p) ≤ 8 := by
  have e : S ⊆ range (P+3) := fun _ h =>
    mem_range.mpr (by have := mem_Icc.mp (sub h); omega)
  have b : 1/2 ≤ ∏ p ∈ S, lane p := by
    refine le_trans (b:=∏ p ∈ range (P+3), lane p) ?_
      (prod_le_prod_of_subset_of_le_one₀ e (fun p _ => (lane_range p).1)
        (fun p _ _ => (lane_range p).2))
    rw [lane_telescope]
    exact (le_div_iff₀ (by positivity : 0 < 2*((P:ℝ)+1))).mpr (by linarith)
  refine (prod_le_prod₀
    (fun _ h => add_nonneg zero_le_one (div_nonneg (toll_nn (mem_Icc.mp (sub h)).1)
      (Nat.cast_nonneg _))) (fun _ h => upper_toll (mem_Icc.mp (sub h)).1)).trans ?_
  rw [prod_pow,prod_inv_distrib]
  have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) b
  rw [one_div] at c
  exact (pow_le_pow_left₀ (by positivity) c 3).trans (by norm_num)

end
end Linnik2.Progression

end

/- APDivisors -/
section
/-! Counting the multiples of a squarefree divisor formed from the primes
not dividing the step. -/
namespace Linnik2.Progression
open Finset
noncomputable section

def choices (J d N : ℕ) (U : Finset ℕ) :=
  (range J).filter fun k => ∀ p ∈ U, p ∣ (N-d*k)

lemma divisibility {U : Finset ℕ} (f : ∀ p ∈ U, Nat.Prime p)
    (m : ℕ) (h : ∀ p ∈ U, p ∣ m) : (∏ p ∈ U, p) ∣ m := by
  by_cases e : m = 0
  · simp [e]
  have sub : U ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨f _ hp,h _ hp,e⟩
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ sub) m.prod_primeFactors_dvd

lemma choices_le {J d N : ℕ} {U : Finset ℕ} (fit : d*J ≤ N)
    (f : ∀ p ∈ U, Nat.Prime p) (g : ∀ p ∈ U, ¬ p ∣ d) :
    ((choices J d N U).card:ℝ) ≤ J/(↑(∏ p ∈ U, p : ℕ):ℝ)+1 := by
  let Q := ∏ p ∈ U, p
  have q : 0 < Q := prod_pos (fun _ h => (f _ h).pos)
  have c : Q.Coprime d := Nat.coprime_prod_left_iff.mpr
    (fun _ h => (f _ h).coprime_iff_not_dvd.mpr (g _ h))
  have key (k : ℕ) (v : k ∈ choices J d N U) : d*k ≡ N [MOD Q] := by
    obtain ⟨u,h⟩ := mem_filter.mp v
    rw [Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left d (mem_range.mp u).le).trans fit)]
    exact divisibility f _ h
  have u : (choices J d N U).card ≤ J/Q+1 := by
    refine (card_le_card_of_injOn (s:=choices J d N U) (t:=range (J/Q+1))
      (fun k => k/Q) ?_ ?_).trans_eq (card_range _)
    · intro k h
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp h).1).le))
    · intro i hi j hj e
      have r : i % Q = j % Q := Nat.ModEq.cancel_left_of_coprime c.gcd_eq_one
        ((key _ hi).trans (key _ hj).symm)
      change i/Q=j/Q at e
      have a := Nat.mod_add_div i Q
      rw [r,e,Nat.mod_add_div] at a
      exact a.symm
  refine (Nat.cast_le.mpr u).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  apply (le_div_iff₀ (by exact_mod_cast q : 0 < (Q:ℝ))).mpr
  exact_mod_cast Nat.div_mul_le_self J Q

end
end Linnik2.Progression

end

/- APExpansion -/
section
/-! The second moment away from the common divisors costs at most 8J+P². -/
namespace Linnik2.Progression
open Finset
noncomputable section

def drift (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ p ∈ S.filter (fun p => p ∣ m), bonus p

lemma drift_expand (S : Finset ℕ) (m : ℕ) :
    drift S m ^ 2 = ∑ U ∈ S.powerset,
      if ∀ p ∈ U, p ∣ m then ∏ p ∈ U, toll p else 0 := by
  rw [← sum_filter]
  have eq : (S.powerset.filter fun U => ∀ p ∈ U, p ∣ m) =
      (S.filter fun p => p ∣ m).powerset := by
    ext U
    simp only [mem_filter,mem_powerset,subset_iff]
    exact ⟨fun h _ hp => ⟨h.1 hp,h.2 _ hp⟩, fun h =>
      ⟨fun _ hp => (h hp).1,fun _ hp => (h hp).2⟩⟩
  rw [eq,← prod_one_add,drift,←prod_pow]
  exact prod_congr rfl (fun _ _ => by unfold toll; ring)

lemma sum_drift (S : Finset ℕ) (J d N : ℕ) :
    (∑ k ∈ range J, drift S (N-d*k)^2) =
      ∑ U ∈ S.powerset, ((choices J d N U).card:ℝ) * ∏ p ∈ U, toll p := by
  simp_rw [drift_expand]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,choices]

theorem drift_bound {S : Finset ℕ} {P J d N : ℕ} (h : 2 ≤ P)
    (sub : S ⊆ Icc 3 P) (f : ∀ p ∈ S, Nat.Prime p) (g : ∀ p ∈ S, ¬ p ∣ d)
    (fit : d*J ≤ N) :
    (∑ k ∈ range J, drift S (N-d*k)^2) ≤ (J:ℝ)*8 + (P:ℝ)^2 := by
  have a := add_le_add (mul_le_mul_of_nonneg_left (main_cost sub)
    (Nat.cast_nonneg J : (0:ℝ) ≤ J)) (endpoint h sub)
  rw [sum_drift]
  refine le_trans ?_ a
  rw [prod_one_add,prod_one_add,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  have v := mem_powerset.mp hu
  have z : 0 ≤ ∏ p ∈ U, toll p :=
    prod_nonneg fun _ hp => toll_nn (mem_Icc.mp (sub (v hp))).1
  have b := choices_le (U:=U) fit (fun p u => f p (v u)) (fun p u => g p (v u))
  refine (mul_le_mul_of_nonneg_right b z).trans_eq ?_
  rw [prod_div_distrib,Nat.cast_prod]
  ring

end
end Linnik2.Progression

end

/- APSplit -/
section
/-! Split the local product into the common factor and the factor that
varies along the progression. -/
namespace Linnik2.Progression
open Finset
noncomputable section

def top (m : ℕ) := max 3 ⌊Real.log (m:ℝ)⌋₊

def wheel (N d : ℕ) := (Icc 3 (top N)).filter fun p => Nat.Prime p ∧ ¬ p ∣ d

def hitFactors (m : ℕ) := (Icc 3 (top m)).filter fun p => Nat.Prime p ∧ p ∣ m

def seriesPart (m : ℕ) : ℝ := ∏ p ∈ hitFactors m, bonus p

lemma split_bound {N d k : ℕ} (hd : 0 < d) (fit : d*k ≤ N) (m : 1 ≤ N-d*k) :
    seriesPart (N-d*k) ≤ gain d N * drift (wheel N d) (N-d*k) := by
  let A := (hitFactors (N-d*k)).filter fun p => p ∣ d
  let B := (hitFactors (N-d*k)).filter fun p => ¬ p ∣ d
  have sa : A ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨h,r⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2.1,r,hd.ne'⟩
  have a : ∏ p ∈ A, bonus p ≤ gain d N := by
    have z : ∏ p ∈ A, bonus p = ∏ p ∈ A, more N p := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨h,t⟩ := mem_filter.mp hp
      obtain ⟨i,_,v⟩ := mem_filter.mp h
      have r : p ∣ N := by simpa only [Nat.sub_add_cancel fit] using dvd_add v (dvd_mul_of_dvd_left t k)
      exact (ite_eq_left (show 3 ≤ p ∧ p ∣ N from ⟨(mem_Icc.mp i).1,r⟩)).symm
    rw [z]
    exact prod_le_prod_of_subset_of_one_le₀ sa
      (fun _ _ => zero_le_one.trans (more_ge ..)) (fun _ _ _ => more_ge ..)
  have high : top (N-d*k) ≤ top N := max_le_max le_rfl
    (Nat.floor_mono (Real.log_le_log (by exact_mod_cast (show 0 < N-d*k from m))
      (Nat.cast_le.mpr (Nat.sub_le _ _))))
  have sb : B ⊆ (wheel N d).filter (fun p => p ∣ N-d*k) := by
    intro p hp
    obtain ⟨h,r⟩ := mem_filter.mp hp
    obtain ⟨i,u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Icc_subset_Icc_right high i,u,r⟩,v⟩
  have b : ∏ p ∈ B, bonus p ≤ drift (wheel N d) (N-d*k) :=
    prod_le_prod_of_subset_of_one_le₀ sb
      (fun _ h => zero_le_one.trans (local_ge (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1))
      (fun _ h _ => local_ge (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  have r : 1 ≤ ∏ p ∈ B, bonus p :=
    one_le_prod₀ fun _ h => local_ge (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  exact (prod_filter_mul_prod_filter_not (hitFactors (N-d*k)) (fun p => p ∣ d) bonus).symm.le.trans
    (mul_le_mul a b (zero_le_one.trans r) (zero_le_one.trans (gain_ge ..)))

lemma top_sq {N H : ℕ} (n : 1 ≤ N) (h : (1+Real.log N)^2 ≤ H) :
    (top N:ℝ)^2 ≤ 9*H := by
  have g : (0:ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast n)
  have u : (top N:ℝ) ≤ 3*(1+Real.log N) := by
    rw [top,Nat.cast_max]
    exact max_le (by push_cast; linarith) (by linarith [Nat.floor_le g])
  exact (pow_le_pow_left₀ (by positivity) u 2).trans (by nlinarith only [h])

theorem second_local {N d H : ℕ} (n : 1 ≤ N) (fit : d*(2*H) ≤ N)
    (h : (1+Real.log N)^2 ≤ H) :
    (∑ k ∈ range (2*H), drift (wheel N d) (N-d*k)^2) ≤ 25*H := by
  have t := drift_bound (S:=wheel N d) (P:=top N)
    (le_trans (by decide : 2 ≤ 3) (le_max_left ..)) (filter_subset _ _)
    (fun _ v => (mem_filter.mp v).2.1) (fun _ v => (mem_filter.mp v).2.2) fit
  push_cast at t
  linarith only [t,top_sq n h]

end
end Linnik2.Progression

end

/- APWindow -/
section
/-! A complementary pair of windows with small errors pays for its predicted mass. -/
namespace Linnik2.Progression
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction
noncomputable section

lemma window_target {X d H s : ℕ} [NeZero d] {r : ZMod d} (hr : IsUnit r)
    (th : d*H ≤ s) (sx : s ≤ 2*X) :
    (H:ℝ)*((d:ℝ)/d.totient) ≤ window (2*X) d H (model d) s r := by
  let u := ((s:ZMod d)-r).val
  have hd : 0 < d := NeZero.pos d
  have du : u < d := ZMod.val_lt _
  let n := fun j => s - d*j - u
  have pos (j : ℕ) (h : j ∈ range H) : d*j+d ≤ d*H :=
    (Nat.mul_succ d j).symm.le.trans (Nat.mul_le_mul_left d (mem_range.mp h))
  have valid (j : ℕ) (h : j ∈ range H) :
      1 ≤ n j ∧ n j ≤ s ∧ s < n j+d*H ∧ (n j:ZMod d)=r := by
    have p := pos j h
    have ur : (u:ZMod d) = (s:ZMod d)-r := ZMod.natCast_zmod_val _
    unfold n
    refine ⟨by omega,by omega,by omega,?_⟩
    rw [Nat.cast_sub (by omega : u ≤ s-d*j),Nat.cast_sub (by omega : d*j ≤ s),
      Nat.cast_mul,ZMod.natCast_self,zero_mul,sub_zero,ur,sub_sub_cancel]
  have inc : (range H).image n ⊆ Icc 1 (2*X) := by
    intro k hk
    obtain ⟨j,h,rfl⟩ := mem_image.mp hk
    obtain ⟨l,a,_⟩ := valid _ h
    exact mem_Icc.mpr ⟨l,a.trans sx⟩
  have inj : Set.InjOn n (range H) := by
    intro i hi j hj e
    have a := pos i hi
    have b := pos j hj
    unfold n at e
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  unfold window
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inc ?_)
  · rw [sum_image inj]
    refine le_of_eq (Eq.trans (b:=∑ _j ∈ range H, (d:ℝ)/d.totient)
      (by simp) (sum_congr rfl ?_))
    intro j hj
    obtain ⟨_,a,b,c⟩ := valid _ hj
    have v := (ZMod.isUnit_iff_coprime (n j) d).mp (c.symm ▸ hr)
    rw [ite_eq_left (show n j ≤ s ∧ s < n j + d*H ∧ (n j:ZMod d) = r from ⟨a,b,c⟩),
      model,ite_eq_left v]
  · intro i _ _
    unfold model
    split_ifs <;> positivity

lemma window_error (X d H s : ℕ) [NeZero d] (r : ZMod d) :
    window (2*X) d H (errorCoeff d) s r =
    window (2*X) d H vonMangoldt s r - window (2*X) d H (model d) s r := by
  unfold window
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by unfold errorCoeff; split <;> simp)

lemma prime_win_nonneg (X d H s : ℕ) (r : ZMod d) :
    0 ≤ window (2*X) d H vonMangoldt s r :=
  sum_nonneg fun _ _ => ite_nonneg vonMangoldt_nonneg le_rfl

lemma pair_cost {p q a b t : ℝ} (u : 0 ≤ p) (v : 0 ≤ q)
    (g : 0 ≤ t) (ha : t ≤ a) (hb : t ≤ b) :
    t^2 / 4 ≤ p*q + (p-a)^2 + (q-b)^2 := by
  by_cases h : p ≤ t/2
  · have e : (t/2)^2 ≤ (a-p)^2 := by gcongr; linarith
    nlinarith [mul_nonneg u v,sq_nonneg (q-b)]
  by_cases k : q ≤ t/2
  · have e : (t/2)^2 ≤ (b-q)^2 := by gcongr; linarith
    nlinarith [mul_nonneg u v,sq_nonneg (p-a)]
  nlinarith [mul_le_mul (le_of_not_ge h) (le_of_not_ge k) (by positivity : 0 ≤ t/2) u,
    sq_nonneg (p-a),sq_nonneg (q-b)]

end
end Linnik2.Progression

end

/- APRow -/
section
/-! The signed discrepancy in each complementary pair can be charged to the
two unweighted sums of squares, including when the unit density is small. -/
namespace Linnik2.Progression
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction
noncomputable section

def cost (X d H s : ℕ) [NeZero d] : ℝ :=
  ∑ r : ZMod d, window (2*X) d H (errorCoeff d) s r ^ 2

def joint (X d H N s t : ℕ) [NeZero d] : ℝ :=
  ∑ r : ZMod d, window (2*X) d H vonMangoldt s r *
    window (2*X) d H vonMangoldt t ((N : ZMod d)-r)

lemma cost_nonneg (X d H s : ℕ) [NeZero d] : 0 ≤ cost X d H s :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma row (X d H N s t : ℕ) [NeZero d] (ev : Even N)
    (hs : d*H ≤ s) (ht : d*H ≤ t) (sx : s ≤ 2*X) (tx : t ≤ 2*X) :
    (H:ℝ)^2 * d / 8 * gain d N ≤ joint X d H N s t + cost X d H s + cost X d H t := by
  let a := (H:ℝ)*((d:ℝ)/d.totient)
  let c := fun (s : ℕ) (r : ZMod d) => window (2*X) d H (errorCoeff d) s r ^ 2
  let p := fun (s : ℕ) (r : ZMod d) => window (2*X) d H vonMangoldt s r
  let f := fun r : ZMod d => p s r*p t (N-r) + c s r + c t (N-r)
  have lp : (H:ℝ)^2*d/8 * gain d N ≤ ∑ _r ∈ eligible d N, a^2/4 := by
    rw [sum_const,nsmul_eq_mul]
    unfold a
    linarith only [mul_le_mul_of_nonneg_left (overlap_gain d N ev) (sq_nonneg (H:ℝ))]
  have up : ∑ r ∈ eligible d N, f r ≤ ∑ r : ZMod d, f r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => add_nonneg
      (add_nonneg (mul_nonneg (prime_win_nonneg ..) (prime_win_nonneg ..)) (sq_nonneg _))
      (sq_nonneg _)
  have m : ∑ _r ∈ eligible d N, a^2/4 ≤ ∑ r ∈ eligible d N, f r := by
    refine sum_le_sum fun r hr => ?_
    have h := (mem_filter.mp hr).2
    unfold f p c
    rw [window_error,window_error]
    exact pair_cost (prime_win_nonneg ..) (prime_win_nonneg ..)
      (by unfold a; positivity) (window_target h.1 hs sx) (window_target h.2 ht tx)
  refine ((lp.trans m).trans up).trans_eq ?_
  have u : ∑ r : ZMod d, c t (N-r) = ∑ r : ZMod d, c t r :=
    Equiv.sum_comp (Equiv.subLeft (N:ZMod d)) (c t)
  unfold f
  rw [sum_add_distrib,sum_add_distrib,u]
  rfl

end
end Linnik2.Progression

end

/- APPayment -/
section
/-! The two windows run in opposite directions. Their mean-square budgets
come from the same central tile. -/
namespace Linnik2.Progression
open Finset LinnikK3Outside.SteppedVariance Linnik2.Step
noncomputable section

def region (X : ℕ) := Ico (X+4) (2*X)

def mass (X d H N : ℕ) [NeZero d] : ℝ :=
  ∑ s ∈ region X, joint X d H N s (N-s)

lemma lower (X N d H : ℕ) [NeZero d] (xn : 3*X ≤ N) (nx : N < 3*X+3)
    (ev : Even N) (x : 1000 ≤ X) (fit : d*H ≤ X) :
    (X:ℝ) * H^2 * d / 16 * gain d N ≤ mass X d H N + 2 * tile X d H (errorCoeff d) := by
  let f := fun s => cost X d H s
  have inc : region X ⊆ Ico X (2*X) := fun _ h => mem_Ico.mpr (by
    have := mem_Ico.mp h; omega)
  have flip : ∀ s ∈ region X, N-s ∈ Ico X (2*X) := by
    intro s h
    have := mem_Ico.mp h
    rw [mem_Ico]
    omega
  have e₁ : ∑ s ∈ region X, f s ≤ tile X d H (errorCoeff d) :=
    sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => cost_nonneg ..
  have e₂ : ∑ s ∈ region X, f (N-s) ≤ tile X d H (errorCoeff d) := by
    have ti : Set.InjOn (fun s => N-s) (region X) := by
      intro s hs t ht a
      have := mem_Ico.mp (inc hs)
      have := mem_Ico.mp (inc ht)
      change N-s = N-t at a
      omega
    rw [← sum_image ti]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr flip) fun _ _ _ => cost_nonneg ..
  have a : ∑ _s ∈ region X, (H:ℝ)^2*d/8 * gain d N ≤
      ∑ s ∈ region X, (joint X d H N s (N-s) + f s + f (N-s)) := by
    refine sum_le_sum fun s hs => ?_
    obtain ⟨l,u⟩ := mem_Ico.mp (inc hs)
    obtain ⟨l',u'⟩ := mem_Ico.mp (flip _ hs)
    exact row _ _ _ _ _ _ ev (fit.trans l) (fit.trans l') u.le u'.le
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at a
  have c : (X:ℝ) ≤ 2*(region X).card := by
    exact_mod_cast (show X ≤ 2*(region X).card by unfold region; rw [Nat.card_Ico]; omega)
  have pg : 0 < gain d N := zero_lt_one.trans_le (gain_ge d N)
  unfold mass
  linarith only [a,e₁,e₂,mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (H:ℝ)^2*d*gain d N)]

theorem mass_lower :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X N d H : ℕ, ∀ [NeZero d],
      1000 ≤ X → 3*X ≤ N → N < 3*X+3 → Even N → 0 < H →
      100*(d*H) ≤ X → K * logScale (2*X)^2 ≤ H →
      (X:ℝ)*H^2*d/32 * gain d N ≤ mass X d H N := by
  obtain ⟨C,hc,M⟩ := tile_control LFunction_eq_zero_re
  refine ⟨1+64*C,by linarith,?_⟩
  intro X N d H _ x xn nx ev h f l
  have b := lower X N d H xn nx ev x (by omega)
  have t : logScale (2*X)^2 ≤ (d:ℝ)*H := by
    have p : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.pos d : 1 ≤ d)
    have v := mul_le_mul_of_nonneg_right p (Nat.cast_nonneg H : (0:ℝ) ≤ H)
    nlinarith only [v,l,mul_nonneg hc.le (sq_nonneg (logScale (2*X)))]
  have m := M X d H x h f t H le_rfl
  have u : 64*C*logScale (2*X)^2 ≤ H := by linarith only [l,sq_nonneg (logScale (2*X))]
  have y := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (X:ℝ)*H^2*d) (gain_ge d N)
  linarith only [b,m,y,mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (X:ℝ)*d*H)]

end
end Linnik2.Progression

end

/- APCount -/
section
/-! Expand one of the two windows. The other window is supported on one
translate of the requested progression, of length at most 2H. -/
namespace Linnik2.Progression
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction
noncomputable section

theorem joint_eq (X d H N s t : ℕ) [NeZero d] :
    joint X d H N s t = ∑ n ∈ Icc 1 (2*X),
      if n ≤ s ∧ s < n+d*H then
        vonMangoldt n * window (2*X) d H vonMangoldt t ((N:ZMod d)-n) else 0 := by
  unfold joint
  conv_lhs => arg 2; ext r; lhs; unfold window
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single (n:ZMod d)]
  · by_cases h : n ≤ s ∧ s < n+d*H
    · simp [h.1,h.2]
    · rw [ite_eq_right (fun a => h ⟨a.1,a.2.1⟩),ite_eq_right h,zero_mul]
  · intro b _ hb
    rw [ite_eq_right (fun a => hb a.2.2.symm),zero_mul]
  · simp

theorem right_window (X d H N s n : ℕ) [NeZero d] (h : n ≤ s) (l : s < n+d*H)
    (fit : s+2*(d*H) ≤ N) :
    window (2*X) d H vonMangoldt (N-s) ((N:ZMod d)-n) ≤
      ∑ k ∈ range (2*H), vonMangoldt (N-d*k-n) := by
  let f := fun k => N-d*k-n
  have hd : 0 < d := NeZero.pos _
  have pk (k : ℕ) (v : k ∈ range (2*H)) : d*k < 2*(d*H) :=
    (Nat.mul_lt_mul_of_pos_left (mem_range.mp v) hd).trans_eq (by ring)
  have e : Set.InjOn f (range (2*H)) := by
    intro x hx y hy w
    have := pk x hx
    have := pk y hy
    unfold f at w
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  unfold window
  rw [← sum_filter]
  change _ ≤ ∑ k ∈ range (2*H), vonMangoldt (f k)
  rw [← sum_image e]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro m hm
  obtain ⟨_,u,v,eq⟩ := mem_filter.mp hm
  have z : (n+m:ℕ) ≡ N [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,eq,add_sub_cancel]
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : n+m ≤ N)).mp z
  refine mem_image.mpr ⟨k,mem_range.mpr ?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [show d*(2*H) = 2*(d*H) by ring]
    omega
  · unfold f
    omega

end
end Linnik2.Progression

end

/- Bridges -/
section
/-!
Finite extraction for positive powers of two. These implications retain their
analytic hypotheses. Each conclusion agrees with the original quantifiers.
-/

namespace Linnik2
open Finset

def W (m : ℕ) : Prop := ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)

def Hit (N d : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q+d

def Rep (N : ℕ) : Prop := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
    ∃ a : Fin 2 → ℕ, N = p + q + ∑ i : Fin 2, 2 ^ (a i + 1)

def Goal : Prop := ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 2 → ℕ, N = p + q + ∑ i : Fin 2, 2 ^ (a i + 1)

theorem rep_iff {N : ℕ} : Rep N ↔ ∃ m ∈ Ioo 0 N, W m ∧ W (N-m) := by
  constructor
  · rintro ⟨p,q,hp,hq,a,he⟩
    rw [Fin.sum_univ_two] at he
    have pp := hp.pos
    have pq := hq.pos
    have h0 := Nat.two_pow_pos (a 0)
    have h1 := Nat.two_pow_pos (a 1)
    exact ⟨p+2^(a 0+1), mem_Ioo.mpr ⟨by omega,by omega⟩, ⟨p,a 0,hp,rfl⟩,
      ⟨q,a 1,hq,by omega⟩⟩
  · rintro ⟨m,hm,⟨p,a,hp,ha⟩,⟨q,b,hq,hb⟩⟩
    refine ⟨p,q,hp,hq,![a,b],?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm' := mem_Ioo.mp hm
    omega

theorem of_two {N u v : ℕ} (h : Hit N (2^(u+1)+2^(v+1))) : Rep N := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  exact ⟨p,q,hp,hq,![u,v],by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] using e⟩

section
open scoped Classical

def thirds (N : ℕ) := (Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)

theorem many_reflections {N : ℕ} (U : Finset ℕ) (P Q : ℕ → Prop)
    (hU : ∀ t ∈ U, t ≤ N) (hR : ∀ t ∈ U, N - t ∈ U) :
    (U.filter P).card + (U.filter Q).card ≤
      U.card + ((U.filter P).filter (fun m => Q (N-m))).card := by
  let A := U.filter P
  let B := A.filter (fun m => ¬ Q (N-m))
  have hb : B.card ≤ (U.filter (fun m => ¬ Q m)).card := by
    refine card_le_card_of_injOn (fun m => N-m) ?_ ?_
    · intro m hm
      obtain ⟨hp,hq⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hR _ (mem_filter.mp hp).1,hq⟩
    · intro m hm n hn e
      have hm' := hU _ (mem_filter.mp (mem_filter.mp hm).1).1
      have hn' := hU _ (mem_filter.mp (mem_filter.mp hn).1).1
      dsimp at e
      omega
  have ha := card_filter_add_card_filter_not (s := A) (fun m => Q (N-m))
  have hq := card_filter_add_card_filter_not (s := U) Q
  change A.card + _ ≤ _ + (A.filter (fun m => Q (N-m))).card
  unfold B at hb
  omega

theorem multiple {N : ℕ} (he : Even N) (hd : 3 ∣ N)
    (h : (thirds N).card < 2 * ((thirds N).filter W).card) : Rep N := by
  have ho (m : ℕ) (hm : m ∈ thirds N) : N - m ∈ thirds N := by
    obtain ⟨h0,hm1,hm2⟩ := mem_filter.mp hm
    obtain ⟨hm0,hmn⟩ := mem_Ioo.mp h0
    have hp : Odd (N - m) := (Nat.odd_sub hmn.le).mpr
      (iff_of_false (Nat.not_odd_iff_even.mpr he) (Nat.not_even_iff_odd.mpr hm1))
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,hp,Nat.dvd_sub hd hm2⟩
  have hpair := many_reflections (thirds N) W W
    (fun _ hm => (mem_Ioo.mp (mem_filter.mp hm).1).2.le) ho
  have hpos : 0 < (((thirds N).filter W).filter (fun m => W (N-m))).card := by omega
  obtain ⟨m,hm⟩ := card_pos.mp hpos
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  obtain ⟨hu,hw⟩ := mem_filter.mp ha
  exact rep_iff.mpr ⟨m,(mem_filter.mp hu).1,hw,hb⟩

theorem off {N : ℕ} (hN : 10 ≤ N)
    (h : ((thirds N).filter W).card ≤
      10 * (((thirds N).filter W).filter (fun m => W (N-m))).card) : Rep N := by
  have a : 9 ∈ (thirds N).filter W := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨by decide,by omega⟩,
      by decide, by decide⟩,7,0,by decide,by decide⟩
  have ha := card_pos.mpr ⟨_,a⟩
  have hpos : 0 < (((thirds N).filter W).filter (fun m => W (N-m))).card := by omega
  obtain ⟨m,hm⟩ := card_pos.mp hpos
  obtain ⟨hu,hb⟩ := mem_filter.mp hm
  obtain ⟨hu,hw⟩ := mem_filter.mp hu
  exact rep_iff.mpr ⟨m,(mem_filter.mp hu).1,hw,hb⟩

theorem from_romanov
    (hmaj : ∃ T : ℕ, ∀ N ≥ T, Even N → 3 ∣ N →
      let U := (Finset.Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)
      U.card < 2 * (U.filter W).card)
    (href : ∃ T : ℕ, ∀ N ≥ T, Even N → ¬ 3 ∣ N →
      let U := (Finset.Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)
      let A := U.filter W
      A.card ≤ 10 * (A.filter (fun m => W (N-m))).card) : Goal := by
  obtain ⟨a,ha⟩ := hmaj
  obtain ⟨b,hb⟩ := href
  refine ⟨max 10 (max a b),fun N hN he => ?_⟩
  by_cases h : 3 ∣ N
  · exact multiple he h (ha N (by omega) he h)
  · exact off (by omega) (hb N (by omega) he h)

theorem from_escape
    (hesc : ∃ T : ℕ, ∀ N ≥ T, Even N → ¬ Hit N 2 → ¬ Hit N 4 →
      let I := Finset.Icc 3 (max 3 (Nat.log 2 N / 2))
      I.card ≤ 4 * (I.filter (fun e => Hit N (2^e))).card) : Goal := by
  obtain ⟨T,hT⟩ := hesc
  refine ⟨T+2,fun N hN he => ?_⟩
  have he' : Even (N-2) := (Nat.even_sub (by omega)).mpr (iff_of_true he even_two)
  have single : ∃ u, Hit (N-2) (2^(u+1)) := by
    by_cases h2 : Hit (N-2) 2
    · exact ⟨0,h2⟩
    by_cases h4 : Hit (N-2) 4
    · exact ⟨1,h4⟩
    let I := Finset.Icc 3 (max 3 (Nat.log 2 (N-2) / 2))
    have ha : 0 < I.card := card_pos.mpr ⟨3,mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩
    have hb : I.card ≤ 4*(I.filter (fun e => Hit (N-2) (2^e))).card :=
      hT _ (by omega) he' h2 h4
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (I.filter (fun e => Hit (N-2) (2^e))).card by omega)
    obtain ⟨hi,hh⟩ := mem_filter.mp he
    have lo := (mem_Icc.mp hi).1
    exact ⟨e-1, by rwa [Nat.sub_add_cancel (show 1 ≤ e by omega)]⟩
  obtain ⟨u,p,q,hp,hq,hr⟩ := single
  exact of_two (u := u) (v := 0) ⟨p,q,hp,hq,by omega⟩

end
end Linnik2

end

/- Carry -/
section
namespace Linnik2
open Finset

noncomputable def primeWeight (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

noncomputable def R (m : ℕ) : ℝ :=
  ∑ p ∈ range (m+1), primeWeight p * primeWeight (m-p)

theorem term_pos {α : Type} {s : Finset α} {f : α → ℝ} (h : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra! he
  exact h.not_ge (sum_nonpos he)

theorem extract_pair {N d : ℕ} (hd : d+4 ≤ N) (h : 0 < R (N-d)) :
    Hit N d := by
  obtain ⟨p,hp,hw⟩ := term_pos h
  have pp : p.Prime := by
    by_contra hn
    simp [primeWeight,hn] at hw
  have pq : (N-d-p).Prime := by
    by_contra hn
    simp [primeWeight,hn] at hw
  have hpm := mem_range.mp hp
  exact ⟨p,N-d-p,pp,pq,by omega⟩

def Small (N : ℕ) := Nat.log 2 N / 4

def Box (j N : ℕ) := Fintype.piFinset (fun _ : Fin j => Icc 1 (Small N))

def Rich {j : ℕ} (d : (Fin j → ℕ) → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 65536 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    c * (N : ℝ) * (Small N : ℝ)^j ≤
      ∑ e ∈ (Box j N).filter (fun e => d e + 4 ≤ N), R (N-d e)

theorem rich_hit {j : ℕ} {d : (Fin j → ℕ) → ℕ} (h : Rich d) :
    ∃ T, ∀ N ≥ T, Even N → ∃ e ∈ Box j N, Hit N (d e) := by
  obtain ⟨c,hc,T,hT,hs⟩ := h
  refine ⟨T,fun N hN he => ?_⟩
  have hn : 0 < N := by omega
  have hlog : 16 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (hT.trans hN)
  have hL : 0 < Small N := by unfold Small; omega
  obtain ⟨e,he',hr⟩ := term_pos
    (lt_of_lt_of_le (by positivity) (hs N hN he))
  obtain ⟨he₁,he₂⟩ := mem_filter.mp he'
  exact ⟨e,he₁,extract_pair he₂ hr⟩

theorem from_one_carry (h : Rich (fun e : Fin 1 → ℕ => 4*2^(e 0))) : Goal := by
  obtain ⟨T,ht⟩ := rich_hit h
  refine ⟨T,fun N hN he => ?_⟩
  obtain ⟨e,_,hh⟩ := ht N hN he
  apply of_two (u := e 0) (v := e 0)
  rwa [show 2^(e 0+1)+2^(e 0+1) = 4*2^(e 0) by ring]

theorem from_two_carry (h : Rich (fun e : Fin 2 → ℕ => 2*2^(e 0) + 2*2^(e 1))) :
    Goal := by
  obtain ⟨T,ht⟩ := rich_hit h
  refine ⟨T,fun N hN he => ?_⟩
  obtain ⟨e,_,hh⟩ := ht N hN he
  apply of_two (u := e 0) (v := e 1)
  rwa [pow_succ',pow_succ']

theorem from_three_carry
    (h : Rich (fun e : Fin 3 → ℕ => 2*2^(e 0) + 2^(e 1) + 2^(e 2))) :
    ∃ T, ∀ N ≥ T, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ∃ a : Fin 3 → ℕ, (∀ i, a i ≤ Small N) ∧
      N = p + q + ∑ i : Fin 3, 2 ^ (a i + 1) := by
  obtain ⟨T,ht⟩ := rich_hit h
  refine ⟨T,fun N hN he => ?_⟩
  obtain ⟨e,hm,p,q,hp,hq,hr⟩ := ht N hN he
  have hu (i : Fin 3) := mem_Icc.mp (Fintype.mem_piFinset.mp hm i)
  refine ⟨p,q,hp,hq,![e 0,e 1-1,e 2-1],?_,?_⟩
  · intro i
    fin_cases i
    · exact (hu 0).2
    · exact (Nat.sub_le _ _).trans (hu 1).2
    · exact (Nat.sub_le _ _).trans (hu 2).2
  · simpa [Fin.sum_univ_succ,Nat.sub_add_cancel (hu 1).1,Nat.sub_add_cancel (hu 2).1,
      pow_succ' (2:ℕ) (e 0),add_assoc] using hr

end Linnik2

end

/- Removal -/
section
/-!
Retain the prime terms when removing proper prime powers. The bound for the
discarded terms uses the Chebyshev estimate as in GrhGoldbachExceptionDensity.
-/
namespace Linnik2
open Finset ArithmeticFunction Filter GoldbachDensityTransfer

theorem prime_weight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  split
  · rename_i h
    exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem R_nonneg (n : ℕ) : 0 ≤ R n :=
  sum_nonneg fun _ _ => mul_nonneg (prime_weight_nonneg _) (prime_weight_nonneg _)

theorem prime_weight_le (p : ℕ) : primeWeight p ≤ vonMangoldt p := by
  unfold primeWeight
  split
  · rename_i h
    exact (vonMangoldt_apply_prime h).symm.le
  · exact vonMangoldt_nonneg

theorem discarded_sum (n : ℕ) :
    ∑ p ∈ range (n+1), (vonMangoldt p - primeWeight p) =
      Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  have hr : range (n+1) = insert 0 (Ioc 0 n) := by ext k; simp
  rw [hr, sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero, show primeWeight 0 = 0 by simp [primeWeight],
    sub_zero, zero_add]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · simp [hp, primeWeight, vonMangoldt_apply_prime hp]
  · simp [hp, primeWeight]

theorem removal (n : ℕ) (hn : 1 ≤ n) :
    mangoldtConvolution n ≤ R n + 2*(Chebyshev.psi n-Chebyshev.theta n)*Real.log n := by
  let v (p : ℕ) := vonMangoldt p - primeWeight p
  have hlog (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log n := by
    rcases eq_or_ne k 0 with rfl | hk₀
    · simpa using Real.log_nonneg (by exact_mod_cast hn)
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₀)
      (by exact_mod_cast hk))
  have hv (p : ℕ) : 0 ≤ v p := sub_nonneg.mpr (prime_weight_le p)
  have pair (k : ℕ) (hk : k ∈ range (n+1)) :
      vonMangoldt k * vonMangoldt (n-k) ≤ primeWeight k * primeWeight (n-k) +
        (v k * Real.log n + v (n-k) * Real.log n) := by
    have h1 := mul_le_mul_of_nonneg_left (hlog (n-k) (Nat.sub_le ..)) (hv k)
    have h2 := mul_le_mul_of_nonneg_left
      ((prime_weight_le k).trans (hlog k (Nat.le_of_lt_succ (mem_range.mp hk)))) (hv (n-k))
    calc
      _ = primeWeight k * primeWeight (n-k) +
          (v k * vonMangoldt (n-k) + v (n-k) * primeWeight k) := by unfold v; ring
      _ ≤ _ := by gcongr
  have href : ∑ k ∈ range (n+1), v (n-k) = ∑ k ∈ range (n+1), v k := by
    simpa using sum_range_reflect v (n+1)
  have hsum : ∑ k ∈ range (n+1), v k = Chebyshev.psi n-Chebyshev.theta n :=
    discarded_sum n
  apply (sum_le_sum pair).trans
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, href, hsum]
  unfold R
  exact le_of_eq (by ring)

theorem removal_eventually {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → mangoldtConvolution n ≤ R n + c*n := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max K 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL := (isLittleO_log_rpow_atTop (r := (1:ℝ)/2) (by norm_num)).bound
    (div_pos hc (mul_pos (by norm_num : (0:ℝ)<2) hA))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hL)
  refine ⟨max 1 N,fun n hn => (removal n (by omega)).trans (add_le_add_right ?_ _)⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left 1 N) hn)
  have hn₀ := zero_le_one.trans hn'
  have hlog := hN n ((le_max_right _ _).trans hn)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn'),
    ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hpow := (hK n).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.sqrt_nonneg _))
  calc
    _ ≤ 2*(A*Real.sqrt n)*(c/(2*A)*Real.sqrt n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog (Real.log_nonneg hn') (by positivity)
    _ = c*n := by
      rw [show 2*(A*Real.sqrt n)*(c/(2*A)*Real.sqrt n) = c*(Real.sqrt n)^2 by field_simp,
        Real.sq_sqrt hn₀]

end Linnik2

end

/- APUpper -/
section
/-! Each ordered pair is counted at most dH times. -/
namespace Linnik2.Progression
open Finset ArithmeticFunction GoldbachDensityTransfer
noncomputable section

theorem multiplicity (n X D : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ s ∈ region X, if n ≤ s ∧ s < n+D then a else 0) ≤ (D:ℝ)*a := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ha
  have u : (region X).filter (fun s => n ≤ s ∧ s < n+D) ⊆ Ico n (n+D) :=
    fun _ h => mem_Ico.mpr (mem_filter.mp h).2
  exact Nat.cast_le.mpr ((card_le_card u).trans_eq (by simp))

theorem mass_upper (X d H N : ℕ) [NeZero d] (xn : 3*X ≤ N) (fit : 2*(d*H) ≤ X) :
    mass X d H N ≤ (d:ℝ)*H*∑ k ∈ range (2*H), mangoldtConvolution (N-d*k) := by
  let V := fun n => vonMangoldt n * ∑ k ∈ range (2*H), vonMangoldt (N-d*k-n)
  have nn (n : ℕ) : 0 ≤ V n :=
    mul_nonneg vonMangoldt_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)
  have m : mass X d H N ≤ ∑ s ∈ region X, ∑ n ∈ Icc 1 (2*X),
      if n ≤ s ∧ s < n+d*H then V n else 0 := by
    refine sum_le_sum fun s hs => ?_
    rw [joint_eq]
    refine sum_le_sum fun n _ => ?_
    split
    · next h =>
        have := (mem_Ico.mp hs).2
        exact mul_le_mul_of_nonneg_left (right_window _ _ _ _ _ _ h.1 h.2 (by omega))
          vonMangoldt_nonneg
    · exact le_rfl
  rw [sum_comm] at m
  have h := m.trans (sum_le_sum (fun n _ => multiplicity n X (d*H) (nn n)))
  rw [←mul_sum,Nat.cast_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold V
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  have kp : d*k ≤ 2*(d*H) := (Nat.mul_le_mul_left d
    (mem_range.mp hk).le).trans_eq (by ring)
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
  intro n hn
  apply mem_range.mpr
  have := mem_Icc.mp hn
  omega

end
end Linnik2.Progression

end

/- APFirst -/
section
/-! The step is arbitrary, uniformly in the endpoint. Only the endpoint needs
to be even. The conclusion uses exactly the prime logarithms in the carry tasks. -/
namespace Linnik2.Progression
open Finset LinnikK3Outside.SteppedVariance GoldbachDensityTransfer
noncomputable section

lemma ratio_log {X N : ℕ} (x : 1 ≤ X) (u : 2*X ≤ N) :
    logScale (2*X)^2 ≤ 4*(1+Real.log N)^2 := by
  have h : (1:ℝ) ≤ 2*X := by exact_mod_cast (show 1 ≤ 2*X by omega)
  have p := zero_lt_one.trans_le h
  have q := Real.log_le_log p (by exact_mod_cast u : 2*(X:ℝ) ≤ N)
  have b : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lo := Real.log_nonneg h
  unfold logScale
  push_cast
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),Real.log_pow]
  push_cast
  rw [show 4*(1+Real.log N)^2 = (2*(1+Real.log N))^2 by ring]
  exact pow_le_pow_left₀ (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])
    (by linarith) _

lemma discard (T N d H : ℕ) (t : 2*T ≤ N) (f : 1000*(d*H) ≤ N)
    (e : ∀ n : ℕ, T ≤ n → mangoldtConvolution n ≤ R n + (1/512)*n) :
    (∑ k ∈ range (2*H), mangoldtConvolution (N-d*k)) ≤
      (∑ k ∈ range (2*H), R (N-d*k)) + N*(H:ℝ)/256 := by
  have u (k : ℕ) (hk : k ∈ range (2*H)) :
      mangoldtConvolution (N-d*k) ≤ R (N-d*k) + (1/512)*N := by
    have kp : d*k ≤ 2*(d*H) := (Nat.mul_le_mul_left d
      (mem_range.mp hk).le).trans_eq (by ring)
    exact (e _ (by omega)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)) _)
  refine (sum_le_sum u).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  push_cast
  ring

theorem first_gain :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ T : ℕ, 3000 ≤ T ∧
      ∀ N d H : ℕ, T ≤ N → Even N → 0 < d → 0 < H →
        1000*(d*H) ≤ N → K*(1+Real.log N)^2 ≤ H →
        (N:ℝ)*H/256 * gain d N ≤ ∑ k ∈ range (2*H), R (N-d*k) := by
  obtain ⟨K,u,h⟩ := mass_lower
  obtain ⟨T,e⟩ := removal_eventually (by norm_num : (0:ℝ) < 1/512)
  refine ⟨4*K,by linarith,max 3000 (2*T),le_max_left ..,?_⟩
  intro N d H n ev hd hp f l
  let X := N/3
  have x : 1000 ≤ X := by unfold X; omega
  have xn : 3*X ≤ N := by unfold X; omega
  have nx : N < 3*X+3 := by unfold X; omega
  have : NeZero d := ⟨hd.ne'⟩
  have g : K*logScale (2*X)^2 ≤ H :=
    (mul_le_mul_of_nonneg_left (ratio_log (by omega : 1 ≤ X) (by omega : 2*X ≤ N))
      (by linarith : 0 ≤ K)).trans (by linarith only [l])
  have a := (h X N d H x xn nx ev hp (by omega) g).trans (mass_upper X d H N xn (by omega))
  have pg : 0 < gain d N := zero_lt_one.trans_le (gain_ge d N)
  have b : (N:ℝ)*H/128 * gain d N ≤ ∑ k ∈ range (2*H), mangoldtConvolution (N-d*k) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (d:ℝ)*H)
    have t : (N:ℝ) ≤ 4*X := by exact_mod_cast (show N ≤ 4*X by omega)
    linarith only [a,mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (d:ℝ)*H^2 * gain d N)]
  have y := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (N:ℝ)*H) (gain_ge d N)
  linarith only [b,y,discard T N d H (by omega) f e]

theorem first_moment :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ T : ℕ, 3000 ≤ T ∧
      ∀ N d H : ℕ, T ≤ N → Even N → 0 < d → 0 < H →
        1000*(d*H) ≤ N → K*(1+Real.log N)^2 ≤ H →
        (N:ℝ)*H/256 ≤ ∑ k ∈ range (2*H), R (N-d*k) := by
  obtain ⟨K,u,T,t,e⟩ := first_gain
  refine ⟨K,u,T,t,?_⟩
  intro N d H n ev hd h f l
  exact (le_mul_of_one_le_right (by positivity) (gain_ge d N)).trans (e N d H n ev hd h f l)

end
end Linnik2.Progression

end

/- APTail -/
section
/-! Convert a global binary pair bound to the product truncated at log m.
The divisor count follows the elementary estimate in CharacterProjection. -/
namespace Linnik2.Progression
open Finset
noncomputable section

def Ceiling (B : ℝ) : Prop := ∃ T : ℕ, 2 ≤ T ∧ ∀ m ≥ T, Even m →
  R m ≤ B * (m:ℝ) * seriesPart m

lemma large_bonus {m p : ℕ} (n : 2 ≤ m) (b : top m < p) :
    bonus p ≤ Real.exp (2 / Real.log m) := by
  have k : 3 < p := lt_of_le_of_lt (le_max_left ..) b
  have r : ⌊Real.log (m:ℝ)⌋₊ < p := lt_of_le_of_lt (le_max_right ..) b
  have v : Real.log m < (p:ℝ) := (Nat.floor_lt (Real.log_natCast_nonneg m)).mp r
  have g : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m from n))
  have h : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p from k)
  have d : (0:ℝ) < p-2 := by linarith
  have e : 1/((p:ℝ)-2) ≤ 2/Real.log m := (div_le_div_iff₀ d g).mpr (by linarith)
  have f : bonus p = 1/((p:ℝ)-2)+1 := by unfold bonus; field_simp; ring
  exact f.le.trans ((add_le_add_left e 1).trans (Real.add_one_le_exp _))

lemma count_log {m : ℕ} (n : 2 ≤ m) :
    (m.primeFactors.card:ℝ) * Real.log 2 ≤ Real.log m := by
  have p : 2^m.primeFactors.card ≤ m := by
    rw [← prod_const]
    exact (prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      (Nat.le_of_dvd (by omega) m.prod_primeFactors_dvd)
  have t := Real.log_le_log (by positivity : 0 < (2:ℝ)^m.primeFactors.card) (by exact_mod_cast p :
    (2:ℝ)^m.primeFactors.card ≤ m)
  rwa [Real.log_pow] at t

lemma series_ge (m : ℕ) : 1 ≤ seriesPart m :=
  one_le_prod₀ fun _ h => local_ge (mem_Icc.mp (mem_filter.mp h).1).1

lemma cutoff_bound (m : ℕ) (n : 2 ≤ m) :
    (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), bonus p) ≤
      Real.exp (2/Real.log 2) * seriesPart m := by
  let F := m.primeFactors.filter fun p => 2 < p
  let A := F.filter fun p => top m < p
  let B := F.filter fun p => ¬ top m < p
  have h : B ⊆ hitFactors m := by
    intro p hp
    obtain ⟨t,b⟩ := mem_filter.mp hp
    obtain ⟨v,e⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨e,le_of_not_gt b⟩, Nat.prime_of_mem_primeFactors v,
      Nat.dvd_of_mem_primeFactors v⟩
  have u : ∏ p ∈ B, bonus p ≤ seriesPart m :=
    prod_le_prod_of_subset_of_one_le₀ h
      (fun _ hp => zero_le_one.trans (local_ge (mem_Icc.mp (mem_filter.mp (h hp)).1).1))
      (fun _ hp _ => local_ge (mem_Icc.mp (mem_filter.mp hp).1).1)
  have ip : 0 ≤ ∏ p ∈ B, bonus p :=
    prod_nonneg fun _ hp => zero_le_one.trans (local_ge (mem_Icc.mp (mem_filter.mp (h hp)).1).1)
  have a : ∏ p ∈ A, bonus p ≤ Real.exp (2/Real.log 2) := by
    refine (prod_le_prod₀ (s:=A) (fun _ hp => zero_le_one.trans (local_ge
      (mem_filter.mp (mem_filter.mp hp).1).2)) (fun _ hp => large_bonus n (mem_filter.mp hp).2)).trans ?_
    rw [prod_const,← Real.exp_nat_mul,Real.exp_le_exp]
    have v : (A.card:ℝ) ≤ m.primeFactors.card := Nat.cast_le.mpr (card_le_card
      ((filter_subset _ _).trans (filter_subset _ _)))
    have g := Real.log_pos (by norm_num : (1:ℝ)<2)
    have g' := Real.log_pos (by exact_mod_cast (show 1 < m from n) : (1:ℝ) < m)
    rw [← mul_div_assoc,div_le_div_iff₀ g' g]
    linarith only [count_log n,mul_le_mul_of_nonneg_right v g.le]
  exact (prod_filter_mul_prod_filter_not F (fun p => top m < p) bonus).symm.le.trans
    (mul_le_mul a u ip (Real.exp_pos _).le)

end
end Linnik2.Progression

end

/- BlockRatio -/
section
/-! Uniform one-third logarithm bound on the local majorant. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def rho (m : ℕ) : ℝ := (m:ℝ)/m.totient

lemma rho_pos {m : ℕ} (p : 0 < m) : 0 < rho m :=
  div_pos (Nat.cast_pos.mpr p) (Nat.cast_pos.mpr (Nat.totient_pos.mpr p))

lemma quotient_bounds {p : ℕ} (a : p.Prime) : 1 ≤ quotient p ∧ quotient p ≤ 2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast a.two_le
  have e : (0:ℝ)<p-1 := by linarith
  exact ⟨(le_div_iff₀ e).mpr (by linarith),(div_le_iff₀ e).mpr (by linarith)⟩

lemma rho_eq {m : ℕ} (p : 0 < m) : rho m = ∏ r ∈ m.primeFactors, quotient r := by
  have b : (0:ℝ) < ∏ r ∈ m.primeFactors, ((r:ℝ)-1) := by
    refine prod_pos ?_
    intro r h
    have : (2:ℝ) ≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
    linarith
  have e : ∏ r ∈ m.primeFactors, ((r:ℝ)-1) = (↑(∏ r ∈ m.primeFactors, (r-1) : ℕ):ℝ) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl ?_
    intro r h
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors h).one_le,Nat.cast_one]
  unfold quotient rho
  rw [prod_div_distrib,div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr p).ne')
    b.ne',e,←Nat.cast_prod,mul_comm _ (m.totient:ℝ)]
  exact_mod_cast (Nat.totient_mul_prod_primeFactors m).symm

lemma rho_cube {m : ℕ} (p : 0 < m) :
    rho m ^ 3 ≤ 4^3 * (3*(m.primeFactors.card:ℝ)+1) := by
  let S := m.primeFactors.filter (fun r => 3 < r)
  let T := m.primeFactors.filter (fun r => ¬3 < r)
  have a : T ⊆ Icc 2 3 := by
    intro r h
    obtain ⟨g,y⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors g).two_le,le_of_not_gt y⟩
  have b : (∏ r ∈ T, quotient r) ≤ 4 := by
    have e : T.card ≤ 2 := (card_le_card a).trans (by decide)
    refine (prod_le_prod₀ (fun r h => zero_le_one.trans
      (quotient_bounds (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)).1)
      (fun r h => (quotient_bounds (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)).2)).trans ?_
    rw [prod_const]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e).trans (by norm_num)
  have c := cube_product S (fun r h =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have u : (S.card:ℝ) ≤ m.primeFactors.card :=
    Nat.cast_le.mpr (card_le_card (filter_subset ..))
  have nn (U : Finset ℕ) (h : U ⊆ m.primeFactors) : 0 ≤ ∏ r ∈ U, quotient r :=
    prod_nonneg (fun _ g => zero_le_one.trans
      (quotient_bounds (Nat.prime_of_mem_primeFactors (h g))).1)
  rw [rho_eq p,←prod_filter_mul_prod_filter_not _ (fun r => 3 < r),mul_pow,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (nn T (filter_subset ..)) b 3)
    (c.trans (by linarith)) (pow_nonneg (nn S (filter_subset ..)) 3) (by norm_num)

lemma rho_bound {X z m : ℕ} (p : 0 < m) (h : m ≤ 2*X)
    (l : logScale (2*X) ≤ (z:ℝ)^9) (u : 1 ≤ z) : rho m ≤ 8*(z:ℝ)^3 := by
  have zp : (1:ℝ) ≤ z := by exact_mod_cast u
  have t : (1:ℝ) ≤ (z:ℝ)^9 := one_le_pow₀ zp
  rcases (show m=1 ∨ 2 ≤ m by omega) with rfl | g
  · norm_num [rho]
    linarith [one_le_pow₀ (n:=3) zp]
  have e := ((Progression.count_log g).trans (log_le_logScale p h)).trans l
  have a := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg m.primeFactors.card : (0:ℝ) ≤ _)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity : (0:ℝ) ≤ 8*(z:ℝ)^3)
  linarith only [a,e,t,rho_cube p]

end
end Linnik2.Block

end

/- BlockRemove -/
section
/-! Effect of deleting primes from a local model. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def cut (p : ℕ) := 1-1/(p:ℝ)
def loss (p n : ℕ) : ℝ := 1/(p:ℝ) + if p ∣ n then 1 else 0

lemma cut_range {p : ℕ} (h : Nat.Prime p) : 0 ≤ cut p ∧ cut p ≤ 1 := by
  have e : (1:ℝ) ≤ p := by exact_mod_cast h.one_le
  exact ⟨sub_nonneg.mpr (div_le_self zero_le_one e),sub_le_self _ (by positivity)⟩

lemma loss_nonneg (p n : ℕ) : 0 ≤ loss p n := by unfold loss; split <;> positivity

lemma cut_error (S : Finset ℕ) (v : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    1-(∏ p ∈ S, cut p) ≤ ∑ p ∈ S, loss p n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S a ih =>
    have h (r : ℕ) (hr : r ∈ S) := v r (mem_insert_of_mem hr)
    have b := ih h
    have q := prod_le_one₀ (fun r hr => (cut_range (h r hr)).1)
      (fun r hr => (cut_range (h r hr)).2)
    rw [sum_insert a,prod_insert a,loss,cut]
    have e : (0:ℝ) ≤ if p ∣ n then 1 else 0 := by split <;> norm_num
    linarith only [e,b,mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 1/p)]

lemma deletion {m g : ℕ} (h : 0 < m) (d : g ∣ m) :
    rho g = (∏ p ∈ m.primeFactors \ g.primeFactors, cut p) * rho m := by
  rw [rho_eq (Nat.pos_of_dvd_of_pos d h),rho_eq h]
  have a := prod_sdiff (f:=quotient) (Nat.primeFactors_mono d h.ne')
  rw [←a,←mul_assoc,←prod_mul_distrib]
  have e : (∏ p ∈ m.primeFactors \ g.primeFactors, cut p * quotient p) = 1 := by
    refine prod_eq_one ?_
    intro p hp
    have v : (2:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).two_le
    have y : (p:ℝ) ≠ 0 := by linarith
    have z : (p:ℝ)-1 ≠ 0 := by linarith
    unfold cut quotient
    field_simp
  rw [e,one_mul]

lemma delete_bound {m g : ℕ} (h : 0 < m) (d : g ∣ m) (n : ℕ) :
    |model m n-model g n| ≤ (∑ p ∈ m.primeFactors \ g.primeFactors, loss p n)*rho m := by
  let S := m.primeFactors \ g.primeFactors
  have v (p : ℕ) (hp : p ∈ S) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have a : rho g ≤ rho m := (deletion h d).le.trans
    (mul_le_of_le_one_left (rho_pos h).le
      (prod_le_one₀ (fun _ y => (cut_range (v _ y)).1) (fun _ y => (cut_range (v _ y)).2)))
  by_cases u : n.Coprime m
  · have b := u.of_dvd_right d
    rw [model,model,ite_eq_left u,ite_eq_left b]
    change |rho m - rho g| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr a),deletion h d,←one_sub_mul]
    exact mul_le_mul_of_nonneg_right (cut_error S v n) (rho_pos h).le
  rw [model,ite_eq_right u,zero_sub,abs_neg]
  by_cases b : n.Coprime g
  · obtain ⟨p,hp,t,w⟩ := Nat.Prime.not_coprime_iff_dvd.mp u
    have y : p ∈ S := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,w,h.ne'⟩,
      fun r => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,t,Nat.dvd_of_mem_primeFactors r⟩) b⟩
    have j : 1 ≤ loss p n := by rw [loss,ite_eq_left t]; exact le_add_of_nonneg_left (by positivity)
    have i := j.trans (single_le_sum (f:=fun p => loss p n) (fun _ _ => loss_nonneg _ _) y)
    rw [model,ite_eq_left b]
    change |rho g| ≤ _
    rw [abs_of_pos (rho_pos (Nat.pos_of_dvd_of_pos d h))]
    exact a.trans (le_mul_of_one_le_left (rho_pos h).le i)
  rw [model,ite_eq_right b,abs_zero]
  exact mul_nonneg (sum_nonneg (fun _ _ => loss_nonneg _ _)) (rho_pos h).le

end
end Linnik2.Block

end

/- BlockLoss -/
section
/-! Price the omitted primes along the progression, using coprimality to its step. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance Linnik2.Progression
noncomputable section

lemma line_loss {H d p x R : ℕ} (h : d*H ≤ x) (a : p.Prime) (t : ¬p ∣ d)
    (r : 0 < R) (b : R ≤ p) (v : R ≤ H) :
    (∑ i ∈ range H, loss p (x-d*i)) ≤ 3*(H:ℝ)/R := by
  have y := choices_le (U:={p}) h (by simpa using a) (by simpa using t)
  simp only [choices,mem_singleton,forall_eq,prod_singleton] at y
  have e : (H:ℝ)/p ≤ (H:ℝ)/R :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr r) (Nat.cast_le.mpr b)
  have z : (1:ℝ) ≤ (H:ℝ)/R :=
    (one_le_div (Nat.cast_pos.mpr r)).mpr (Nat.cast_le.mpr v)
  simp only [loss,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter]
  rw [mul_one,←mul_div_assoc,mul_one,mul_div_assoc]
  linarith only [e,y,z]

def omitted (m D : ℕ) := m.primeFactors \ (Nat.gcd m D).primeFactors

lemma missed {D m d q p R : ℕ} (t : p ∈ omitted m D) (a : m=d*q) (b : D=d*R.factorial) :
    Nat.Prime p ∧ ¬ p ∣ d ∧ R < p ∧ p ∈ q.primeFactors := by
  obtain ⟨h,u⟩ := mem_sdiff.mp t
  obtain ⟨e,v,w⟩ := Nat.mem_primeFactors.mp h
  have g : ¬p ∣ D := fun z => u (Nat.mem_primeFactors.mpr
    ⟨e,Nat.dvd_gcd v z,(Nat.gcd_pos_of_pos_left D (Nat.pos_of_ne_zero w)).ne'⟩)
  have i : ¬p ∣ d := fun j => g (b.symm ▸ dvd_mul_of_dvd_left j _)
  have l : R < p := lt_of_not_ge fun j =>
    g (b.symm ▸ dvd_mul_of_dvd_right (Nat.dvd_factorial e.pos j) d)
  rw [a] at v w
  exact ⟨e,i,l,Nat.mem_primeFactors.mpr ⟨e,(e.dvd_mul.mp v).resolve_left i,right_ne_zero_of_mul w⟩⟩

lemma count_omitted {D m d q R : ℕ} (a : m=d*q) (b : D=d*R.factorial)
    (p : 0 < q) (r : 1 < R) (v : q ≤ R^8) : (omitted m D).card ≤ 8 := by
  have e : omitted m D ⊆ q.primeFactors := fun _ t => (missed t a b).2.2.2
  have h : R^(omitted m D).card ≤ R^8 := by
    rw [←prod_const]
    exact (prod_le_prod (fun _ t => (missed t a b).2.2.1.le)).trans
      ((Nat.le_of_dvd p (dvd_trans (prod_dvd_prod_of_subset _ _ _ e)
        q.prod_primeFactors_dvd)).trans v)
  exact (pow_le_pow_iff_right₀ r).mp h

lemma sum_loss {D m d q x H R : ℕ} (a : m=d*q) (b : D=d*R.factorial)
    (p : 0 < q) (r : 1 < R) (v : q ≤ R^8) (j : R ≤ H) (h : d*H ≤ x) (u : 0 < m) :
    (∑ i ∈ range H, |model m (x-d*i) - model (Nat.gcd m D) (x-d*i)|) ≤
      (24*H/(R:ℝ))*rho m := by
  refine (sum_le_sum fun i _ => delete_bound u (Nat.gcd_dvd_left m D) (x-d*i)).trans ?_
  rw [←sum_mul,sum_comm]
  apply mul_le_mul_of_nonneg_right _ (rho_pos u).le
  have l (s : ℕ) (hs : s ∈ omitted m D) :
      (∑ i ∈ range H, loss s (x-d*i)) ≤ 3*(H:ℝ)/R := by
    obtain ⟨e,t,y,_⟩ := missed hs a b
    exact line_loss h e t (by omega) y.le j
  refine (sum_le_sum l).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have o : ((omitted m D).card:ℝ) ≤ 8 := by exact_mod_cast count_omitted a b p r v
  exact (mul_le_mul_of_nonneg_right o (by positivity : (0:ℝ) ≤ 3*H/R)).trans_eq (by ring)

end
end Linnik2.Block

end

/- BlockPhase -/
section
/-! Pigeonhole approximation and an explicit small-boundary translation inequality. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

lemma phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

lemma phase_dist (t : ℝ) (m : ℤ) : ‖phase t - 1‖ ≤ 8*|t-m| := by
  have e : phase t = phase (t-m) := by
    conv_lhs => rw [← sub_add_cancel t (m:ℝ),phase_add,phase_int,mul_one]
  rw [e,phase,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

lemma choose_step {Q : ℕ} (h : 0 < Q) (θ : ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∀ j : ℕ,
      ‖phase (((q*j:ℕ):ℝ)*θ)-1‖ ≤ 8*(j:ℝ)/Q := by
  obtain ⟨q,p,a,e⟩ := Real.exists_nat_abs_mul_sub_round_le θ h
  let m := round ((q:ℝ)*θ)
  refine ⟨q,p,a,?_⟩
  intro j
  refine (phase_dist _ ((j:ℤ)*m)).trans ?_
  push_cast
  rw [show (q:ℝ)*j*θ-j*m = j*(q*θ-m) by ring,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have y : |(q:ℝ)*θ-m| ≤ 1/Q := e.trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg j))
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

def pol (d H : ℕ) (f : ℕ → ℝ) (x : ℕ) (θ : ℝ) : ℂ :=
  ∑ i ∈ range H, (f (x-d*i):ℂ)*phase (i*θ)

lemma pol_sub (d H : ℕ) (f g : ℕ → ℝ) (x : ℕ) (θ : ℝ) :
    pol d H (f-g) x θ = pol d H f x θ - pol d H g x θ := by
  simp only [pol,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

lemma pol_norm (d H : ℕ) (f : ℕ → ℝ) (x : ℕ) (θ : ℝ) :
    ‖pol d H f x θ‖ ≤ ∑ i ∈ range H, |f (x-d*i)| := by
  unfold pol
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma pol_le {M : ℝ} {f : ℕ → ℝ} {x : ℕ} (b : ∀ u ≤ x, |f u| ≤ M)
    (d H : ℕ) (θ : ℝ) : ‖pol d H f x θ‖ ≤ H*M :=
  (pol_norm ..).trans ((sum_le_sum (fun _ _ => b _ (Nat.sub_le ..))).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_range]))

lemma pol_split (d H t : ℕ) (f : ℕ → ℝ) (x : ℕ) (θ : ℝ) :
    pol d (t+H) f x θ = pol d t f x θ + pol d H f (x-d*t) θ * phase (t*θ) := by
  unfold pol
  rw [sum_range_add,sum_mul]
  rw [add_right_inj]
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.cast_add,add_mul,phase_add,Nat.mul_add,←Nat.sub_sub]
  ring

end
end Linnik2.Block

end

/- BlockWindow -/
section
/-! Anchoring a complete stepped interval at each of its m admissible endpoints. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance Linnik2.Step
noncomputable section

lemma win_index {x u m n j : ℕ} [NeZero m] (h : u < m) (a : n ≤ x+u)
    (b : x+u < n+m*j) (e : (n:ZMod m)=x) :
    ∃ i ∈ range j, n = x-m*i := by
  let i := (x+u-n)/m
  have mi : m*i ≤ x+u-n := Nat.mul_div_le _ _
  have k : x+u-n < m*(i+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div (x+u-n) m
    have := Nat.mod_lt (x+u-n) (NeZero.pos m)
    unfold i
    omega
  have v := point_index (x:ZMod m)
    (show n+m*i ≤ x+u by omega) (show x+u < n+m*(i+1) by omega) e
  rw [Nat.cast_add,add_sub_cancel_left,ZMod.val_natCast_of_lt h] at v
  refine ⟨i,mem_range.mpr ?_,by omega⟩
  exact lt_of_not_ge fun t => by have := Nat.mul_le_mul_left m t; omega

lemma win_eq {x u m X j : ℕ} [NeZero m] (h : u < m) (p : m*j < x)
    (r : x ≤ 2*X) (f : ℕ → ℝ) :
    window (2*X) m j f (x+u) (x:ZMod m) = ∑ i ∈ range j, f (x-m*i) := by
  let A := (Icc 1 (2*X)).filter (fun n => n ≤ x+u ∧ x+u < n+m*j ∧ (n:ZMod m)=x)
  have b (i : ℕ) (hi : i ∈ range j) : m*i+m ≤ m*j := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left m (mem_range.mp hi)
  have a : (range j).image (fun i => x-m*i) = A := by
    ext n
    constructor
    · intro g
      obtain ⟨i,hi,rfl⟩ := mem_image.mp g
      have := b _ hi
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega,?_⟩
      rw [Nat.cast_sub (by omega : m*i ≤ x),Nat.cast_mul,ZMod.natCast_self,zero_mul,sub_zero]
    · intro g
      obtain ⟨_,v,w,e⟩ := mem_filter.mp g
      obtain ⟨i,hi,y⟩ := win_index h v w e
      exact mem_image.mpr ⟨i,hi,y.symm⟩
  have e : Set.InjOn (fun i => x-m*i) (range j) := by
    intro i hi k hk y
    have := b i hi
    have := b k hk
    change x-m*i=x-m*k at y
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (by omega)
  change (∑ n ∈ Icc 1 (2*X), if n ≤ x+u ∧ x+u < n+m*j ∧ (n:ZMod m)=x then f n else 0) = _
  rw [← sum_filter]
  change ∑ n ∈ A, f n = _
  rw [←a,sum_image e]

lemma lift_inj (m : ℕ) [NeZero m] (S : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => (p.1+p.2,(p.1:ZMod m))) (S ×ˢ range m) := by
  rintro ⟨x,u⟩ h ⟨y,v⟩ g e
  have a : u < m := mem_range.mp h.2
  have b : v < m := mem_range.mp g.2
  obtain ⟨j,k⟩ : x+u=y+v ∧ (x:ZMod m)=y := Prod.mk.inj e
  have t : (u:ZMod m)=v := by
    have r := congrArg (Nat.cast : ℕ → ZMod m) j
    rw [Nat.cast_add,Nat.cast_add,k] at r
    exact add_left_cancel r
  have := congrArg ZMod.val t
  rw [ZMod.val_natCast_of_lt a,ZMod.val_natCast_of_lt b] at this
  exact Prod.ext (by dsimp; omega) this

end
end Linnik2.Block

end

/- BlockPay -/
section
/-! Cancel the multiplicity of residue windows in the tile bound. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance Linnik2.Step
noncomputable section

def slide (m J : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (∑ i ∈ range J, f (x-m*i))/J

lemma tile_lift {m J X : ℕ} [NeZero m] (v : m*J < X)
    (f : ℕ → ℝ) (S : Finset ℕ) (a : ∀ x ∈ S, X ≤ x ∧ x+m ≤ 2*X) :
    (∑ x ∈ S, (∑ i ∈ range J, f (x-m*i))^2) * m ≤ tile X m J f := by
  let F (p : ℕ × ZMod m) := window (2*X) m J f p.1 p.2 ^ 2
  let g (p : ℕ × ℕ) := (p.1+p.2,(p.1:ZMod m))
  have inc : (S ×ˢ range m).image g ⊆ (Ico X (2*X)) ×ˢ univ := by
    intro p hp
    obtain ⟨⟨x,u⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨s,r⟩ := mem_product.mp h
    have := a _ s
    have := mem_range.mp r
    exact mem_product.mpr ⟨mem_Ico.mpr (by dsimp [g] at *; omega),mem_univ _⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=F) inc (fun p _ _ => sq_nonneg _)
  have i : Set.InjOn g (↑(S ×ˢ range m) : Set (ℕ × ℕ)) := by
    rw [coe_product]
    exact lift_inj m S
  rw [sum_product,sum_image i,sum_product] at b
  refine le_trans ?_ b
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  have h := a _ hx
  have e (u : ℕ) (hu : u ∈ range m) :
      F (g (x,u)) = (∑ i ∈ range J, f (x-m*i))^2 := by
    dsimp only [F,g]
    rw [win_eq (mem_range.mp hu) (by omega) (by omega)]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_range,mul_comm]

def Paid (C : ℝ) (X m J : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ x ∈ S, X ≤ x ∧ x+m ≤ 2*X) →
    (∑ x ∈ S, slide m J (errorCoeff m) x ^ 2) ≤ C * X * logScale (2*X)^2 / J

theorem pay :
    ∃ C : ℝ, 0 < C ∧ ∀ X m J : ℕ, 1000 ≤ X → 0 < m → 0 < J →
      100*(m*J) ≤ X → logScale (2*X)^2 ≤ (J:ℝ) → Paid C X m J := by
  obtain ⟨C,c,t⟩ := tile_control LFunction_eq_zero_re
  refine ⟨C,c,?_⟩
  intro X m J x mp jp fit l S a
  let : NeZero m := ⟨mp.ne'⟩
  have u : (1:ℝ) ≤ m := by exact_mod_cast mp
  have b := t X m J x jp fit
    (l.trans (le_mul_of_one_le_left (by positivity) u)) J le_rfl
  have y := (tile_lift (by omega : m*J < X) _ S a).trans b
  simp only [slide,div_pow,← sum_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
  linarith only [mul_le_mul_of_nonneg_right y (Nat.cast_nonneg J : (0:ℝ) ≤ J)]

end
end Linnik2.Block

end

/- BlockSlide -/
section
/-! Transfer a short twisted block to a mean on nearby progressions. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

lemma pol_shift {M : ℝ} {f : ℕ → ℝ} {x : ℕ} (b : ∀ u ≤ x, |f u| ≤ M)
    (d H t : ℕ) (θ : ℝ) :
    ‖pol d H f x θ - pol d H f (x-d*t) θ‖ ≤
      2*t*M + H*M*‖phase (t*θ) - 1‖ := by
  have r := pol_split d H t f x θ
  rw [add_comm t H,pol_split] at r
  have e : pol d H f x θ - pol d H f (x-d*t) θ =
      pol d t f x θ - pol d t f (x-d*H) θ * phase (H*θ) +
      pol d H f (x-d*t) θ * (phase (t*θ)-1) := by linear_combination r
  have s (u v : ℕ) : ‖pol d u f (x-v) θ‖ ≤ u*M :=
    pol_le (fun y h => b y (h.trans (Nat.sub_le ..))) _ _ _
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_phase,mul_one]
    linarith only [pol_le b d t θ,s t (d*H)]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (s H (d*t)) (norm_nonneg _)

lemma commute (d H m J : ℕ) (f : ℕ → ℝ) (x : ℕ) (θ : ℝ) :
    pol d H (slide m J f) x θ = (∑ j ∈ range J, pol d H f (x-m*j) θ)/(J:ℂ) := by
  simp only [pol,slide,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.sub_sub,Nat.sub_sub,add_comm (d*i)]

lemma average_le {J : ℕ} (j : 0 < J) (F : ℕ → ℂ) (y : ℂ) {E : ℝ}
    (b : ∀ i ∈ range J, ‖y-F i‖ ≤ E) :
    ‖y - (∑ i ∈ range J, F i)/(J:ℂ)‖ ≤ E := by
  have z : (J:ℂ) ≠ 0 := by exact_mod_cast j.ne'
  have e : y - (∑ i ∈ range J, F i)/(J:ℂ) = (∑ i ∈ range J, (y-F i))/(J:ℂ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
    field_simp
  rw [e,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr j)]
  exact ((norm_sum_le _ _).trans (sum_le_sum b)).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_range,mul_comm])

lemma drift {J Q q : ℕ} (j : 0 < J) (v : q ≤ Q) {θ : ℝ}
    (a : ∀ i : ℕ, ‖phase (((q*i:ℕ):ℝ)*θ)-1‖ ≤ 8*(i:ℝ)/Q)
    {M : ℝ} (nn : 0 ≤ M) {f : ℕ → ℝ} {x : ℕ} (b : ∀ u ≤ x, |f u| ≤ M)
    (d H : ℕ) :
    ‖pol d H f x θ - pol d H (slide (d*q) J f) x θ‖ ≤
      2*((Q:ℝ)*J)*M+H*M*(8*J/Q) := by
  rw [commute]
  apply average_le j
  intro i hi
  rw [Nat.mul_assoc]
  refine (pol_shift b d H (q*i) θ).trans (add_le_add ?_ ?_)
  · rw [Nat.cast_mul]
    have := (mem_range.mp hi).le
    gcongr
  exact mul_le_mul_of_nonneg_left ((a i).trans (by
    have := (mem_range.mp hi).le
    gcongr)) (by positivity)

end
end Linnik2.Block

end

/- BlockEnergy -/
section
/-! Elementary square-sum bounds with arbitrary finite sets of valid anchors. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def energy (d H : ℕ) (f : ℕ → ℝ) (θ : ℝ) (S : Finset ℕ) :=
  ∑ x ∈ S, ‖pol d H f x θ‖^2

lemma sub_energy {d H : ℕ} {f g : ℕ → ℝ} {θ : ℝ} {S : Finset ℕ}
    {A B : ℝ} (ea : energy d H f θ S ≤ A) (eb : energy d H g θ S ≤ B) :
    energy d H (f-g) θ S ≤ 2*A+2*B := by
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ea (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left eb (by norm_num : (0:ℝ) ≤ 2)))
  unfold energy
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [pol_sub]
  have e (a b : ℂ) : ‖a-b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2,sq_nonneg (‖a‖-‖b‖)]
  exact e _ _

lemma add_error {d H : ℕ} {f g : ℕ → ℝ} {θ : ℝ} {S : Finset ℕ}
    {A B : ℝ} (ea : energy d H (f-g) θ S ≤ A) (eb : energy d H g θ S ≤ B) :
    energy d H f θ S ≤ 2*A+2*B := by
  have e : g-(g-f) = f := sub_sub_cancel _ _
  have y : energy d H (g-f) θ S = energy d H (f-g) θ S := by
    unfold energy
    refine sum_congr rfl ?_
    intro x _
    rw [pol_sub,pol_sub,norm_sub_rev]
  have r := sub_energy eb (y.le.trans ea)
  rwa [e,add_comm] at r

lemma image_sum {S : Finset ℕ} {t : ℕ} (a : ∀ x ∈ S, t ≤ x) (w : ℕ → ℝ) :
    ∑ x ∈ S, w (x-t) = ∑ x ∈ S.image (fun x => x-t), w x := by
  symm
  apply sum_image
  intro x hx y hy e
  have := a x hx
  have := a y hy
  change x-t = y-t at e
  omega

lemma pol_square (d H x : ℕ) (f : ℕ → ℝ) (θ : ℝ) :
    ‖pol d H f x θ‖^2 ≤ H * ∑ i ∈ range H, f (x-d*i)^2 := by
  have b : (∑ i ∈ range H, |f (x-d*i)|)^2 ≤ ((range H).card:ℝ) *
      ∑ i ∈ range H, |f (x-d*i)|^2 := sq_sum_le_card_mul_sum_sq
  simp only [sq_abs,card_range] at b
  exact (pow_le_pow_left₀ (norm_nonneg _) (pol_norm ..) 2).trans b

lemma energy_slide {C : ℝ} {X m J d H : ℕ} {S : Finset ℕ} (t : Paid C X m J)
    (a : ∀ x ∈ S, X+d*H ≤ x ∧ x+m ≤ 2*X) (θ : ℝ) :
    energy d H (slide m J (errorCoeff m)) θ S ≤
      (H:ℝ)^2 * (C * X * logScale (2*X)^2 / J) := by
  let F := slide m J (errorCoeff m)
  have b (i : ℕ) (hi : i ∈ range H) :
      (∑ x ∈ S, F (x-d*i)^2) ≤ C * X * logScale (2*X)^2 / J := by
    have v := Nat.mul_le_mul_left d (mem_range.mp hi).le
    rw [image_sum (t:=d*i) (fun x hx => by have := a x hx; omega) (fun x => F x ^ 2)]
    apply t
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := a y hy
    omega
  refine (sum_le_sum (s:=S) (fun x _ => pol_square d H x F θ)).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum b) (Nat.cast_nonneg H)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,←mul_assoc,←sq]

end
end Linnik2.Block

end

/- BlockCommute -/
section
/-! Discrete Jensen inequality and the common-period comparison. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction
noncomputable section

lemma mean_sq {J : ℕ} (h : 0 < J) (f : ℕ → ℂ) :
    ‖(∑ j ∈ range J, f j)/(J:ℂ)‖^2 ≤ (∑ j ∈ range J, ‖f j‖^2)/(J:ℝ) := by
  have p : (0:ℝ)<J := Nat.cast_pos.mpr h
  have v : (∑ j ∈ range J, ‖f j‖)^2 ≤ ((range J).card:ℝ) *
      ∑ j ∈ range J, ‖f j‖^2 := sq_sum_le_card_mul_sum_sq
  rw [card_range] at v
  rw [norm_div,Complex.norm_natCast,div_pow,div_le_div_iff₀ (by positivity) p]
  have b := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range J) f) 2).trans v
  exact (mul_le_mul_of_nonneg_right b p.le).trans_eq (by ring)

lemma mean_energy {S : Finset ℕ} {m J d H : ℕ} {θ E : ℝ} {f : ℕ → ℝ}
    (j : 0 < J) (a : ∀ x ∈ S, m*J ≤ x)
    (b : ∀ k ∈ range J, energy d H f θ (S.image (fun x => x-m*k)) ≤ E) :
    energy d H (slide m J f) θ S ≤ E := by
  have r (x : ℕ) : ‖pol d H (slide m J f) x θ‖^2 ≤
      (∑ i ∈ range J, ‖pol d H f (x-m*i) θ‖^2)/(J:ℝ) := by
    rw [commute]
    exact mean_sq j _
  have l (k : ℕ) (v : k ∈ range J) :
      (∑ x ∈ S, ‖pol d H f (x-m*k) θ‖^2) ≤ E := by
    have y (x : ℕ) (hx : x ∈ S) := (Nat.mul_le_mul_left m (mem_range.mp v).le).trans (a x hx)
    rw [image_sum y (fun x => ‖pol d H f x θ‖^2)]
    exact b k v
  refine (sum_le_sum (s:=S) (fun x _ => r x)).trans ?_
  rw [←sum_div,sum_comm,div_le_iff₀ (by positivity)]
  exact (sum_le_sum l).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range,mul_comm])

lemma model_period {m D x k : ℕ} (v : m ∣ D) (a : D*k ≤ x) :
    model m (x-D*k) = model m x := by
  have e : (↑(x-D*k:ℕ):ZMod m) = x := by
    rw [Nat.cast_sub a,Nat.cast_mul,(ZMod.natCast_eq_zero_iff D m).mpr v,zero_mul,sub_zero]
  have c : Nat.Coprime (x-D*k) m ↔ Nat.Coprime x m := by
    rw [←ZMod.isUnit_iff_coprime,←ZMod.isUnit_iff_coprime,e]
  rw [model,model,if_congr c rfl rfl]

lemma model_mean {m D x J : ℕ} (p : 0 < J) (v : m ∣ D) (a : D*J ≤ x) :
    slide D J (errorCoeff m) x = slide D J vonMangoldt x - model m x := by
  have t (k : ℕ) (h : k ∈ range J) : errorCoeff m (x-D*k) =
      vonMangoldt (x-D*k) - model m x := by
    rw [errorCoeff,model_period v ((Nat.mul_le_mul_left D (mem_range.mp h).le).trans a)]
  rw [slide,slide,sum_congr rfl t,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
    sub_div,mul_div_cancel_left₀ _ (by positivity : (J:ℝ) ≠ 0)]

lemma compare {d H D J g x : ℕ} (p : 0 < J) (v : g ∣ D) (a : d*H+D*J ≤ x)
    (θ : ℝ) : pol d H (errorCoeff D) x θ =
      pol d H (errorCoeff g - (slide D J (errorCoeff g) - slide D J (errorCoeff D))) x θ := by
  unfold pol
  refine sum_congr rfl ?_
  intro i hi
  have h : D*J ≤ x-d*i := by have := Nat.mul_le_mul_left d (mem_range.mp hi).le; omega
  have y : errorCoeff D (x-d*i) =
      (errorCoeff g - (slide D J (errorCoeff g) - slide D J (errorCoeff D))) (x-d*i) := by
    simp only [Pi.sub_apply,model_mean p v h,model_mean p (dvd_refl D) h]
    unfold errorCoeff
    ring
  rw [y]

end
end Linnik2.Block

end

/- BlockScales -/
section
/-! Fix the scales as integer powers so all losses are explicit. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction
noncomputable section

def wheel (d z : ℕ) := d * (z^8).factorial

structure Spec (X d H z : ℕ) : Prop where
  large : 1000 ≤ X
  step : 0 < d
  size : 1 < z
  log : logScale (2*X) ≤ (z:ℝ)^9
  length : z^84 ≤ H
  fits : 100*(d*H) ≤ X
  period : 100*(wheel d z*z^28) ≤ X

variable {X d H z : ℕ}

lemma Spec.zp (p : Spec X d H z) : 0 < z := zero_lt_one.trans p.size
lemma Spec.zr (p : Spec X d H z) : (0:ℝ) < z := Nat.cast_pos.mpr p.zp
lemma Spec.hp (p : Spec X d H z) : 0 < H := (pow_pos p.zp _).trans_le p.length
lemma Spec.wp (p : Spec X d H z) : 0 < wheel d z := Nat.mul_pos p.step (Nat.factorial_pos _)

lemma Spec.zpow (p : Spec X d H z) {i j : ℕ} (e : i ≤ j) : z^i ≤ z^j :=
  Nat.pow_le_pow_right p.zp e

lemma Spec.logpos (p : Spec X d H z) : 0 ≤ logScale (2*X) := by
  have := p.large
  exact zero_le_one.trans (one_le_logScale (by omega))

lemma Spec.log_sq (p : Spec X d H z) : logScale (2*X)^2 ≤ (↑(z^28:ℕ):ℝ) := by
  rw [Nat.cast_pow]
  have b := pow_le_pow_left₀ p.logpos p.log 2
  rw [←pow_mul] at b
  exact b.trans (pow_le_pow_right₀ (by exact_mod_cast p.zp : (1:ℝ) ≤ z) (by decide))

lemma Spec.small {q : ℕ} (p : Spec X d H z) (u : q ≤ z^42) :
    100*((d*q)*z^28) ≤ X := by
  have e : q*z^28 ≤ H :=
    (Nat.mul_le_mul_right _ u).trans (by
      rw [←pow_add]
      exact (p.zpow (by decide : 42+28 ≤ 84)).trans p.length)
  rw [Nat.mul_assoc d]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d e)).trans p.fits

lemma Spec.extent {m : ℕ} (p : Spec X d H z) (e : 100*(m*z^28) ≤ X) :
    100*m ≤ X := by
  have b := Nat.le_mul_of_pos_right m (pow_pos p.zp 28)
  omega

lemma Spec.model_cap {m : ℕ} (p : Spec X d H z) (u : 0 < m)
    (e : 100*m ≤ X) (n : ℕ) : |model m n| ≤ 8*(z:ℝ)^3 := by
  unfold model
  split
  · rw [abs_of_nonneg (by positivity)]
    exact rho_bound u (by omega) p.log p.zp
  rw [abs_zero]
  positivity

lemma Spec.cap {m : ℕ} (p : Spec X d H z) (u : 0 < m) (e : 100*m ≤ X)
    (n : ℕ) (v : n ≤ 2*X) : |errorCoeff m n| ≤ 9*(z:ℝ)^9 := by
  have r : Real.log n ≤ (z:ℝ)^9 := by
    rcases Nat.eq_zero_or_pos n with t | t
    · simp only [t,Nat.cast_zero,Real.log_zero]; positivity
    exact (log_le_logScale t v).trans p.log
  have a := vonMangoldt_le_log.trans r
  have l := pow_le_pow_right₀ (by exact_mod_cast p.zp : (1:ℝ) ≤ z) (by decide : 3 ≤ 9)
  unfold errorCoeff
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg vonMangoldt_nonneg]
  linarith only [a,l,p.model_cap u e n]

def budget (X H z : ℕ) := (X:ℝ)*H^2/(z:ℝ)^10

lemma Spec.scaled (p : Spec X d H z) {C : ℝ} (c : 0 < C) :
    (H:ℝ)^2 * (C * X * logScale (2*X)^2 / (↑(z^28:ℕ):ℝ)) ≤ C * budget X H z := by
  have zp := p.zr
  have v := pow_le_pow_left₀ p.logpos p.log 2
  push_cast
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ C*X))
    (by positivity : (0:ℝ) ≤ (z:ℝ)^28)) (sq_nonneg (H:ℝ))).trans_eq ?_
  unfold budget
  field_simp

end
end Linnik2.Block

end

/- BlockPoint -/
section
/-! All pointwise losses in the comparison to a divisor of the common period. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

lemma drift_calc {z H : ℝ} (zp : 0 < z) (h : z^84 ≤ H) :
    2*(z^42*z^28)*(9*z^9)+H*(9*z^9)*(8*z^28/z^42) ≤ 90*H/z^5 := by
  have b : 2*(z^42*z^28)*(9*z^9) ≤ 18*H/z^5 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  have e : H*(9*z^9)*(8*z^28/z^42) = 72*H/z^5 := by field_simp; ring
  rw [e]
  exact (add_le_add_left b _).trans_eq (by ring)

def shadow (d z q : ℕ) := Nat.gcd (d*q) (wheel d z)

variable {X d H z q x : ℕ}

lemma trim (p : Spec X d H z) (j : 0 < q) (v : q ≤ z^42) (b : d*H ≤ x)
    (θ : ℝ) :
    ‖pol d H (errorCoeff (shadow d z q)) x θ - pol d H (errorCoeff (d*q)) x θ‖ ≤
      192*H/(z:ℝ)^5 := by
  have r : 1 < z^8 := one_lt_pow₀ p.size (by decide)
  have w : q ≤ (z^8)^8 := v.trans (by rw [←pow_mul]; exact p.zpow (by decide))
  have u := Nat.mul_pos p.step j
  have a := sum_loss (rfl : d*q=d*q) (show wheel d z = d * (z^8).factorial from rfl)
    j r w ((p.zpow (by decide : 8 ≤ 84)).trans p.length) b u
  have e : errorCoeff (shadow d z q) - errorCoeff (d*q) =
      model (d*q) - model (shadow d z q) := by
    funext n
    simp only [Pi.sub_apply,errorCoeff,sub_sub_sub_cancel_left]
  rw [←pol_sub,e]
  refine (pol_norm ..).trans (a.trans ?_)
  have f := p.extent (p.small v)
  have y := rho_bound u (by omega) p.log p.zp
  have zp := p.zr
  refine (mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ) ≤ 24*H/↑(z^8:ℕ))).trans_eq ?_
  push_cast
  field_simp
  ring

def Close (z q : ℕ) (θ : ℝ) : Prop :=
  0 < q ∧ q ≤ z^42 ∧ ∀ j : ℕ, ‖phase (((q*j:ℕ):ℝ)*θ)-1‖ ≤ 8*(j:ℝ)/↑(z^42:ℕ)

lemma close_step (p : Spec X d H z) (θ : ℝ) : ∃ q, Close z q θ :=
  choose_step (pow_pos p.zp _) θ

lemma near_point (p : Spec X d H z) {θ : ℝ} (a : Close z q θ) (b : d*H ≤ x)
    (c : x ≤ 2*X) :
    ‖pol d H (errorCoeff (shadow d z q) - slide (d*q) (z^28) (errorCoeff (d*q))) x θ‖ ≤
      282*H/(z:ℝ)^5 := by
  obtain ⟨j,v,e⟩ := a
  have s := trim p j v b θ
  have u := p.cap (Nat.mul_pos p.step j) (p.extent (p.small v))
  have r := drift (pow_pos p.zp 28) v e (by positivity : (0:ℝ) ≤ 9*(z:ℝ)^9)
    (fun n h => u n (h.trans c)) d H
  simp only [Nat.cast_pow] at r
  rw [pol_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pol d H (errorCoeff (d*q)) x θ) _).trans ?_
  exact (add_le_add s (r.trans (drift_calc p.zr (by exact_mod_cast p.length)))).trans_eq (by ring)

end
end Linnik2.Block

end

/- BlockNear -/
section
/-! Uniform square means on all sets strictly inside the two endpoint tiles. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def Pays (C : ℝ) := ∀ X m J : ℕ, 1000 ≤ X → 0 < m → 0 < J →
  100*(m*J) ≤ X → logScale (2*X)^2 ≤ (J:ℝ) → Paid C X m J

def inner (X : ℕ) (S : Finset ℕ) : Prop := ∀ x ∈ S, 6*X ≤ 5*x ∧ 5*x ≤ 9*X
def inside (X : ℕ) (S : Finset ℕ) : Prop := ∀ x ∈ S, 10*X ≤ 9*x ∧ 9*x ≤ 17*X

variable {X d H z q : ℕ} {S : Finset ℕ} {C θ : ℝ}

lemma inside.card (a : inside X S) (pos : 0 < X) : (S.card:ℝ) ≤ 2*X := by
  have e : S ⊆ Icc 1 (2*X) ∨ X=0 := by
    by_cases h : X=0
    · exact Or.inr h
    left
    intro x hx
    have := a x hx
    rw [mem_Icc]
    omega
  rcases e with h | h
  · have u := card_le_card h
    rw [Nat.card_Icc] at u
    exact_mod_cast (show S.card ≤ 2*X by omega)
  · omega

lemma inside.room (a : inside X S) (p : Spec X d H z) {m : ℕ} (f : 100*m ≤ X) :
    ∀ x ∈ S, X+d*H ≤ x ∧ x+m ≤ 2*X := by
  intro x hx
  have := a x hx
  have := p.fits
  omega

lemma charged (p : Spec X d H z) (a : inside X S) (k : Pays C) (c : 0 < C)
    {m : ℕ} (h : 0 < m) (fit : 100*(m*z^28) ≤ X) (t : ℝ) :
    energy d H (slide m (z^28) (errorCoeff m)) t S ≤ C * budget X H z :=
  (energy_slide (k X m _ p.large h (pow_pos p.zp _) fit p.log_sq)
    (a.room p (p.extent fit)) t).trans (p.scaled c)

lemma near_energy (p : Spec X d H z) (a : inside X S) (k : Pays C) (c : 0 < C)
    (b : Close z q θ) :
    energy d H (errorCoeff (shadow d z q)) θ S ≤ (4*282^2+2*C) * budget X H z := by
  let f := errorCoeff (shadow d z q)
  let g := slide (d*q) (z^28) (errorCoeff (d*q))
  have e (x : ℕ) (hx : x ∈ S) : ‖pol d H (f-g) x θ‖^2 ≤ (282*H/(z:ℝ)^5)^2 := by
    have := a x hx
    have := p.fits
    exact pow_le_pow_left₀ (norm_nonneg _) (near_point p b (by omega) (by omega)) 2
  have r : energy d H (f-g) θ S ≤ 2*282^2*budget X H z := by
    refine (sum_le_sum e).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (a.card (by have := p.large; omega)) (sq_nonneg _)).trans_eq
      (by unfold budget; ring)
  have t := charged p a k c (Nat.mul_pos p.step b.1) (p.small b.2.1) θ
  exact (add_error r t).trans_eq (by ring)

lemma inner.middle (a : inner X S) : inside X S := by
  intro x hx
  have := a x hx
  omega

lemma inner.move (a : inner X S) (p : Spec X d H z) (i : ℕ) (hi : i ∈ range (z^28)) :
    inside X (S.image (fun x => x-wheel d z*i)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have := a y hy
  have := Nat.mul_le_mul_left (wheel d z) (mem_range.mp hi).le
  have := p.period
  omega

end
end Linnik2.Block

end

/- BlockUniform -/
section
/-! One large-sieve type estimate for a block, uniform in its additive frequency. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def Uniform (C : ℝ) := ∀ X d H z, Spec X d H z →
  ∀ S, inner X S → ∀ θ,
    energy d H (errorCoeff (wheel d z)) θ S ≤ C * budget X H z

theorem uniform : ∃ C : ℝ, 0 < C ∧ Uniform C := by
  obtain ⟨C,c,k⟩ := pay
  refine ⟨6*(4*282^2+2*C)+4*C,by positivity,?_⟩
  intro X d H z p S a θ
  let D := wheel d z
  let J := z^28
  have w (x : ℕ) (hx : x ∈ S) : d*H+D*J ≤ x := by
    have := a x hx
    have e : 100*(D*J) ≤ X := p.period
    have := p.fits
    omega
  obtain ⟨q,b⟩ := close_step p θ
  let g := shadow d z q
  have t : g ∣ D := Nat.gcd_dvd_right _ _
  have j : 0 < J := pow_pos p.zp _
  have y : energy d H (errorCoeff D) θ S =
      energy d H (errorCoeff g - (slide D J (errorCoeff g) - slide D J (errorCoeff D))) θ S := by
    unfold energy
    refine sum_congr rfl ?_
    intro x hx
    rw [compare j t (w _ hx)]
  have r := near_energy p a.middle k c b
  have s : energy d H (slide D J (errorCoeff g)) θ S ≤ (4*282^2+2*C) * budget X H z :=
    mean_energy j (fun x hx => (Nat.le_add_left _ _).trans (w x hx))
      (fun i hi => near_energy p (a.move p i hi) k c b)
  have e := charged p a.middle k c p.wp p.period θ
  change energy d H (errorCoeff D) θ S ≤ _
  rw [y]
  exact (sub_energy r (sub_energy s e)).trans_eq (by ring)

end
end Linnik2.Block

end

/- BlockCenter -/
section
/-! A symmetric interval containing many complete residue blocks. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def left (X : ℕ) := X + X/4
def center (X N : ℕ) := Icc (left X) (N-left X)

structure Span (X N : ℕ) : Prop where
  large : 1000 ≤ X
  lower : 3*X ≤ N
  upper : N < 3*X+3

variable {X N : ℕ}

lemma centered (p : Span X N) : inner X (center X N) := by
  obtain ⟨a,b,c⟩ := p
  intro x hx
  have := mem_Icc.mp hx
  unfold left at this
  omega

lemma paired {x : ℕ} (h : x ∈ center X N) : N-x ∈ center X N ∧ N-(N-x)=x := by
  have := mem_Icc.mp h
  exact ⟨mem_Icc.mpr (by omega),by omega⟩

lemma reflect_sum {M : Type*} [AddCommMonoid M] (X N : ℕ) (f : ℕ → M) :
    (∑ x ∈ center X N, f (N-x)) = ∑ x ∈ center X N, f x := by
  refine sum_bij' (fun x _ => N-x) (fun x _ => N-x)
    (fun _ h => (paired h).1) (fun _ h => (paired h).1)
    (fun _ h => (paired h).2) (fun _ h => (paired h).2) (fun _ _ => rfl)

lemma centered_span (p : Span X N) {x : ℕ} (h : x ∈ center X N) :
    X ≤ x ∧ X ≤ N-x ∧ x ≤ 2*X ∧ N-x ≤ 2*X := by
  have := centered p _ h
  have := centered p _ (paired h).1
  omega

def corr (X N d H : ℕ) (f g : ℕ → ℝ) (θ : ℝ) :=
  ∑ x ∈ center X N, pol d H f x θ * pol d H g (N-x) θ

lemma corr_symm (X N d H : ℕ) (f g : ℕ → ℝ) (θ : ℝ) :
    corr X N d H f g θ = corr X N d H g f θ := by
  unfold corr
  rw [←reflect_sum X N (fun x => pol d H g x θ * pol d H f (N-x) θ)]
  refine sum_congr rfl ?_
  intro x hx
  rw [(paired hx).2,mul_comm]

lemma corr_bound (X N d H : ℕ) (f g : ℕ → ℝ) (θ : ℝ) :
    ‖corr X N d H f g θ‖^2 ≤ energy d H f θ (center X N) * energy d H g θ (center X N) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (center X N)
    (fun x => pol d H f x θ * pol d H g (N-x) θ)) 2).trans ?_
  simp only [norm_mul]
  have b := sum_mul_sq_le_sq_mul_sq (center X N) (fun x => ‖pol d H f x θ‖)
    (fun x => ‖pol d H g (N-x) θ‖)
  rw [reflect_sum X N (fun x => ‖pol d H g x θ‖^2)] at b
  exact b

end
end Linnik2.Block

end

/- BlockInteg -/
section
/-! Parseval in the twist variable. Only a single power of log is lost here. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance MeasureTheory
noncomputable section

def poly (H : ℕ) (f : ℕ → ℝ) (θ : ℝ) :=
  ∑ i ∈ range H, (f i:ℂ)*phase (i*θ)

lemma poly_cont (H : ℕ) (f : ℕ → ℝ) : Continuous (poly H f) := by
  unfold poly phase
  fun_prop

lemma poly_parseval (H : ℕ) (f : ℕ → ℝ) :
    (∫ θ in Set.Ioc (0:ℝ) 1, ‖poly H f θ‖^2) = ∑ i ∈ range H, f i ^ 2 := by
  cases H with
  | zero => simp [poly]
  | succ n =>
    have b := Conjectures.Goldbach.ContinuousParseval n f
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at b
    exact b

lemma pol_int (d H : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    IntegrableOn (fun θ => ‖pol d H f x θ‖^2) (Set.Ioc (0:ℝ) 1) :=
  ((poly_cont H (fun i => f (x-d*i))).norm.pow 2).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

lemma energy_int (d H : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) :
    IntegrableOn (fun θ => energy d H f θ S) (Set.Ioc (0:ℝ) 1) :=
  integrable_finsetSum _ (fun x _ => pol_int d H f x)

lemma energy_sum (d H : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) :
    (∫ θ in Set.Ioc (0:ℝ) 1, energy d H f θ S) =
      ∑ i ∈ range H, ∑ x ∈ S, f (x-d*i)^2 := by
  unfold energy
  rw [integral_finsetSum _ (fun x _ => pol_int d H f x),sum_comm (s:=range H)]
  exact sum_congr rfl (fun x _ => poly_parseval H (fun i => f (x-d*i)))

variable {X N d H z : ℕ}

lemma sum_prime (p : Spec X d H z) :
    (∑ n ∈ range (2*X), ArithmeticFunction.vonMangoldt n ^ 2) ≤ 16*X*(z:ℝ)^9 := by
  open ArithmeticFunction in
    have b (n : ℕ) (hn : n ∈ range (2*X)) : vonMangoldt n ^ 2 ≤
        vonMangoldt n * (z:ℝ)^9 := by
      rw [sq]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      rcases Nat.eq_zero_or_pos n with e | e
      · simp only [e,ArithmeticFunction.map_zero]; positivity
      exact vonMangoldt_le_log.trans ((log_le_logScale e (mem_range.mp hn).le).trans p.log)
    refine (sum_le_sum b).trans ?_
    rw [←sum_mul]
    have t := Chebyshev.sum_range_vonMangoldt_le (2*X)
    push_cast at t
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [t,mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg X)]

lemma sum_model (p : Spec X d H z) :
    (∑ n ∈ range (2*X), model (wheel d z) n ^ 2) ≤ 128*X*(z:ℝ)^9 := by
  have b (n : ℕ) (_h : n ∈ range (2*X)) :
      model (wheel d z) n ^ 2 ≤ (8*(z:ℝ)^3)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (p.model_cap p.wp (p.extent p.period) n) 2
  refine (sum_le_sum b).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  have a := pow_le_pow_right₀ (by exact_mod_cast p.zp : (1:ℝ) ≤ z) (by decide : 6 ≤ 9)
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg X)]

lemma energy_center (p : Spec X d H z) (a : Span X N) (f : ℕ → ℝ) (Y : ℝ)
    (b : (∑ n ∈ range (2*X), f n ^ 2) ≤ Y) :
    (∫ θ in Set.Ioc (0:ℝ) 1, energy d H f θ (center X N)) ≤ H*Y := by
  have e (i : ℕ) (hi : i ∈ range H) :
      (∑ x ∈ center X N, f (x-d*i)^2) ≤ Y := by
    have := p.large
    have := p.fits
    have := Nat.mul_le_mul_left d (mem_range.mp hi).le
    have r (x : ℕ) (hx : x ∈ center X N) : d*i ≤ x := by
      have := centered a x hx
      omega
    rw [image_sum r (fun x => f x ^ 2)]
    apply le_trans _ b
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := centered a x hx
    rw [mem_range]
    omega
  rw [energy_sum]
  exact (sum_le_sum e).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range])

end
end Linnik2.Block

end

/- BlockCoeff -/
section
/-! The frequency k represents the shift d k. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction
noncomputable section

def row (H k : ℕ) :=
  ((range H) ×ˢ (range H)).filter (fun ij : ℕ × ℕ => ij.1+ij.2=k)

def pairing (X N d : ℕ) (f : ℕ → ℝ) (ij : ℕ × ℕ) :=
  ∑ x ∈ center X N, f (x-d*ij.1)*f (N-x-d*ij.2)

def coeff (X N d H : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  ∑ ij ∈ row H k, pairing X N d f ij

lemma expand_pair (X N d H : ℕ) (f : ℕ → ℝ) (θ : ℝ) :
    corr X N d H f f θ =
      ∑ ij ∈ range H ×ˢ range H, (pairing X N d f ij : ℂ) *
        phase (↑(ij.1+ij.2:ℕ)*θ) := by
  let F (x : ℕ) (ij : ℕ × ℕ) :=
    ((f (x-d*ij.1)*f (N-x-d*ij.2):ℝ):ℂ)*phase (↑(ij.1+ij.2:ℕ)*θ)
  have e (x : ℕ) : pol d H f x θ * pol d H f (N-x) θ =
      ∑ ij ∈ range H ×ˢ range H, F x ij := by
    rw [pol,pol,sum_product,sum_mul]
    refine sum_congr rfl ?_
    intro i _
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j _
    dsimp only [F]
    rw [Nat.cast_add,add_mul,phase_add,Complex.ofReal_mul]
    ring
  unfold corr
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro ij _
  rw [pairing,Complex.ofReal_sum,sum_mul]

lemma expand_corr (X N d H : ℕ) (f : ℕ → ℝ) (θ : ℝ) :
    corr X N d H f f θ = poly (2*H) (coeff X N d H f) θ := by
  let F (ij : ℕ × ℕ) := (pairing X N d f ij : ℂ)*phase (↑(ij.1+ij.2:ℕ)*θ)
  have a : ∀ ij ∈ range H ×ˢ range H, ij.1+ij.2 ∈ range (2*H) := by
    intro ij hi
    obtain ⟨i,j⟩ := mem_product.mp hi
    have := mem_range.mp i
    have := mem_range.mp j
    rw [mem_range]
    omega
  rw [expand_pair,←sum_fiberwise_of_maps_to (g:=fun ij : ℕ × ℕ => ij.1+ij.2) a F]
  unfold poly
  refine sum_congr rfl ?_
  intro k _
  rw [coeff,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl ?_
  intro ij h
  unfold F
  rw [(mem_filter.mp h).2]

def discrepancy (X N d H z : ℕ) :=
  coeff X N d H vonMangoldt - coeff X N d H (model (wheel d z))

lemma poly_sub (H : ℕ) (f g : ℕ → ℝ) (θ : ℝ) :
    poly H (f-g) θ = poly H f θ - poly H g θ := by
  simp only [poly,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

lemma change_corr (X N d H : ℕ) (f g : ℕ → ℝ) (θ : ℝ) :
    corr X N d H f f θ - corr X N d H g g θ =
      corr X N d H (f-g) f θ + corr X N d H (f-g) g θ := by
  have e : corr X N d H (f-g) f θ = corr X N d H f f θ - corr X N d H g f θ := by
    simp only [corr,pol_sub,sub_mul,sum_sub_distrib]
  have r : corr X N d H (f-g) g θ = corr X N d H f g θ - corr X N d H g g θ := by
    simp only [corr,pol_sub,sub_mul,sum_sub_distrib]
  rw [e,r,corr_symm X N d H f g]
  ring

lemma difference (X N d H z : ℕ) (θ : ℝ) :
    poly (2*H) (discrepancy X N d H z) θ =
      corr X N d H (errorCoeff (wheel d z)) vonMangoldt θ +
      corr X N d H (errorCoeff (wheel d z)) (model (wheel d z)) θ := by
  rw [discrepancy,poly_sub,←expand_corr,←expand_corr,change_corr]
  rfl

end
end Linnik2.Block

end

/- BlockGrid -/
section
/-! Embed many complete periods with prescribed complementary unit residues. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance Linnik2.Progression
noncomputable section

def chunks (X D : ℕ) := X/(4*D)
def start (X D : ℕ) := D*(left X / D + 1)
def node (X D a : ℕ) [NeZero D] (p : ℕ × ZMod D) :=
  start X D + D*p.1 + p.2.val + a

variable {X N D a b : ℕ} [NeZero D]

lemma chunks_bound (h : 100*D ≤ X) : X ≤ 8*(chunks X D*D) := by
  have p : 0 < D := NeZero.pos _
  have := Nat.mod_add_div X (4*D)
  have := Nat.mod_lt X (by omega : 0 < 4*D)
  unfold chunks
  rw [mul_comm (X / (4*D)) D]
  rw [mul_assoc 4] at *
  omega

lemma start_bound (X D : ℕ) [NeZero D] : left X ≤ start X D ∧ start X D ≤ left X + D := by
  unfold start
  rw [Nat.mul_succ]
  have := Nat.mod_add_div (left X) D
  have := Nat.mod_lt (left X) (NeZero.pos D)
  omega

lemma node_center (s : Span X N) (h : 100*D ≤ X) (ha : 100*a ≤ X)
    (p : ℕ × ZMod D) (v : p.1 ∈ range (chunks X D)) :
    node X D a p ∈ center X N := by
  have w := Nat.mul_le_mul_left D (mem_range.mp v)
  rw [Nat.mul_succ] at w
  have q : 4*(D*chunks X D) ≤ X := by
    rw [←mul_assoc]
    exact Nat.mul_div_le _ _
  have r := start_bound X D
  have := ZMod.val_lt p.2
  have := s.lower
  unfold center node
  rw [mem_Icc]
  unfold left at *
  omega

lemma node_residue (X D a : ℕ) [NeZero D] (p : ℕ × ZMod D) :
    (↑(node X D a p - a : ℕ) : ZMod D) = p.2 := by
  simp only [node,Nat.add_sub_cancel,start,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val]

lemma node_inj (X D a : ℕ) [NeZero D] : Function.Injective (node X D a) := by
  intro p q e
  have t : p.2 = q.2 := by rw [←node_residue X D a p,e,node_residue]
  apply Prod.ext _ t
  unfold node at e
  rw [t] at e
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos D) (by omega)

lemma gap_eq (s : Span X N) (ha : 100*a ≤ X) (hb : 100*b ≤ X) {x : ℕ}
    (v : x ∈ center X N) : a ≤ x ∧ b ≤ N-x ∧ x-a ≤ N-(a+b) ∧
      N-x-b = N-(a+b)-(x-a) := by
  have := centered_span s v
  omega

lemma node_value (s : Span X N) (h : 100*D ≤ X) (ha : 100*a ≤ X) (hb : 100*b ≤ X)
    (p : ℕ × ZMod D) (v : p.1 ∈ range (chunks X D)) (u : p.2 ∈ eligible D (N-(a+b))) :
    model D (node X D a p - a) * model D (N-node X D a p-b) = rho D ^ 2 := by
  obtain ⟨_,_,e,t⟩ := gap_eq s ha hb (node_center s h ha p v)
  obtain ⟨i,j⟩ := (mem_filter.mp u).2
  have y : (node X D a p-a).Coprime D := by
    rw [←ZMod.isUnit_iff_coprime,node_residue]
    exact i
  have w : (N-node X D a p-b).Coprime D := by
    rw [←ZMod.isUnit_iff_coprime,t,Nat.cast_sub e,node_residue]
    exact j
  rw [model,ite_eq_left y,model,ite_eq_left w,sq]
  rfl

end
end Linnik2.Block

end

/- BlockLower -/
section
/-! Lower bound for the model and upper bound by the actual convolution. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance Linnik2.Progression ArithmeticFunction GoldbachDensityTransfer
noncomputable section

variable {X N D a b : ℕ}

lemma model_nonneg (D n : ℕ) : 0 ≤ model D n := by
  unfold model
  split <;> positivity

lemma local_sum [NeZero D] (s : Span X N) (h : 100*D ≤ X) (ha : 100*a ≤ X) (hb : 100*b ≤ X)
    (e : Even (N-(a+b))) :
    (X:ℝ)/16 ≤ ∑ x ∈ center X N, model D (x-a) * model D (N-x-b) := by
  let U := eligible D (N-(a+b))
  let T := range (chunks X D) ×ˢ U
  let f (x : ℕ) := model D (x-a) * model D (N-x-b)
  have v : T.image (node X D a) ⊆ center X N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact node_center s h ha p (mem_product.mp hp).1
  have y : (∑ x ∈ T.image (node X D a), f x) = ((chunks X D:ℕ):ℝ) * U.card * rho D ^ 2 := by
    have r (p : ℕ × ZMod D) (hp : p ∈ T) : f (node X D a p) = rho D ^ 2 :=
      node_value s h ha hb p (mem_product.mp hp).1 (mem_product.mp hp).2
    rw [sum_image (node_inj _ _ _).injOn,sum_congr rfl r,sum_const,nsmul_eq_mul]
    unfold T
    rw [card_product,card_range,Nat.cast_mul]
  have i : (D:ℝ)/2 ≤ U.card * rho D ^ 2 := overlap D _ e
  have j : (X:ℝ) ≤ 8*(↑(chunks X D)*D:ℝ) := by exact_mod_cast chunks_bound h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) v
    (fun _ _ _ => mul_nonneg (model_nonneg ..) (model_nonneg ..)))
  rw [y]
  linarith only [j,mul_le_mul_of_nonneg_left i (Nat.cast_nonneg (chunks X D))]

lemma actual_sum (s : Span X N) (ha : 100*a ≤ X) (hb : 100*b ≤ X) :
    (∑ x ∈ center X N, vonMangoldt (x-a) * vonMangoldt (N-x-b)) ≤
      mangoldtConvolution (N-(a+b)) := by
  let f (y : ℕ) := vonMangoldt y * vonMangoldt (N-(a+b)-y)
  have h (x : ℕ) (hx : x ∈ center X N) := gap_eq s ha hb hx
  have v : (center X N).image (fun x => x-a) ⊆ range (N-(a+b)+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le (h x hx).2.2.1)
  have r (x : ℕ) (hx : x ∈ center X N) :
      vonMangoldt (x-a) * vonMangoldt (N-x-b) = f (x-a) := by
    unfold f
    rw [(h x hx).2.2.2]
  rw [sum_congr rfl r,image_sum (fun x hx => (h x hx).1)]
  exact sum_le_sum_of_subset_of_nonneg v (fun _ _ _ =>
    mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

lemma row_bounds {d H k : ℕ} (v : 100*(d*H) ≤ X)
    {ij : ℕ × ℕ} (t : ij ∈ row H k) :
    100*(d*ij.1) ≤ X ∧ 100*(d*ij.2) ≤ X ∧ d*ij.1+d*ij.2=d*k := by
  obtain ⟨u,r⟩ := mem_filter.mp t
  obtain ⟨i,j⟩ := mem_product.mp u
  have b (x : ℕ) (hx : x ∈ range H) :=
    (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left d (mem_range.mp hx).le)).trans v
  exact ⟨b _ i,b _ j,by rw [←Nat.mul_add,r]⟩

lemma coeff_pair {d H z k : ℕ} (p : Spec X d H z) (s : Span X N) (e : Even (N-d*k)) :
    ((row H k).card:ℝ) * (X/16:ℝ) ≤ coeff X N d H (model (wheel d z)) k ∧
    coeff X N d H vonMangoldt k ≤ (row H k).card * mangoldtConvolution (N-d*k) := by
  let : NeZero (wheel d z) := ⟨p.wp.ne'⟩
  constructor
  · rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro ij hij
    obtain ⟨a,b,r⟩ := row_bounds p.fits hij
    exact local_sum s (p.extent p.period) a b (by rwa [r])
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro ij hij
  obtain ⟨a,b,r⟩ := row_bounds p.fits hij
  rw [←r]
  exact actual_sum s a b

end
end Linnik2.Block

end

/- BlockBad -/
section
/-! Recenter a block so that every requested shift has multiplicity at least H. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction GoldbachDensityTransfer
noncomputable section

lemma row_card {H k : ℕ} (b : k < H) : H ≤ (row (2*H) (H+k)).card := by
  let f (i : ℕ) := (i+1,H+k-(i+1))
  have r : (range H).card ≤ (row (2*H) (H+k)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by unfold f; dsimp; omega),
        mem_range.mpr (by unfold f; dsimp; omega)⟩,(by unfold f; dsimp; omega)⟩
    · intro i _ j _ e
      have := congrArg Prod.fst e
      exact Nat.succ.inj this
  rwa [card_range] at r

def weak (m : ℕ) := R m ≤ (m:ℝ)/256
def low (N d H : ℕ) := (range H).filter (fun k => R (N-d*k) ≤ ((N-d*k:ℕ):ℝ)/256)

variable {X N d H z k T : ℕ}

lemma recenter (p : Spec X d (2*H) z) (a : Span X (N+d*H)) (b : k < H) :
    N+d*H-d*(H+k) = N-d*k ∧ X ≤ N-d*k ∧ N-d*k ≤ 4*X := by
  have := p.fits
  have := a.large
  have := a.lower
  have := a.upper
  have := Nat.mul_le_mul_left d b.le
  rw [Nat.mul_add]
  rw [show d*(2*H)=2*(d*H) by ring] at *
  omega

lemma coeff_bad (p : Spec X d (2*H) z) (a : Span X (N+d*H)) (v : T ≤ X)
    (e : Even N) (r : Even d)
    (b : ∀ m ≥ T, mangoldtConvolution m ≤ R m + 1/256*m)
    (h : k ∈ low N d H) :
    ((H:ℝ)*X/32)^2 ≤ discrepancy X (N+d*H) d (2*H) z (H+k) ^ 2 := by
  obtain ⟨i,u⟩ := mem_filter.mp h
  have s := mem_range.mp i
  obtain ⟨g,j,w⟩ := recenter p a s
  have ev : Even (N+d*H-d*(H+k)) := by
    rw [g]
    have t := r.mul_right k
    rw [Nat.even_iff] at t e ⊢
    omega
  obtain ⟨l,m⟩ := coeff_pair p a ev
  rw [g] at m
  have y : mangoldtConvolution (N-d*k) ≤ (X:ℝ)/32 := by
    have q : (↑(N-d*k:ℕ):ℝ) ≤ 4*X := by exact_mod_cast w
    linarith only [b _ (v.trans j),u,q]
  have m' := m.trans (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _))
  have c : (H:ℝ) ≤ (row (2*H) (H+k)).card := by exact_mod_cast row_card s
  have d' : (H:ℝ)*X/32 ≤ -discrepancy X (N+d*H) d (2*H) z (H+k) := by
    rw [discrepancy,Pi.sub_apply]
    linarith only [l,m',mul_le_mul_of_nonneg_right c (Nat.cast_nonneg X)]
  exact (pow_le_pow_left₀ (by positivity) d' 2).trans_eq (neg_sq _)

end
end Linnik2.Block

end

/- BlockCost -/
section
/-! Mean-square discrepancy on the full block of binary shifts. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance ArithmeticFunction MeasureTheory
noncomputable section

variable {X N d H z : ℕ} {C : ℝ}

lemma add_norm_sq (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,sq_nonneg (‖a‖-‖b‖)]

lemma energy_nonneg (d H : ℕ) (f : ℕ → ℝ) (θ : ℝ) (S : Finset ℕ) :
    0 ≤ energy d H f θ S := sum_nonneg fun _ _ => sq_nonneg _

lemma point_cost (p : Spec X d H z) (a : Span X N) (u : Uniform C) (θ : ℝ) :
    ‖poly (2*H) (discrepancy X N d H z) θ‖^2 ≤
      2*(C * budget X H z) *
        (energy d H vonMangoldt θ (center X N) +
          energy d H (model (wheel d z)) θ (center X N)) := by
  rw [difference]
  have r (f : ℕ → ℝ) : ‖corr X N d H (errorCoeff (wheel d z)) f θ‖^2 ≤
      C * budget X H z * energy d H f θ (center X N) :=
    (corr_bound ..).trans (mul_le_mul_of_nonneg_right (u _ _ _ _ p _ (centered a) θ)
      (energy_nonneg ..))
  refine (add_norm_sq ..).trans ?_
  rw [mul_assoc 2,mul_add (C*budget X H z)]
  exact mul_le_mul_of_nonneg_left (add_le_add (r _) (r _)) (by norm_num)

theorem mean_square (p : Spec X d H z) (a : Span X N) (c : 0 < C) (u : Uniform C) :
    (∑ k ∈ range (2*H), discrepancy X N d H z k ^ 2) ≤
      288*C*(X:ℝ)^2*H^3/(z:ℝ) := by
  have i := energy_int d H vonMangoldt (center X N)
  have j := energy_int d H (model (wheel d z)) (center X N)
  have y : IntegrableOn (fun θ => ‖poly (2*H) (discrepancy X N d H z) θ‖^2)
      (Set.Ioc (0:ℝ) 1) :=
    ((poly_cont ..).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let E := 2*(C*budget X H z)
  have e : 0 ≤ E := by unfold E budget; positivity
  rw [←poly_parseval]
  refine (integral_mono y ((i.add j).const_mul E)
    (fun θ => point_cost p a u θ)).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add i j]
  have l := add_le_add (energy_center p a _ _ (sum_prime p))
    (energy_center p a _ _ (sum_model p))
  refine (mul_le_mul_of_nonneg_left l e).trans_eq ?_
  have := p.zr
  unfold E budget
  field_simp
  ring

end
end Linnik2.Block

end

/- BlockConclusion -/
section
/-! Uniform concentration of the binary prime convolution on a short progression. -/
namespace Linnik2.Block
open Finset LinnikK3Outside.SteppedVariance GoldbachDensityTransfer
noncomputable section

lemma weak_count {X N d H z T : ℕ} {C : ℝ} (p : Spec X d (2*H) z)
    (a : Span X (N+d*H)) (v : T ≤ X) (e : Even N) (r : Even d)
    (b : ∀ m ≥ T, mangoldtConvolution m ≤ R m + 1/256*m)
    (u : Uniform C) (c : 0 < C) :
    ((low N d H).card:ℝ)*z ≤ 2359296*C*H := by
  let f := discrepancy X (N+d*H) d (2*H) z
  have inc : (low N d H).image (fun k => H+k) ⊆ range (2*(2*H)) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have := mem_range.mp (mem_filter.mp hk).1
    rw [mem_range]
    omega
  have j : Set.InjOn (fun k => H+k) (low N d H) := fun _ _ _ _ => Nat.add_left_cancel
  have y : ((low N d H).card:ℝ)*((H:ℝ)*X/32)^2 ≤
      (∑ k ∈ range (2*(2*H)), f k ^ 2) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => sq_nonneg _))
    rw [sum_image j,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ h => coeff_bad p a v e r b h
  have w := (le_div_iff₀ p.zr).mp (y.trans (mean_square p a c u))
  have h : 0 < H := by have := p.hp; omega
  have x : 0 < X := by have := p.large; omega
  push_cast at w
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (H:ℝ)^2*X^2)
  linarith only [w]

theorem concentration :
    ∃ B : ℝ, 0 < B ∧ ∃ T : ℕ, ∀ X N d H z : ℕ, T ≤ X → Spec X d (2*H) z →
      Span X (N+d*H) → Even N → Even d →
      (((range H).filter (fun k => R (N-d*k) ≤ ((N-d*k:ℕ):ℝ)/256)).card:ℝ)*z ≤ B*H := by
  obtain ⟨C,c,u⟩ := uniform
  obtain ⟨T,b⟩ := removal_eventually (by norm_num : (0:ℝ) < 1/256)
  exact ⟨2359296*C,by positivity,T,fun _ _ _ _ _ v p a e r => weak_count p a v e r b u c⟩

end
end Linnik2.Block

end

/- RamCycle -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

/-! Periodic real functions on the integers, with a finite mean. -/

def Cycle (n : ℕ) (f : ℤ → ℝ) : Prop :=
  ∀ ⦃x y : ℤ⦄, (x : ZMod n) = (y : ZMod n) → f x = f y

def avg (n : ℕ) (f : ℤ → ℝ) := (∑ i ∈ range n, f i)/n

variable {n m : ℕ} {f g : ℤ → ℝ}

lemma Cycle.extend (h : Cycle n f) (e : n ∣ m) : Cycle m f := by
  intro x y t
  apply h
  rw [ZMod.intCast_eq_intCast_iff] at *
  exact Int.ModEq.of_dvd (by exact_mod_cast e) t

lemma Cycle.mul (hf : Cycle n f) (hg : Cycle n g) : Cycle n (fun i => f i * g i) :=
  fun _ _ e => congrArg₂ (·*·) (hf e) (hg e)

lemma Cycle.pre (h : Cycle n f) (a b : ℤ) : Cycle n (fun i => f (a+b*i)) := by
  intro x y e
  apply h
  simp only [Int.cast_add,Int.cast_mul,e]

lemma Cycle.abs (h : Cycle n f) : Cycle n (fun i => |f i|) :=
  fun _ _ e => congrArg _ (h e)

lemma Cycle.val [NeZero n] (h : Cycle n f) (i : ℤ) : f ((i:ZMod n).val) = f i :=
  h (by rw [Int.cast_natCast,ZMod.natCast_zmod_val])

lemma residue_sum [NeZero n] (f : ℤ → ℝ) :
    (∑ i ∈ range n, f i) = ∑ i : ZMod n, f i.val := by
  symm
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr (ZMod.val_lt i))
    (fun _ _ _ _ e => ZMod.val_injective n e) ?_ (fun _ _ => rfl)
  intro i hi
  exact ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩

lemma avg_residue [NeZero n] (f : ℤ → ℝ) :
    avg n f = (∑ i : ZMod n, f i.val)/n := by rw [avg,residue_sum]

lemma average_crt [NeZero n] [NeZero m] (hn : Cycle n f) (hm : Cycle m g)
    (e : n.Coprime m) :
    avg (n*m) (fun x => f x * g x) = avg n f * avg m g := by
  have a : (∑ i : ZMod (n*m), f i.val * g i.val) =
      ∑ i : ZMod n × ZMod m, f i.1.val * g i.2.val := by
    apply Fintype.sum_equiv (ZMod.chineseRemainder e).toEquiv
    intro x
    have t := map_natCast (ZMod.chineseRemainder e) x.val
    rw [ZMod.natCast_zmod_val] at t
    change _ = f ((ZMod.chineseRemainder e x).1.val) * g ((ZMod.chineseRemainder e x).2.val)
    rw [t]
    exact congrArg₂ (·*·) (hn (by simp)).symm (hm (by simp)).symm
  rw [avg_residue,avg_residue,avg_residue,a,←univ_product_univ,sum_product,Nat.cast_mul,div_mul_div_comm]
  rw [sum_mul]
  simp only [mul_sum]

lemma avg_one (n : ℕ) [NeZero n] : avg n (fun _ => 1) = 1 := by
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [avg,p]

lemma avg_extend [NeZero m] [NeZero n] (hn : Cycle n f) :
    avg (n*m) f = avg n f := by
  let y (i : ℕ) := f i
  have a (u : ℕ) : (∑ j ∈ range (n*u), y j) = u * ∑ j ∈ range n, y j := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      rw [add_right_inj]
      apply sum_congr rfl
      intro j _
      apply hn
      rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  change (∑ j ∈ range (n*m), y j)/↑(n*m:ℕ) = (∑ j ∈ range n, y j)/n
  rw [a,Nat.cast_mul,mul_comm (n:ℝ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast NeZero.ne m)


end
end Linnik2.Ram

end

/- RamResidue -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

variable {n m : ℕ} {f : ℤ → ℝ}

lemma avg_dvd [NeZero m] (p : 0 < n) (a : Cycle n f) (d : n ∣ m) :
    avg m f = avg n f := by
  obtain ⟨v,rfl⟩ := d
  let : NeZero n := ⟨p.ne'⟩
  have h : 0 < n*v := NeZero.pos _
  let : NeZero v := ⟨(Nat.pos_of_mul_pos_left h).ne'⟩
  exact avg_extend a

lemma avg_pre [NeZero n] (hf : Cycle n f) (a b : ℤ) (e : IsUnit (b : ZMod n)) :
    avg n (fun i => f (a+b*i)) = avg n f := by
  let g : ZMod n → ZMod n := fun i => a+(b:ZMod n)*i
  have j : Function.Injective g := by
    intro x y h
    exact e.mul_right_inj.mp (add_left_cancel h)
  let v := Equiv.ofBijective g (Finite.injective_iff_bijective.mp j)
  rw [avg_residue,avg_residue,←v.sum_comp (fun i => f i.val)]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  apply hf
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

lemma avg_neg_step [NeZero n] (hf : Cycle n f) (a : ℤ) (b : ℕ) (e : b.Coprime n) :
    avg n (fun i => f (a-b*i)) = avg n f := by
  simp_rw [sub_eq_add_neg,←neg_mul]
  apply avg_pre hf
  rw [Int.cast_neg,Int.cast_natCast]
  exact ((ZMod.isUnit_iff_coprime b n).mpr e).neg

lemma Cycle.neg_step (hf : Cycle n f) (a : ℤ) (b : ℕ) :
    Cycle n (fun i => f (a-b*i)) := by
  simp_rw [sub_eq_add_neg,←neg_mul]
  exact hf.pre _ _

lemma sum_eq_avg [NeZero n] (f : ℤ → ℝ) : (∑ i ∈ range n, f i) = n * avg n f := by
  rw [avg,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]

lemma sum_blocks [NeZero n] (a : Cycle n f) (k : ℕ) :
    (∑ i ∈ range (n*k), f i) = ↑k * (n * avg n f) := by
  rcases Nat.eq_zero_or_pos k with rfl|e
  · simp
  let : NeZero k := ⟨e.ne'⟩
  rw [sum_eq_avg,avg_extend a,Nat.cast_mul,mul_comm (n:ℝ),mul_assoc]

lemma abs_mean (n : ℕ) (f : ℤ → ℝ) : |avg n f| ≤ avg n (fun i => |f i|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)


end
end Linnik2.Ram

end

/- RamInterval -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

variable {n : ℕ} {f : ℤ → ℝ}

lemma avg_nonneg {g : ℤ → ℝ} (n : ℕ) (h : ∀ z, 0 ≤ g z) :
    0 ≤ avg n g := div_nonneg (sum_nonneg (fun _ _ => h _)) (Nat.cast_nonneg _)

lemma avg_mono {f g : ℤ → ℝ} (n : ℕ) (h : ∀ x, f x ≤ g x) :
    avg n f ≤ avg n g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => h _)) (Nat.cast_nonneg n)

lemma partial_sum [NeZero n] (hf : Cycle n f) (u : ℕ) :
    (∑ i ∈ range u, f i) =
      ↑(u/n) * (n * avg n f) + ∑ i ∈ range (u % n), f i := by
  have t := Nat.div_add_mod u n
  conv_lhs => rw [←t,sum_range_add,sum_blocks hf]
  rw [add_right_inj]
  refine sum_congr rfl ?_
  intro i _
  apply hf
  rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    zero_mul,zero_add]

lemma partial_cap [NeZero n] (hf : Cycle n f) (a : ∀ i, 0 ≤ f i) (u : ℕ) :
    (∑ i ∈ range u, f i) ≤ (↑(u/n)+1) * (n * avg n f) := by
  rw [partial_sum hf,add_mul,one_mul]
  exact add_le_add_right ((sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.mod_lt u (NeZero.pos n)).le) (fun i _ _ => a i)).trans_eq (sum_eq_avg f)) _

lemma partial_error [NeZero n] (hf : Cycle n f) (u : ℕ) :
    |(∑ i ∈ range u, f i)-u*avg n f| ≤ 2*n * avg n (fun x => |f x|) := by
  have h : (u:ℝ) = n*↑(u/n)+(↑(u % n):ℝ) := by exact_mod_cast (Nat.div_add_mod u n).symm
  have a := (abs_sum_le_sum_abs (fun i : ℕ => f i) (range (u % n))).trans
    ((sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt u (NeZero.pos n)).le)
      (fun i _ _ => abs_nonneg _)).trans_eq (sum_eq_avg (fun t => |f t|)))
  have b : |↑(u % n)*avg n f| ≤ n * avg n (fun t => |f t|) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (by exact_mod_cast (Nat.mod_lt u (NeZero.pos n)).le)
      (abs_mean ..) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [partial_sum hf,h,show ∀ s : ℝ, ↑(u/n) * (n * avg n f) + s -
    (n*↑(u/n)+(↑(u % n):ℝ)) * avg n f = s-↑(u % n)*avg n f from fun _ => by ring]
  exact (abs_sub ..).trans ((add_le_add a b).trans_eq (by ring))

lemma interval_error [NeZero n] (hf : Cycle n f) (u : ℕ) (a : ℤ) :
    |(∑ i ∈ range u, f (a+i))-u*avg n f| ≤ 2*n * avg n (fun x => |f x|) := by
  have h := partial_error (hf.pre a 1) u
  have z : IsUnit ((1:ℤ):ZMod n) := by simp
  rw [avg_pre hf a 1 z,avg_pre hf.abs a 1 z] at h
  simpa only [one_mul] using h

end
end Linnik2.Ram

end

/- MomentCRT -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)]

abbrev Rings (q : P → ℕ) (p : P) := ZMod (q p)

def together (f : (p : P) → Rings q p → ℝ) (T : Finset P) (x : ℤ) := ∏ p ∈ T, f p x

omit [∀ p, NeZero (q p)] in
lemma cycle (f : (p : P) → Rings q p → ℝ) (T : Finset P) :
    Cycle (∏ p ∈ T, q p) (together f T) := by
  intro x y hy
  refine prod_congr rfl fun p hp => ?_
  exact Cycle.extend (f:=fun x => f p x) (n:=q p) (fun _ _ e => congrArg (f p) e)
    (dvd_prod_of_mem q hp) hy

lemma joint_mean [DecidableEq P] (h : Pairwise fun i j => (q i).Coprime (q j))
    (f : (p : P) → Rings q p → ℝ) (T : Finset P) :
    avg (∏ p ∈ T, q p) (together f T) = ∏ p ∈ T, 𝔼 z, f p z := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact avg_one 1
  | @insert p T hp ih =>
    have e : (q p).Coprime (∏ j ∈ T, q j) := Nat.coprime_prod_right_iff.mpr
      fun j hj => h (fun eq => hp (eq.symm ▸ hj))
    let : NeZero (∏ j ∈ T, q j) := ⟨(prod_pos fun j _ => NeZero.pos (q j)).ne'⟩
    have cf : Cycle (q p) (fun x => f p x) := fun _ _ g => congrArg _ g
    rw [prod_insert hp,prod_insert hp]
    have k : together f (insert p T) = fun x : ℤ => f p x * together f T x :=
      funext fun _ => prod_insert hp
    rw [k,average_crt cf (cycle f T) e,ih]
    congr 1
    rw [avg_residue,expect_eq_sum_div_card,card_univ,ZMod.card]
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]


end
end Linnik2.Sieve

end

/- MomentSegment -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {n a b : ℕ} [NeZero n]

def segment (a b : ℕ) (z : ZMod n) : ℝ := if a ≤ z.val ∧ z.val < b then 1 else 0

omit [NeZero n] in
lemma segment_nn (a b : ℕ) (z : ZMod n) : 0 ≤ segment a b z := by
  unfold segment;split <;> norm_num

lemma segment_mean (hb : b ≤ n) (f : ℤ → ℝ) :
    (𝔼 z : ZMod n, segment a b z * f z.val) =
      (∑ i ∈ range (b-a), f (a+i)) / n := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card]
  simp only [segment,ite_mul,one_mul,zero_mul,←sum_filter]
  congr 1
  symm
  have eq (i : ℕ) (hi : i ∈ range (b-a)) :
      ((↑(a+i:ℕ) : ZMod n)).val = a+i := by
    apply ZMod.val_natCast_of_lt
    rw [mem_range] at hi
    omega
  refine sum_bij (fun i _ => (↑(a+i:ℕ) : ZMod n)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_univ,true_and,eq i hi]
    rw [mem_range] at hi
    omega
  · intro i hi j hj e
    have y := congrArg ZMod.val e
    rw [eq i hi,eq j hj] at y
    omega
  · intro z hz
    simp only [mem_filter,mem_univ,true_and] at hz
    refine ⟨z.val-a,mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le hz.1,ZMod.natCast_zmod_val]
  intro i hi
  rw [eq i hi,Nat.cast_add]


end
end Linnik2.Sieve

end

/- MomentSeam -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {n : ℕ} [NeZero n] {I : Type*} [DecidableEq I]

def wrap (w : I → ℕ) (z : ZMod n) (i : I) := decide (z.val < w i)

lemma bounds (w : I → ℕ) (k : I → Bool) (S : Finset I) :
    ∃ l u : ℕ, u ≤ n ∧ ∀ z : ZMod n, (∀ i ∈ S, wrap w z i = k i) ↔ l ≤ z.val ∧ z.val < u := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,n,le_rfl,fun z => by simp [z.val_lt]⟩
  | @insert i S _ ih =>
    obtain ⟨l,u,hu,e⟩ := ih
    cases h : k i with
    | false =>
      refine ⟨max l (w i),u,hu,fun z => ?_⟩
      rw [forall_mem_insert,e,h]
      simp only [wrap,decide_eq_false_iff_not,not_lt]
      omega
    | true =>
      refine ⟨l,min u (w i),(min_le_left _ _).trans hu,fun z => ?_⟩
      rw [forall_mem_insert,e,h]
      simp only [wrap,decide_eq_true_eq]
      omega

variable [Fintype I]

def zone (w : I → ℕ) (k : I → Bool) (z : ZMod n) : ℝ := if wrap w z = k then 1 else 0

lemma zone_segment (w : I → ℕ) (k : I → Bool) :
    ∃ l u : ℕ, u ≤ n ∧ zone (n:=n) w k = segment l u := by
  obtain ⟨l,u,hu,e⟩ := bounds (n:=n) w k univ
  refine ⟨l,u,hu,funext fun z => ?_⟩
  simp only [zone,segment,←e z,mem_univ,forall_const,funext_iff]

omit [NeZero n] in
lemma zone_sum (w : I → ℕ) (z : ZMod n) : ∑ k, zone w k z = 1 := by simp [zone]


end
end Linnik2.Sieve

end

/- MomentCRTError -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)]

lemma interval_bound [DecidableEq P] (h : Pairwise fun i j => (q i).Coprime (q j))
    (f : (p : P) → Rings q p → ℝ) (hf : ∀ p x, 0 ≤ f p x ∧ f p x ≤ 1)
    (T : Finset P) (u : ℕ) (a : ℤ) :
    |(∑ i ∈ range u, together f T (a+i)) - u*∏ p ∈ T, 𝔼 z, f p z| ≤
      2*(↑(∏ p ∈ T, q p):ℝ) := by
  let : NeZero (∏ j ∈ T, q j) := ⟨(prod_pos fun j _ => NeZero.pos (q j)).ne'⟩
  rw [←joint_mean h f]
  apply (interval_error (cycle f T) u a).trans
  apply mul_le_of_le_one_right (by positivity)
  rw [←avg_one (∏ j ∈ T, q j)]
  apply avg_mono
  intro x
  rw [together,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  rw [abs_of_nonneg (hf _ _).1]
  exact (hf _ _).2

omit [∀ p, NeZero (q p)] in
lemma length_control {H r : ℕ} (h : 1 ≤ H) (hg : ∀ p, q p ≤ H) {T : Finset P} (hT : T.card ≤ r) :
    (∏ p ∈ T, q p) ≤ H^r := by
  calc
    _ ≤ ∏ _ ∈ T, H := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => hg _
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right h hT


end
end Linnik2.Sieve

end

/- MomentTests -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)]
variable {n a b : ℕ} [NeZero n]
variable [LinearOrder P] {H r : ℕ}

def sample (q : P → ℕ) (z : ZMod n) (p : P) : Rings q p := z.val

def rounding (n H r : ℕ) := (2:ℝ)*H^r/n

omit [∀ p, NeZero (q p)] [LinearOrder P] in
lemma stage (hb : b ≤ n) (f : (p : P) → Rings q p → ℝ) (T : Finset P) :
    (𝔼 z : ZMod n, segment a b z * ∏ p ∈ T, f p (sample q z p)) =
    (∑ i ∈ range (b-a), together f T (a+i)) / n := by
  simpa only [sample,together,Int.cast_natCast] using
    (segment_mean (a:=a) hb (together f T))

lemma segment_tests (h : Pairwise fun i j => (q i).Coprime (q j))
    (hh : 1 ≤ H) (hq : ∀ p, q p ≤ H) (hb : b ≤ n) :
    Tests (sample (n:=n) q) (segment a b) ((↑(b-a:ℕ):ℝ)/n) (rounding n H r) r := by
  intro T hT f hf
  have k := interval_bound h f hf T (b-a) a
  unfold rounding
  rw [stage hb,div_mul_eq_mul_div,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply k.trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast length_control hh hq hT) (by norm_num)


end
end Linnik2.Sieve

end

/- MomentOffset -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {n : ℕ} [NeZero n]

lemma wrap_val (z u : ZMod n) (h : z.val < u.val) : (z-u).val = z.val+n-u.val := by
  have a := u.val_lt
  have t : z.val+n-u.val < n := by omega
  have hv : (↑(z.val+n-u.val:ℕ) : ZMod n) = z-u := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
  rw [←hv,ZMod.val_natCast_of_lt t]

lemma shift_eq (z u : ZMod n) (m : ℕ) :
    (↑(z-u).val : ZMod m) = z.val + (if z.val < u.val then (n:ZMod m) else 0) - u.val := by
  by_cases h : z.val < u.val
  · have a := u.val_lt
    rw [wrap_val z u h,ite_eq_left h,Nat.cast_sub (by omega),Nat.cast_add]
  rw [ite_eq_right h,add_zero,ZMod.val_sub (not_lt.mp h),Nat.cast_sub (not_lt.mp h)]

def bump (n m : ℕ) (b : Bool) : ZMod m := if b then -(n:ZMod m) else 0

lemma unit_eq (z u : ZMod n) (m : ℕ) {k : Bool} (e : decide (z.val < u.val) = k) :
    avoid 0 (↑(z-u).val : ZMod m) = avoid (bump n m k + ↑u.val) (↑z.val : ZMod m) := by
  subst k
  rw [shift_eq]
  unfold bump avoid hit
  simp only [decide_eq_true_eq]
  by_cases h : z.val < u.val
  · simp only [h,↓reduceIte,sub_eq_zero,eq_neg_add_iff_add_eq,add_comm (n:ZMod m)]
  simp only [h,↓reduceIte,add_zero,zero_add,sub_eq_zero]


end
end Linnik2.Sieve

end

/- MomentCut -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)] [Fintype P] [LinearOrder P]
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n] {H r : ℕ}

def rough (q : P → ℕ) (c : P → ℝ) (z : ZMod n) :=
  ∏ p, c p * avoid 0 (sample q z p)

def points (q : P → ℕ) (u : I → ZMod n) (k : I → Bool) (p : P) (i : I) : Rings q p :=
  bump n (q p) (k i) + (u i).val

lemma paste (h : Pairwise fun i j => (q i).Coprime (q j))
    (hh : 1 ≤ H) (hq : ∀ p, q p ≤ H) (c : P → ℝ) (u : I → ZMod n) :
    Splice (points q u) c (sample q) (fun z i => rough q c (z-u i)) (rounding n H r) r := by
  let w (i : I) := (u i).val
  refine ⟨zone w,zone_sum w,?_⟩
  intro k
  obtain ⟨a,b,hb,e⟩ := zone_segment (n:=n) w k
  refine ⟨fun x => by rw [e];exact segment_nn _ _ _,?_,?_⟩
  · rw [e]
    refine ⟨_,by positivity,?_,segment_tests h hh hq hb⟩
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast (Nat.sub_le b a).trans hb
  intro z hz i
  have t : wrap w z=k := by
    by_contra ne
    exact hz (by simp [zone,ne])
  exact prod_congr rfl fun p _ => congrArg (c p * ·)
    (unit_eq z (u i) (q p) (k:=k i) (congrFun t i))


end
end Linnik2.Sieve

end

/- MomentAssemble -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

open Model
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)] [Fintype P] [LinearOrder P]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} [NeZero n] {H r m : ℕ}
variable {a : ι → ZMod n} {η : ℝ} {c : P → ℝ}

def chartOffset (q : P → ℕ) (n : ℕ) (k : Chart m → Bool) (p : P) (i : Chart m) :=
  bump n (q p) (k i)

def reduce (q : P → ℕ) (a : ι → ZMod n) (p : P) (i : ι) := sample q (a i) p

omit [∀ p, NeZero (q p)] [Fintype P] [LinearOrder P] [Fintype ι] [Nonempty ι] [NeZero n] in
lemma lifted (q : P → ℕ) (ha : ∀ i j, (a i).val+(a j).val < n)
    (x : Fin m → Quad ι) (k : Chart m → Bool) :
    orbit (reduce q a) (chartOffset q n k) x = points q (table a x) k := by
  funext p i
  simp only [orbit,track,loc,reduce,chartOffset,sample,points,table,onsite,ZMod.val_add_of_lt
    (ha _ _),Nat.cast_add]

def bound (q : P → ℕ) [∀ p, NeZero (q p)] (c : P → ℝ) (n H m r : ℕ) (η : ℝ) :=
  ceilingBound (Chart m → Bool) (Rings q) c m r η (rounding n H r)

theorem middle (h : Pairwise fun i j => (q i).Coprime (q j))
    (hH : 1 ≤ H) (hq : ∀ p, q p ≤ H) (ha : ∀ i j, (a i).val+(a j).val < n)
    (hn : 0 ≤ η) (hb : η ≤ 1)
    (hr : ∀ p, root (Rings q p) ≤ η^3) (hd : ∀ p, Diffuse (reduce q a p) (η^3))
    (hc : ∀ p, 1 ≤ c p) (he : ∀ p, c p*(1-rate (Rings q p))=1)
    (m r : ℕ) :
    moment a (rough q c-1) m ≤ bound q c n H m r η := by
  apply combine (r:=r) hn hb (show 0 ≤ rounding n H r by unfold rounding; positivity)
    hr hd hc he (chartOffset q n) (sample q)
  intro x
  simp_rw [lifted q ha]
  exact paste h hH hq c (table a x)


end
end Linnik2.Sieve

end
