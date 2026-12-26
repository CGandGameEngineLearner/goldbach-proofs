import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U03
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.EnergyRange
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger004 for the common LinnikFiveUnconditional environment.

/- QuadLabels -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

section
variable (S : Band)
def modOf (A : Finset S.Idx) := ∏ p ∈ A, S.num p

theorem modOf_inj : Function.Injective (modOf S) := by
  intro A B e
  ext p
  rw [←prod_mem S.pair S.two p A,←prod_mem S.pair S.two p B]
  exact iff_of_eq (congrArg (S.num p ∣ ·) e)

lemma modOf_pos (A : Finset S.Idx) : 0 < modOf S A := prod_pos fun _ _ => NeZero.pos _

lemma prime_factors (A : Finset S.Idx) : (modOf S A).primeFactors = A.image S.num := by
  have h : modOf S A = ∏ p ∈ A.image S.num, p :=
    (prod_image (f:=id) (fun _ _ _ _ e => Subtype.ext e)).symm
  rw [h]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact S.prime q

lemma modOf_free (A : Finset S.Idx) : Squarefree (modOf S A) := by
  have h := Nat.squarefree_prod_primeFactors (modOf S A)
  rw [prime_factors,prod_image (show Set.InjOn S.num A from
    fun _ _ _ _ e => Subtype.ext e)] at h
  exact h

lemma modOf_tot (A : Finset S.Idx) :
    ((modOf S A).totient : ℝ) = ∏ p ∈ A, ((S.num p:ℝ)-1) := by
  induction A using Finset.induction_on with
  | empty => simp [modOf]
  | @insert p A h ih =>
    have e : Nat.Coprime (S.num p) (modOf S A) :=
      Nat.coprime_prod_right_iff.mpr fun q hq => S.pair (fun he => h (he ▸ hq))
    rw [show modOf S (insert p A) = S.num p * modOf S A from prod_insert h,prod_insert h,
      Nat.totient_mul e,Nat.cast_mul,ih,Nat.totient_prime (S.prime p),
      Nat.cast_sub (S.prime p).one_le,Nat.cast_one]

lemma diag_id (A : Finset S.Idx) :
    diag (Rings S.num) S.muler A = 1/((modOf S A).totient:ℝ) := by
  rw [modOf_tot,one_div,←prod_inv_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [rate, show Fintype.card (Rings S.num p) = S.num p from ZMod.card _]
  have h : 2 ≤ (S.num p:ℝ) := by exact_mod_cast S.two p
  have h' : (S.num p:ℝ) - 1 ≠ 0 := by linarith
  have he := S.law.form p
  rw [rate,show Fintype.card (Rings S.num p) = S.num p from ZMod.card _] at he
  have h0 : (S.num p:ℝ) ≠ 0 := by linarith
  field_simp at he ⊢
  linarith
end


end
end Linnik2.Cubes.AP

end

/- QuadModuli -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

def cleanSet (B y : ℕ) := (Icc 1 y).filter (fun d => Squarefree d ∧ d.Coprime (wheel B))

lemma image_mod (B y : ℕ) :
    (divisors (band B y).num y).image (modOf (band B y)) = cleanSet B y := by
  let S := band B y
  ext d
  constructor
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨modOf_pos S A,(mem_filter.mp ha).2⟩,modOf_free S A,?_⟩
    exact Nat.coprime_prod_left_iff.mpr fun p _ => (S.prime p).coprime_iff_not_dvd.mpr
      (factor_clear p)
  intro h
  obtain ⟨h₁,hq,hc⟩ := mem_filter.mp h
  obtain ⟨h₀,hy⟩ := mem_Icc.mp h₁
  let A := univ.filter (fun p : S.Idx => S.num p ∈ d.primeFactors)
  have ee : A.image S.num = d.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,h,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp h).2
    intro hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hh : p ∈ S.support := mem_filter.mpr
      ⟨in_primes.mpr ⟨hpr,Nat.cast_le.mpr ((Nat.le_of_dvd h₀ hd).trans hy)⟩,
        hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hc)⟩
    exact mem_image.mpr ⟨⟨p,hh⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have he : modOf S A = d := by
    have e := Nat.prod_primeFactors_of_squarefree hq
    rw [←ee,prod_image (show Set.InjOn S.num A from fun _ _ _ _ e => Subtype.ext e)] at e
    exact e
  exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ A),
    he.le.trans hy⟩,he⟩

theorem mass_id (B y : ℕ) :
    mass (Rings (band B y).num) (band B y).muler (divisors (band B y).num y) =
      TZPS.sqfHarmonic (wheel B) y := by
  change _ = ∑ d ∈ cleanSet B y, 1/(d.totient:ℝ)
  rw [←image_mod, sum_image (modOf_inj _).injOn]
  exact sum_congr rfl fun A _ => diag_id _ A


end
end Linnik2.Cubes.AP

end

/- QuadScale -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

lemma unit_ratio (g : 0 < B) :
    residueMass B * ((wheel B).totient : ℝ) / (wheel B:ℝ) = 1 := by
  let W := wheel B
  have hp : 0 < (W:ℝ) := Nat.cast_pos.mpr (wheel_pos g)
  have ht := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors W)
  push_cast at ht
  rw [div_eq_iff hp.ne',one_mul]
  change (∏ p ∈ W.primeFactors, Shell.factor p) * (W.totient:ℝ) = W
  rw [ht,mul_left_comm,←prod_mul_distrib]
  refine (congrArg ((W:ℝ) * ·) (prod_eq_one ?_)).trans (mul_one _)
  intro p h
  rw [←one_div]
  exact (factor_bounds (Nat.prime_of_mem_primeFactors h).two_le).2.2

theorem profile_approx (g : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 1 ≤ y →
      |residueMass B * TZPS.sqfHarmonic (wheel B) y - log y| ≤ C := by
  obtain ⟨C,hC,h⟩ := TZPS.sqfHarmonic_approx (wheel_pos g)
  have hp := zero_lt_one.trans_le (residue_ge B)
  refine ⟨residueMass B*C,by positivity,?_⟩
  intro y hy
  have e := mul_le_mul_of_nonneg_left (h y hy) hp.le
  rw [←abs_of_pos hp,←abs_mul,mul_sub,←mul_assoc,←mul_div_assoc,unit_ratio g,one_mul] at e
  simpa only [abs_of_pos hp] using e

def uniformK := 1 + 2 * exp (eulerMascheroniConstant + 1)

lemma K_one : 1 ≤ uniformK := le_add_of_nonneg_right (by positivity)

theorem sharp_mass (g : 0 < B) :
    ∀ᶠ y : ℕ in atTop, (∏ p, (band B y).muler p) ≤ uniformK *
      mass (Rings (band B y).num) (band B y).muler (divisors (band B y).num y) := by
  obtain ⟨C,hC,h⟩ := profile_approx g
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (wheel B),hl.eventually_ge_atTop (2*C),
    tendsto_natCast_atTop_atTop.eventually euler_range] with y hy h₁ h₂
  change 2*C ≤ log y at h₁
  have hh := h y ((wheel_pos g).trans_le hy)
  have hp : log y ≤ 2*(residueMass B * TZPS.sqfHarmonic (wheel B) y) := by
    linarith only [h₁,(abs_le.mp hh).1]
  rw [mass_id]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (residue_ge B))
  rw [←euler_band g hy,mul_left_comm]
  refine h₂.2.trans ?_
  unfold uniformK
  exact (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans (by
    linarith only [show 0 ≤ residueMass B * TZPS.sqfHarmonic (wheel B) y by linarith only [hp,h₁,hC] ])


end
end Linnik2.Cubes.AP

end

/- HyPrice -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {S : Band} {L t j k K y z : ℕ} {A B : Finset S.Idx} {δ ε : ℝ}
open Linnik2.Cubes.AP

abbrev price (S : Band) (D : Finset (Finset S.Idx)) := mass (Rings S.num) S.muler D

lemma light20 (hs : ∀ p, S.num p ≤ y) :
    light (Rings S.num) (partition S y) 20 := by
  have h := grouped hs
  norm_num at h
  exact h

lemma include_zero (S : Band) (hy : 1 ≤ y) (K k : ℕ) :
    ∅ ∈ Hybrid.total S y K k :=
  mem_filter.mpr ⟨empty_in _ _,by simpa [front] using hy⟩

lemma tail_zero (S : Band) (y K k : ℕ) :
    ∅ ∈ rest S y K k := mem_filter.mpr ⟨empty_in _ _, by simp⟩

theorem strong_price (hK : 0 < K) (hs : ∀ p, S.num p ≤ y)
    (he : 20*uniformK/K ≤ ε)
    (hc : (∏ p, S.muler p) ≤ uniformK * price S (divisors S.num y)) (k : ℕ) :
    (1-ε)*price S (divisors S.num y) ≤ price S (Hybrid.total S y K k) := by
  have h₀ := retain S.law (light20 hs) hK (fun p => (S.prime p).pos) k y
  have hp : 0 ≤ price S (divisors S.num y) := sum_nonneg fun A _ =>
    prod_nonneg fun p _ => mul_nonneg (zero_le_one.trans (S.law.lo p)) rate_nn
  have hd := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (20:ℝ)/K)
  rw [←mul_assoc,div_mul_eq_mul_div _ _ uniformK] at hd
  rw [sub_mul,one_mul,sub_le_iff_le_add]
  exact h₀.trans (add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_right he hp)))

lemma large_mass (hK : 0 < K) (hs : ∀ p, S.num p ≤ y) (he : 20*uniformK/K ≤ 1/2)
    (hc : (∏ p, S.muler p) ≤ uniformK * price S (divisors S.num y)) (k : ℕ) :
    (∏ p, S.muler p) ≤ 2*uniformK * price S (Hybrid.total S y K k) := by
  have h₀ := strong_price hK hs he hc k
  apply hc.trans
  have h := mul_le_mul_of_nonneg_left h₀ (by linarith only [K_one] : 0 ≤ 2*uniformK)
  linarith only [h]

lemma rest_mass (hs : ∀ p, S.num p ≤ y) (hkj : k ≤ j)
    (hc : (∏ p, S.muler p) ≤ 2*uniformK * price S (Hybrid.total S y K k)) :
    (∏ p, S.muler p) ≤ (2*uniformK*exp (40*j)) * price S (rest S y K j) := by
  have ht := prefix_mass S.law (light20 hs) S.num k y K j
  apply hc.trans
  unfold Hybrid.total price mass diag
  rw [factored hkj,mul_assoc (2*uniformK)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht ?_)
    (by linarith only [K_one])
  exact zero_le_one.trans (mass_lower S.law (tail_zero S y K j))


end
end Linnik2.Sieve.Shell.Hybrid

end

/- HyFront -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {L t j k K y z : ℕ}
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {u : P → ℕ} {b : P → Fin L} {A : Finset P}
variable {B : Finset P}

variable [∀ p, DecidableEq (Ω p)]
open Linnik2.Cubes.AP

lemma front_bound (h : Law Ω c) (g : light Ω b 20) (y K k : ℕ)
    (u : P → ℕ) (s x : Space Ω) {H : ℝ}
    (hh : ∑ p ∈ front b j univ, hit (s p) (x p) ≤ H) :
    |poly c (short u b k y K j) s x| ≤ exp (40*j+H) := by
  unfold poly basis
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_prod]
  refine le_trans (sum_le_sum_of_subset_of_nonneg prefix_inside
    (fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _)) ?_
  rw [←prod_one_add]
  have hu (p : P) : 1 + |col (c p) (s p) (x p)| ≤
      exp (2*rate (Ω p)+hit (s p) (x p)) := by
    rw [add_comm]
    exact (add_le_add_left (col_l1 (h.form p) (h.lo p) (h.hi p) _ _) 1).trans (add_one_le_exp _)
  refine le_trans (prod_le_prod₀ (fun p _ => by positivity) (fun p _ => hu p)) ?_
  rw [←exp_sum,exp_le_exp,sum_add_distrib,←mul_sum]
  linarith only [hh,light_prefix g j]

theorem dominate (h : Law Ω c) (g : light Ω b 20) (hy : 1 ≤ y)
    (hj : k ≤ j) (K : ℕ) (u : P → ℕ) (s x : Space Ω) {H : ℝ}
    (hh : ∑ p ∈ front b j univ, hit (s p) (x p) ≤ H) :
    squareWeight c (cutset u b k y K) s x ≤
      exp (40*j+H)^2 * squareWeight c (tail b K j) s x := by
  have h₀ : ∅ ∈ short u b k y K j := mem_filter.mpr ⟨mem_filter.mpr
    ⟨empty_in _ _,by simpa [front] using hy⟩,by simp⟩
  have h₁ : ∅ ∈ tail b K j := mem_filter.mpr ⟨empty_in _ _,by simp⟩
  rw [weight_split hj]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (sq_nonneg _)
    (zero_le_one.trans (mass_lower h h₁)))
  refine le_trans (div_le_self (sq_nonneg _) (mass_lower h h₀)) ?_
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (front_bound h g y K k u s x hh) _


end
end Linnik2.Sieve.Shell.Hybrid

end

/- QuadMean -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

lemma col_l1_exact {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {c : ℝ}
    (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (s : Ω) :
    (𝔼 x, |col c s x|) = 2*rate Ω := by
  have h (x : Ω) : |col c s x| = col c s x + 2*hit s x := by
    by_cases he : x = s
    · rw [he,col_hit hc]; norm_num [hit]
    rw [col_off c he,abs_of_nonneg (mul_nonneg (zero_le_one.trans hn) rate_nn)]
    simp [hit,he]
  simp only [h,expect_add_distrib,←mul_expect,hit_mean,col_mean,zero_add]

open Ram
variable {Q : Type*} [Fintype Q] [LinearOrder Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {b : Q → ℝ}
variable {s : Sites I (Rings u)} {f : Slot I → Finset Q}
variable {z N : ℕ} [NeZero N] {D : Finset (Finset Q)}

lemma factor_bound_two (h : Law (Rings u) b) (p : Q) (e : p ∈ univ.biUnion f) :
    (u p : ℝ) * (𝔼 z, |line (b p) (s p) (grid Q (Slot I) f p) z|) ≤ 2 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp e
  have ht : i ∈ grid Q (Slot I) f p := by simpa [grid] using hi
  have hh := expect_le_expect (s:=univ) fun z _ =>
    core_one (h.form p) (h.lo p) (h.hi p) (s p) ht (fun _ => z)
  rw [col_l1_exact (h.form p) (h.lo p)] at hh
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq
  simp only [rate,Rings,ZMod.card]
  have hn : (u p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp


end
end Linnik2.Sieve.Shell

end

/- QuadPeriod -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {Q : Type*} [Fintype Q] [LinearOrder Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {b : Q → ℝ}
variable {s : Sites I (Rings u)} {f : Slot I → Finset Q}
variable {z N : ℕ} [NeZero N] {D : Finset (Finset Q)}

lemma period_l1 (hp : Pairwise fun i j => (u i).Coprime (u j)) (h : Law (Rings u) b) :
    (period u f:ℝ) * avg (period u f) (fun x => |slice s b f x|) ≤
      (2:ℝ)^(univ.biUnion f).card := by
  let y (p : Q) (z : Rings u p) := |line (b p) (s p) (grid Q (Slot I) f p) z|
  simp only [slice,abs_prod]
  change _ * avg _ (together y univ) ≤ _
  rw [restrict_slice (f:=f) (by intro p he z; simp [y,inactive he,line,core]),period,
    joint_mean hp,Nat.cast_prod,←prod_mul_distrib,←prod_const]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (expect_nonneg (fun _ _ => abs_nonneg _))) (fun p e => factor_bound_two h p e)

omit [NeZero N] [Fintype Q] [DecidableEq I] in
lemma inexpensive {δ : ℝ} (hd : 0 ≤ δ) (hu : ∀ p, 2 ≤ (u p:ℝ)^δ)
    (hf : (period u f:ℝ) ≤ N) :
    (2:ℝ)^(univ.biUnion f).card ≤ (N:ℝ)^δ := by
  rw [←prod_const]
  refine (prod_le_prod₀ (fun _ _ => by norm_num) fun p _ => hu p).trans ?_
  have hp (p : Q) : 0 < (u p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Nat.cast_nonneg _) hf hd)
  rw [period,Nat.cast_prod,Real.rpow_def_of_pos (prod_pos fun p _ => hp p),
    Real.log_prod (fun p _ => (hp p).ne'),sum_mul,Real.exp_sum]
  exact prod_congr rfl fun p _ => Real.rpow_def_of_pos (hp p) _


end
end Linnik2.Sieve.Shell

end

/- QuadSlice -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {Q : Type*} [Fintype Q] [LinearOrder Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {b : Q → ℝ}
variable {s : Sites I (Rings u)} {f : Slot I → Finset Q}
variable {z N : ℕ} [NeZero N] {D : Finset (Finset Q)}

theorem slice_segment {δ : ℝ} (hd : 0 ≤ δ) (hu : ∀ p, 2 ≤ (u p:ℝ)^δ)
    (hp : Pairwise fun i j => (u i).Coprime (u j)) (h : Law (Rings u) b)
    (hf : period u f ≤ N) (s : Sites I (Rings u)) {a l : ℕ} (hl : l ≤ N) :
    |(𝔼 x : ZMod N, segment a l x * slice s b f x.val) -
      (↑(l-a:ℕ):ℝ)/N * avg (period u f) (slice s b f)| ≤
      2*(N:ℝ)^δ/N := by
  have : NeZero (period u f) := ⟨(prod_pos fun _ _ => NeZero.pos _).ne'⟩
  have ht := inexpensive hd hu (Nat.cast_le (α:=ℝ) |>.mpr hf)
  have hi := (interval_error (slice_cycle (f:=f) (s:=s) (b:=b)) (l-a) a)
  rw [mul_assoc] at hi
  have h' := hi.trans (mul_le_mul_of_nonneg_left ((period_l1 hp h).trans ht) zero_le_two)
  rw [segment_mean hl,div_mul_eq_mul_div,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)


end
end Linnik2.Sieve.Shell

end

/- QuadTruncate -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {Q : Type*} [Fintype Q] [LinearOrder Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {b : Q → ℝ}
variable {s : Sites I (Rings u)} {f : Slot I → Finset Q}
variable {z N : ℕ} [NeZero N] {D : Finset (Finset Q)}

def roundCost (I : Type*) [Fintype I] (N z : ℕ) (δ : ℝ) :=
  (z:ℝ)^Fintype.card (Slot I) * (2*(N:ℝ)^δ/N)

theorem truncate_segment {δ : ℝ} (hd : 0 ≤ δ) (hu : ∀ p, 2 ≤ (u p:ℝ)^δ)
    (hp : Pairwise fun i j => (u i).Coprime (u j)) (h : Law (Rings u) b)
    (hD : ∅ ∈ D) (hc : D.card ≤ z) (hs : ∀ S ∈ D, (∏ p ∈ S, u p) ≤ z)
    (hn : z^Fintype.card (Slot I) ≤ N) (s : Sites I (Rings u)) {a l : ℕ} (hl : l ≤ N) :
    |(𝔼 x : ZMod N, segment a l x * ∏ i, centered b D (oneSite s i) (sample u x)) -
      (↑(l-a:ℕ):ℝ)/N * (𝔼 y, ∏ i, centered b D (oneSite s i) y)| ≤
      roundCost I N z δ := by
  have hv (x : ZMod N) :
      segment a l x * (∏ i, centered b D (oneSite s i) (sample u x)) =
        ∑ f ∈ family (Slot I) D, α (mass (Rings u) b D) f *
          (segment a l x * slice s b f x.val) := by
    rw [expand_at h hD s (fun _ => sample u x),mul_sum]
    refine sum_congr rfl fun f _ => ?_
    simp only [slice,line,sample,Int.cast_natCast]
    ring
  simp_rw [hv,partial_sum,←mul_expect]
  rw [tied_total h hD,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _f ∈ family (Slot I) D, 2*(N:ℝ)^δ/N := by
      refine sum_le_sum fun f hf => ?_
      rw [mul_left_comm ((↑(l-a:ℕ):ℝ)/N),←mul_sub,abs_mul,←slice_mean hp]
      refine (mul_le_of_le_one_left (abs_nonneg _) (α_small (mass_lower h hD) _)).trans ?_
      exact slice_segment hd hu hp h ((period_limit hs hf).trans hn) s hl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,family,Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
      unfold roundCost
      gcongr


end
end Linnik2.Sieve.Shell

end

/- QuadFlexible -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ} {K : ℝ}
variable {D : Finset (Finset P)}

lemma flex_sub (hD : ∅ ∈ D) (h : Law Ω c) (g : Collision s d) (hk : 1 ≤ K)
    (hm : (∏ p, c p) ≤ K * mass Ω c D) (A : Finset I) :
    |(𝔼 x, ∏ i ∈ A, squareWeight c D (oneSite s i) x) - 1| ≤
      K ^ Fintype.card I * fineFee I Ω d := by
  have e := normalized hD h (collision_sub g A)
  rw [independent (Ω:=fun _ : A => Space Ω)
    (fun i x => squareWeight c D (oneSite (fun p (j : A) => s p j.val) i) x)] at e
  simp only [mean_plain hD h,prod_const_one] at e
  have hp := zero_lt_one.trans_le (mass_lower h hD)
  have t (x : Space Ω) := prod_attach A fun i => squareWeight c D (oneSite s i) x
  simp_rw [←t]
  apply e.trans
  have ke := zero_le_one.trans hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fee_sub A g.1)
    (pow_nonneg ke (Fintype.card I)))
  rw [fineFee,mul_left_comm (K^_),←mul_assoc (K^_)]
  apply mul_le_mul_of_nonneg_left _ (friction_pos _ g.1)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (pow_le_pow_left₀ (div_nonneg (prod_nonneg fun _ _ => zero_le_one.trans (h.lo _)) hp.le)
    ((div_le_iff₀ hp).mpr hm) _).trans
    ((pow_le_pow_right₀ hk (by rw [Fintype.card_coe]; exact card_le_univ A)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))

theorem flex_model [Nonempty I] (hD : ∅ ∈ D) (h : Law Ω c) (g : Collision s d) (hk : 1 ≤ K)
    (hm : (∏ p, c p) ≤ K * mass Ω c D) :
    |𝔼 x, ∏ i, centered c D (oneSite s i) x| ≤ K ^ Fintype.card I * finePenalty I Ω d := by
  let u (x : Space Ω) (i : I) := squareWeight c D (oneSite s i) x
  let v (_ : Unit) (_ : I) := (1:ℝ)
  have a (A : Finset I) :
      |fragment (fun _ => 1) u A - fragment (fun _ => 1) v A| ≤
        K ^ Fintype.card I * fineFee I Ω d := by
    simpa only [fragment,u,v,prod_const_one,one_mul,expect_const univ_nonempty]
      using flex_sub hD h g hk hm A
  have b := whole_error a
  have e : full (fun _ => 1) v = 0 := by simp [full,v]
  rw [e,sub_zero] at b
  rw [finePenalty,mul_left_comm]
  simpa only [full,one_mul,u,squareWeight,centered] using b


end
end Linnik2.Sieve.Shell

end

/- QuadTilt -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)
variable {K δ : ℝ}

theorem Band.sharp_tilted (hz : 1 < z) (hk : 1 ≤ K)
    (hm : (∏ p, S.muler p) ≤ K * mass (Rings S.num) S.muler (divisors S.num z))
    (hd : 0 ≤ δ) (hu : ∀ p, 2 ≤ (S.num p:ℝ)^δ)
    (hn : z^Fintype.card (Slot I) ≤ N)
    (t : S.Space) (y : I → ZMod N) {d : (I → Bool) → S.Idx → ℝ}
    (g : ∀ k, Collision (S.positions t y k) (d k)) :
    |Sieve.centered y (S.tilt t z)| ≤
      ∑ k, (roundCost I N z δ + K^Fintype.card I * finePenalty I (Rings S.num) (d k)) := by
  let w (i : I) := (y i).val
  have j (x : ZMod N) : (∏ i, (S.tilt t z (x-y i)-1)) = ∑ k, zone w k x *
      ∏ i, centered S.muler (divisors S.num z)
        (oneSite (S.positions t y k) i) (sample S.num x) := by
    simp only [zone,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    exact prod_congr rfl fun i _ => S.at_site t z x y (wrap w x) rfl i
  unfold Sieve.centered
  simp_rw [j,partial_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  obtain ⟨a,b,hb,e⟩ := zone_segment (n:=N) w k
  rw [e]
  have ht := truncate_segment (a:=a) hd hu S.pair S.law (S.prepare hz).zero
    (card_divisors S.pair S.two z) (S.prepare hz).support hn (S.positions t y k) hb
  have hf := flex_model (S.prepare hz).zero S.law (g k) hk hm
  have hw : (↑(b-a:ℕ):ℝ)/N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le b a).trans hb)
    (Nat.cast_nonneg _)
  have h' := (mul_le_of_le_one_left (abs_nonneg _) hw).trans hf
  rw [←abs_of_nonneg (show 0 ≤ (↑(b-a:ℕ):ℝ)/N by positivity),←abs_mul] at h'
  have y := (abs_add_le _ _).trans (add_le_add ht h')
  rw [sub_add_cancel] at y
  exact y


end
end Linnik2.Sieve.Shell

end

/- MixedCost -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}

def fee (B d : ℕ) (v : Fin M) := d * 2^(B*v.val)

def good (M B d k y : ℕ) := (univ : Finset (Fin M)).filter fun v =>
  fee B d v ≤ y ∧ y ≤ k * fee B d v

lemma narrow {d k y : ℕ} (hb : 0 < B) (hd : 0 < d) {v u : Fin M}
    (hv : v ∈ good M B d k y) (hu : u ∈ good M B d k y) :
    v.val < u.val + k := by
  by_contra! hl
  have h : B*u.val + k ≤ B*v.val :=
    calc
      _ ≤ B*(u.val+k) := by rw [mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hb) _
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  have h₁ := (mem_filter.mp hv).2.1
  have h₂ := (mem_filter.mp hu).2.2
  have g : 0 < fee B d u := by unfold fee; positivity
  apply (not_lt.mpr (h₁.trans h₂))
  calc
    _ < 2^k * fee B d u := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self g
    _ = d * 2^(B*u.val+k) := by unfold fee; rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

lemma good_card (M : ℕ) {d : ℕ} (hb : 0 < B) (hd : 0 < d) (k y : ℕ) :
    (good M B d k y).card ≤ k := by
  by_cases h : (good M B d k y).Nonempty
  · obtain ⟨u,hu,hmin⟩ := exists_min_image _ Fin.val h
    have le : (good M B d k y).image Fin.val ⊆ Ico u.val (u.val+k) := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact mem_Ico.mpr ⟨hmin _ hv,narrow hb hd hv hu⟩
    simpa only [card_image_of_injective _ Fin.val_injective,Nat.card_Ico,
      Nat.add_sub_cancel_left] using card_le_card le
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _


end
end Linnik2.Wheel.Mixed

end

/- MixedSplit -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}

def pack (B : ℕ) (a : I → ℕ) (S : Finset I) (z : I → Fin M) (y : ℕ) :=
  (univ : Finset (I → Fin M)).filter fun f =>
    (∀ i, i ∉ S → f i = z i) ∧ ∑ i ∈ S, fee B (a i) (f i) = y

lemma packed (B : ℕ) (a : I → ℕ) (z : I → Fin M) (y : ℕ) :
    (pack B a ∅ z y).card ≤ 1 := by
  apply card_le_one.mpr
  intro f hf g hg
  funext i
  exact ((mem_filter.mp hf).2.1 _ (notMem_empty i)).trans
    ((mem_filter.mp hg).2.1 _ (notMem_empty i)).symm

lemma split_off (B : ℕ) (a : I → ℕ) (S : Finset I) (h : S.Nonempty)
    (z : I → Fin M) (y : ℕ) :
    pack B a S z y ⊆ S.biUnion fun i => (good M B (a i) S.card y).biUnion fun u =>
      pack B a (S.erase i) (update z i u) (y - fee B (a i) u) := by
  intro f hf
  obtain ⟨hl,hs⟩ := (mem_filter.mp hf).2
  obtain ⟨i,hi,hm⟩ := exists_max_image S (fun i => fee B (a i) (f i)) h
  have he := sum_erase_add _ (fun i => fee B (a i) (f i)) hi
  rw [hs] at he
  refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨f i,mem_filter.mpr
    ⟨mem_univ _,?_,?_⟩,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩⟩
  · exact (Nat.le_add_left _ _).trans_eq he
  · rw [←hs]
    exact (sum_le_sum hm).trans_eq (by rw [sum_const,smul_eq_mul])
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [update_self]
    rw [update_of_ne e]
    exact hl _ fun hj' => hj (mem_erase.mpr ⟨e,hj'⟩)
  · exact Nat.eq_sub_of_add_eq he


end
end Linnik2.Wheel.Mixed

end

/- MixedCount -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}

theorem count (hb : 0 < B) (ha : ∀ i, 0 < a i) (S : Finset I)
    (z : I → Fin M) (y : ℕ) :
    (pack B a S z y).card ≤ (S.card.factorial)^2 := by
  induction S using Finset.strongInductionOn generalizing z y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simpa only [card_empty,Nat.factorial_zero,one_pow] using packed B a z y
    have H := card_le_card (split_off B a S hs z y)
    refine H.trans ?_
    let n := (S.card-1).factorial^2
    have h : S.card * (S.card * n) = S.card.factorial^2 := by
      have he : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel (card_pos.mpr hs)).symm
      have r := Nat.factorial_succ (S.card-1)
      rw [←he] at r
      rw [r,mul_pow,sq S.card,mul_assoc]
    refine le_trans ?_ h.le
    apply card_biUnion_le_card_mul
    intro i hi
    apply le_trans (card_biUnion_le_card_mul _ _ n ?_)
    · exact Nat.mul_le_mul_right _ (good_card M hb (ha i) _ _)
    intro u _
    unfold n
    rw [←card_erase_of_mem hi]
    exact ih _ (erase_ssubset hi) _ _


end
end Linnik2.Wheel.Mixed

end

/- MixedSite -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}
variable {S : Finset ℕ} {w b : ℤ} {x : (I → Fin M) → ℤ}

def value (B : ℕ) (a : I → ℕ) (f : I → Fin M) : ℕ := ∑ i, fee B (a i) (f i)

structure Site (B : ℕ) (S : Finset ℕ) (x : (I → Fin M) → ℤ) (w b : ℤ)
    (a : I → ℕ) : Prop where
  pos : ∀ i, 0 < a i
  unit : ∀ i q, q ∈ S → ¬(q:ℤ) ∣ a i
  identity : ∀ f, w * x f = b + value B a f
  size : ∀ f, (x f).natAbs ≤ 2^(M^2)

lemma Site.rare (g : Site B S x w b a) (hb : 0 < B) (hm : 0 < M) (h : Outside B S) :
    (univ.filter fun f => M^2 < (marks S (x f)).card).card ≤ (Fintype.card I).factorial^2 := by
  let z : I → Fin M := fun _ => ⟨0,hm⟩
  rw [←card_univ]
  refine le_trans (card_le_card ?_) (count hb g.pos univ z (-b).toNat)
  intro f hf
  have e : x f = 0 := by
    by_contra en
    exact (mem_filter.mp hf).2.not_ge (few_marks h en (g.size f))
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => False.elim (hi (mem_univ i)),?_⟩
  have t := g.identity f
  rw [e,mul_zero] at t
  change value B a f = _
  omega

lemma value_update (B : ℕ) (a : I → ℕ) (z : I → Fin M) (i : I) (v : Fin M) :
    value B a (update z i v) =
      ∑ j ∈ univ.erase i, fee B (a j) (z j) + fee B (a i) v := by
  unfold value
  rw [←sum_erase_add _ _ (mem_univ i),update_self]
  exact congrArg (· + fee B (a i) v) (sum_congr rfl fun j hj => by
    rw [update_of_ne (mem_erase.mp hj).1])


end
end Linnik2.Wheel.Mixed

end

/- MixedLine -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}
variable {S : Finset ℕ} {w b : ℤ} {x : (I → Fin M) → ℤ}

def row (S : Finset ℕ) (x : (I → Fin M) → ℤ) (i : I) (z : I → Fin M) (j : ℕ) :=
  if h : j < M then cut M (marks S (x (update z i ⟨j,h⟩))) else ∅

theorem Site.line (p : Site B S x w b a) (h : Outside B S) (i : I) (z : I → Fin M) :
    Line B M (cut M S) (row S x i z) := by
  refine ⟨fun j hj q hq => ?_,?_⟩
  · rw [row,dite_eq_left (mem_range.mp hj)] at hq
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  intro j hj k hk e q u v
  rw [row,dite_eq_left (mem_range.mp hj)] at u
  rw [row,dite_eq_left (mem_range.mp hk)] at v
  obtain ⟨hq,uj⟩ := mem_filter.mp (mem_filter.mp u).1
  have vk := (mem_filter.mp (mem_filter.mp v).1).2
  have g := dvd_sub (dvd_mul_of_dvd_right vk w) (dvd_mul_of_dvd_right uj w)
  rw [p.identity,p.identity,add_sub_add_left_eq_sub,value_update,value_update,
    Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub] at g
  apply power_divide (h q hq).1 (h q hq).2.1 (p.unit i q hq) e
  simpa only [fee,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_sub] using g


end
end Linnik2.Wheel.Mixed

end

/- MixedRow -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}
variable {S : Finset ℕ} {w b : ℤ} {x : (I → Fin M) → ℤ}
open Filter Real
variable {D : ℕ} {C ε : ℝ}

lemma Site.stripe (p : Site B S x w b a) (h : Outside B S) (i : I) (z : I → Fin M)
    (hm : 0 < M)
    (t : ∀ f, Line B M (cut M S) f → (∑ j ∈ range M, energy D (f j)) ≤ M*ε) :
    (𝔼 v, energy D (cut M (marks S (x (update z i v))))) ≤ ε := by
  have ht := t _ (p.line h i z)
  rw [←Fin.sum_univ_eq_sum_range] at ht
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  apply (div_le_iff₀' (by exact_mod_cast hm : (0:ℝ)<M)).mpr
  simpa only [row,dite_eq_left (Fin.isLt _),Fin.eta] using ht

lemma Site.cropped [NeZero M] (p : Site B S x w b a) (h : Outside B S) (i : I)
    (t : ∀ f, Line B M (cut M S) f → (∑ j ∈ range M, energy D (f j)) ≤ M*ε) :
    (𝔼 z, energy D (cut M (marks S (x z)))) ≤ ε := by
  rw [GridCS.resample i]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=I → Fin M)) ε]
  exact expect_le_expect fun z _ => p.stripe h i z (NeZero.pos M) t


end
end Linnik2.Wheel.Mixed

end

/- MixedTail -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}
variable {S : Finset ℕ} {w b : ℤ} {x : (I → Fin M) → ℤ}
open Filter Real
variable {D : ℕ} {C ε : ℝ}

lemma tail_small (C : ℝ) {m : ℕ} (h : 2*D < m) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (m.factorial:ℝ)^2 * heavy C D M ≤ (M:ℝ)^m * ε := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((m.factorial^2 * exp C ^ D)/ε))] with M hm ht
  have t := (div_le_iff₀ he).mp ht
  have a : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  unfold heavy
  calc
    _ = (m.factorial^2 * exp C ^ D) * (M:ℝ)^(2*D) := (mul_assoc _ _ _).symm
    _ ≤ (M * ε) * (M:ℝ)^(2*D) := mul_le_mul_of_nonneg_right t (by positivity)
    _ = (M:ℝ)^(2*D+1) * ε := by rw [pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a h) he.le

lemma Site.tail [NeZero M] (p : Site B S x w b a) (h : Outside B S) (hb : 0 < B)
    (ht : ((Fintype.card I).factorial:ℝ)^2 * heavy C D M ≤ (M:ℝ)^(Fintype.card I) * ε) :
    (𝔼 z, if M^2 < (marks S (x z)).card then heavy C D M else 0) ≤ ε := by
  have := NeZero.pos M
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    div_le_iff₀' (by positivity),←sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (heavy_nn ..)).trans ht
  exact_mod_cast p.rare hb (NeZero.pos M) h


end
end Linnik2.Wheel.Mixed

end

/- MixedBound -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {B M : ℕ} {a : I → ℕ}
variable {S : Finset ℕ} {w b : ℤ} {x : (I → Fin M) → ℤ}
open Filter Real
variable {D : ℕ} {C ε : ℝ}

lemma own (u : Recip C) (hm : 0 < M) (hd : D ≤ M) (hs : Outside B S)
    (hc : S.card ≤ 2^(M^2)) (t : ℤ) : energy D (marks S t) ≤
    exp 1 * (energy D (cut M (marks S t)) + D/(M:ℝ)) +
    if M^2 < (marks S t).card then heavy C D M else 0 := by
  split
  · have a : marks S t ⊆ S := filter_subset _ _
    apply le_add_of_nonneg_of_le
    · exact mul_nonneg (exp_pos 1).le (add_nonneg (energy_nn _ _) (by positivity))
    exact heavy_upper u D hm (fun p hp => hs p (a hp)) ((card_le_card a).trans hc)
  next e =>
    rw [add_zero]
    exact cut_energy hm hd (not_lt.mp e)

lemma Site.avg [NeZero M] (u : Recip C) (p : Site B S x w b a) (h : Outside B S)
    (hc : S.card ≤ 2^(M^2)) (hb : 0 < B) (hd : D ≤ M) (i : I)
    (hl : ∀ f, Line B M (cut M S) f → (∑ j ∈ range M, energy D (f j)) ≤ M*(ε/(4*exp 1)))
    (hr : (D:ℝ)/M ≤ ε/(4*exp 1))
    (ht : ((Fintype.card I).factorial:ℝ)^2 * heavy C D M ≤ (M:ℝ)^(Fintype.card I) * (ε/2)) :
    (𝔼 f, energy D (marks S (x f))) ≤ ε := by
  apply (expect_le_expect (s:=univ) fun f _ => own u (NeZero.pos M) hd h hc (x f)).trans
  rw [expect_add_distrib,←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (p.cropped h i hl) hr) (exp_pos 1).le) (p.tail h hb ht)).trans
  simpa only [one_mul] using (combine (ε:=ε) (R:=1)).le


end
end Linnik2.Wheel.Mixed

end

/- MixedMain -/
section
namespace Linnik2.Wheel.Mixed
open Finset Function
open scoped BigOperators
noncomputable section

open Filter Real

abbrev WordSpace (M m : ℕ) := Fin m → Fin M

def Safe (B M m D : ℕ) (S : Finset ℕ) (ε : ℝ) :=
  ∀ (g : WordSpace M m → ℤ) (w b : ℤ) (a : Fin m → ℕ), Site B S g w b a →
    (𝔼 l, energy D (marks S (g l))) ≤ ε

/-- Uniform dyadic moment for full product words, with no restriction on repetitions. -/
theorem safe {D m : ℕ} (hd : 0 < D) (h : 2*D < m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, Outside n.factorial S →
      S.card ≤ 2^(M^2) → Safe n.factorial M m D S ε := by
  obtain ⟨C,u⟩ := recip
  have p : 0 < ε/(4*exp 1) := by positivity
  filter_upwards [line_small hd p] with n hn
  filter_upwards [hn,ratio_small D p,tail_small C h (half_pos he),
    eventually_ge_atTop D] with M hw ht hp hm
  have : NeZero M := ⟨(hd.trans_le hm).ne'⟩
  intro S hs hc g w b a v
  exact v.avg u hs hc (Nat.factorial_pos n) hm ⟨0,by omega⟩
    (hw _ (cut_out hs M) (cut_bound hs M)) ht (by rw [Fintype.card_fin]; exact hp)


end
end Linnik2.Wheel.Mixed

end

/- WordsFrame -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}

structure Frame (S : Band) (B N : ℕ) (A : I → WordSpace M m → ℕ) : Prop where
  room : 2*N ≤ 2^(M^2)
  small : ∀ z : I → WordSpace M m, (∑ i, A i (z i)) < N
  axis : ∀ i, ∃ (w b : ℤ) (a : Fin m → ℕ), (∀ j, 0 < a j) ∧
    (∀ j p, p ∈ S.support → ¬(p:ℤ) ∣ a j) ∧
    ∀ l, w*A i l = b + Mixed.value B a l

abbrev shifts (N : ℕ) (A : I → WordSpace M m → ℕ) : I → WordSpace M m → ZMod N :=
  fun i l => A i l

omit [NeZero N] in
lemma Frame.value (h : Frame S B N A) (z v : I → WordSpace M m) (p : Vertex I) :
    (vertex (shifts N A) z v p).val = ∑ i, A i (mix p.val z v i) := by
  unfold vertex offset shifts
  rw [←Nat.cast_sum,ZMod.val_natCast_of_lt (h.small _)]


end
end Linnik2.Cubes.Words

end

/- WordsAxis -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable (z v : I → WordSpace M m) (k : Vertex I → Bool)

omit [NeZero N] in
lemma Frame.axis_at (h : Frame S B N A) (p : Vertex I) (i : I) :
    ∃ c : ℤ, ∀ l, shiftVal (vertex (shifts N A) (update z i l) v) k p =
      c + if i ∈ p.val then 0 else (A i l:ℤ) := by
  let r := ∑ j ∈ univ.erase i, A j (mix p.val z v j)
  let d := if k p then -(N:ℤ) else 0
  have e (l : WordSpace M m) :
      shiftVal (vertex (shifts N A) (update z i l) v) k p =
      d + (↑(A i (mix p.val (update z i l) v i) + r):ℤ) := by
    have b (j : I) (hj : j ∈ univ.erase i) :
        mix p.val (update z i l) v j = mix p.val z v j := by
      simp only [mix,update_of_ne (mem_erase.mp hj).1]
    rw [shiftVal,h.value,←add_sum_erase _ _ (mem_univ i)]
    simp only [d,r,sum_congr rfl (fun j hj => congrArg (A j) (b j hj))]
  by_cases u : i ∈ p.val
  · exact ⟨d + (↑(A i (v i) + r):ℤ),fun l => by rw [e];simp [mix,u]⟩
  refine ⟨d + r,fun l => ?_⟩
  rw [e]
  simp only [mix,u,↓reduceIte,update_self,Nat.cast_add]
  abel


end
end Linnik2.Cubes.Words

end

/- WordsPair -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable (z v : I → WordSpace M m) (k : Vertex I → Bool)

def delta (N : ℕ) (A : I → WordSpace M m → ℕ) (v z : I → WordSpace M m)
    (k : Vertex I → Bool) :=
  Sieve.Shell.diff (vertex (shifts N A) z v) k

lemma Frame.slice (h : Frame S B N A) {p q : Vertex I} (e : p ≠ q)
    {i : I} (hi : ¬(i ∈ p.val ↔ i ∈ q.val)) :
    ∃ (w b : ℤ) (a : Fin m → ℕ), Mixed.Site B S.support
      (fun l => delta N A v (update z i l) k (p,q)) w b a := by
  have size (l : WordSpace M m) :
      (delta N A v (update z i l) k (p,q)).natAbs ≤ 2^(M^2) :=
    (diff_bound _ _ _).trans h.room
  obtain ⟨c,hc⟩ := Frame.axis_at z v k h p i
  obtain ⟨d,hd⟩ := Frame.axis_at z v k h q i
  obtain ⟨w,b,a,h₀,u,r⟩ := h.axis i
  push Not at hi
  rcases hi with ⟨f,g⟩|⟨f,g⟩
  · refine ⟨-w,w*(d-c)+b,a,h₀,u,?_,size⟩
    intro l
    simp only [delta,Sieve.Shell.diff,e,↓reduceIte,hc,hd,f,g]
    linear_combination r l
  refine ⟨w,w*(c-d)+b,a,h₀,u,?_,size⟩
  intro l
  simp only [delta,Sieve.Shell.diff,e,↓reduceIte,hc,hd,f,g]
  linear_combination r l


end
end Linnik2.Cubes.Words

end

/- WordsAverage -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε : ℝ}

lemma Frame.pair_avg (h : Frame S B N A) (he : 0 ≤ ε)
    (hb : Safe B M m (exponent (Vertex I)) S.support ε)
    (v : I → WordSpace M m) (k : Vertex I → Bool) (e : Vertex I × Vertex I) :
    (𝔼 z, energy (exponent (Vertex I)) (marks S.support (delta N A v z k e))) ≤ ε := by
  obtain ⟨p,q⟩ := e
  by_cases t : p = q
  · subst q
    simpa only [delta,Sieve.Shell.diff,↓reduceIte,diagonal,expect_const univ_nonempty] using
      (show (0:ℝ) ≤ ε from he)
  obtain ⟨i,hi⟩ := index p q t
  rw [GridCS.resample i]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=I → WordSpace M m)) ε]
  refine expect_le_expect fun z _ => ?_
  obtain ⟨w,b,a,g⟩ := Frame.slice z v k h t hi
  exact hb _ w b a g

lemma Frame.loss_avg (h : Frame S B N A) (he : 0 ≤ ε)
    (hb : Safe B M m (exponent (Vertex I)) S.support ε)
    (v : I → WordSpace M m) (k : Vertex I → Bool) :
    (𝔼 z, S.loss (Vertex I) (delta N A v z k)) ≤
      (Fintype.card (Vertex I × Vertex I):ℝ) * ε := by
  rw [←card_univ,←nsmul_eq_mul,←sum_const]
  simp only [Band.loss,partial_sum]
  exact sum_le_sum fun e _ => h.pair_avg he hb v k e


end
end Linnik2.Cubes.Words

end

/- WordsBlock -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε : ℝ}
variable {n z : ℕ}

lemma Frame.piece (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support) (hd : drift (Vertex I) n ≤ 1)
    (v : I → WordSpace M m) (k : Vertex I → Bool) :
    (𝔼 z', (truncateCost (Vertex I) N z +
      finePenalty (Vertex I) (Rings S.num) (S.flags (delta N A v z' k)))) ≤
    midCost (Vertex I) N z n ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  rw [expect_add_distrib,expect_const univ_nonempty]
  apply add_le_add le_rfl
  apply (expect_le_expect (s:=univ) fun z' _ => S.tariff hn hs hd (delta N A v z' k)).trans
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.loss_avg he hb v k))
    (by unfold bulk; positivity)


end
end Linnik2.Cubes.Words

end

/- WordsVolume -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε : ℝ}
variable {n z : ℕ}

theorem Frame.volume_bound (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support) (hd : drift (Vertex I) n ≤ 1)
    (hz : 1 < z) (hm : (∑ p, Real.log (S.num p)/(S.num p : ℝ)) ≤ Real.log z / 2)
    (t : S.Space) :
    volume (shifts N A) (S.tilt t z-1) ≤ ceiling (Vertex I) N z n ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  rw [GridCS.expansion]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  have e (u : I → WordSpace M m) := le_of_abs_le (S.tilted_bound hz hm t
    (vertex (shifts N A) u v) (fun k => S.collide t _ k))
  apply (expect_le_expect (s:=univ) fun u _ => e u).trans
  rw [partial_sum,ceiling,←card_univ,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun k _ => h.piece he hb hn hs hd v k


end
end Linnik2.Cubes.Words

end

/- WordsMain -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function
open scoped BigOperators
noncomputable section

open Filter Real
variable (I : Type*) [DecidableEq I] [Fintype I] {m : ℕ}

/-- Uniform box bound for boundedly many directions and an arbitrary residue sieve. -/
theorem control (hm : 2*exponent (Vertex I) < m) {ε : ℝ} (he : 0 < ε) :
    ∃ z₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (z : ℕ), z₀ ≤ z → ∀ S : Band, Ready I n M N z S →
    ∀ A : I → WordSpace M m → ℕ, Frame S n.factorial N A → ∀ t : S.Space,
      volume (shifts N A) (S.tilt t z-1) ≤ ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let δ := ε / budget (Vertex I)
  have hp : 0 < δ := div_pos he (budget_pos _)
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨z₀,hz₀,c⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (lim.eventually (eventually_ge_atTop (4/δ)))).exists
  refine ⟨z₀,?_⟩
  filter_upwards [safe exponent_pos hm hp,eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (48*price (Vertex I)/min δ 1))] with n a hn b
  have hd : drift (Vertex I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  filter_upwards [a,eventually_ge_atTop 1] with M ha hl
  have : NeZero M := ⟨by omega⟩
  intro N _ z h S g A v t
  have hz : 1 < z := hz₀.trans h
  have e : 4/(z:ℝ) ≤ δ := by
    rw [div_le_iff₀ (show (0:ℝ)<z by positivity),mul_comm δ]
    exact (div_le_iff₀ hp).mp (c.trans (Nat.cast_le.mpr h))
  apply (v.volume_bound hp.le (ha S.support g.outside g.count) hn g.outside
    (le_min_iff.mp hd).2 hz g.retains t).trans
  apply (ceiling_le (truncate_limit (by omega) g.depth e) (le_min_iff.mp hd).1).trans
  exact le_of_eq (mul_div_cancel₀ ε (budget_pos _).ne')


end
end Linnik2.Cubes.Words

end

/- QuadVolume -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε : ℝ}
variable {n z : ℕ}
variable {K η : ℝ}

theorem Frame.sharp (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support)
    (hd : drift (Vertex I) n ≤ 1) (hd' : drift (Vertex I) n ≤ ε)
    (hz : 1 < z) (hk : 1 ≤ K)
    (hm : (∏ p, S.muler p) ≤ K * mass (Rings S.num) S.muler (divisors S.num z))
    (hη : 0 ≤ η) (hu : ∀ p, 2 ≤ (S.num p:ℝ)^η)
    (hN : z^Fintype.card (Slot (Vertex I)) ≤ N)
    (hr : roundCost (Vertex I) N z η ≤ ε) (t : S.Space) :
    volume (shifts N A) (S.tilt t z-1) ≤ K^Fintype.card (Vertex I) * budget (Vertex I) * ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  rw [GridCS.expansion]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  have e (u : I → WordSpace M m) := le_of_abs_le (S.sharp_tilted hz hk hm hη hu hN t
    (vertex (shifts N A) u v) (fun k => S.collide t _ k))
  apply (expect_le_expect (s:=univ) fun u _ => e u).trans
  let F := K^Fintype.card (Vertex I)
  have hF : 1 ≤ F := one_le_pow₀ hk
  rw [partial_sum,budget,mul_left_comm, mul_assoc,←card_univ (α:=Vertex I → Bool),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [expect_add_distrib,expect_const univ_nonempty,←mul_expect]
  rw [mul_assoc (K^_),add_mul,one_mul,mul_add]
  refine add_le_add (hr.trans (le_mul_of_one_le_left he hF))
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hF))
  apply (expect_le_expect (s:=univ) fun z' _ => S.tariff hn hs hd (delta N A v z' k)).trans
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  rw [mul_assoc (bulk _),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hd' (h.loss_avg he hb v k))
    (by unfold bulk; positivity)


end
end Linnik2.Cubes.Words

end

/- WheelAPClass -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ}
variable {r : ℕ}

def target (B y r : ℕ) : (band B y).Space :=
  fun p => (wheel B : ZMod ((band B y).num p))⁻¹ * -(r:ZMod ((band B y).num p))

lemma off {x : ZMod N} (hp : (r+wheel B*x.val).Prime)
    (hy : y < r+wheel B*x.val) (p : (band B y).Idx) :
    sample (band B y).num x p ≠ target B y r p := by
  let q := (band B y).num p
  have hq := (band B y).prime p
  have hc : Nat.Coprime (wheel B) q := (hq.coprime_iff_not_dvd.mpr (factor_clear p)).symm
  intro e
  change (x.val : ZMod q) = (wheel B : ZMod q)⁻¹ * -(r:ZMod q) at e
  have d : q ∣ (r+wheel B*x.val) := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,e,←mul_assoc,
      ZMod.coe_mul_inv_eq_one _ hc,one_mul,add_neg_cancel]
  have g : q ≤ y := top p
  rcases hp.eq_one_or_self_of_dvd _ d with a|a
  · exact hq.ne_one a
  omega

def X (B y r : ℕ) (x : ZMod N) := (band B y).tilt (target B y r) (y^4) x

lemma X_nn (B y r : ℕ) (x : ZMod N) (hy : 1 < y) : 0 ≤ X B y r x :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band B y).law
    ((band B y).prepare (one_lt_pow₀ hy (by decide : (4:ℕ) ≠ 0))).zero))


end
end Linnik2.Cubes.AP

end

/- WheelAPValue -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ}
variable {r : ℕ}

def P (B y r : ℕ) (x : ZMod N) :=
  if (r+wheel B*x.val).Prime ∧ y < r+wheel B*x.val
  then log (r+wheel B*x.val : ℕ)/residueMass B else 0

lemma P_nn (B y r : ℕ) (x : ZMod N) : 0 ≤ P B y r x := by
  unfold P
  split
  · exact div_nonneg (log_natCast_nonneg _) (zero_le_one.trans (residue_ge B))
  exact le_rfl

lemma X_value {x : ZMod N} (hp : (r+wheel B*x.val).Prime)
    (hy : y < r+wheel B*x.val) :
    X B y r x = mass (Rings (band B y).num) (band B y).muler
      (divisors (band B y).num (y^4)) := by
  let S := band B y
  have t : poly S.muler (divisors S.num (y^4)) (target B y r) (sample S.num x) =
      mass (Rings S.num) S.muler (divisors S.num (y^4)) :=
    sum_congr rfl fun _ _ => prod_congr rfl fun p _ =>
      col_off (S.muler p) (off hp hy p)
  rw [X,Band.tilt,squareWeight,t,sq,mul_self_div_self]

def costFactor (k : ℕ) := 2 * (k:ℝ) / exp (eulerMascheroniConstant-1)
lemma factor_pos (k : ℕ) : 0 ≤ costFactor k := by unfold costFactor; positivity


end
end Linnik2.Cubes.AP

end

/- WheelAPCover -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ}
variable {r k : ℕ}

def Good (B y : ℕ) :=
  0 < B ∧ wheel B ≤ y ∧ 1 < y ∧ log 4 + 4 ≤ log y ∧
  exp (eulerMascheroniConstant-1) * log y ≤ Sieve.Shell.euler (primes y)

lemma good_eventually (hB : 0 < B) : ∀ᶠ y : ℕ in atTop, Good B y := by
  filter_upwards [level 1,eventually_ge_atTop (wheel B),
    tendsto_natCast_atTop_atTop.eventually euler_range] with y e a t
  exact ⟨hB,a,e.1,e.2.2,t.1⟩

lemma Good.cover (hy : Good B y) {x : ZMod N} (hx : r+wheel B*x.val ≤ y^k) :
    P B y r x ≤ costFactor k * X B y r x := by
  obtain ⟨h,g,u,l,e⟩ := hy
  rw [P]
  split
  next a =>
    have j := log_le_log (Nat.cast_pos.mpr a.1.pos : (0:ℝ) < (r+wheel B*x.val:ℕ))
      (Nat.cast_le.mpr hx)
    rw [Nat.cast_pow,log_pow] at j
    have hr := zero_lt_one.trans_le (residue_ge B)
    rw [div_le_iff₀ hr]
    apply j.trans
    have w : exp (eulerMascheroniConstant-1) * log y / 2 ≤ residueMass B * X B y r x := by
      rw [X_value a.1 a.2]
      exact (div_le_div_of_nonneg_right e (by norm_num)).trans (product_floor h g u l)
    rw [mul_assoc,mul_comm (X ..)]
    apply le_trans _ (mul_le_mul_of_nonneg_left w (factor_pos k))
    unfold costFactor
    exact le_of_eq (by field_simp)
  exact mul_nonneg (factor_pos k) (X_nn _ _ _ _ u)


end
end Linnik2.Cubes.AP

end

/- WheelAPAtom -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {d : ℕ}

def atom (B d j : ℕ) := d*(2^(B*j)-1)/wheel B

lemma atom_dvd (B : ℕ) (hd : 2 ∣ d) (j : ℕ) :
    wheel B * atom B d j = d*(2^(B*j)-1) := by
  exact Nat.mul_div_cancel' (Nat.mul_dvd_mul hd
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right B j)))

lemma atom_eq (B : ℕ) (hd : 2 ∣ d) (j : ℕ) :
    wheel B * atom B d j + d = d * 2^(B*j) := by
  rw [atom_dvd B hd]
  conv_lhs => rhs;rw [←mul_one d]
  rw [←mul_add,Nat.sub_add_cancel (one_le_pow₀ (by decide : (1:ℕ)≤2))]

def block (B d : ℕ) (l : Label M m) := ∑ i ∈ l.val, atom B d i

lemma block_eq (B : ℕ) (hd : 2 ∣ d) (l : Label M m) :
    wheel B * block B d l + (m+1)*d = d * dyad B l.val := by
  have e : l.val.card = m+1 := (mem_powersetCard.mp l.property).2
  have f : (m+1)*d = ∑ _ ∈ l.val,d := by rw [sum_const,e,smul_eq_mul]
  rw [f,block,mul_sum,←sum_add_distrib]
  simp only [atom_eq B hd,←mul_sum,dyad]

lemma block_int (B : ℕ) (hd : 2 ∣ d) (l : Label M m) :
    (wheel B:ℤ) * block B d l = -(↑((m+1)*d:ℕ):ℤ) + (d:ℤ)*dyad B l.val := by
  rw [neg_add_eq_sub,eq_sub_iff_add_eq]
  exact_mod_cast block_eq B hd l


end
end Linnik2.Cubes.AP

end

/- WheelAPFrame -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {d C : ℕ}

structure Progressions (B C : ℕ) (d : I → ℕ) : Prop where
  pos : ∀ i, 0 < d i
  cap : ∀ i, d i ≤ C
  even : ∀ i, 2 ∣ d i
  smooth : ∀ i, ∀ q : ℕ, q.Prime → q ∣ d i → q ∣ wheel B

lemma block_cap (B : ℕ) (hd : d ≤ C) (l : Label M m) :
    block B d l ≤ (m+1)*(C*2^(B*M)) := by
  have e : l.val.card = m+1 := (mem_powersetCard.mp l.property).2
  have r : (m+1)*(C*2^(B*M)) = ∑ _ ∈ l.val, C*2^(B*M) := by
    rw [sum_const,e,smul_eq_mul]
  rw [r]
  refine sum_le_sum fun i hi => ?_
  have g : i < M := mem_range.mp ((mem_powersetCard.mp l.property).1 hi)
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hd ((Nat.sub_le _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left B g.le))))

omit [DecidableEq I] [NeZero N] in
theorem frame {d : I → ℕ} (y : ℕ) (p : Progressions B C d)
    (h : Fintype.card I*((m+1)*(C*2^(B*M))) < N)
    (r : 2*N ≤ 2^(M^2)) :
    Frame (band B y) B N (fun i => block B (d i) : I → Label M m → ℕ) := by
  refine ⟨r,?_,?_⟩
  · intro l
    apply lt_of_le_of_lt _ h
    have g := sum_le_sum (s:=univ) fun i _ => block_cap B (p.cap i) (l i)
    rwa [sum_const,card_univ,smul_eq_mul] at g
  intro i
  refine ⟨wheel B,d i,-(↑((m+1)*d i:ℕ):ℤ),by exact_mod_cast (p.pos i).ne',?_,
    block_int B (p.even i)⟩
  exact fun q hq g => (mem_filter.mp hq).2
    (p.smooth i q ((band B y).valid _ hq) (by exact_mod_cast g))


end
end Linnik2.Cubes.AP

end

/- WheelAPFits -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {C r : ℕ}

def logLevel (I : Type*) [Fintype I] := 2*depth I + 1

structure Fits (I : Type*) [Fintype I] (B M m N y C : ℕ) : Prop where
  room : 2*N ≤ 2^(M^2)
  short : Fintype.card I*((m+1)*(C*2^(B*M))) < N
  lower : y^depth I ≤ N
  upper : N < (y+1)^depth I

omit [DecidableEq I] [NeZero N] in
lemma Fits.progression (h : Fits I B M m N y C) (g : Good B y) (hr : r < wheel B)
    {j : ℕ} (hj : j < N) :
    r + wheel B*j ≤ y^logLevel I := by
  have u := g.2.2.1
  have w : r + wheel B*j ≤ wheel B*N := by
    apply le_trans _ (Nat.mul_le_mul_left _ hj : wheel B*(j+1) ≤ wheel B*N)
    rw [Nat.mul_succ,add_comm]
    exact Nat.add_le_add le_rfl hr.le
  have v : y+1 ≤ y^2 := by nlinarith
  have yk := h.upper.le.trans (Nat.pow_le_pow_left v (depth I))
  rw [logLevel,pow_succ',pow_mul]
  exact w.trans (Nat.mul_le_mul g.2.1 yk)

omit [DecidableEq I] in
lemma Fits.cover (h : Fits I B M m N y C) (g : Good B y) (hr : r < wheel B)
    (x : ZMod N) : P B y r x ≤ costFactor (logLevel I) * X B y r x :=
  g.cover (h.progression g hr x.val_lt)


end
end Linnik2.Cubes.AP

end

/- WordsStep -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {d : Fin m → ℕ} {C : ℕ}

def step (B : ℕ) (d : Fin m → ℕ) (l : WordSpace M m) := ∑ i, atom B (d i) (l i).val

lemma step_eq (B : ℕ) (hd : ∀ i, 2 ∣ d i) (l : WordSpace M m) :
    wheel B * step B d l + ∑ i, d i = Mixed.value B d l := by
  rw [step,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => atom_eq B (hd i) _

lemma step_int (B : ℕ) (hd : ∀ i, 2 ∣ d i) (l : WordSpace M m) :
    (wheel B:ℤ) * step B d l = -(↑(∑ i, d i):ℤ) + Mixed.value B d l := by
  rw [neg_add_eq_sub,eq_sub_iff_add_eq]
  exact_mod_cast step_eq B hd l

lemma step_cap (B : ℕ) (hd : ∀ j, d j ≤ C) (l : WordSpace M m) :
    step B d l ≤ (m+1)*(C*2^(B*M)) := by
  have h (i : Fin m) : atom B (d i) (l i).val ≤ C * 2^(B*M) :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul (hd i) ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left B (l i).isLt.le))))
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)


end
end Linnik2.Cubes.Words

end

/- WordsForm -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {C : ℕ}

structure Forms (B C : ℕ) (d : I → Fin m → ℕ) : Prop where
  pos : ∀ i j, 0 < d i j
  cap : ∀ i j, d i j ≤ C
  even : ∀ i j, 2 ∣ d i j
  smooth : ∀ i j, ∀ q : ℕ, q.Prime → q ∣ d i j → q ∣ wheel B

omit [DecidableEq I] [NeZero N] in
theorem frame {d : I → Fin m → ℕ} (y : ℕ) (p : Forms B C d)
    (h : Fintype.card I*((m+1)*(C*2^(B*M))) < N)
    (r : 2*N ≤ 2^(M^2)) :
    Frame (band B y) B N (fun i => step B (d i) : I → WordSpace M m → ℕ) := by
  refine ⟨r,?_,?_⟩
  · intro l
    apply lt_of_le_of_lt _ h
    have g := sum_le_sum (s:=univ) fun i _ => step_cap B (p.cap i) (l i)
    rwa [sum_const,card_univ,smul_eq_mul] at g
  intro i
  refine ⟨wheel B,-(↑(∑ j, d i j):ℤ),d i,p.pos i,?_,step_int B (p.even i)⟩
  exact fun j q hq g => (mem_filter.mp hq).2
    (p.smooth i j q ((band B y).valid _ hq) (by exact_mod_cast g))


end
end Linnik2.Cubes.Words

end

/- WordsUniform -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {C : ℕ} {ε : ℝ}

def leaps (B N : ℕ) (d : Fin m → ℕ) : WordSpace M m → ZMod N := fun l => step B d l

def Available (I : Type*) [Fintype I] [DecidableEq I] (B M m y : ℕ) (ε : ℝ) :=
  Good B y ∧ m+1 ≤ M ∧ ∀ (N : ℕ) [NeZero N] (C : ℕ),
    Fits I B M m N y C → ∀ d : I → Fin m → ℕ, Forms B C d → ∀ r : ℕ,
    volume (fun i => leaps B N (d i) : I → WordSpace M m → ZMod N) (X B y r-1) ≤ ε

theorem available (I : Type*) [Fintype I] [DecidableEq I] (hm : 2*exponent (Vertex I) < m)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ᶠ y : ℕ in atTop,
      Available I n.factorial M m y ε := by
  obtain ⟨z₀,h⟩ := control I hm he
  filter_upwards [h] with n hn
  filter_upwards [hn,eventually_ge_atTop (m+1)] with M hM hp
  filter_upwards [level z₀,good_eventually (Nat.factorial_pos n)] with y h1 h2
  refine ⟨h2,hp,?_⟩
  intro N _ C g d l r
  exact hM N (y^4) h1.2.1 _ (ready h1.1 h1.2.2 g.room g.lower n)
    _ (frame y l g.short g.room) (target n.factorial y r)


end
end Linnik2.Cubes.Words

end

/- GridRoot -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

open Model
variable {G : Type*} [AddCommGroup G] [Fintype I] [Nonempty I] [Fintype G]
  [Fintype J] [Nonempty J]

lemma root {a : I → J → G} {w : G → ℝ} {σ : ℝ} (hs : 0 ≤ σ)
    (hv : volume a w ≤ σ^(2^Fintype.card I))
    (h : I → G → ℝ) (hb : ∀ i y, |h i y| ≤ 1) :
    |𝔼 x, w x * ∏ i, shift (a i) (h i) x| ≤ σ := by
  have he : Even ((2 : ℕ)^Fintype.card I) :=
    even_two.pow_of_ne_zero Fintype.card_ne_zero
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hs (pow_ne_zero _ two_ne_zero)).mp
  rw [he.pow_abs]
  exact (test_one a w h hb).trans hv

lemma test {a : I → J → G} {w : G → ℝ} {σ R : ℝ} (hs : 0 ≤ σ) (hr : 0 < R)
    (hv : volume a w ≤ σ^(2^Fintype.card I))
    (h : I → G → ℝ) (hb : ∀ i y, |h i y| ≤ R) :
    |𝔼 x, w x * ∏ i, shift (a i) (h i) x| ≤ R^Fintype.card I * σ := by
  let g : I → G → ℝ := fun i => R⁻¹ • h i
  have hg (i : I) (y : G) : |g i y| ≤ 1 := by
    simp only [g,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hr]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hb i y)
  have hh (i : I) : h i = R • g i := by simp [g,smul_smul,hr.ne']
  have e (x : G) :
      w x * (∏ i, shift (a i) (h i) x) =
        R^Fintype.card I * (w x * ∏ i, shift (a i) (g i) x) := by
    simp only [hh,map_smul,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]
    ring
  simp only [e,←mul_expect,abs_mul,abs_of_nonneg (pow_nonneg hr.le (Fintype.card I))]
  exact mul_le_mul_of_nonneg_left (root hs hv g hg) (pow_nonneg hr.le _)


end
end Linnik2.GridCS

end

/- GridQuartic -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

open Model
variable {G : Type*} [AddCommGroup G] [Fintype G] [Fintype J] [Nonempty J]

def four {α : Type*} (A B : α) : Fin 4 → α := fun i => if i.val < 2 then A else B

lemma quartic {A B : J → G} {w : G → ℝ} {σ R : ℝ} (hs : 0 ≤ σ) (hr : 0 < R)
    (hv : volume (four A B) w ≤ σ^16)
    {u v : G → ℝ} (hu : ∀ y, |u y| ≤ R) (hw : ∀ y, |v y| ≤ R) :
    |𝔼 x, w x * (shift A u x * shift B v x)^2| ≤ R^4 * σ := by
  have hb (i : Fin 4) (y : G) : |four u v i y| ≤ R := by
    unfold four; split <;> first | exact hu _ | exact hw _
  have hh := test hs hr (a:=four A B) (w:=w) (by simpa using hv) _ hb
  have eq (x : G) : (∏ i : Fin 4, shift (four A B i) (four u v i) x) =
      (shift A u x * shift B v x)^2 := by
    rw [Fin.prod_univ_four]
    change shift A u x * shift A u x * shift B v x * shift B v x = _
    ring
  simpa only [eq, Fintype.card_fin] using hh

omit [Fintype G] [Nonempty J] in
lemma commute (B : J → G) (v : G → ℝ) (x t : G) :
    shift B (fun y => v (y+t)) x = shift B v (x+t) := by
  simp only [shift_at, add_right_comm x t]


end
end Linnik2.GridCS

end

/- FusionCS -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

def root (f g : I → ℝ) (i : I) := Real.sqrt (f i) * Real.sqrt (g i)

omit [Fintype I] in
lemma root_sq {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (i : I) :
    (root f g i)^2 = f i * g i := by
  rw [root,mul_pow,Real.sq_sqrt (hf i),Real.sq_sqrt (hg i)]

lemma root_cs {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (𝔼 i, root f g i)^2 ≤ (𝔼 i, f i) * (𝔼 i, g i) := by
  simpa only [root,Real.sq_sqrt (hf _),Real.sq_sqrt (hg _)] using
    expect_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))

theorem root_fourth {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (𝔼 i, f i * g i)^4 ≤ (𝔼 i, root f g i)^2 * ((𝔼 i, f i^3) * (𝔼 i, g i^3)) := by
  let u := root f g
  let v := root (fun i => f i^3) (fun i => g i^3)
  have hn (i : I) : 0 ≤ u i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hm (i : I) : 0 ≤ v i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h (i : I) : root u v i = f i * g i := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (hf i) (hg i))).mp
    change (root u v i)^2 = _
    rw [root_sq hn hm]
    apply (sq_eq_sq₀ (mul_nonneg (hn i) (hm i)) (sq_nonneg _)).mp
    unfold u v
    rw [mul_pow,root_sq hf hg,root_sq (f:=fun i => f i^3) (g:=fun i => g i^3)
      (fun j => pow_nonneg (hf j) _) (fun j => pow_nonneg (hg j) _)]
    ring
  rw [show 4 = 2*2 by rfl,pow_mul]
  simp_rw [←h]
  refine (pow_le_pow_left₀ (sq_nonneg _) (root_cs hn hm) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (root_cs (fun i => pow_nonneg (hf i) _)
    (fun i => pow_nonneg (hg i) _)) (sq_nonneg _)


end
end Linnik2.Fusion

end

/- FusionConditional -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

theorem conditional {u v : G → I → ℝ}
    (hu : ∀ x i, 0 ≤ u x i) (hv : ∀ x i, 0 ≤ v x i) :
    (𝔼 x, 𝔼 i, u x i*v x i)^4 ≤ (𝔼 x, (𝔼 i, u x i)*(𝔼 i, v x i)) *
      ((𝔼 x, 𝔼 i, (u x i)^3) * (𝔼 x, 𝔼 i, (v x i)^3)) := by
  have h := root_fourth (f:=Function.uncurry u) (g:=Function.uncurry v)
    (fun i => hu i.1 i.2) (fun i => hv i.1 i.2)
  simp only [←univ_product_univ,expect_product,Function.uncurry,root] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (expect_nonneg fun x _ => expect_nonneg fun i _ => pow_nonneg (hu x i) _)
    (expect_nonneg fun x _ => expect_nonneg fun i _ => pow_nonneg (hv x i) _)))
  refine (sq_avg _).trans (expect_le_expect fun x _ => ?_)
  exact root_cs (hu x) (hv x)


end
end Linnik2.Fusion

end

/- FusionGate -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

def gate (t s : ℝ) := min t (max (t-s) 0)

lemma gate_nn {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : 0 ≤ gate t s :=
  le_min ht (le_max_right _ _)

lemma gate_quarter {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    s * gate t s ≤ t^2/4 := by
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (gate_nn ht s)).trans (by positivity)
  rcases le_total t s with h | h
  · simp [gate,max_eq_right (sub_nonpos.mpr h),min_eq_right ht]
    positivity
  have e : gate t s ≤ t-s :=
    (min_le_right _ _).trans_eq (max_eq_left (sub_nonneg.mpr h))
  refine (mul_le_mul_of_nonneg_left e hs).trans ?_
  linarith only [sq_nonneg (t-2*s)]

lemma gate_step {t C y z : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hc : y ≤ C) (s : ℝ) :
    t*y ≤ C * gate t s + |s*z| + |s| * |y-z| := by
  have a : t ≤ gate t s + |s| := by
    rw [gate,←min_add_add_right]
    exact le_min (le_add_of_nonneg_right (abs_nonneg _))
      (by linarith only [le_abs_self s, le_max_left (t-s) 0])
  have b : |s*y| ≤ |s*z| + |s| * |y-z| := by
    rw [←abs_mul]
    exact (show s*y = s*z + s*(y-z) by ring) ▸ abs_add_le _ _
  calc
    _ ≤ (gate t s + |s|)*y := mul_le_mul_of_nonneg_right a hy
    _ = y * gate t s + |s*y| := by rw [abs_mul,abs_of_nonneg hy]; ring
    _ ≤ _ := by rw [add_assoc]; exact add_le_add (mul_le_mul_of_nonneg_right hc
      (gate_nn ht _)) b


end
end Linnik2.Fusion

end

/- FusionPair -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

variable [AddCommGroup G]

def third (f : G → ℝ) := 𝔼 x, (f x)^3

lemma third_shift [Nonempty I] (a : I → G) (f : G → ℝ) :
    (𝔼 x, 𝔼 i, f (x + a i)^3) = third f := by
  rw [expect_comm]
  simp_rw [mean_shift (f:=fun x => (f x)^3)]
  exact expect_const univ_nonempty _

lemma correlated (a b : I → G) (f g : G → ℝ) :
    (𝔼 x, 𝔼 i, f (x+(-a) i) * g (x+b i)) = pair f (shift (a+b) g) := by
  simp only [pair,shift_at,mul_expect]
  rw [expect_comm,expect_comm (f:=fun x i => f x*g (x+(a+b) i))]
  refine expect_congr rfl ?_
  intro i _
  symm
  exact Fintype.expect_equiv (Equiv.addRight (a i)) _ _ fun x => by simp [add_assoc]

theorem fuse [Nonempty I] (a b : I → G) {f g : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    pair f (shift (a+b) g) ^ 4 ≤ pair f (shift a (shift b g)) * (third f * third g) := by
  have h := conditional (u:=fun x i => f (x+(-a) i)) (v:=fun x i => g (x+b i))
    (fun _ _ => hf _) (fun _ _ => hg _)
  rw [third_shift,third_shift,correlated] at h
  rw [pair_adj a,pair_symm (shift b g)]
  exact h


end
end Linnik2.Fusion

end

/- FusionJensen -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

variable [AddCommGroup G]

omit [Fintype G] in
theorem shift_nn (a : I → G) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ shift a f x := expect_nonneg fun _ _ => hf _

lemma cube_avg [Nonempty I] {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (𝔼 i, f i)^3 ≤ 𝔼 i, (f i)^3 := by
  let u := 𝔼 i, f i
  have hu : 0 ≤ u := expect_nonneg fun i _ => hf i
  calc
    _ = 𝔼 i, (3*u^2*f i - 2*u^3) := by
      rw [expect_sub_distrib,←mul_expect,expect_const univ_nonempty]
      change u^3 = 3*u^2*u - 2*u^3
      ring
    _ ≤ _ := expect_le_expect fun i _ => by
      linarith only [mul_nonneg (sq_nonneg (f i-u))
        (add_nonneg (hf i) (show 0 ≤ 2*u by positivity))]

theorem third_le [Nonempty I] (a : I → G) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    third (shift a f) ≤ third f := by
  refine le_trans ?_ (third_shift a f).le
  exact expect_le_expect fun x _ => cube_avg (f:=fun i => f (x+a i)) (fun _ => hf _)

omit [AddCommGroup G] in
theorem third_nn {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ third f :=
  expect_nonneg fun x _ => pow_nonneg (hf x) _


end
end Linnik2.Fusion

end

/- FusionChain -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

variable [AddCommGroup G] [Nonempty I]
variable {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)

omit [AddCommGroup G] in
lemma pair_nn (u v : G → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    0 ≤ pair u v := expect_nonneg fun x _ => mul_nonneg (hu x) (hv x)

include hf hg in
lemma first_two (a b c : I → G) :
    pair f (shift (a+b) (shift c g)) ^ 4 ≤
      pair f (shift a (shift b (shift c g))) * (third f * third g) := by
  have e := shift_nn c hg
  refine (fuse a b hf e).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (third_le c hg) (third_nn hf)) (pair_nn _ _ hf (shift_nn _ (shift_nn _ e)))

include hf hg in
theorem three (a b c : I → G) :
    pair f (shift (a+b+c) g) ^ 16 ≤
      pair f (shift a (shift b (shift c g))) * (third f * third g)^5 := by
  rw [show 16 = 4*4 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (fuse (a+b) c hf hg) _).trans ?_
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (first_two hf hg a b c) (by positivity))
  rw [mul_assoc,←pow_succ']

include hf hg in
theorem positive {a b c : I → G} (h : 0 < pair f (shift (a+b+c) g)) :
    0 < pair f (shift a (shift b (shift c g))) :=
  pos_of_mul_pos_left ((pow_pos h 16).trans_le (three hf hg a b c))
    (pow_nonneg (mul_nonneg (third_nn hf) (third_nn hg)) _)


end
end Linnik2.Fusion

end

/- FusionSplit -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

variable [AddCommGroup G]

def tri (a b : I → G) (f s g : G → ℝ) :=
  𝔼 x, 𝔼 i, f (x+(-a) i) * |s x * g (x+b i)|

omit [Fintype G] in
lemma split_one {t C D : ℝ} {f v s : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, v x ≤ C) (hs : ∀ x, |s x| ≤ D)
    (ht : 0 ≤ t) (g : G → ℝ) (a b : I → G) (x : G) :
    t*(𝔼 i, f (x+(-a) i) * v (x+b i)) ≤
      C*(shift (-a) f x * gate t (s x)) +
      (𝔼 i, f (x+(-a) i) * |s x*g (x+b i)|) +
      D*(𝔼 i, f (x+(-a) i) * |v (x+b i)-g (x+b i)|) := by
  simp only [shift_at,expect_mul,mul_expect,←expect_add_distrib]
  refine expect_le_expect ?_
  intro i _
  have m := (gate_step (z:=g (x+b i)) ht (hv (x+b i)) (hc _) (s x)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_left m (hf (x+(-a) i))]

theorem split {t C D : ℝ} {f v s : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, v x ≤ C) (hs : ∀ x, |s x| ≤ D)
    (ht : 0 ≤ t) (g : G → ℝ) (a b : I → G) :
    t*pair f (shift (a+b) v) ≤
      C*pair (shift (-a) f) (gate t ∘ s) + tri a b f s g +
      D*pair (shift (-(a+b)) f) (fun x => |v x-g x|) := by
  have e := expect_le_expect (s:=univ) fun x _ => split_one hf hv hc hs ht g a b x
  rw [pair_symm (shift (-(a+b)) f),←pair_adj]
  simp only [expect_add_distrib,←mul_expect] at e
  rw [correlated] at e
  rw [←correlated (a:=a) (b:=b) (g:=fun x => |v x-g x|)]
  exact e


end
end Linnik2.Fusion

end

/- FusionCost -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

variable [AddCommGroup G] [Nonempty I]

def cost (a b : I → G) (w s g : G → ℝ) :=
  𝔼 x, 𝔼 i, w (x+(-a) i) * (s x * g (x+b i))^2

lemma mean_pair (a : I → G) (f : G → ℝ) :
    (𝔼 x, 𝔼 i, f (x+a i)) = 𝔼 x, f x := by
  rw [expect_comm]
  simp_rw [mean_shift]
  exact expect_const univ_nonempty _

lemma tri_cost (a b : I → G) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (s g : G → ℝ) :
    (tri a b f s g)^2 ≤ (𝔼 x, f x) * cost a b f s g := by
  let p : G × I → ℝ := fun u => f (u.1+(-a) u.2)
  let v : G × I → ℝ := fun u => s u.1 * g (u.1+b u.2)
  have h := weighted p (fun i => |v i|)
  have hp (i : G × I) : |p i| = p i := abs_of_nonneg (hf _)
  simp only [pair,hp,sq_abs,←univ_product_univ,expect_product,p,v] at h
  rw [mean_pair] at h
  exact h

omit [Nonempty I] in
lemma transport (a b : I → G) {f X : G → ℝ} {U : ℝ} (h : ∀ x, f x ≤ U * X x)
    (s g : G → ℝ) : cost a b f s g ≤ U * cost a b X s g := by
  simp only [cost,mul_expect]
  refine expect_le_expect fun x _ => expect_le_expect fun i _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)

omit [Nonempty I] in
lemma unit_cost (a b : I → G) (s g : G → ℝ) :
    cost a b 1 s g = pair (fun x => (s x)^2) (shift b (fun x => (g x)^2)) := by
  simp only [cost,Pi.one_apply,one_mul,mul_pow,pair,shift_at,mul_expect]


end
end Linnik2.Fusion

end

/- FusionBounds -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

lemma gate_mean {t e : ℝ} {s F : G → ℝ} (ht : 0 ≤ t)
    (h : pair (F-s) (gate t ∘ s) ≤ e) [Nonempty G] :
    pair F (gate t ∘ s) ≤ t^2/4 + e := by
  rw [pair_sub] at h
  have g : pair s (gate t ∘ s) ≤ t^2/4 :=
    expect_le univ_nonempty (fun x _ => gate_quarter ht (s x))
  linarith only [h,g]

lemma tail {M δ : ℝ} {h v g : G → ℝ} (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hv : size h ≤ M^2) (hg : size (v-g) ≤ δ^2) :
    pair h (fun x => |v x-g x|) ≤ M * δ := by
  apply le_of_sq_le_sq _ (mul_nonneg hm hd)
  unfold pair
  refine (expect_mul_sq_le_sq_mul_sq _ h (fun x => |v x - g x|)).trans ?_
  simp only [mul_pow,sq_abs]
  exact mul_le_mul hv hg (size_nn (v-g)) (sq_nonneg _)

variable [AddCommGroup G] [Nonempty I]

lemma tri_bound {a b : I → G} {p X s g : G → ℝ} {U A H ε : ℝ}
    (hp : ∀ x, 0 ≤ p x) (ha : (𝔼 x, p x) ≤ A) (hu : 0 ≤ U)
    (hX : ∀ x, p x ≤ U * X x)
    (h : cost a b X s g ≤ cost a b 1 s g + ε)
    (hsg : pair (fun x => (s x)^2) (shift b (fun x => (g x)^2)) ≤ H) :
    tri a b p s g ≤ Real.sqrt (A * U * (H+ε)) := by
  apply Real.le_sqrt_of_sq_le
  apply (tri_cost a b hp s g).trans
  rw [mul_assoc]
  refine mul_le_mul ha ((transport a b hX s g).trans ?_) ?_
    ((expect_nonneg fun x _ => hp x).trans ha)
  · rw [←unit_cost a b] at hsg
    exact mul_le_mul_of_nonneg_left (h.trans (add_le_add hsg le_rfl)) hu
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => mul_nonneg (hp _) (sq_nonneg _)


end
end Linnik2.Fusion

end

/- FusionApprox -/
section
namespace Linnik2.Fusion
open Finset Model
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Fintype I] [Fintype G]

variable [AddCommGroup G] [Nonempty I]
variable {a b : I → G} {p v s g X : G → ℝ} {C D M δ t A U ε H e : ℝ}

/-- A quantitative fusion estimate with a rough left input.
The two independent samples meet at the proxy `s`. The majorant
is only tested against a bivariate second moment. -/
theorem approximate
    (hp : ∀ x, 0 ≤ p x) (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, v x ≤ C)
    (hs : ∀ x, |s x| ≤ D) (hx : ∀ x, p x ≤ U * X x)
    (ht : 0 ≤ t) (hu : 0 ≤ U) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (ha : (𝔼 x, p x) ≤ A) (h2 : size (shift (-(a+b)) p) ≤ M^2)
    (hg : size (v-g) ≤ δ^2)
    (hgate : pair (shift (-a) p-s) (gate t ∘ s) ≤ e)
    (h : cost a b X s g ≤ cost a b 1 s g + ε)
    (hsg : pair (fun x => (s x)^2) (shift b (fun x => (g x)^2)) ≤ H) :
    t*pair p (shift (a+b) v) ≤ C*(t^2/4 + e) +
      Real.sqrt (A * U * (H+ε)) + D*(M * δ) := by
  refine (split hp hv hc hs ht g a b).trans ?_
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (gate_mean ht hgate) ((hv 0).trans (hc 0)))
    (tri_bound hp ha hu hx h hsg)) (mul_le_mul_of_nonneg_left
      (tail hm hd h2 hg) ((abs_nonneg _).trans (hs 0)))


end
end Linnik2.Fusion

end

/- GridTransfer -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

open Model Fusion
variable {G : Type*} [AddCommGroup G] [Fintype G] [Fintype J] [Nonempty J]
  {A B : J → G} {X u v : G → ℝ} {σ R : ℝ}

lemma local_cost (hs : 0 ≤ σ) (hr : 0 < R)
    (hv : volume (four A B) (X-1) ≤ σ^16)
    (hu : ∀ y, |u y| ≤ R) (hw : ∀ y, |v y| ≤ R) (c d : G) :
    (𝔼 x, X (x+c) * (shift A u x * shift B v (x+d))^2) ≤
    (𝔼 x, (shift A u x * shift B v (x+d))^2) + R^4 * σ := by
  have h := quartic (A:=A) (B:=B) (w:=fun x => (X-1) (x+c)) hs hr
    (by rw [translate]; exact hv) hu (v:=fun y => v (y+d)) (fun y => hw _)
  simp only [commute,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul,expect_sub_distrib] at h
  rw [add_comm]
  exact sub_le_iff_le_add.mp (le_of_abs_le h)

omit [DecidableEq I] in
lemma transfer [Fintype I] [Nonempty I] (a b : I → G) (hs : 0 ≤ σ) (hr : 0 < R)
    (hv : volume (four A B) (X-1) ≤ σ^16)
    (hu : ∀ y, |u y| ≤ R) (hw : ∀ y, |v y| ≤ R) :
    cost a b X (shift A u) (shift B v) ≤ cost a b 1 (shift A u) (shift B v) + R^4 * σ := by
  have e := expect_le_expect (s:=univ)
    fun i _ => local_cost hs hr hv hu hw ((-a) i) (b i)
  rw [expect_add_distrib,expect_const univ_nonempty,expect_comm,expect_comm (s:=univ) (t:=univ)
    (f:=fun i x => (shift A u x * shift B v (x+b i))^2)] at e
  simpa only [cost,Pi.one_apply,one_mul] using e


end
end Linnik2.GridCS

end

/- GridFusion -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

open Model Fusion

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fintype J] [Nonempty J]
  [Fintype I] [Nonempty I]
  {A B : J → G} {a b : I → G} {p v u r X : G → ℝ} {C D M δ t L U σ H e R : ℝ}

omit [DecidableEq I] in
theorem fuse_grid
    (hp : ∀ x, 0 ≤ p x) (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, v x ≤ C)
    (hs : ∀ x, |shift A u x| ≤ D) (hx : ∀ x, p x ≤ U * X x)
    (ht : 0 ≤ t) (hu : 0 ≤ U) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (ha : (𝔼 x, p x) ≤ L) (h2 : size (shift (-(a+b)) p) ≤ M^2)
    (hg : size (v-shift B r) ≤ δ^2)
    (hgate : pair (shift (-a) p-shift A u) (gate t ∘ shift A u) ≤ e)
    (hσ : 0 ≤ σ) (hr : 0 < R)
    (hw : volume (four A B) (X-1) ≤ σ^16)
    (hA : ∀ y, |u y| ≤ R) (hB : ∀ y, |r y| ≤ R)
    (hsg : pair (fun x => (shift A u x)^2) (shift b (fun x => (shift B r x)^2)) ≤ H) :
    t*pair p (shift (a+b) v) ≤ C*(t^2/4 + e) +
      Real.sqrt (L * U * (H+R^4 * σ)) + D*(M * δ) :=
  approximate hp hv hc hs hx ht hu hm hd ha h2 hg hgate (transfer a b hσ hr hw hA hB) hsg


end
end Linnik2.GridCS

end

/- WordsTest -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
open Model
variable {C r : ℕ} {σ R : ℝ}

def probe (M m B : ℕ) (d : Fin m → ℕ) (f : ZMod N → ℝ) : ZMod N → ℝ :=
  shift (leaps B N d : WordSpace M m → ZMod N) f

omit [NeZero N] in
lemma probe_at (M m B : ℕ) (d : Fin m → ℕ) (f : ZMod N → ℝ) (x : ZMod N) :
    probe M m B d f x = 𝔼 l : WordSpace M m, f (x+step B d l) := rfl

theorem Available.test [Nonempty I] (h : Available I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Fits I B M m N y C)
    (d : I → Fin m → ℕ) (hd : Forms B C d)
    (u : I → ZMod N → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (X B y r x-1) * ∏ i, probe M m B (d i) (u i) x| ≤
      R^Fintype.card I * σ := by
  have : NeZero M := ⟨by have := h.2.1; omega⟩
  exact GridCS.test hs hR (h.2.2 N C g d hd r) u hu

lemma Available.mean [Nonempty I] (h : Available I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (g : Fits I B M m N y C)
    (d : I → Fin m → ℕ) (hd : Forms B C d) (r : ℕ) :
    |(𝔼 x : ZMod N, X B y r x) - 1| ≤ σ := by
  have : NeZero M := ⟨by have := h.2.1; omega⟩
  have e := h.test hs zero_lt_one g d hd (fun _ _ => 1) (fun _ _ => by simp) r
  simpa only [probe_at,expect_const univ_nonempty,prod_const_one,mul_one,
    expect_sub_distrib,one_pow,one_mul] using e


end
end Linnik2.Cubes.Words

end

/- QuadRounding -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter
open scoped BigOperators
noncomputable section

variable {J : Type*} [Fintype J] {N z : ℕ}
def works (J : Type*) [Fintype J] (N z : ℕ) :=
  (z:ℝ)^Fintype.card (Slot J) ≤ (N:ℝ)^(0.99994:ℝ)

lemma works.le (h : works J N z) (hN : 1 ≤ N) : z ^ Fintype.card (Slot J) ≤ N := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  exact h.trans (rpow_le_self_of_one_le (by exact_mod_cast hN) (by norm_num))

theorem rounding (J : Type*) [Fintype J] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℕ, works J N z → roundCost J N z 0.00004 ≤ ε := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00002)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop (2/ε)] with N hn h
  intro z hz
  have hp : 0 < (N:ℝ) := by positivity
  have hh : 2 ≤ (N:ℝ)^(0.00002:ℝ) * ε := (div_le_iff₀ he).mp h
  unfold roundCost
  rw [←mul_div_assoc,div_le_iff₀ hp]
  calc
    _ ≤ (N:ℝ)^(0.99994:ℝ) * (((N:ℝ)^(0.00002:ℝ)*ε)*(N:ℝ)^(0.00004:ℝ)) :=
      mul_le_mul hz (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity) (by positivity)
    _ = ε*((N:ℝ)^(0.99994:ℝ) * (N:ℝ)^(0.00002:ℝ) * (N:ℝ)^(0.00004:ℝ)) := by ring
    _ = ε * N := by
      rw [←rpow_add hp,←rpow_add hp,show (0.99994:ℝ)+0.00002+0.00004 = 1 by norm_num,rpow_one]


end
end Linnik2.Cubes.Words

end

/- QuadStrong -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter
open scoped BigOperators
noncomputable section

open AP
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N n z B C y : ℕ} [NeZero N]
variable {ε σ R : ℝ}

structure Room (I : Type*) [Fintype I] [DecidableEq I] (B M m N y C : ℕ) : Prop where
  capacity : 2*N ≤ 2^(M^2)
  short : Fintype.card I*((m+1)*(C*2^(B*M))) < N
  depth : works (Vertex I) N y

def steep (B y r : ℕ) (x : ZMod N) := (band B y).tilt (target B y r) y x

def Strong (I : Type*) [Fintype I] [DecidableEq I] (B M m y : ℕ) (ε : ℝ) :=
  1 ≤ M ∧ ∀ (N : ℕ) [NeZero N] (C : ℕ), Room I B M m N y C →
    ∀ d : I → Fin m → ℕ, Forms B C d → ∀ r : ℕ,
    volume (fun i => leaps B N (d i) : I → WordSpace M m → ZMod N) (steep B y r-1) ≤ ε

theorem strong (I : Type*) [Fintype I] [DecidableEq I]
    (hm : 2*exponent (Vertex I) < m) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M₀ y₀ : ℕ, ∀ M ≥ M₀, ∀ y ≥ y₀,
      Strong I n.factorial M m y ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let K := uniformK
  let δ := ε / (K^Fintype.card (Vertex I) * budget (Vertex I))
  have hp : 0 < δ := div_pos he (mul_pos (pow_pos (zero_lt_one.trans_le K_one) _) (budget_pos _))
  have hx := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00004)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (rounding (Vertex I) hp)
  filter_upwards [safe exponent_pos hm hp,eventually_ge_atTop 1,hx.eventually_ge_atTop 2,
    lim.eventually (eventually_ge_atTop (48*price (Vertex I)/min δ 1))] with n a hn hx' b
  have hd : drift (Vertex I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  obtain ⟨M₀,hM⟩ := eventually_atTop.mp (a.and (eventually_ge_atTop 1))
  obtain ⟨y₀,hY⟩ := eventually_atTop.mp ((sharp_mass (Nat.factorial_pos n)).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop N₀)))
  refine ⟨M₀,y₀,?_⟩
  intro M hM₀ y hy₀
  obtain ⟨ha,hl⟩ := hM M hM₀
  obtain ⟨hmass,hy,h₀⟩ := hY y hy₀
  have : NeZero M := ⟨by omega⟩
  refine ⟨hl,?_⟩
  intro N _ C g d l r
  have hw := g.depth.le (NeZero.pos N)
  have hh : y ≤ N := (Nat.le_self_pow Fintype.card_ne_zero y).trans hw
  have hc : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans (hh.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans g.capacity))
  have hu (p : (band n.factorial y).Idx) : 2 ≤ ((band n.factorial y).num p:ℝ)^(0.00004:ℝ) := by
    have e := beyond_wheel _ (band_out n.factorial y) p.val p.property
    exact le_trans hx' (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr e.le) (by norm_num))
  have hf := frame y l g.short g.capacity
  refine (hf.sharp hp.le (ha _ (band_out _ _) hc) hn (band_out _ _)
    (le_min_iff.mp hd).2 (le_min_iff.mp hd).1 hy K_one hmass
    (by norm_num : (0:ℝ) ≤ 0.00004) hu hw
    (hN₀ N (h₀.trans hh) y g.depth) (target n.factorial y r)).trans_eq ?_
  exact mul_div_cancel₀ ε (mul_pos (pow_pos (zero_lt_one.trans_le K_one) _) (budget_pos _)).ne'


end
end Linnik2.Cubes.Words

end

/- MassTable -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

/- Logarithmic sizes are in millionths. In the half-interval [0,b/2]
we mark (x,y] and (z,w], with the smooth factor on opposite sides. -/
def a : ℕ := 124990
def b (j : ℕ) : ℕ := 437800 + 500*j
def d (j : ℕ) : ℕ := b j + a
def lo (j : ℕ) : ℕ := 2*d j - 999700
def hi (j : ℕ) : ℕ := min (d j / 2) (min (1999700 - 3*d j) ((1999700 - 2*d j)/3))
def x (j : ℕ) : ℕ := max 15000 (lo j - a)
def y (j : ℕ) : ℕ := hi j - a
def z (j : ℕ) : ℕ := max (y j) (lo j)
def w (j : ℕ) : ℕ := min (hi j) (b j / 2)
def width (j : ℕ) : ℕ := 2*((y j-x j)+(w j-z j))

def good (j : ℕ) : Prop :=
  15000 ≤ x j ∧ x j < y j ∧ y j ≤ z j ∧ z j < w j ∧ 2*w j ≤ b j ∧
  2*d j ≤ x j + a + 999700 ∧ 2*d j ≤ z j + 999700 ∧
  2*(y j+a) ≤ d j ∧ 2*w j ≤ d j ∧
  3*d j + (y j + a) ≤ 1999700 ∧ 3*d j + w j ≤ 1999700 ∧
  2*d j + 3*(y j+a) ≤ 1999700 ∧ 2*d j + 3*w j ≤ 1999700 ∧
  d j ≤ 599800

theorem row (j : ℕ) (hj : j < 75) : good j := by
  unfold good w z y x hi lo d b a
  omega

def gain (j : ℕ) : ℕ := 1000000 * width j / (b j + width j)

theorem exact_gain : ((List.range 75).map gain).sum = 27027442 := by decide +kernel


end
end Linnik2.Skew.Band

end

/- MassPrice -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

def size (k : ℕ) : ℝ := (k:ℝ)/1000000
def credit (j : ℕ) : ℝ := 2 * size (width j) / (size (b j) + size (width j))
def level : ℝ := size 437300 + ∑ j ∈ range 75, size 500 * credit j

private lemma table (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]; simp

theorem gain_le (j : ℕ) : (gain j : ℝ)/1000000000 ≤ size 500 * credit j := by
  have hb : 0 < b j := by unfold b; omega
  have hd : (gain j : ℝ) * ((b j:ℝ) + width j) ≤ 1000000*width j := by
    exact_mod_cast Nat.div_mul_le_self (1000000 * width j) (b j + width j)
  unfold credit size
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [hd]

theorem level_lower : 0.464327442 ≤ level := by
  have ht : (∑ i ∈ range 75, gain i) = 27027442 := (table gain 75).trans exact_gain
  have hr : (∑ i ∈ range 75, (gain i:ℝ)) = 27027442 := by exact_mod_cast ht
  have hh := sum_le_sum (s:=range 75) fun i _ => gain_le i
  rw [← Finset.sum_div,hr] at hh
  unfold level
  have hs : size 437300 = 0.4373 := by norm_num [size]
  rw [hs]
  linarith only [hh]

/-- Reserve for replacing the limiting model by actual separated profiles. -/
theorem price_bound {A B : ℝ} (hA : 0.12498 ≤ A) (hB : level - 0.0001 ≤ B) :
    (1-B)/A ≤ 4.287 := by
  rw [div_le_iff₀ (by linarith)]
  linarith only [level_lower,hA,hB]


end
end Linnik2.Skew.Band

end

/- SkewCosts -/
section
namespace Linnik2.Skew
open Real Finset Filter

noncomputable section

/-- The loss in the first cusp for long dual sums. -/
def price (U H : ℝ) : ℝ := max (H^2) (H^4/U)

/-- Use ordinary Weil in the range where the level is smaller than the profile's
horizontal parameter. -/
def extra (Q U V : ℝ) : ℝ := if Q ≤ U^2 * V then Q else Q^2 / V

lemma low {U H : ℝ} : H^2 ≤ price U H := le_max_left _ _
lemma high {U H : ℝ} : H^4/U ≤ price U H := le_max_right _ _

theorem price_le {U H V z : ℝ} (hU : 0 < U) (hH : 0 < H)
    (hV : 0 < V) (hz : 0 < z) (a : 2*log H ≤ 2*log z + log V)
    (b : 4*log H - log U ≤ 2*log z + log V) :
    price U H ≤ z^2 * V := by
  refine max_le ?_ ?_
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul, log_pow, log_div, Nat.cast_ofNat]
    assumption

theorem price_cross {U H Q V z : ℝ} (hU : 0 < U) (hH : 0 < H)
    (hQ : 0 < Q) (hV : 0 < V) (hz : 0 < z)
    (a : 2*log H + 2*log U ≤ 2*log z + log Q + log V)
    (b : 4*log H + log U ≤ 2*log z + log Q + log V) :
    price U H * U^2 ≤ z^2 * Q * V := by
  rw [price, max_mul_of_nonneg _ _ (sq_nonneg _)]
  refine max_le ?_ ?_
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul, log_pow, log_div, Nat.cast_ofNat]
    linarith only [a,b]

theorem price_weil {U H Q V z : ℝ} (hU : 0 < U) (hH : 0 < H)
    (hQ : 0 < Q) (hV : 0 < V) (hz : 0 < z)
    (a : price U H ≤ z^2 * V)
    (b : 2*log U + log V ≤ log Q →
      2*log H + log Q ≤ 2*log z + 2*log V ∧
      4*log H - log U + log Q ≤ 2*log z + 2*log V) :
    price U H * extra Q U V ≤ z^2 * Q * V := by
  unfold extra
  split
  · exact (mul_le_mul_of_nonneg_right a hQ.le).trans_eq (by ring)
  next h =>
    have d := log_le_log (by positivity) (not_le.mp h).le
    simp (disch := positivity) only [log_mul, log_pow, Nat.cast_ofNat] at d
    obtain ⟨f,g⟩ := b d
    rw [price, max_mul_of_nonneg _ _ (by positivity : 0 ≤ Q^2 / V)]
    refine max_le ?_ ?_
    all_goals
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      simp (disch := positivity) only [log_mul, log_pow, log_div, Nat.cast_ofNat]
      linarith only [f,g]

end
end Linnik2.Skew

end

/- SkewLogs -/
section
namespace Linnik2.Skew
open Real Finset Filter

noncomputable section

theorem log_costs {x q u v h g : ℝ}
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hg : 0 ≤ g) (huv : u ≤ v)
    (hq : q + g ≤ 0.571401*x) (hp : u+v+g ≤ 0.571401*x)
    (ht : h + x ≤ 0.000002*x + q + u + v + g) :
    let z := -(0.00004:ℝ) * x
    (2*h ≤ 2*z+v ∧ 4*h-u ≤ 2*z+v) ∧
    (2*h+2*u ≤ 2*z+q+v ∧ 4*h+u ≤ 2*z+q+v) ∧
    (2*u+v ≤ q → 2*h+q ≤ 2*z+2*v ∧ 4*h-u+q ≤ 2*z+2*v) := by
  dsimp
  have t : 2*u+v ≤ q → u ≤ 0.142804*x := by
    intro hw
    linarith only [ht,hq,hh,hg,hw]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · linarith only [hx,hq,hp,huv,ht,hg]
  · linarith only [hx,hq,hp,ht,hg]
  · linarith only [hx,hq,hp,huv,ht,hg]
  · linarith only [hx,hq,hp,huv,ht,hg]
  intro hw
  constructor
  · linarith only [hx,hq,t hw,ht,hg]
  · linarith only [hx,hq,hw,ht,hg,hh,hp]

theorem apply_costs {X Q V H U G : ℝ}
    (hX : 1 ≤ X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (huv : U ≤ V) (hq : log Q + log G ≤ 0.571401 * log X)
    (hp : log U + log V + log G ≤ 0.571401 * log X)
    (ht : log H + log X ≤ 0.000002*log X + log Q + log U + log V + log G) :
    let z := X^(-(0.00004:ℝ))
    price U H ≤ z^2*V ∧ price U H * U^2 ≤ z^2*Q*V ∧
    price U H * extra Q U V ≤ z^2*Q*V := by
  have hh := zero_lt_one.trans_le hH
  have hx := zero_lt_one.trans_le hX
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e⟩ := log_costs (log_nonneg hX) (log_nonneg hH)
    (log_nonneg hG) (log_le_log hU huv) hq hp ht
  rw [← log_rpow hx] at a b c d e
  have l := price_le hU hh hV (by positivity) a b
  exact ⟨l,price_cross hU hh hQ hV (by positivity) c d,
    price_weil hU hh hQ hV (by positivity) l e⟩


end
end Linnik2.Skew

end

/- SkewRange -/
section
namespace Linnik2.Skew
open Real Finset Filter

noncomputable section

/-- The mixed range in terms of the two products QG and UVG, the large factor V
and the absolute displacement A. No comparison of Q with UV is required. -/
theorem mixed_range {X Q V H U G A : ℝ}
    (hX : 1 ≤ X) (hx : log 256 ≤ 0.000001 * log X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (ha : 1 ≤ A) (huv : U ≤ V)
    (hq : Q*G ≤ 2*X^(0.5714:ℝ))
    (hp : U*V*G ≤ 4*X^(0.5714:ℝ))
    (hh : H*X ≤ 2*X^(0.000001:ℝ)*Q*U*V*G)
    (hs : A*(Q*V*G)^2 ≤ 16*X^(1.9996:ℝ))
    (hv : U*V^2*G ≤ 8*X^(0.9998:ℝ)) :
    let z := X^(-(0.00004:ℝ))
    Q ≤ X ∧ 256*V ≤ Q ∧ 256 ≤ U ∧ H ≤ U ∧ A*H^2 ≤ U^2 ∧
      z ≤ 1 ∧ price U H ≤ z^2*V ∧ price U H * U^2 ≤ z^2*Q*V ∧
      price U H * extra Q U V ≤ z^2*Q*V ∧ H ≤ z*U := by
  have x := log_nonneg hX
  have t := log_nonneg hH
  have g := log_nonneg hG
  have p := log_nonneg ha
  have m : log 2 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 256)).trans hx
  have n : log 4 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 256)).trans hx
  have i : log 8 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 256)).trans hx
  have j : log 16 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 16) (by norm_num : (16:ℝ) ≤ 256)).trans hx
  have q := log_le_log (by positivity) hq
  have u := log_le_log (by positivity) hp
  have h := log_le_log (by positivity) hh
  have s := log_le_log (by positivity) hs
  have v := log_le_log (by positivity) hv
  simp (disch := positivity) only [log_mul, log_rpow, log_pow, Nat.cast_ofNat] at q u h s v
  have d : log H - log U ≤ -(0.00019:ℝ) * log X := by
    linarith only [x,m,h,s,j,p]
  obtain ⟨c₁,c₂,c₃⟩ := apply_costs hX hQ hV hH hU hG huv (by linarith only [m,q])
    (by linarith only [n,u]) (by linarith only [m,h])
  refine ⟨?_,?_,?_,?_,?_,?_,c₁,c₂,c₃,?_⟩
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    try simp (disch := positivity) only [log_mul, log_pow, log_rpow, log_one, Nat.cast_ofNat]
  · linarith only [x,q,g,m]
  · linarith only [x,t,v,i,h,m,hx]
  · linarith only [x,t,d,hx]
  · linarith only [x,d]
  · linarith only [x,s,j,h,m]
  · linarith only [x]
  · linarith only [x,d]


end
end Linnik2.Skew

end

/- SkewRoot -/
section
namespace Linnik2.Skew
open Real Finset Filter

noncomputable section

lemma power_compare {H S F M A : ℝ}
    (hs : 0 ≤ S) (hh : S ≤ H)
    (hf : 0 ≤ F) (hm : 0 ≤ M) :
    F * H^3 * (M+H*A) * S^4 ≤ H^4 * (F * S^3 * (M+S*A)) := by
  have h : 0 ≤ F * H^3 * S^3 * ((H-S)*M) :=
    mul_nonneg (by have := hs.trans hh; positivity) (mul_nonneg (sub_nonneg.mpr hh) hm)
  linarith only [h]

theorem small_root {H U : ℕ} (hH : 1 ≤ H) (hHU : H ≤ U) :
    let S := min H U.sqrt
    1 ≤ S ∧ S^2 ≤ U ∧ S ≤ H ∧ (H:ℝ)^4 ≤ 4 * price U H * (S:ℝ)^2 := by
  have hs : 1 ≤ U.sqrt := Nat.sqrt_pos.mpr (hH.trans hHU)
  have hv := Nat.sqrt_le' U
  have hu : (U:ℝ) ≤ 4 * (U.sqrt:ℝ)^2 := by
    have h₁ := (Nat.lt_succ_sqrt' U).le
    have h₂ : U.sqrt.succ ≤ 2 * U.sqrt := by omega
    have h₃ := h₁.trans (Nat.pow_le_pow_left h₂ 2)
    rw [mul_pow] at h₃
    exact_mod_cast (show U ≤ 4 * U.sqrt^2 from h₃)
  have us : (0:ℝ) < U := by exact_mod_cast hH.trans hHU
  refine ⟨le_min hH hs, (Nat.pow_le_pow_left (min_le_right H U.sqrt) 2).trans hv,
    min_le_left _ _, ?_⟩
  rcases le_total H U.sqrt with h|h
  · rw [min_eq_left h]
    have l : (H:ℝ)^2 ≤ 4 * price U H :=
      (low (U := U)).trans (le_mul_of_one_le_left
        ((sq_nonneg _).trans low) (by norm_num))
    exact (show (H:ℝ)^4 = (H:ℝ)^2 * (H:ℝ)^2 by ring).le.trans
      (mul_le_mul_of_nonneg_right l (sq_nonneg _))
  · rw [min_eq_right h]
    have l := (div_le_iff₀ us).mp (high (H := H))
    exact l.trans ((mul_le_mul_of_nonneg_left hu
      ((sq_nonneg _).trans low)).trans_eq (by ring))

lemma combine_root {H U S C F : ℝ} (hs : 0 < S) (hc : 0 ≤ C)
    (hu : H^4 ≤ 4 * price U H * S^2)
    (hp : F * S^4 ≤ H^4 * (C * U^4 * S^2)) :
    F ≤ (4*C) * U^4 * price U H := by
  apply le_of_mul_le_mul_right _ (pow_pos hs 4)
  exact hp.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring))


end
end Linnik2.Skew

end

/- SkewCharge -/
section
namespace Linnik2.Skew
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo

noncomputable section

private theorem charge_compare (A H S j l l' : ℕ) (h : S ≤ H) :
    charge A H j l l' * (S:ℝ)^4 ≤ (H:ℝ)^4 * charge A S j l l' := by
  dsimp only [charge]
  exact power_compare (by positivity) (by exact_mod_cast h) (by positivity) (by positivity)

/-- A version of the residue sum without the restriction H² ≤ U. -/
theorem charges (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U H A : ℕ} {B : ℝ},
      3 ≤ X → U ≤ X → 1 ≤ H → H ≤ U → 1 ≤ B → B * H ≤ U →
      0 < A → A ≤ X →
      (∑ p ∈ Collisions.denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, charge A H j p.1 p.2 / j)
        ≤ C * (X : ℝ)^ε * (U : ℝ)^4 * price U H := by
  obtain ⟨C,hC,hc⟩ := charge_sum ε he
  refine ⟨4*C,by positivity,?_⟩
  intro X U H A B hx hU hH hHU hb hbh ha haX
  let S := min H U.sqrt
  obtain ⟨hs,hv,hsh,hu⟩ := small_root hH hHU
  have hbs : B * S ≤ U := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hsh) (zero_le_one.trans hb)).trans hbh
  have e := hc hx hU hs hv hb hbs ha haX
  rw [mul_assoc (4:ℝ) C]
  refine combine_root (by exact_mod_cast hs) (by positivity) hu ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (H:ℝ)^4))
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (charge_compare _ _ _ _ _ _ hsh) (by positivity)


end
end Linnik2.Skew

end

/- SkewResidue -/
section
namespace Linnik2.Skew
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo

noncomputable section

/- Adapted from GBLin.SplitGeo.arithmetic in BlueLinnikSubpowerTripleVariance.EnergyRows.
The averaged sum is now paid by max(H²,H⁴/U). -/
def uniform : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {X U H : ℕ} {B : ℝ} {a : ℤ},
    3 ≤ X → U ≤ X → 1 ≤ H → H ≤ U → 1 ≤ B → B * H ≤ U →
    a ≠ 0 → a.natAbs ≤ X →
    ∃ R : ℕ → ℕ → ℕ → ℝ, Majorizes a H R ∧
      (∑ p ∈ Collisions.denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, R j p.1 p.2 / j)
        ≤ C * (X : ℝ)^ε * (U : ℝ)^4 * price U H

private theorem divisorMax_le {X U j : ℕ} {D : ℝ} (hU : U ≤ X) (hj : 0 < j)
    (hD : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card:ℝ) ≤ D)
    {p : ℕ × ℕ} (hp : p ∈ Collisions.denoms U) :
    divisorMax j p.1 p.2 ≤ D := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hx,hx'⟩ := mem_Ioc.mp hx
  obtain ⟨hy,hy'⟩ := mem_Ioc.mp hy
  let g := p.1.gcd p.2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega : 0 < p.1)
  have hr (l : ℕ) (hl : 0 < l) (hl' : l ≤ U) (hlg : g ∣ l) :
      ((rest (j*g) (l/g)).divisors.card:ℝ) ≤ D := by
    have hu := Nat.div_pos (Nat.le_of_dvd hl hlg) hg
    have he := (part_rest (Nat.mul_pos hj hg) hu).1
    exact hD _ (Nat.pos_of_mul_pos_left (he.symm ▸ hu))
      ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (hl'.trans hU)))
  exact max_le (hr _ (by omega) hx' (Nat.gcd_dvd_left _ _))
    (hr _ (by omega) hy' (Nat.gcd_dvd_right _ _))

theorem arithmetic : uniform := by
  intro ε he
  obtain ⟨C, hC, hcharge⟩ := charges (ε/2) (by positivity)
  obtain ⟨D, hD, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε/6) (by positivity)
  refine ⟨D^3*C, by positivity, ?_⟩
  intro X U H B a hX hU hH hHU hB hBH ha haX
  refine ⟨residueCost a.natAbs H, majorizes_cost a H, ?_⟩
  have hc := hcharge hX hU hH hHU hB hBH (Int.natAbs_pos.mpr ha) haX
  let W := D * (X:ℝ)^(ε/6)
  have hW : 0 ≤ W := by unfold W; positivity
  have hd (n : ℕ) (hn : 0 < n) (hn' : n ≤ X) : (n.divisors.card:ℝ) ≤ W := by
    refine (hdiv n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn') (by positivity)
  calc
    _ ≤ W^3 * ∑ p ∈ Collisions.denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊,
        charge a.natAbs H j p.1 p.2 / j := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [residueCost, ← mul_div_assoc]
      have h₁ := divisorMax_le hU (mem_Icc.mp hj).1 hd hp
      have h₂ : 0 ≤ divisorMax j p.1 p.2 := by unfold divisorMax; dsimp only; positivity
      have h₃ := charge_nonneg a.natAbs H j p.1 p.2
      gcongr
    _ ≤ W^3 * (C * (X:ℝ)^(ε/2) * (U:ℝ)^4 * price U H) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      have hx : 0 < (X:ℝ) := by positivity
      have hp : ((X:ℝ)^(ε/6))^3 * (X:ℝ)^(ε/2) = (X:ℝ)^ε := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      unfold W
      rw [← hp]
      ring


end
end Linnik2.Skew

end

/- SkewFirst -/
section
namespace Linnik2.Skew
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open Dwork.Tau.Mean.Geom.Collisions
noncomputable section

/- Row summation adapted from BlueLinnikSubpowerTripleVariance.EnergyRows.
Both the gcd term and the off-diagonal are estimated with the new price. -/
private def pairCost (U H : ℕ) (B : ℝ) (R : ℕ → ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  128000 * ((U:ℝ)^2 * B) * (2 * (p.1.gcd p.2:ℝ) * price U H) +
    10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, R j p.1 p.2 / j

variable {a : ℤ} {U H r : ℕ} {B D : ℝ} {α : ℕ → ℕ → ℂ} {R : ℕ → ℕ → ℕ → ℝ}

private lemma cost_nonneg (hB : 1 ≤ B) (hR : Majorizes a H R) (p : ℕ × ℕ) :
    0 ≤ pairCost U H B R p := by
  have hb := zero_le_one.trans hB
  have hP : 0 ≤ price U H := (sq_nonneg _).trans low
  unfold pairCost
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun j _ =>
    div_nonneg (hR.1 j p.1 p.2) (by positivity)))

private lemma one_pair (ha : a ≠ 0) (hH : H ≤ U) (hB : 1 ≤ B) (hR : Majorizes a H R)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U) {p : ℕ × ℕ}
    (hp : p ∈ divisors U r) :
    let G := seed (r * B) (pairTrig a H p.1 p.2 α) β₀
    (dot r G G).re ≤ pairCost U H B R p := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hr₀,hrU⟩ := mem_Icc.mp (mem_filter.mp hr).1
  have hl := left_pos hp
  have hl' := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_product.mp hp).2).1
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 < (r:ℝ)*B := by positivity
  have hr' : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hrU
  have h := pair_orbit hl hl' hB hR α hα
  rw [he] at h
  refine h.trans (add_le_add_left ?_ _)
  refine (pair_diagonal ha hp hH hα ht).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr' hb.le) (by positivity))
    (mul_le_mul_of_nonneg_left low (by positivity)) (by positivity) (by positivity)

private lemma one_row (ha : a ≠ 0) (hH : H ≤ U) (hB : 1 ≤ B) (hR : Majorizes a H R)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U)
    (hd : (r.divisors.card:ℝ) ≤ D) :
    let F := seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀
    (dot r F F).re ≤ D * ∑ p ∈ divisors U r, pairCost U H B R p := by
  intro F
  let G := fun p : ℕ × ℕ => seed (r * B) (pairTrig a H p.1 p.2 α) β₀
  have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 < (r:ℝ)*B := by positivity
  have hF : ChartTest F :=
    chartTest_seed ht β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  have hG : ∀ p ∈ divisors U r, ChartTest (G p) :=
    fun _ hp => pair_chart a (mem_filter.mp hp).1 α ht
  have hc : ((divisors U r).card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_divisors hr)).trans hd
  exact (sum_dot_le r hF hG (row_seed a U H r α _)).trans
    (mul_le_mul hc (sum_le_sum fun p hp => one_pair ha hH hB hR hα hr hp)
      (sum_nonneg (fun p hp => dot_nonneg r (hG p hp)))
      (le_trans (by positivity) hd))

private lemma total_cost {Z : ℝ} (hD : 0 ≤ D)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ U^2 → (n.divisors.card : ℝ) ≤ D)
    (hB : 1 ≤ B) (hZ : (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, R j p.1 p.2 / j)
      ≤ Z * (U:ℝ)^4 * price U H) :
    (∑ p ∈ denoms U, pairCost U H B R p) ≤
      (256000*D + 10^9*Z) * B * (U:ℝ)^4 * price U H := by
  have hb := zero_le_one.trans hB
  unfold pairCost
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← mul_sum]
  have hP : 0 ≤ price U H := (sq_nonneg _).trans low
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_gcd hD hdiv)
        (by positivity)) (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hZ (by positivity))) ?_
  exact le_of_eq (by ring)

theorem first_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U H : ℕ} {B : ℝ} {a : ℤ},
    3 ≤ X → U ≤ X → 1 ≤ H → H ≤ U → 1 ≤ B → B * H ≤ U →
    a ≠ 0 → a.natAbs ≤ X →
    ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
    (∑ r ∈ rows U, (dot r
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)).re)
      ≤ C * (X : ℝ)^ε * B * (U : ℝ)^4 * price U H := by
  obtain ⟨C,hC,hc⟩ := Linnik2.Skew.arithmetic (ε/2) (by positivity)
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε / 4) (by positivity)
  refine ⟨M * (256000*M + 10^9*C),by positivity,?_⟩
  intro X U H B a hX hUX hH hHU hB hBH ha haX α hα
  obtain ⟨R,hR,hr⟩ := hc hX hUX hH hHU hB hBH ha haX
  have hh : H ≤ U := hHU
  let D := M * (X:ℝ)^(ε/2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hdiv (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ U ^ 2) : (n.divisors.card : ℝ) ≤ D := by
    refine (hτ n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hm : (n : ℝ) ≤ (X : ℝ) ^ 2 := by
      exact_mod_cast hn'.trans (Nat.pow_le_pow_left hUX 2)
    refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ ε / 4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hd (r : ℕ) (hr : r ∈ rows U) : (r.divisors.card:ℝ) ≤ D :=
    (mem_Icc.mp (mem_filter.mp hr).1).elim (hdiv r)
  refine (sum_le_sum fun r h => one_row ha hh hB hR hα h (hd r h)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    ((sum_divisors U _ (cost_nonneg hB hR)).trans (total_cost hD hdiv hB hr)) hD).trans_eq ?_
  unfold D
  have he : (X:ℝ)^ε = ((X:ℝ)^(ε/2))^2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [he]
  ring

end
end Linnik2.Skew

end

/- SkewWeil -/
section
namespace Linnik2.Skew
open Real Finset Filter
open Dwork.Tau.Mean.Geom
noncomputable section

/- The complementary level estimate, adapted from the second energy in
BlueLinnikSubpowerTripleVariance.EnergyRange. Here the cost is Q²/V in place of Q. -/
private lemma mem_level {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hl : R ≤ (r:ℝ))
    (hu : (r:ℝ) < 2*R) : r ∈ levels R := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, Nat.le_floor hu.le⟩,hl,hu⟩

private lemma rows_subset (U : ℕ) :
    rows U ⊆ (levels ((U:ℝ)^2 / 4) ∪ levels ((U:ℝ)^2 / 2)) ∪ levels ((U:ℝ)^2) := by
  intro r hr
  obtain ⟨hi,hl⟩ := mem_filter.mp hr
  obtain ⟨hr₁,hu⟩ := mem_Icc.mp hi
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr₁
  have h₂ : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hu
  have h₃ : (U:ℝ)^2 ≤ 4*(r:ℝ) := by exact_mod_cast hl
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2/2) with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_level hr₁ (by linarith) (by linarith)))
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2) with h' | h'
  · exact mem_union_left _ (mem_union_right _ (mem_level hr₁ h (by linarith)))
  · exact mem_union_right _ (mem_level hr₁ h' (by linarith))

private lemma union_cost (s t : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    ∑ r ∈ s ∪ t, w r ≤ (∑ r ∈ s, w r) + ∑ r ∈ t, w r := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

private lemma rows_cost (U : ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    {B : ℝ} (h : ∀ R : ℝ, (U:ℝ)^2/4 ≤ R → R ≤ (U:ℝ)^2 →
      ∑ r ∈ levels R, w r ≤ B) :
    ∑ r ∈ rows U, w r ≤ 3*B := by
  have hsum := sum_le_sum_of_subset_of_nonneg (rows_subset U)
    (fun r _ _ => hw r)
  refine hsum.trans ((union_cost _ _ w hw).trans ?_)
  rw [show (3:ℝ) * B = B+B+B by ring]
  refine add_le_add ((union_cost _ _ w hw).trans (add_le_add ?_ ?_)) ?_
  all_goals exact h _ (by nlinarith [sq_nonneg (U:ℝ)]) (by nlinarith [sq_nonneg (U:ℝ)])

private lemma price_band {Q V U : ℕ} (hV : 1 ≤ V) (hQV : 256 * V ≤ Q) (hUV : U ≤ V) :
    32 ≤ (Q:ℝ)/(4*V) ∧ (Q:ℝ)/(4*V) ≤ (Q:ℝ) ∧
      1 ≤ (Q:ℝ) ∧ (U:ℝ) ≤ (Q:ℝ) := by
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq : 256*(V:ℝ) ≤ Q := by exact_mod_cast hQV
  refine ⟨?_,?_,by linarith,by exact_mod_cast (show U ≤ Q by omega)⟩
  · rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)]
    linarith
  · exact div_le_self (by positivity) (by linarith)

private lemma estimate_short_power {ε q m R u : ℝ} (hε : 0 < ε)
    (hq : 1 ≤ q) (hm : 32 ≤ m) (hmq : m ≤ q) (hr : 1 ≤ R)
    (hu : 0 ≤ u) (huq : u ≤ q) (hR : R ≤ u^2) :
    (m * R * q^2) ^ (ε/5) ≤ q ^ ε := by
  have hre : 0 ≤ R := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hbase : m * R * q^2 ≤ q^5 := by
    calc
      _ ≤ q * q^2 * q^2 := by
        gcongr
        exact hR.trans (by gcongr)
      _ = _ := by ring
  calc
    _ ≤ (q^5)^ (ε/5) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ q)]
      norm_num
      ring_nf

theorem weil_energy (ε : ℝ) (hε : 0 < ε) :
  ∃ K : ℝ, 0 < K ∧ ∀ {Q V U : ℕ} {B:ℝ},
    1 ≤ V → 256 * V ≤ Q → 256 ≤ U → U ≤ V →
    1 ≤ B → B ≤ Q →
    (∑ r ∈ rows U, (dot r (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)
      (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)).re) ≤
    K * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + (Q:ℝ)^2/V) := by
  have ha : ApproxSelf := @has_approx
  obtain ⟨A,hA,hs⟩ := ha.weil lam_weil (ε/5) (by positivity)
  refine ⟨3*(4*A), by positivity, ?_⟩
  intro Q V U B hV hQV hU hUV hB hBQ
  obtain ⟨hm,hmq,hq,huq⟩ := price_band hV hQV hUV
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq₀ : 0 < (Q:ℝ) := by linarith
  have hB₀ : 0 < B := by linarith
  have ht : 1 ≤ (Q:ℝ)^2/B := by
    rw [le_div_iff₀ hB₀]
    nlinarith
  have hu : (Q:ℝ)^2/B ≤ (Q:ℝ)^2 := div_le_self (by positivity) hB
  have hct := chart_fc hm ht β₀_good
  let M : ℝ := Q/(4*(V:ℝ))
  let T : ℝ := (Q:ℝ)^2/B
  have hb (R : ℝ) (hr : (U:ℝ)^2/4 ≤ R) (hR : R ≤ (U:ℝ)^2) :
      (∑ r ∈ levels R, (dot r (seed T (fc M) β₀)
        (seed T (fc M) β₀)).re) ≤
        4 * A * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + (Q:ℝ)^2/V) := by
    have hu₁ : (256:ℝ) ≤ U := by exact_mod_cast hU
    have hR₁ : 1 ≤ R := by nlinarith
    have hp : (M*R*T)^(ε/5) ≤ (Q:ℝ)^ε := by
      refine le_trans ?_ (estimate_short_power hε hq hm hmq hR₁ (Nat.cast_nonneg U) huq hR)
      exact Real.rpow_le_rpow (by unfold M T; positivity)
        (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    have hl : selfMass M R T β₀ ≤ profile M R T :=
      (le_add_of_nonneg_left (by unfold M; positivity : 0 ≤ R+M)).trans (ha.mass_le hm hR₁ ht β₀_good)
    have hh := hl.trans (hs _ R _ hm hR₁ ht)
    have hsqrt : Real.sqrt T ≤ (Q:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, hu⟩
    have hmt : M * Real.sqrt T ≤ (Q:ℝ)^2/V := by
      refine (mul_le_mul_of_nonneg_left hsqrt (by unfold M; positivity)).trans ?_
      unfold M
      field_simp
      nlinarith
    calc
      _ = 4*((Q:ℝ)*V/B) * selfMass M R T β₀ := by
        unfold selfMass
        rw [Finset.mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mass_eq, ← mul_assoc,
            show 4*((Q:ℝ)*V/B)*(M/T)=1 by unfold M T; field_simp, one_mul]
      _ ≤ 4*((Q:ℝ)*V/B)*(A * (Q:ℝ)^ε * ((U:ℝ)^2 + (Q:ℝ)^2/V)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hh.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp hA.le) (add_le_add hR hmt)
          (by positivity) (by positivity)
      _ = _ := by ring
  refine (rows_cost U _ (fun r => dot_nonneg r hct) hb).trans_eq ?_
  ring


end
end Linnik2.Skew

end

/- SkewCross -/
section
namespace Linnik2.Skew
open Real Finset Filter

noncomputable section

/- The two costs are adapted from BlueLinnikSubpowerTripleVariance.EnergyRange.
The positive H argument of cross_cost is now the whole first-cusp price. -/
theorem cross_cost {C D A B Q U V H z F G S W : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 < B) (hQ : 0 ≤ Q)
    (hV : 0 ≤ V) (hz : 0 ≤ z)
    (hH : 0 ≤ H) (h₁ : H*W ≤ z^2 * Q * V) (h₂ : H*U^2 ≤ z^2 * Q * V)
    (hf : F ≤ C*A*B*U^4*H) (hg : G ≤ D*A*(Q*V/B)*(U^2+W))
    (hg₀ : 0 ≤ G) (hs : S^2 ≤ F*G) :
    S ≤ Real.sqrt (2*C*D)*A*z*Q*V*U^2 := by
  have hsum : H*U^2 + H*W ≤ 2*(z^2*Q*V) :=
    (add_le_add h₂ h₁).trans_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  refine (hs.trans (mul_le_mul hf hg hg₀ (by positivity))).trans ?_
  calc
    _ = C*D*A^2*Q*V*U^4 * (H*U^2 + H*W) := by field_simp
    _ ≤ C*D*A^2*Q*V*U^4 * (2*(z^2*Q*V)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 2*C*D by positivity)]
      ring

theorem error_cost {E A Q U V H z : ℝ}
    (hE : 0 < E) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h₁ : H^2 ≤ z^2 * V) (h₂ : H ≤ z*U) :
    E*A*(Q*H^2*U^2 + Q*V*H*U) ≤ 2*E*A*z*Q*V*U^2 := by
  have ht := h₁.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hz hz' (by decide : 2 ≠ 0)) hV)
  calc
    _ ≤ E*A*(Q*(z*V)*U^2 + Q*V*(z*U)*U) := by gcongr
    _ = _ := by ring


end
end Linnik2.Skew

end

/- SkewSecond -/
section
namespace Linnik2.Skew
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo

noncomputable section

theorem second_bound (ε : ℝ) (hε : 0 < ε) :
  ∃ K : ℝ, 0 < K ∧ ∀ {Q V U : ℕ} {B:ℝ},
    1 ≤ V → 256 * V ≤ Q → 256 ≤ U → U ≤ V → 1 ≤ B → B ≤ Q →
    (∑ r ∈ rows U, (dot r (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)
      (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)).re) ≤
    K * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + extra Q U V) := by
  obtain ⟨C,hC,hc⟩ := second_energy ε hε
  obtain ⟨D,hD,hd⟩ := weil_energy ε hε
  refine ⟨max C D, lt_max_of_lt_left hC,?_⟩
  intro Q V U B hV hQV hU hUV hB hBQ
  have hb : 0 < B := zero_lt_one.trans_le hB
  unfold extra
  split
  next h =>
    refine (hc hV hQV (by omega : 1 ≤ U) hUV (by exact_mod_cast h) hB hBQ).trans ?_
    gcongr
    exact le_max_left _ _
  next =>
    refine (hd hV hQV hU hUV hB hBQ).trans ?_
    gcongr
    exact le_max_right _ _


end
end Linnik2.Skew

end

/- SkewBlock -/
section
namespace Linnik2.Skew
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory
noncomputable section

/- The Fricke pairing and pole term are from
BlueLinnikSubpowerTripleVariance.EnergyRange. Both self-energies have changed. -/
private theorem paired_sq {Q B M : ℝ} {U : ℕ} (hQ : 0 < Q) (hB : 0 < B)
    (hM : 32 ≤ M) (hU : 256 ≤ U^2) (s : Finset ℤ) (b : ℕ → ℤ → ℂ) :
    let F := fun r : ℕ => seed (r * B) (trig s (b r)) β₀
    let G := seed (Q^2/B) (fc M) β₀
    0 ≤ (∑ r ∈ rows U, (dot r G G).re) ∧
    (∑ r ∈ rows U, ‖scaledCross r Q B (trig s (b r)) (fc M)‖)^2 ≤
      (∑ r ∈ rows U, (dot r (F r) (F r)).re) * ∑ r ∈ rows U, (dot r G G).re := by
  have hf : Measurable (fc M) := Complex.measurable_ofReal.comp (f_measurable M)
  have hb (x : ℝ) : ‖fc M x‖ ≤ 2 := by
    rw [fc, Complex.norm_real, Real.norm_eq_abs]
    exact f_bound (by linarith) x
  have hp : Function.Periodic (fc M) 1 := fun x => congrArg Complex.ofReal (f_periodic M x)
  have hG := chartTest_seed (T := Q^2/B) (by positivity) β₀_good hf ⟨2,hb⟩
  have hF (r : ℕ) (hr : r ∈ rows U) :
      ChartTest (seed (r*B) (trig s (b r)) β₀) := by
    have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
    exact chartTest_seed (by positivity) β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  refine ⟨sum_nonneg fun r _ => dot_nonneg r hG,
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun r hr => dot_nonneg r (hF r hr))
      (fun r _ => dot_nonneg r hG) ?_⟩
  intro r hr
  have h₂ : 2 ≤ r := by have := (mem_filter.mp hr).2; omega
  have hI : ∃ K : ℝ, ∀ x, ‖trig s (b r) x‖ ≤ K ∧ ‖fc M x‖ ≤ K :=
    ⟨max (∑ n ∈ s, ‖b r n‖) 2, fun x => ⟨(trig_bound s (b r) x).trans (le_max_left _ _),
      (hb x).trans (le_max_right _ _)⟩⟩
  rw [← scaled_fricke h₂ hQ hB (trig_continuous _ _).measurable hf hI (trig_periodic _ _) hp]
  exact fricke_norm_dot_sq_le r (hF r hr) hG

theorem block_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {B z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → 1 ≤ B → B*H ≤ U → a ≠ 0 → a.natAbs ≤ X →
      0 ≤ z → z ≤ 1 → price U H ≤ z^2*V →
      price U H*(U:ℝ)^2 ≤ z^2*Q*V → price U H * extra Q U V ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
        blockIntegral a Q V H U B α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hf⟩ := first_bound ε hε
  obtain ⟨D,hD,hg⟩ := second_bound ε hε
  obtain ⟨E,hE,he⟩ := center_bound ε hε
  refine ⟨2*E + Real.sqrt (2*C*D), by positivity, ?_⟩
  intro X Q V H U B z a hX hQX hV hQV hH hHU hUV hQU hB hBU ha haX hz hz' hz₁ hz₂ hz₄ hz₃ α hα
  have hHU' : H ≤ U := hHU
  have hU := hH.trans hHU'
  have hUQ : U ≤ Q := by omega
  have hQ : 0 < Q := by omega
  have hQ' : 0 < (Q:ℝ) := by positivity
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBQ : B ≤ (Q:ℝ) :=
    (le_mul_of_one_le_right hB'.le (by exact_mod_cast hH : 1 ≤ (H:ℝ))).trans
      (hBU.trans (by exact_mod_cast hUQ))
  have hU₂ : 256 ≤ U^2 := hQU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)
  let M := (Q:ℝ)/(4*V)
  have hM : 32 ≤ M := by
    apply (le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)).mpr
    linarith only [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV, Nat.cast_nonneg (α := ℝ) V]
  let P := fun r => scaledCross r Q B (fullTrig a U H α r) (gc M)
  let R := fun r => scaledCross r Q B (fullTrig a U H α r) (fc M)
  have h₁ := hf hX (hUQ.trans hQX) hH hHU hB hBU ha haX α hα
  have h₂ := hg hV hQV hQU hUV hB hBQ
  have h₃ := he hX hQX hV hQV hH hHU' hUV hB hBQ ha haX α hα
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg Q) (by exact_mod_cast hQX : (Q:ℝ) ≤ X) hε.le
  obtain ⟨hpos,hcross⟩ := paired_sq hQ' hB' hM hU₂ (insert 0 (ns a U H)) (cSum a U H α)
  have hc : (∑ r ∈ rows U, ‖R r‖) ≤
      Real.sqrt (2*C*D)*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 := by
    have hP : 0 ≤ price U H := (sq_nonneg _).trans low
    have hW : 0 ≤ extra Q U V := by unfold extra; split <;> positivity
    exact cross_cost hC hD (by positivity) hB' hQ'.le (by positivity) hz hP hz₄ hz₂
      h₁ (h₂.trans (by gcongr)) hpos hcross
  have hd : (∑ r ∈ rows U, ‖P r - R r‖) ≤
      2*E*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 :=
    h₃.trans (error_cost hE (by positivity) hQ'.le (by positivity)
      (by positivity) hz hz' (low.trans hz₁) hz₃)
  calc
    _ ≤ ∑ r ∈ rows U, (P r).re := mixed_lower a hV hQV hU hB hBQ α
    _ ≤ ∑ r ∈ rows U, (‖P r - R r‖ + ‖R r‖) := by
      refine sum_le_sum fun r _ => (Complex.re_le_norm _).trans ?_
      exact norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact (add_le_add hd hc).trans_eq (by ring)

end
end Linnik2.Skew

end
